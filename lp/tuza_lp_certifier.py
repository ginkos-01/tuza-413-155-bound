#!/usr/bin/env python3
"""Exact Rational LP Certifier for Tuza's Conjecture (< 8/3).

Implements two-stage certification:
  Stage 1: Discovery via scipy.optimize.linprog(method="highs").
  Stage 2: Pure exact-rational (fractions.Fraction / sympy.Rational) Farkas dual
           and primal witness verification over Q (zero floating-point rounding).

Adheres strictly to .agent/rules/exact-rational-lp.md and
.agent/skills/tuza-lp-certifier/SKILL.md.
"""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
import sympy as sp
from scipy.optimize import linprog

WORKSPACE_ROOT = Path(__file__).resolve().parent.parent
EIGHT_THIRDS = Fraction(8, 3)


def parse_frac(val: Any) -> Fraction:
    """Parse exact Fraction strictly from int, str ('p/q' or decimal), or Fraction.

    NEVER accepts Python floats to avoid binary floating-point contamination.
    """
    if isinstance(val, Fraction):
        return val
    if isinstance(val, bool):
        raise ValueError(f"Boolean not allowed as rational: {val}")
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        return Fraction(val.strip())
    raise TypeError(f"Refusing to convert {type(val).__name__} ({val!r}) to exact Fraction")


def frac_to_sp(f: Fraction) -> sp.Rational:
    return sp.Rational(f.numerator, f.denominator)


def sp_to_frac(r: sp.Expr) -> Fraction:
    r = sp.nsimplify(r, rational=True) if not isinstance(r, sp.Rational) else r
    if isinstance(r, sp.Integer):
        return Fraction(int(r), 1)
    if isinstance(r, sp.Rational):
        return Fraction(int(r.p), int(r.q))
    raise ValueError(f"Non-rational SymPy expression encountered: {r!r}")


def format_frac(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else f"{f.numerator}"


def load_lp_spec(
    matrix_path: Path,
    regime: Optional[str] = None,
    candidate_rows: Optional[List[Dict[str, Any]]] = None,
    replace_rows: Optional[Dict[str, Dict[str, Any]]] = None,
    extensions: Optional[List[str]] = None,
    extra_eq: Optional[List[Dict[str, Any]]] = None,
    extra_ub: Optional[List[Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    """Load an LP matrix JSON and apply regime, extensions, replacements, and candidate rows."""
    data = json.loads(Path(matrix_path).read_text(encoding="utf-8"))
    if "provenance" not in data:
        raise ValueError(f"LP matrix {matrix_path} missing required 'provenance' field")

    var_names: List[str] = list(data["variables"])
    obj: Dict[str, Fraction] = {k: parse_frac(v) for k, v in data["objective"].items()}
    eq_rows: List[Dict[str, Any]] = [dict(r) for r in data.get("eq_constraints", [])]
    ub_rows: List[Dict[str, Any]] = [dict(r) for r in data.get("ub_constraints", [])]

    if extensions:
        ext_map = data.get("optional_extensions", {})
        for ext_name in extensions:
            ext = ext_map[ext_name]
            if "replace_row" in ext:
                target = ext["replace_row"]
                ub_rows = [ext["with"] if r["name"] == target else r for r in ub_rows]
            if "add_row" in ext:
                ub_rows.append(dict(ext["add_row"]))
            if "add_eq_row" in ext:
                eq_rows.append(dict(ext["add_eq_row"]))

    if replace_rows:
        for target_name, new_row in replace_rows.items():
            replaced = False
            for i, r in enumerate(ub_rows):
                if r["name"] == target_name:
                    ub_rows[i] = dict(new_row)
                    replaced = True
                    break
            if not replaced:
                for i, r in enumerate(eq_rows):
                    if r["name"] == target_name:
                        eq_rows[i] = dict(new_row)
                        replaced = True
                        break
            if not replaced:
                raise KeyError(f"Row {target_name!r} not found for replacement")

    if regime is not None:
        reg_map = data.get("regimes", {})
        if regime not in reg_map:
            raise KeyError(f"Regime {regime!r} not found in {matrix_path}; available: {list(reg_map)}")
        reg = reg_map[regime]
        eq_rows.extend(dict(r) for r in reg.get("extra_eq", []))
        ub_rows.extend(dict(r) for r in reg.get("extra_ub", []))

    if extra_eq:
        eq_rows.extend(dict(r) for r in extra_eq)
    if extra_ub:
        ub_rows.extend(dict(r) for r in extra_ub)
    if candidate_rows:
        for crow in candidate_rows:
            if crow.get("sense", "le") == "eq":
                eq_rows.append(dict(crow))
            else:
                ub_rows.append(dict(crow))

    # Convert all coefficients strictly to Fractions
    def convert_row(r: Dict[str, Any]) -> Dict[str, Any]:
        return {
            "name": r["name"],
            "coeffs": {k: parse_frac(v) for k, v in r["coeffs"].items()},
            "rhs": parse_frac(r["rhs"]),
            "source": r.get("source", ""),
        }

    return {
        "name": data.get("name", matrix_path.stem),
        "provenance": data["provenance"],
        "paper_sha256": data.get("paper_sha256", {}),
        "regime": regime,
        "variables": var_names,
        "objective": obj,
        "eq_rows": [convert_row(r) for r in eq_rows],
        "ub_rows": [convert_row(r) for r in ub_rows],
        "raw": data,
    }


def verify_farkas_dual(
    spec: Dict[str, Any],
    y_ub: Dict[str, Fraction],
    y_eq: Dict[str, Fraction],
) -> Tuple[bool, Fraction, List[str]]:
    """Verify exact Farkas dual feasibility over Q for maximizing c^T x s.t. A_ub x <= b_ub, A_eq x = b_eq, x >= 0."""
    errors: List[str] = []
    ub_map = {r["name"]: r for r in spec["ub_rows"]}
    eq_map = {r["name"]: r for r in spec["eq_rows"]}

    # 1. Dual non-negativity on inequality constraints
    for name, val in y_ub.items():
        if name not in ub_map:
            errors.append(f"Unknown ub constraint in dual: {name}")
        elif val < 0:
            errors.append(f"Negative dual multiplier on ub row {name}: {val}")

    for name in y_eq:
        if name not in eq_map:
            errors.append(f"Unknown eq constraint in dual: {name}")

    # 2. Exact column feasibility: (y_ub^T A_ub + y_eq^T A_eq)_j >= c_j
    for v in spec["variables"]:
        lhs = Fraction(0)
        for name, val in y_ub.items():
            if val != 0 and name in ub_map:
                lhs += val * ub_map[name]["coeffs"].get(v, Fraction(0))
        for name, val in y_eq.items():
            if val != 0 and name in eq_map:
                lhs += val * eq_map[name]["coeffs"].get(v, Fraction(0))
        cj = spec["objective"].get(v, Fraction(0))
        if lhs < cj:
            errors.append(f"Dual infeasibility on variable {v}: lhs={lhs} < c={cj} (diff={lhs - cj})")

    # 3. Exact upper bound: y_ub^T b_ub + y_eq^T b_eq
    bound = Fraction(0)
    for name, val in y_ub.items():
        if val != 0 and name in ub_map:
            bound += val * ub_map[name]["rhs"]
    for name, val in y_eq.items():
        if val != 0 and name in eq_map:
            bound += val * eq_map[name]["rhs"]

    return (len(errors) == 0), bound, errors


def verify_primal_witness(
    spec: Dict[str, Any],
    x: Dict[str, Fraction],
) -> Tuple[bool, Fraction, List[str]]:
    """Verify exact rational primal feasibility and objective value over Q."""
    errors: List[str] = []
    for v in spec["variables"]:
        xv = x.get(v, Fraction(0))
        if xv < 0:
            errors.append(f"Negative primal variable {v} = {xv}")

    for r in spec["eq_rows"]:
        lhs = sum((coef * x.get(v, Fraction(0)) for v, coef in r["coeffs"].items()), Fraction(0))
        if lhs != r["rhs"]:
            errors.append(f"Eq violation on {r['name']}: lhs={lhs} != rhs={r['rhs']}")

    for r in spec["ub_rows"]:
        lhs = sum((coef * x.get(v, Fraction(0)) for v, coef in r["coeffs"].items()), Fraction(0))
        if lhs > r["rhs"]:
            errors.append(f"Ub violation on {r['name']}: lhs={lhs} > rhs={r['rhs']}")

    obj_val = sum((coef * x.get(v, Fraction(0)) for v, coef in spec["objective"].items()), Fraction(0))
    return (len(errors) == 0), obj_val, errors


def _solve_exact_system_hinted(
    spec: Dict[str, Any],
    res: Any,
    max_den: int = 100000,
) -> Tuple[Optional[Dict[str, Fraction]], Optional[Dict[str, Fraction]], Optional[Dict[str, Fraction]]]:
    """Attempt fast exact rational dual & primal reconstruction from HiGHS solution."""
    vars_list = spec["variables"]
    ub_rows = spec["ub_rows"]
    eq_rows = spec["eq_rows"]

    # Check primal via rational limit_denominator first (exact verification follows)
    x_cand: Dict[str, Fraction] = {}
    for j, v in enumerate(vars_list):
        xv = float(res.x[j])
        x_cand[v] = Fraction(0) if abs(xv) < 1e-11 else Fraction(xv).limit_denominator(max_den)
    primal_ok, _, _ = verify_primal_witness(spec, x_cand)
    primal_exact = x_cand if primal_ok else None

    # Check dual via rational limit_denominator (note scipy marginals for max c^T x via min -c^T x:
    # dual of min -c^T x s.t. A_ub x <= b_ub has marginals <= 0, so y_ub = -marginals >= 0,
    # and y_eq = -eq_marginals).
    y_ub_cand: Dict[str, Fraction] = {}
    for i, r in enumerate(ub_rows):
        mv = -float(res.ineqlin.marginals[i]) if res.ineqlin.marginals is not None else 0.0
        y_ub_cand[r["name"]] = Fraction(0) if mv < 1e-11 else Fraction(mv).limit_denominator(max_den)
    y_eq_cand: Dict[str, Fraction] = {}
    for i, r in enumerate(eq_rows):
        mv = -float(res.eqlin.marginals[i]) if res.eqlin.marginals is not None else 0.0
        y_eq_cand[r["name"]] = Fraction(0) if abs(mv) < 1e-11 else Fraction(mv).limit_denominator(max_den)

    dual_ok, d_bound, _ = verify_farkas_dual(spec, y_ub_cand, y_eq_cand)
    if dual_ok and (primal_exact is None or abs(float(d_bound) - (-res.fun)) < 1e-9):
        return (
            {k: v for k, v in y_ub_cand.items() if v != 0},
            {k: v for k, v in y_eq_cand.items() if v != 0},
            primal_exact,
        )
    return None, None, primal_exact


def _solve_exact_basis_sympy(
    spec: Dict[str, Any],
    res: Any,
) -> Tuple[Optional[Dict[str, Fraction]], Optional[Dict[str, Fraction]]]:
    """Extract active basis columns/rows from HiGHS and solve y^T A_B = c_B^T exactly in SymPy."""
    vars_list = spec["variables"]
    ub_rows = spec["ub_rows"]
    eq_rows = spec["eq_rows"]

    active_var_idx = [j for j, xv in enumerate(res.x) if xv > 1e-9]
    # Active ub rows: either nonzero dual or near-zero slack
    ub_slack = res.ineqlin.residual if hasattr(res.ineqlin, "residual") else np.array([1.0] * len(ub_rows))
    active_ub_idx = []
    for i in range(len(ub_rows)):
        mv = -float(res.ineqlin.marginals[i])
        if mv > 1e-9:
            active_ub_idx.append(i)
    # Also try including tight ub rows if needed
    tight_ub_idx = [i for i in range(len(ub_rows)) if abs(float(ub_slack[i])) < 1e-8]

    for ub_set in (active_ub_idx, sorted(set(active_ub_idx) | set(tight_ub_idx))):
        # Build symbolic matrix M * y = rhs for variables in active_var_idx
        row_items = [("ub", i, ub_rows[i]) for i in ub_set] + [("eq", i, eq_rows[i]) for i in range(len(eq_rows))]
        if not row_items or not active_var_idx:
            continue
        A_T_rows = []
        rhs_vec = []
        for j in active_var_idx:
            v = vars_list[j]
            A_T_rows.append([frac_to_sp(r["coeffs"].get(v, Fraction(0))) for _, _, r in row_items])
            rhs_vec.append(frac_to_sp(spec["objective"].get(v, Fraction(0))))
        # Add objective target row: y^T b == exact rational limit of -res.fun
        target_f = Fraction(-float(res.fun)).limit_denominator(50000)
        A_T_rows.append([frac_to_sp(r["rhs"]) for _, _, r in row_items])
        rhs_vec.append(frac_to_sp(target_f))

        M = sp.Matrix(A_T_rows)
        rhs_m = sp.Matrix(rhs_vec)
        try:
            sols = sp.linsolve((M, rhs_m))
        except Exception:
            continue
        if not sols:
            continue
        sol_tuple = next(iter(sols))
        # Only immediately accept unique/parameter-free exact solution; if free symbols exist, substitute 0
        free_syms = list(sp.Tuple(*sol_tuple).free_symbols)
        if not free_syms:
            y_ub_d, y_eq_d = {}, {}
            for (kind, _, r), val in zip(row_items, sol_tuple):
                fv = sp_to_frac(val)
                if fv == 0:
                    continue
                if kind == "ub":
                    y_ub_d[r["name"]] = fv
                else:
                    y_eq_d[r["name"]] = fv
            ok, _, _ = verify_farkas_dual(spec, y_ub_d, y_eq_d)
            if ok:
                return y_ub_d, y_eq_d
        else:
            # Solve small exact dual LP via sympy.solvers.simplex? Or pin free symbols to 0 if feasible
            subs_zero = {sym: 0 for sym in free_syms}
            y_ub_d, y_eq_d = {}, {}
            for (kind, _, r), val in zip(row_items, sol_tuple):
                fv = sp_to_frac(val.subs(subs_zero))
                if fv == 0:
                    continue
                if kind == "ub":
                    y_ub_d[r["name"]] = fv
                else:
                    y_eq_d[r["name"]] = fv
            ok, _, _ = verify_farkas_dual(spec, y_ub_d, y_eq_d)
            if ok:
                return y_ub_d, y_eq_d
    return None, None


def _solve_exact_dual_simplex_fallback(
    spec: Dict[str, Any],
    target_bound: Optional[Fraction] = None,
) -> Tuple[Optional[Dict[str, Fraction]], Optional[Dict[str, Fraction]], Optional[Fraction]]:
    """Exact rational dual solve over Q using sympy.solvers.simplex.lpmin (fallback for degenerate bases)."""
    from sympy.solvers.simplex import lpmin

    # Dual LP: min y_ub^T b_ub + y_eq_pos^T b_eq - y_eq_neg^T b_eq
    # s.t. y_ub^T A_ub + (y_eq_pos - y_eq_neg)^T A_eq >= c^T, y_ub >= 0, y_eq_pos >= 0, y_eq_neg >= 0
    ub_rows = spec["ub_rows"]
    eq_rows = spec["eq_rows"]
    n_ub = len(ub_rows)
    n_eq = len(eq_rows)
    n_d = n_ub + 2 * n_eq

    c_dual = (
        [frac_to_sp(r["rhs"]) for r in ub_rows]
        + [frac_to_sp(r["rhs"]) for r in eq_rows]
        + [frac_to_sp(-r["rhs"]) for r in eq_rows]
    )
    # lpmin expects A * y <= b, so negate A^T y >= c => (-A^T) y <= -c
    A_dual = []
    b_dual = []
    for v in spec["variables"]:
        row = (
            [frac_to_sp(-r["coeffs"].get(v, Fraction(0))) for r in ub_rows]
            + [frac_to_sp(-r["coeffs"].get(v, Fraction(0))) for r in eq_rows]
            + [frac_to_sp(r["coeffs"].get(v, Fraction(0))) for r in eq_rows]
        )
        A_dual.append(row)
        b_dual.append(frac_to_sp(-spec["objective"].get(v, Fraction(0))))

    val, pt = lpmin(c_dual, A_dual, b_dual)
    y_ub_d: Dict[str, Fraction] = {}
    y_eq_d: Dict[str, Fraction] = {}
    for i, r in enumerate(ub_rows):
        fv = sp_to_frac(pt[i])
        if fv != 0:
            y_ub_d[r["name"]] = fv
    for i, r in enumerate(eq_rows):
        fv = sp_to_frac(pt[n_ub + i] - pt[n_ub + n_eq + i])
        if fv != 0:
            y_eq_d[r["name"]] = fv
    ok, bound, errs = verify_farkas_dual(spec, y_ub_d, y_eq_d)
    if not ok:
        raise RuntimeError(f"Exact SymPy lpmin dual failed verification: {errs}")
    return y_ub_d, y_eq_d, bound


def _solve_exact_primal_fallback(spec: Dict[str, Any]) -> Optional[Dict[str, Fraction]]:
    """Exact rational primal solve using sympy.solvers.simplex.lpmax."""
    from sympy.solvers.simplex import lpmax

    vars_list = spec["variables"]
    c_p = [frac_to_sp(spec["objective"].get(v, Fraction(0))) for v in vars_list]
    A_p = []
    b_p = []
    for r in spec["ub_rows"]:
        A_p.append([frac_to_sp(r["coeffs"].get(v, Fraction(0))) for v in vars_list])
        b_p.append(frac_to_sp(r["rhs"]))
    for r in spec["eq_rows"]:
        A_p.append([frac_to_sp(r["coeffs"].get(v, Fraction(0))) for v in vars_list])
        b_p.append(frac_to_sp(r["rhs"]))
        A_p.append([frac_to_sp(-r["coeffs"].get(v, Fraction(0))) for v in vars_list])
        b_p.append(frac_to_sp(-r["rhs"]))
    try:
        _, pt = lpmax(c_p, A_p, b_p)
    except Exception:
        return None
    x_d = {v: sp_to_frac(pt[j]) for j, v in enumerate(vars_list) if sp_to_frac(pt[j]) != 0}
    ok, _, _ = verify_primal_witness(spec, x_d)
    return x_d if ok else None


def certify_lp(
    spec: Dict[str, Any],
    use_exact_fallback: bool = True,
) -> Dict[str, Any]:
    """Run two-stage exact rational certification on an LP spec."""
    vars_list = spec["variables"]
    idx = {v: j for j, v in enumerate(vars_list)}
    n = len(vars_list)

    # Stage 1: HiGHS floating-point discovery
    c_np = np.array([-float(spec["objective"].get(v, Fraction(0))) for v in vars_list], dtype=float)
    A_ub_np = np.zeros((len(spec["ub_rows"]), n), dtype=float) if spec["ub_rows"] else None
    b_ub_np = np.zeros(len(spec["ub_rows"]), dtype=float) if spec["ub_rows"] else None
    for i, r in enumerate(spec["ub_rows"]):
        for v, coef in r["coeffs"].items():
            A_ub_np[i, idx[v]] = float(coef)
        b_ub_np[i] = float(r["rhs"])

    A_eq_np = np.zeros((len(spec["eq_rows"]), n), dtype=float) if spec["eq_rows"] else None
    b_eq_np = np.zeros(len(spec["eq_rows"]), dtype=float) if spec["eq_rows"] else None
    for i, r in enumerate(spec["eq_rows"]):
        for v, coef in r["coeffs"].items():
            A_eq_np[i, idx[v]] = float(coef)
        b_eq_np[i] = float(r["rhs"])

    res = linprog(
        c_np,
        A_ub=A_ub_np,
        b_ub=b_ub_np,
        A_eq=A_eq_np,
        b_eq=b_eq_np,
        bounds=(0, None),
        method="highs",
    )
    if not res.success:
        return {
            "status": "FAIL_PRIMAL_INFEASIBLE_OR_UNBOUNDED",
            "provenance": spec["provenance"],
            "name": spec["name"],
            "regime": spec["regime"],
            "highs_message": str(res.message),
        }

    # Stage 2: Exact rational dual & primal reconstruction and verification over Q
    method_used = "highs_hint_exact_check"
    y_ub, y_eq, x_primal = _solve_exact_system_hinted(spec, res)

    if y_ub is None:
        method_used = "sympy_active_basis_solve"
        y_ub, y_eq = _solve_exact_basis_sympy(spec, res)

    if y_ub is None and use_exact_fallback:
        method_used = "sympy_exact_simplex_dual"
        y_ub, y_eq, _ = _solve_exact_dual_simplex_fallback(spec)

    if y_ub is None:
        return {
            "status": "FAIL_INVALID_DUAL",
            "provenance": spec["provenance"],
            "name": spec["name"],
            "regime": spec["regime"],
            "highs_fun": -float(res.fun),
        }

    dual_ok, exact_bound, dual_errs = verify_farkas_dual(spec, y_ub, y_eq)
    if not dual_ok:
        return {
            "status": "FAIL_INVALID_DUAL",
            "provenance": spec["provenance"],
            "name": spec["name"],
            "regime": spec["regime"],
            "errors": dual_errs,
        }

    # Verify exact primal witness matches dual bound (strong duality certificate)
    primal_obj: Optional[Fraction] = None
    primal_ok = False
    if x_primal is not None:
        primal_ok, primal_obj, _ = verify_primal_witness(spec, x_primal)
    if not primal_ok or primal_obj != exact_bound:
        x_fb = _solve_exact_primal_fallback(spec)
        if x_fb is not None:
            primal_ok, primal_obj, _ = verify_primal_witness(spec, x_fb)
            if primal_ok:
                x_primal = x_fb

    gap = EIGHT_THIRDS - exact_bound
    if exact_bound < EIGHT_THIRDS:
        status = "PASS_STRICT_BELOW_8_3"
    elif exact_bound == EIGHT_THIRDS:
        status = "PASS_NO_IMPROVEMENT"
    else:
        status = "FAIL_ABOVE_8_3"

    # Identify active (tight) rows at primal witness if available
    active_rows: List[str] = []
    if x_primal is not None:
        for r in spec["ub_rows"]:
            lhs = sum((coef * x_primal.get(v, Fraction(0)) for v, coef in r["coeffs"].items()), Fraction(0))
            if lhs == r["rhs"]:
                active_rows.append(r["name"])
    else:
        active_rows = sorted(y_ub.keys())

    cert: Dict[str, Any] = {
        "status": status,
        "name": spec["name"],
        "provenance": spec["provenance"],
        "paper_sha256": spec.get("paper_sha256", {}),
        "regime": spec["regime"],
        "certification_method": method_used,
        "exact_bound": format_frac(exact_bound),
        "exact_bound_num": exact_bound.numerator,
        "exact_bound_den": exact_bound.denominator,
        "exact_bound_float": float(exact_bound),
        "gap_below_8_3": format_frac(gap),
        "gap_below_8_3_num": gap.numerator,
        "gap_below_8_3_den": gap.denominator,
        "gap_below_8_3_float": float(gap),
        "farkas_dual_verified_over_Q": True,
        "strong_duality_primal_verified_over_Q": bool(primal_ok and primal_obj == exact_bound),
        "active_rows": active_rows,
        "exact_dual_multipliers": {
            "ub": {k: format_frac(v) for k, v in y_ub.items()},
            "eq": {k: format_frac(v) for k, v in y_eq.items()},
        },
        "exact_primal_witness": {k: format_frac(v) for k, v in x_primal.items()} if x_primal is not None else None,
        "highs_float_opt": -float(res.fun),
    }
    return cert


def three_way_elimination_bound(
    delta_u: Fraction,
    C_eta: Fraction,
    C_u_grid: List[Fraction],
) -> Dict[str, Dict[str, Any]]:
    """Compute exact model-independent 3-way elimination bounds from Section 4 Level A."""
    out: Dict[str, Dict[str, Any]] = {}
    for cu in C_u_grid:
        drop = (Fraction(8) * delta_u) / (
            Fraction(3) * (Fraction(9) * C_eta * cu + Fraction(108) * cu + Fraction(772) * delta_u)
        )
        b = EIGHT_THIRDS - drop
        out[str(cu)] = {
            "bound": format_frac(b),
            "bound_float": float(b),
            "drop_below_8_3": format_frac(drop),
            "drop_float": float(drop),
        }
    return out


def verbatim_two_way_bridge_bound(delta_u: Fraction) -> Dict[str, Any]:
    """Exact verbatim 2-way elimination between 27*tau <= 72*k and 317*tau <= 845*k + 19*u.

    Combining (27*tau + delta_u*u <= 72*k) * 19 + (317*tau - 19*u <= 845*k) * delta_u:
        (513 + 317*delta_u) * tau <= (1368 + 845*delta_u) * k
    """
    num = Fraction(1368) + Fraction(845) * delta_u
    den = Fraction(513) + Fraction(317) * delta_u
    b = num / den
    gap = EIGHT_THIRDS - b
    return {
        "delta_u": format_frac(delta_u),
        "bound": format_frac(b),
        "bound_float": float(b),
        "gap_below_8_3": format_frac(gap),
        "gap_float": float(gap),
    }


def certify_candidate_file(candidate_path: Path, out_path: Optional[Path] = None) -> Dict[str, Any]:
    """Execute the full SKILL.md protocol for a candidate JSON file."""
    cand = json.loads(candidate_path.read_text(encoding="utf-8"))
    matrix_path = Path(cand["matrix_path"])
    if not matrix_path.is_absolute():
        matrix_path = WORKSPACE_ROOT / matrix_path

    # Step 1: Audit prerequisite gate
    for crow in cand.get("candidate_rows", []):
        audit_path_str = crow.get("audit_cert_path")
        if not audit_path_str:
            print(f"REJECT: candidate row {crow.get('name')} missing audit_cert_path", file=sys.stderr)
            sys.exit(1)
        ap = Path(audit_path_str)
        if not ap.is_absolute():
            ap = WORKSPACE_ROOT / ap
        if not ap.exists():
            print(f"REJECT: audit_cert_path {ap} does not exist", file=sys.stderr)
            sys.exit(1)
        ac = json.loads(ap.read_text(encoding="utf-8"))
        if ac.get("status") != "PASS_ZERO_VIOLATIONS":
            print(f"REJECT: audit status is {ac.get('status')!r}, expected 'PASS_ZERO_VIOLATIONS'", file=sys.stderr)
            sys.exit(1)

    # Step 2: Baseline ablation regression (without candidate rows)
    base_spec = load_lp_spec(matrix_path, regime=cand.get("regime", "general"))
    base_cert = certify_lp(base_spec)
    ablation_ok = base_cert["exact_bound"] == "8/3" and base_cert["farkas_dual_verified_over_Q"]
    if not ablation_ok:
        raise RuntimeError(f"Baseline ablation check failed: {base_cert['exact_bound']}")

    # Step 3: Append candidate rows and certify
    cand_rows = []
    for crow in cand.get("candidate_rows", []):
        if crow.get("eta_scope") == "eta_zero_only" and "eta" not in crow.get("coeffs", {}):
            raise ValueError(f"eta_zero_only row {crow['name']} requires explicit -C_eta * eta relaxation")
        cand_rows.append(crow)

    new_spec = load_lp_spec(matrix_path, regime=cand.get("regime", "general"), candidate_rows=cand_rows)
    cert = certify_lp(new_spec)
    cert["baseline_ablation_passed"] = ablation_ok

    # Step 4: Model-independent sanity cross-check
    interp = cand.get("interpolation_params")
    if interp:
        du = parse_frac(interp["delta_u"])
        ce = parse_frac(interp.get("C_eta", "0"))
        cu_grid = [parse_frac(x) for x in interp.get("C_u_grid", [18, 36, 72, 144])]
        cert["three_way_elimination_bounds"] = three_way_elimination_bound(du, ce, cu_grid)
        cert["verbatim_two_way_bridge"] = verbatim_two_way_bridge_bound(du)

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(cert, indent=2), encoding="utf-8")
    return cert


def main() -> None:
    parser = argparse.ArgumentParser(description="Tuza Exact Rational LP Certifier")
    parser.add_argument("--matrix", type=str, default=None, help="Path to LP matrix JSON")
    parser.add_argument("--regime", type=str, default=None, help="Regime name inside matrix JSON")
    parser.add_argument("--candidate", type=str, default=None, help="Path to candidate JSON spec")
    parser.add_argument("--out", type=str, default=None, help="Output certificate JSON path")
    parser.add_argument("--ext", action="append", default=[], help="Optional extension name(s)")
    args = parser.parse_args()

    if args.candidate:
        cert = certify_candidate_file(Path(args.candidate), Path(args.out) if args.out else None)
    elif args.matrix:
        spec = load_lp_spec(Path(args.matrix), regime=args.regime, extensions=args.ext)
        cert = certify_lp(spec)
        if args.out:
            p = Path(args.out)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps(cert, indent=2), encoding="utf-8")
    else:
        parser.error("Provide either --matrix or --candidate")
        return

    print(json.dumps({
        "status": cert["status"],
        "name": cert["name"],
        "provenance": cert["provenance"],
        "regime": cert.get("regime"),
        "exact_bound": cert.get("exact_bound"),
        "gap_below_8_3": cert.get("gap_below_8_3"),
        "method": cert.get("certification_method"),
        "farkas_dual_verified_over_Q": cert.get("farkas_dual_verified_over_Q"),
        "strong_duality_primal_verified_over_Q": cert.get("strong_duality_primal_verified_over_Q"),
    }, indent=2))


if __name__ == "__main__":
    main()
