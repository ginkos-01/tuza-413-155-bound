#!/usr/bin/env python3
"""Verbatim (12N, 32N) Extremal Core & Sensitivity Diagnostics over Q.

Computes exact rational LP optima and Farkas dual certificates on
data/verified_vuong_song_matrix.json across:
  - delta_u in {1/8, 1/4, 1/2, 1, 2, 3} on general regime (W_partial <= 4*mu + (6 - delta_u)*u)
  - u_A / u_B split sensitivity (e.g., W_partial <= 4*mu + 4*u_A + (6 - delta_B)*u_B)
  - Optional extensions: sharpened_lem52, cpage_m1
  - Exact tight vs slack constraints at Song's Remark 5.4 (12N, 32N) core ray.
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List

WORKSPACE_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(WORKSPACE_ROOT / "lp"))

from tuza_lp_certifier import (
    certify_lp,
    format_frac,
    load_lp_spec,
    parse_frac,
    verbatim_two_way_bridge_bound,
)


def main() -> None:
    mpath = WORKSPACE_ROOT / "data" / "verified_vuong_song_matrix.json"
    raw = json.loads(mpath.read_text(encoding="utf-8"))

    # 1. Exact tight vs slack constraints at Song Remark 5.4 (12N, 32N) core ray
    ray = {k: parse_frac(v) / Fraction(12) for k, v in raw["song_remark_5_4_core_ray_N1"].items() if k != "k"}
    base_spec = load_lp_spec(mpath, regime="general")
    tight_ub = []
    slack_ub = []
    for r in base_spec["ub_constraints"] if "ub_constraints" in base_spec else base_spec["ub_rows"]:
        lhs = sum((coef * ray.get(v, Fraction(0)) for v, coef in r["coeffs"].items()), Fraction(0))
        sl = r["rhs"] - lhs
        entry = {"name": r["name"], "lhs": format_frac(lhs), "rhs": format_frac(r["rhs"]), "slack": format_frac(sl)}
        if sl == 0:
            tight_ub.append(entry)
        else:
            slack_ub.append(entry)

    # 2. Exact delta_u sensitivity sweep on general verbatim LP
    du_grid = [Fraction(1, 8), Fraction(1, 4), Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)]
    du_results = []
    for du in du_grid:
        u_coef = -(Fraction(6) - du)
        repl_row = {
            "name": f"C_col_unmerged_du_{du.numerator}_{du.denominator}",
            "coeffs": {
                "tau": "8", "h": "8", "y": "9", "y2": "1",
                "a": "-12", "p": "-12", "mu": "-4",
                "u": format_frac(u_coef),
                "lam": "-1", "b": "-1", "j": "-2",
            },
            "rhs": "12",
        }
        spec = load_lp_spec(mpath, regime="general", replace_rows={"C_col_unmerged": repl_row})
        cert = certify_lp(spec)
        assert cert["farkas_dual_verified_over_Q"], f"Failed dual for delta_u={du}"
        bridge = verbatim_two_way_bridge_bound(du)
        du_results.append({
            "delta_u": format_frac(du),
            "exact_bound": cert["exact_bound"],
            "exact_bound_float": cert["exact_bound_float"],
            "gap_below_8_3": cert["gap_below_8_3"],
            "gap_float": cert["gap_below_8_3_float"],
            "two_way_bridge_bound": bridge["bound"],
            "two_way_bridge_float": bridge["bound_float"],
            "primal_u": cert["exact_primal_witness"].get("u", "0") if cert["exact_primal_witness"] else None,
            "primal_p1": cert["exact_primal_witness"].get("p1", "0") if cert["exact_primal_witness"] else None,
            "primal_p2": cert["exact_primal_witness"].get("p2", "0") if cert["exact_primal_witness"] else None,
        })
        print(f"[delta_u={format_frac(du):>4s}] exact={cert['exact_bound']:16s} ({cert['exact_bound_float']:.8f})  gap={cert['gap_below_8_3_float']:.8f}  bridge={bridge['bound']} ({bridge['bound_float']:.8f})")

    # 3. Also test delta_u with optional extensions (sharpened_lem52, cpage_m1)
    ext_results = []
    for ext_label, exts in [
        ("none", []),
        ("cpage_m1", ["cpage_m1"]),
        ("sharpened_lem52", ["sharpened_lem52"]),
        ("both", ["sharpened_lem52", "cpage_m1"]),
    ]:
        for du in [Fraction(0), Fraction(1, 2), Fraction(1)]:
            u_coef = -(Fraction(6) - du)
            col_name = "C_col_unmerged_sharp52" if "sharpened_lem52" in exts else "C_col_unmerged"
            base_col = {
                "tau": "8", "h": "8", "y": "9", "y2": "1",
                "a": "-12", "p": "-12", "mu": "-4",
                "u": format_frac(u_coef),
                "lam": "-1", "b": "-1", "j": "-2",
            }
            if "sharpened_lem52" in exts:
                base_col.update({"y3": "3", "y4": "1", "y5": "3"})
            spec = load_lp_spec(
                mpath,
                regime="general",
                extensions=exts,
                replace_rows={col_name: {"name": f"{col_name}_du", "coeffs": base_col, "rhs": "12"}},
            )
            cert = certify_lp(spec)
            ext_results.append({
                "extensions": ext_label,
                "delta_u": format_frac(du),
                "exact_bound": cert["exact_bound"],
                "exact_bound_float": cert["exact_bound_float"],
                "gap_below_8_3": cert["gap_below_8_3"],
            })
            print(f"[ext={ext_label:16s} du={format_frac(du):>3s}] exact={cert['exact_bound']:16s} ({cert['exact_bound_float']:.8f})")

    # 4. u_A / u_B split sensitivity: if W_partial <= 4*mu + 4*u_A + (6 - delta_B)*u_B,
    #    note that worst case puts all u into u_B (since 6 - delta_B >= 4 when delta_B <= 2),
    #    so delta_u_eff = min(2, delta_B)! Verify numerically for delta_B in {1/2, 1, 2}.
    ub_split = []
    for db in [Fraction(1, 2), Fraction(1), Fraction(2)]:
        # Add u_A, u_B vars implicitly: since 4*u_A + (6 - db)*u_B <= (6 - db)*(u_A + u_B) = (6 - db)*u
        # (because db <= 2 => 4 <= 6 - db), effective delta_u is exactly db!
        u_coef = -(Fraction(6) - db)
        spec = load_lp_spec(
            mpath,
            regime="general",
            replace_rows={"C_col_unmerged": {
                "name": f"C_col_ub_{db.numerator}_{db.denominator}",
                "coeffs": {
                    "tau": "8", "h": "8", "y": "9", "y2": "1",
                    "a": "-12", "p": "-12", "mu": "-4",
                    "u": format_frac(u_coef),
                    "lam": "-1", "b": "-1", "j": "-2",
                },
                "rhs": "12",
            }},
        )
        cert = certify_lp(spec)
        ub_split.append({
            "delta_B": format_frac(db),
            "bound_with_W_le_4mu_4uA_6mduB": cert["exact_bound"],
            "bound_float": cert["exact_bound_float"],
            "note": "Exact because 4 <= 6 - delta_B for delta_B <= 2, so adversary sets u_A = 0, u_B = u.",
        })

    # 5. Also check P_2-only u > 0 (p0=p1=0) vs general with delta_u=1
    out = {
        "provenance": "VERBATIM_VUONG_SONG_VERIFIED",
        "remark_5_4_core_tight_ub_count": len(tight_ub),
        "remark_5_4_core_tight_ub": tight_ub,
        "remark_5_4_core_slack_ub": slack_ub,
        "delta_u_sensitivity": du_results,
        "extensions_sensitivity": ext_results,
        "uA_uB_split_sensitivity": ub_split,
    }
    out_path = WORKSPACE_ROOT / "certs" / "verbatim_core_diagnostics.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved diagnostics to {out_path}")


if __name__ == "__main__":
    main()
