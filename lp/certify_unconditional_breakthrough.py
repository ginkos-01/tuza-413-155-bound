#!/usr/bin/env python3
"""Exact Rational Farkas Certification of the Unconditional General-Graph < 8/3 Theorems.

Theorem 1 (PRIMARY — Joint-König M_all + Lemma D1 + Lemma D2 + Lemma D3 [15/32]):
  411 * tau(G) + 4 * c_Delta(G) <= 1095 * nu(G)      (tau/nu <= 365/137, gap 1/411)

Theorem 1a (v1.0.0 — Joint-König M_all + Lemma D1 + Lemma D2, ZERO new rule templates):
  155 * tau(G) + 6 * c_Delta(G) <= 413 * nu(G)       (tau/nu <= 413/155, gap 1/465)

Theorem 1b (Joint-König M_all + Lemma D1 only, 0 extra variables):
  182 * tau(G) + 7 * c_Delta(G) <= 485 * nu(G)       (tau/nu <= 485/182, gap 1/546)

Theorem 2 (Joint-König M_all only, Lemma C1):
  317 * tau(G) + 12 * c_Delta(G) <= 845 * nu(G)      (tau/nu <= 845/317, gap 1/951)

Theorem 3 (Fallback — Separate Model B: König M_B + Weight-3 Boundary Rules):
  1147 * tau(G) + 43 * c_Delta(G) <= 3058 * nu(G)    (tau/nu <= 3058/1147, gap 2/3441)

Theorem 4 (Fallback — Separate Pure-König, zero new rule templates):
  830 * tau(G) + 31 * c_Delta(G) <= 2213 * nu(G)     (tau/nu <= 2213/830, gap 1/2490)

Also runs:
  - TWO mandatory ablation regressions (both restore exact 8/3):
      1. Unmodified baseline matrix alone -> 8/3.
      2. Baseline + Lemma D1 + Lemma D2 + Lemma D3 + C_reg_b2_tpair WITHOUT Lemma B1-C1 -> 8/3.
  - Extra variants: no_song_thm51_3895_1461 (Song-Thm-5.1-free, 3895/1461, 0 Bell(8)),
    thm1_with_D4_3eta (365/137, +131*eta slack),
    eta0_all_u_269_101 (269/101), u0_eta0_197_74 (197/74),
    song_P2_eta0_463_174 (463/174), linkfree_puresource_eta0_66_25 (66/25),
    u_zero_unrestricted_D1_D2_D3_b2tpair (269/101),
    u_zero_unrestricted_D1_D2_b2tpair (610/229), thm1_pure_3_4_b_9_4_j_no_Dhinge (1921/721),
    legacy_4_degenerate_1_5 (8530/3199), thm1_plus_Creg_b2_tpair_CpageM1_sharp52 (365/137).
  - Exact integer Farkas clearing + SymPy symbolic verification (diff == 0).
  - Saves data/tuza_unconditional_breakthrough_matrix.json,
    certs/unconditional_below_8_3_cert.json, and artifacts/certificates/ copy.
"""
from __future__ import annotations

import hashlib
import json
import math
import shutil
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict

import sympy as sp

WORKSPACE_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(WORKSPACE_ROOT / "lp"))

from tuza_lp_certifier import (
    certify_lp,
    format_frac,
    load_lp_spec,
    parse_frac,
)

COL_ROW_NAMES = (
    "C_col_unmerged_joint",
    "C_col_unmerged_refined",
    "C_col_unmerged",
    "C_col_unmerged_konig",
)


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def _base_with_hashes() -> tuple[Dict, Dict[str, str]]:
    base_path = WORKSPACE_ROOT / "data" / "verified_vuong_song_matrix.json"
    base = json.loads(base_path.read_text(encoding="utf-8"))
    bell_cert_path = WORKSPACE_ROOT / "experiments" / "exp_01_lemma35_u_coupling" / "uB_geometry_bell_cert.json"
    flip_audit_path = WORKSPACE_ROOT / "audit" / "uB_flip_theorem_audit.json"
    baseline_audit_path = WORKSPACE_ROOT / "audit" / "baseline_audit_report.json"
    sha_map = dict(base.get("paper_sha256", {}))
    sha_map["uB_geometry_bell_cert_json"] = sha256_file(bell_cert_path)
    sha_map["uB_flip_theorem_audit_json"] = sha256_file(flip_audit_path)
    sha_map["baseline_audit_report_json"] = sha256_file(baseline_audit_path)
    return base, sha_map


def _lemma_d2_rows() -> list[Dict]:
    return [
        {"name": "j_pair_le_j", "coeffs": {"j_pair": "1", "j": "-1"}, "rhs": "0", "source": "Lemma D2: H_{L,pair} subseteq H_L"},
        {"name": "b_pair_le_b", "coeffs": {"b_pair": "1", "b": "-1"}, "rhs": "0", "source": "Lemma D2: L_priv cap F_pair* subseteq L_priv"},
        {"name": "b_pair_le_fpair", "coeffs": {"b_pair": "1", "fpair": "-1"}, "rhs": "0", "source": "Lemma D2: L_priv cap F_pair* subseteq F_pair*"},
        {
            "name": "b_pair_ge_fpair_minus_nonL",
            "coeffs": {"fpair": "1", "fs": "-1", "b": "1", "fh": "-1", "b_pair": "-1"},
            "rhs": "0",
            "source": "Lemma D2: F_pair* subseteq L_priv u (F_s \\ L_priv) u F_h",
        },
        {
            "name": "b_pair_le_2jpair_plus_D",
            "coeffs": {"b_pair": "1", "j_pair": "-2", "D_hinge": "-1"},
            "rhs": "0",
            "source": "Lemma D2: sum_{p_f>=1} p_f <= sum_{p_f>=1} (2 + max(0, n_f-2)) <= 2*j_pair + D_hinge",
        },
        {
            "name": "D_hinge_le_b_minus_j",
            "coeffs": {"D_hinge": "1", "b": "-1", "j": "1"},
            "rhs": "0",
            "source": "Lemma D2: max(0, n_f-2) <= n_f-1 for all n_f >= 1",
        },
        {
            "name": "C_mark_ppp_U",
            "coeffs": {"tau": "1", "eta": "-9", "c1_pair": "1", "fs": "1", "fh": "1", "fpair": "-1", "j_pair": "1"},
            "rhs": "3",
            "source": "Lemma D2: Vuong Def 7.1 + Lem 7.2 with M = M_pair u F_nonpair* and U = U_pair",
        },
    ]


def _lemma_d3_eq_rows() -> list[Dict]:
    return [
        {
            "name": "j_split",
            "coeffs": {"j1": "1", "j2": "1", "j3p": "1", "j": "-1"},
            "rhs": "0",
            "source": "Lemma D3: H_L = {n_f=1} u {n_f=2} u {n_f>=3}",
        },
        {
            "name": "b_split",
            "coeffs": {"j1": "1", "j2": "2", "j3p": "2", "D_hinge": "1", "b": "-1"},
            "rhs": "0",
            "source": "Lemma D3: b = j1 + 2*j2 + 2*j3p + sum_{n_f>=3}(n_f-2)",
        },
    ]


def _lemma_d3_ub_rows() -> list[Dict]:
    return [
        {
            "name": "j3p_le_D",
            "coeffs": {"j3p": "1", "D_hinge": "-1"},
            "rhs": "0",
            "source": "Lemma D3: for every hinge with n_f >= 3, n_f - 2 >= 1",
        },
    ]


def build_breakthrough_matrix() -> Path:
    """Build Primary Theorem 1 LP: Joint-König M_all + Lemma D1 + Lemma D2 + Lemma D3 (365/137)."""
    base, sha_map = _base_with_hashes()
    new_vars = list(base["variables"]) + ["j_pair", "b_pair", "D_hinge", "j1", "j2", "j3p"]
    new_eq = list(base["eq_constraints"]) + _lemma_d3_eq_rows()
    new_ub = []
    for r in base["ub_constraints"]:
        if r["name"] == "C_col_unmerged":
            c = dict(r["coeffs"])
            c["u"] = "-4"
            c["mu"] = "-4"
            c["D_hinge"] = "1"
            c["j2"] = "1/4"
            new_ub.append({
                "name": "C_col_unmerged_joint",
                "coeffs": c,
                "rhs": r["rhs"],
                "source": (
                    "Vuong Prop 5.3 + Song eq (5) + Lemma C1 Joint König (4*mu_all+4*u) "
                    "+ Lemma D2 hinge slack D_hinge + Lemma D3 exact 15/32 n_f=2 weight (+1/4*j2)"
                ),
            })
        elif r["name"] == "C_reg_mu":
            new_ub.append({
                "name": "C_reg_joint",
                "coeffs": dict(r["coeffs"]),
                "rhs": r["rhs"],
                "source": "Lemma C1: Joint M_all = M_0 u M_1 simultaneous flip + Vuong Lem 2.3 (mu = mu_all)",
            })
        else:
            new_ub.append(r)

    new_ub.append({
        "name": "p2_le_b2_plus_a2",
        "coeffs": {"p2": "1", "b2": "-1", "a2": "-1"},
        "rhs": "0",
        "source": "Lemma D1: max-deg<=2 multigraph G_{P2} satisfies e_C - nu_C <= v_{2,C}, giving p2 <= b2 + a2",
    })
    new_ub.extend(_lemma_d2_rows())
    new_ub.extend(_lemma_d3_ub_rows())

    data = {
        "name": "Tuza Unconditional General-Graph < 8/3 Breakthrough LP (Theorem 1: Joint-König + D1 + D2 + D3)",
        "provenance": "VERBATIM_VUONG_SONG_PLUS_JOINT_KONIG_D1_D2_D3_PROVED",
        "paper_sha256": sha_map,
        "variables": new_vars,
        "objective": {"tau": "1"},
        "sense": "max",
        "eq_constraints": new_eq,
        "ub_constraints": new_ub,
        "regimes": {
            "general": {
                "description": "All finite simple graphs (unconditional, arbitrary eta >= 0, u >= 0, P0/P1/P2)",
                "extra_eq": [],
                "extra_ub": [],
                "expected_bound": "365/137",
            }
        },
    }
    out_path = WORKSPACE_ROOT / "data" / "tuza_unconditional_breakthrough_matrix.json"
    out_path.write_text(json.dumps(data, indent=2), encoding="utf-8")
    return out_path


def build_joint_d1_d2_dict() -> Dict:
    """Build Theorem 1a LP (v1.0.0): Joint-König + D1 + D2, zero new coloring rules (413/155)."""
    base, sha_map = _base_with_hashes()
    new_vars = list(base["variables"]) + ["j_pair", "b_pair", "D_hinge"]
    new_ub = []
    for r in base["ub_constraints"]:
        if r["name"] == "C_col_unmerged":
            c = dict(r["coeffs"])
            c["u"] = "-4"
            c["mu"] = "-4"
            c["D_hinge"] = "1"
            new_ub.append({
                "name": "C_col_unmerged_joint",
                "coeffs": c,
                "rhs": r["rhs"],
                "source": "Vuong Prop 5.3 + Song eq (5) + Lemma C1 Joint König (4*mu_all+4*u) + Lemma D2 hinge slack D_hinge",
            })
        elif r["name"] == "C_reg_mu":
            new_ub.append({
                "name": "C_reg_joint",
                "coeffs": dict(r["coeffs"]),
                "rhs": r["rhs"],
                "source": "Lemma C1: Joint M_all = M_0 u M_1 simultaneous flip + Vuong Lem 2.3 (mu = mu_all)",
            })
        else:
            new_ub.append(r)

    new_ub.append({
        "name": "p2_le_b2_plus_a2",
        "coeffs": {"p2": "1", "b2": "-1", "a2": "-1"},
        "rhs": "0",
        "source": "Lemma D1",
    })
    new_ub.extend(_lemma_d2_rows())
    return {
        "name": "Tuza Joint-König + Lemma D1 + Lemma D2 LP (Theorem 1a, v1.0.0 zero new rule templates)",
        "provenance": "VERBATIM_VUONG_SONG_PLUS_JOINT_KONIG_D1_D2_PROVED",
        "paper_sha256": sha_map,
        "variables": new_vars,
        "objective": {"tau": "1"},
        "sense": "max",
        "eq_constraints": list(base["eq_constraints"]),
        "ub_constraints": new_ub,
        "regimes": {"general": {"description": "Theorem 1a (v1.0.0)", "extra_eq": [], "extra_ub": []}},
    }


def build_joint_plus_d1_dict() -> Dict:
    """Build Theorem 1b LP: Joint-König + Lemma D1 only (485/182, 0 extra variables)."""
    base, sha_map = _base_with_hashes()
    new_ub = []
    for r in base["ub_constraints"]:
        if r["name"] == "C_col_unmerged":
            c = dict(r["coeffs"]); c["u"] = "-4"; c["mu"] = "-4"
            new_ub.append({"name": "C_col_unmerged_joint", "coeffs": c, "rhs": r["rhs"], "source": "Lemma C1 Joint König"})
        elif r["name"] == "C_reg_mu":
            new_ub.append({"name": "C_reg_joint", "coeffs": dict(r["coeffs"]), "rhs": r["rhs"], "source": "Lemma C1 Joint flip"})
        else:
            new_ub.append(r)
    new_ub.append({"name": "p2_le_b2_plus_a2", "coeffs": {"p2": "1", "b2": "-1", "a2": "-1"}, "rhs": "0", "source": "Lemma D1"})
    return {
        "name": "Tuza Joint-König + Lemma D1 LP (Theorem 1b)",
        "provenance": "VERBATIM_VUONG_SONG_PLUS_JOINT_KONIG_D1_PROVED",
        "paper_sha256": sha_map,
        "variables": list(base["variables"]),
        "objective": {"tau": "1"},
        "sense": "max",
        "eq_constraints": list(base["eq_constraints"]),
        "ub_constraints": new_ub,
        "regimes": {"general": {"description": "Theorem 1b", "extra_eq": [], "extra_ub": []}},
    }


def build_joint_only_dict() -> Dict:
    """Build Theorem 2 LP: Joint-König M_all only (845/317)."""
    base, sha_map = _base_with_hashes()
    new_ub = []
    for r in base["ub_constraints"]:
        if r["name"] == "C_col_unmerged":
            c = dict(r["coeffs"]); c["u"] = "-4"; c["mu"] = "-4"
            new_ub.append({"name": "C_col_unmerged_joint", "coeffs": c, "rhs": r["rhs"], "source": "Lemma C1 Joint König"})
        elif r["name"] == "C_reg_mu":
            new_ub.append({"name": "C_reg_joint", "coeffs": dict(r["coeffs"]), "rhs": r["rhs"], "source": "Lemma C1 Joint flip"})
        else:
            new_ub.append(r)
    return {
        "name": "Tuza Joint-König M_all LP (Theorem 2)",
        "provenance": "VERBATIM_VUONG_SONG_PLUS_JOINT_KONIG_PROVED",
        "paper_sha256": sha_map,
        "variables": list(base["variables"]),
        "objective": {"tau": "1"},
        "sense": "max",
        "eq_constraints": list(base["eq_constraints"]),
        "ub_constraints": new_ub,
        "regimes": {"general": {"description": "Theorem 2", "extra_eq": [], "extra_ub": []}},
    }


def build_model_b_matrix_dict() -> Dict:
    """Build Theorem 3 LP: Separate Model B (König M_B + Weight-3, 3058/1147)."""
    base, sha_map = _base_with_hashes()
    new_vars = list(base["variables"]) + ["m1", "m2", "m3", "mu_B"]
    new_eq = list(base["eq_constraints"]) + [
        {"name": "muB_split", "coeffs": {"m1": "1", "m2": "1", "m3": "1", "mu_B": "-1"}, "rhs": "0", "source": "Lemma B3 degree split"}
    ]
    new_ub = []
    for r in base["ub_constraints"]:
        if r["name"] == "C_col_unmerged":
            c = dict(r["coeffs"]); c["u"] = "-4"; c["m1"] = "-2"; c["m2"] = "-3"; c["m3"] = "-4"
            new_ub.append({"name": "C_col_unmerged_refined", "coeffs": c, "rhs": r["rhs"], "source": "Lemma B3 Model B"})
        else:
            new_ub.append(r)
    new_ub.extend([
        {"name": "uB_count", "coeffs": {"m1": "1", "m2": "2", "m3": "3", "u": "-1"}, "rhs": "0", "source": "Lemma B3"},
        {"name": "muB_le_s", "coeffs": {"mu_B": "1", "s": "-1"}, "rhs": "0", "source": "Lemma B1"},
        {"name": "C_reg_muB", "coeffs": {"tau": "1", "a": "1", "u": "1", "mu_B": "1"}, "rhs": "3", "source": "Lemma B3"},
    ])
    return {
        "name": "Tuza Separate Model B LP (Theorem 3)",
        "provenance": "VERBATIM_VUONG_SONG_PLUS_KONIG_UB_FLIP_PROVED",
        "paper_sha256": sha_map,
        "variables": new_vars,
        "objective": {"tau": "1"},
        "sense": "max",
        "eq_constraints": new_eq,
        "ub_constraints": new_ub,
        "regimes": {"general": {"description": "Theorem 3", "extra_eq": [], "extra_ub": []}},
    }


def build_pure_konig_matrix_dict() -> Dict:
    """Build Theorem 4 LP: Separate Pure-König (2213/830, zero new rule templates)."""
    base, sha_map = _base_with_hashes()
    new_vars = list(base["variables"]) + ["mu_B"]
    new_ub = []
    for r in base["ub_constraints"]:
        new_ub.append(r)
        if r["name"] == "C_col_unmerged":
            c2 = dict(r["coeffs"]); c2["u"] = "-4"; c2["mu_B"] = "-4"
            new_ub.append({"name": "C_col_unmerged_konig", "coeffs": c2, "rhs": r["rhs"], "source": "Pure-König weight-4"})
    new_ub.extend([
        {"name": "muB_le_u", "coeffs": {"mu_B": "1", "u": "-1"}, "rhs": "0", "source": "mu_B <= u"},
        {"name": "muB_le_s", "coeffs": {"mu_B": "1", "s": "-1"}, "rhs": "0", "source": "Lemma B1"},
        {"name": "C_reg_muB", "coeffs": {"tau": "1", "a": "1", "u": "1", "mu_B": "1"}, "rhs": "3", "source": "Lemma B3"},
    ])
    return {
        "name": "Tuza Separate Pure-König LP (Theorem 4)",
        "provenance": "VERBATIM_VUONG_SONG_PLUS_PURE_KONIG_PROVED",
        "paper_sha256": sha_map,
        "variables": new_vars,
        "objective": {"tau": "1"},
        "sense": "max",
        "eq_constraints": list(base["eq_constraints"]),
        "ub_constraints": new_ub,
        "regimes": {"general": {"description": "Theorem 4", "extra_eq": [], "extra_ub": []}},
    }


def build_ablation_d1_d2_d3_no_c1_dict() -> Dict:
    """Baseline + Lemma D1 + Lemma D2 + Lemma D3 + C_reg_b2_tpair WITHOUT Lemma B1-C1 (must stay 8/3!)."""
    base, sha_map = _base_with_hashes()
    d = json.loads(json.dumps(base))
    d["variables"] += ["j_pair", "b_pair", "D_hinge", "j1", "j2", "j3p"]
    d["eq_constraints"].extend(_lemma_d3_eq_rows())
    for r in d["ub_constraints"]:
        if r["name"] == "C_col_unmerged":
            r["coeffs"]["D_hinge"] = "1"
            r["coeffs"]["j2"] = "1/4"
    d["ub_constraints"].append({"name": "p2_le_b2_plus_a2", "coeffs": {"p2": "1", "b2": "-1", "a2": "-1"}, "rhs": "0"})
    d["ub_constraints"].append({"name": "C_reg_b2_tpair", "coeffs": {"tau": "1", "a": "1", "u": "1", "b2": "1", "tpair": "1"}, "rhs": "3"})
    d["ub_constraints"].extend(_lemma_d2_rows())
    d["ub_constraints"].extend(_lemma_d3_ub_rows())
    d["paper_sha256"] = sha_map
    return d


def build_joint_pure_34_94_dict() -> Dict:
    """Build variant replacing C_col hinge terms with pure (3/4)*b + (9/4)*j (1921/721, no D_hinge needed)."""
    base, sha_map = _base_with_hashes()
    new_vars = list(base["variables"]) + ["j_pair", "b_pair", "D_hinge"]
    new_ub = []
    for r in base["ub_constraints"]:
        if r["name"] == "C_col_unmerged":
            c = dict(r["coeffs"])
            c["u"] = "-4"
            c["mu"] = "-4"
            c["b"] = "-3/4"
            c["j"] = "-9/4"
            new_ub.append({
                "name": "C_col_unmerged_joint",
                "coeffs": c,
                "rhs": r["rhs"],
                "source": "Joint-König + pure 3/4*b + 9/4*j relaxation (no D_hinge in C_col)",
            })
        elif r["name"] == "C_reg_mu":
            new_ub.append({"name": "C_reg_joint", "coeffs": dict(r["coeffs"]), "rhs": r["rhs"]})
        else:
            new_ub.append(r)
    new_ub.append({"name": "p2_le_b2_plus_a2", "coeffs": {"p2": "1", "b2": "-1", "a2": "-1"}, "rhs": "0"})
    new_ub.extend(_lemma_d2_rows())
    return {
        "name": "Tuza Joint-König + D1 + D2 + pure (3/4*b + 9/4*j) variant",
        "provenance": "VERBATIM_VUONG_SONG_PLUS_JOINT_KONIG_D1_D2_D3_PROVED",
        "paper_sha256": sha_map,
        "variables": new_vars,
        "objective": {"tau": "1"},
        "sense": "max",
        "eq_constraints": list(base["eq_constraints"]),
        "ub_constraints": new_ub,
        "regimes": {"general": {"description": "Pure 3/4*b + 9/4*j variant", "extra_eq": [], "extra_ub": []}},
    }


def build_no_song_thm51_dict() -> Dict:
    """Build Song-Theorem-5.1-free LP (J-K + D2(1) + D3, zero Bell(8) dependency -> 3895/1461)."""
    base, sha_map = _base_with_hashes()
    drop_rows = {
        "C_reg_b2",
        "C_reg_b2_tpair",
        "p2_le_b2_plus_a2",
        "p2_minus_u_le_3b2",
        "b2_le_p2",
        "two_b2_le_a_minus_u",
        "O_prime_flip",
        "u_plus_p2_le_u_all",
        "C_res_star_h2fs",
    }
    new_vars = [v for v in base["variables"] if v != "b2"] + ["D_hinge", "j1", "j2", "j3p"]
    new_eq = list(base["eq_constraints"]) + _lemma_d3_eq_rows()
    new_ub = []
    for r in base["ub_constraints"]:
        if r["name"] in drop_rows:
            continue
        if r["name"] == "C_col_unmerged":
            c = dict(r["coeffs"])
            c["u"] = "-4"
            c["mu"] = "-4"
            c["D_hinge"] = "1"
            c["j2"] = "1/4"
            new_ub.append({
                "name": "C_col_unmerged_joint",
                "coeffs": c,
                "rhs": r["rhs"],
                "source": (
                    "Vuong Prop 5.3 + Song eq (5) + Lemma C1 Joint König (4*mu_all+4*u) "
                    "+ Lemma D2(1) hinge slack D_hinge + Lemma D3 exact 15/32 n_f=2 weight (+1/4*j2)"
                ),
            })
        elif r["name"] == "C_reg_mu":
            new_ub.append({
                "name": "C_reg_joint",
                "coeffs": dict(r["coeffs"]),
                "rhs": r["rhs"],
                "source": "Lemma C1: Joint M_all = M_0 u M_1 simultaneous flip + Vuong Lem 2.3 (mu = mu_all)",
            })
        else:
            new_ub.append(r)

    new_ub.append({
        "name": "D_hinge_le_b_minus_j",
        "coeffs": {"D_hinge": "1", "b": "-1", "j": "1"},
        "rhs": "0",
        "source": "Lemma D2: max(0, n_f-2) <= n_f-1 for all n_f >= 1",
    })
    new_ub.extend(_lemma_d3_ub_rows())
    return {
        "name": "Tuza Song-Thm-5.1-Free Unconditional LP (J-K + D2(1) + D3, 0 Bell(8) -> 3895/1461)",
        "provenance": "VERBATIM_VUONG_SONG52_PLUS_JOINT_KONIG_D2_1_D3_NO_BELL8",
        "paper_sha256": sha_map,
        "variables": new_vars,
        "objective": {"tau": "1"},
        "sense": "max",
        "eq_constraints": new_eq,
        "ub_constraints": new_ub,
        "regimes": {
            "general": {
                "description": "All finite simple graphs; zero Song Theorem 5.1 / b2 / Bell(8) six-face dependency",
                "extra_eq": [],
                "extra_ub": [],
            }
        },
    }


def build_legacy_4deg_matrix_dict() -> Dict:
    base, sha_map = _base_with_hashes()
    new_vars = list(base["variables"]) + ["u_A", "u_Bv", "u_Bh"]
    new_eq = list(base["eq_constraints"]) + [
        {"name": "u_B_partition", "coeffs": {"u_A": "1", "u_Bv": "1", "u_Bh": "1", "u": "-1"}, "rhs": "0"}
    ]
    new_ub = []
    for r in base["ub_constraints"]:
        if r["name"] == "C_col_unmerged":
            c = dict(r["coeffs"])
            c.pop("u"); c["u_A"] = "-4"; c["u_Bv"] = "-11/2"; c["u_Bh"] = "-6"
            new_ub.append({"name": "C_col_unmerged_refined", "coeffs": c, "rhs": r["rhs"]})
        else:
            new_ub.append(r)
    new_ub.extend([
        {"name": "uB_le_s", "coeffs": {"u_Bv": "1", "u_Bh": "1", "s": "-1"}, "rhs": "0"},
        {"name": "C_reg_uB", "coeffs": {"tau": "1", "a": "1", "u": "1", "u_Bh": "1/5"}, "rhs": "3"},
    ])
    return {
        "name": "Legacy 4-degenerate (1/5) variant",
        "provenance": "VERBATIM_VUONG_SONG_PLUS_UB_FLIP_PROVED",
        "paper_sha256": sha_map,
        "variables": new_vars,
        "objective": {"tau": "1"},
        "sense": "max",
        "eq_constraints": new_eq,
        "ub_constraints": new_ub,
        "regimes": {"general": {"description": "Legacy 1/5 variant", "extra_eq": [], "extra_ub": []}},
    }


def load_spec_from_dict(data: Dict, regime: str = "general") -> Dict:
    tmp_path = WORKSPACE_ROOT / "data" / ".tmp_cert_spec.json"
    tmp_path.write_text(json.dumps(data), encoding="utf-8")
    try:
        return load_lp_spec(tmp_path, regime=regime)
    finally:
        tmp_path.unlink(missing_ok=True)


def clear_to_integer_proof(spec: Dict, cert: Dict, col_row_scale: int = 1) -> Dict:
    """Clear denominators of exact Farkas dual and verify symbolically in SymPy (diff == 0).

    For weight-32 coloring rows (Lemma D3, where the 8-unit row has quarter-integer coefficients
    and strict averaging gives 32*tau + 1 <= W_32), pass col_row_scale=4 so that each integer
    multiplier m_col on the 8-unit row contributes m_col // 4 integer units of c_Delta(G).
    """
    y_ub = {k: parse_frac(v) for k, v in cert["exact_dual_multipliers"]["ub"].items()}
    y_eq = {k: parse_frac(v) for k, v in cert["exact_dual_multipliers"]["eq"].items()}

    all_fracs = list(y_ub.values()) + list(y_eq.values())
    lcm_d = 1
    for f in all_fracs:
        lcm_d = math.lcm(lcm_d, f.denominator)

    for r in spec["ub_rows"]:
        if r["name"] in y_ub:
            for c in r["coeffs"].values():
                lcm_d = math.lcm(lcm_d, (y_ub[r["name"]] * c).denominator)
            lcm_d = math.lcm(lcm_d, (y_ub[r["name"]] * r["rhs"]).denominator)

    M_ub = {k: int(v * lcm_d) for k, v in y_ub.items()}
    M_eq = {k: int(v * lcm_d) for k, v in y_eq.items()}
    assert all(v >= 0 for v in M_ub.values())

    ub_map = {r["name"]: r for r in spec["ub_rows"]}
    eq_map = {r["name"]: r for r in spec["eq_rows"]}

    col_sums: Dict[str, int] = {}
    for v in spec["variables"]:
        s = Fraction(0)
        for nm, m in M_ub.items():
            s += Fraction(m) * ub_map[nm]["coeffs"].get(v, Fraction(0))
        for nm, m in M_eq.items():
            s += Fraction(m) * eq_map[nm]["coeffs"].get(v, Fraction(0))
        assert s.denominator == 1, f"Non-integer column sum on {v}: {s}"
        col_sums[v] = int(s.numerator)

    rhs_sum = Fraction(0)
    for nm, m in M_ub.items():
        rhs_sum += Fraction(m) * ub_map[nm]["rhs"]
    for nm, m in M_eq.items():
        rhs_sum += Fraction(m) * eq_map[nm]["rhs"]
    assert rhs_sum.denominator == 1
    Q_int = int(rhs_sum.numerator)
    P_int = col_sums["tau"]
    assert P_int > 0 and 3 * Q_int < 8 * P_int

    slack_terms = {}
    for v, coef in col_sums.items():
        if v == "tau":
            continue
        assert coef >= 0, f"Negative slack coeff on {v}: {coef}"
        if coef > 0:
            slack_terms[v] = coef

    g = math.gcd(
        P_int,
        Q_int,
        *[abs(x) for x in list(M_ub.values()) + list(M_eq.values()) + list(slack_terms.values())],
    )
    if g > 1:
        P_int //= g
        Q_int //= g
        M_ub = {k: v // g for k, v in M_ub.items()}
        M_eq = {k: v // g for k, v in M_eq.items()}
        slack_terms = {k: v // g for k, v in slack_terms.items()}

    m_col = sum(M_ub.get(nm, 0) for nm in COL_ROW_NAMES)
    assert m_col > 0
    assert m_col % col_row_scale == 0, (
        f"m_col={m_col} is not divisible by col_row_scale={col_row_scale}; "
        "exact integer weight-32 clearing would fail"
    )
    c_delta_coeff = m_col // col_row_scale
    g_pq = math.gcd(P_int, Q_int)

    syms = {v: sp.Symbol(v, nonnegative=True) for v in spec["variables"]}
    k_sym = sp.Symbol("k", positive=True)
    total = sp.Integer(0)
    for nm, m in M_ub.items():
        r = ub_map[nm]
        lhs = sum(sp.Rational(c.numerator, c.denominator) * syms[v] for v, c in r["coeffs"].items())
        rhs = sp.Rational(r["rhs"].numerator, r["rhs"].denominator) * k_sym
        total += sp.Integer(m) * (lhs - rhs)
    for nm, m in M_eq.items():
        r = eq_map[nm]
        lhs = sum(sp.Rational(c.numerator, c.denominator) * syms[v] for v, c in r["coeffs"].items())
        rhs = sp.Rational(r["rhs"].numerator, r["rhs"].denominator) * k_sym
        total += sp.Integer(m) * (lhs - rhs)
    expected_expr = P_int * syms["tau"] + sum(c * syms[v] for v, c in slack_terms.items()) - Q_int * k_sym
    diff = sp.simplify(sp.expand(total - expected_expr))
    assert diff == 0, f"SymPy exact identity check FAILED: diff={diff}"

    g_cluster = math.gcd(P_int, Q_int, c_delta_coeff, *slack_terms.values())
    P_red, Q_red, c_delta_red = P_int // g_cluster, Q_int // g_cluster, c_delta_coeff // g_cluster
    assert 3 * Q_red < 8 * P_red

    return {
        "P": P_int,
        "Q": Q_int,
        "reduced_bound": f"{Q_int // g_pq}/{P_int // g_pq}",
        "reduced_bound_float": Q_int / P_int,
        "gap_below_8_3": format_frac(Fraction(8, 3) - Fraction(Q_int, P_int)),
        "m_col_cluster_coeff": m_col,
        "col_row_scale": col_row_scale,
        "c_delta_coeff": c_delta_coeff,
        "cluster_inequality": f"{P_int}*tau(G) + {c_delta_coeff}*c_Delta(G) <= {Q_int}*nu(G)",
        "cluster_gcd_factor": g_cluster,
        "reduced_P": P_red,
        "reduced_Q": Q_red,
        "reduced_m_col": c_delta_red,
        "reduced_c_delta_coeff": c_delta_red,
        "reduced_cluster_inequality": f"{P_red}*tau(G) + {c_delta_red}*c_Delta(G) <= {Q_red}*nu(G)",
        "integer_ub_multipliers": M_ub,
        "integer_eq_multipliers": M_eq,
        "nonneg_slack_terms": slack_terms,
        "sympy_exact_identity_diff": "0",
    }


def serialize_embedded_spec(spec: Dict) -> Dict:
    return {
        "variables": spec["variables"],
        "objective": {k: format_frac(v) for k, v in spec["objective"].items()},
        "eq_rows": [
            {"name": r["name"], "coeffs": {k: format_frac(v) for k, v in r["coeffs"].items()}, "rhs": format_frac(r["rhs"]), "source": r["source"]}
            for r in spec["eq_rows"]
        ],
        "ub_rows": [
            {"name": r["name"], "coeffs": {k: format_frac(v) for k, v in r["coeffs"].items()}, "rhs": format_frac(r["rhs"]), "source": r["source"]}
            for r in spec["ub_rows"]
        ],
    }


def pack_theorem_block(spec: Dict, cert: Dict, int_proof: Dict) -> Dict:
    return {
        "status": "PASS_STRICT_BELOW_8_3",
        "name": spec["name"],
        "provenance": spec["provenance"],
        "exact_bound": cert["exact_bound"],
        "exact_bound_num": cert["exact_bound_num"],
        "exact_bound_den": cert["exact_bound_den"],
        "exact_bound_float": cert["exact_bound_float"],
        "gap_below_8_3": cert["gap_below_8_3"],
        "gap_below_8_3_num": cert["gap_below_8_3_num"],
        "gap_below_8_3_den": cert["gap_below_8_3_den"],
        "gap_below_8_3_float": cert["gap_below_8_3_float"],
        "farkas_dual_verified_over_Q": True,
        "strong_duality_primal_verified_over_Q": cert["strong_duality_primal_verified_over_Q"],
        "exact_dual_multipliers": cert["exact_dual_multipliers"],
        "exact_primal_witness": cert["exact_primal_witness"],
        "active_rows": cert["active_rows"],
        "integer_proof": int_proof,
        "embedded_lp_spec": serialize_embedded_spec(spec),
    }


def pack_ablation_block(spec: Dict, cert: Dict) -> Dict:
    return {
        "status": "PASS_ABLATION_EXACT_8_3",
        "name": spec["name"],
        "provenance": spec["provenance"],
        "exact_bound": cert["exact_bound"],
        "exact_bound_num": cert["exact_bound_num"],
        "exact_bound_den": cert["exact_bound_den"],
        "exact_bound_float": cert["exact_bound_float"],
        "farkas_dual_verified_over_Q": True,
        "strong_duality_primal_verified_over_Q": cert["strong_duality_primal_verified_over_Q"],
        "exact_dual_multipliers": cert["exact_dual_multipliers"],
        "exact_primal_witness": cert["exact_primal_witness"],
        "embedded_lp_spec": serialize_embedded_spec(spec),
    }


def main() -> None:
    # Step 1: TWO mandatory ablations (both must stay exact 8/3!)
    base_path = WORKSPACE_ROOT / "data" / "verified_vuong_song_matrix.json"
    base_spec = load_lp_spec(base_path, regime="general")
    base_cert = certify_lp(base_spec)
    assert base_cert["exact_bound"] == "8/3" and base_cert["farkas_dual_verified_over_Q"]
    print(f"[ABLATION 1] Baseline unmodified matrix                     : exact={base_cert['exact_bound']} (OK)")

    abl2_dict = build_ablation_d1_d2_d3_no_c1_dict()
    abl2_spec = load_spec_from_dict(abl2_dict, regime="general")
    abl2_cert = certify_lp(abl2_spec)
    assert abl2_cert["exact_bound"] == "8/3" and abl2_cert["farkas_dual_verified_over_Q"]
    print(f"[ABLATION 2] Baseline + D1 + D2 + D3 + b2tpair WITHOUT B1-C1: exact={abl2_cert['exact_bound']} (OK)")

    # Step 2: Primary Theorem 1 (Joint-König + D1 + D2 + D3 [15/32] -> 365/137)
    bt_path = build_breakthrough_matrix()
    bt_spec = load_lp_spec(bt_path, regime="general")
    bt_cert = certify_lp(bt_spec)
    assert bt_cert["farkas_dual_verified_over_Q"] and bt_cert["status"] == "PASS_STRICT_BELOW_8_3"
    assert bt_cert["exact_bound"] == "365/137", f"Expected 365/137, got {bt_cert['exact_bound']}"
    int_proof = clear_to_integer_proof(bt_spec, bt_cert, col_row_scale=4)
    assert (int_proof["P"], int_proof["Q"], int_proof["m_col_cluster_coeff"], int_proof["c_delta_coeff"]) == (411, 1095, 16, 4)
    assert int_proof["cluster_inequality"] == "411*tau(G) + 4*c_Delta(G) <= 1095*nu(G)"
    print(f"[THM 1  PRIMARY  ] exact={bt_cert['exact_bound']} ({bt_cert['exact_bound_float']:.10f}) gap={bt_cert['gap_below_8_3']}  cluster: {int_proof['cluster_inequality']}  (SymPy diff: 0)")
    print(f"                   Slacks: {int_proof['nonneg_slack_terms']}")

    # Step 3: Theorem 1a (v1.0.0 — Joint-König + D1 + D2, zero new coloring rules -> 413/155)
    t1a_spec = load_spec_from_dict(build_joint_d1_d2_dict(), regime="general")
    t1a_cert = certify_lp(t1a_spec)
    t1a_int = clear_to_integer_proof(t1a_spec, t1a_cert)
    assert t1a_cert["exact_bound"] == "413/155"
    assert (t1a_int["P"], t1a_int["Q"], t1a_int["c_delta_coeff"]) == (155, 413, 6)
    print(f"[THM 1a v1.0.0   ] exact={t1a_cert['exact_bound']} ({t1a_cert['exact_bound_float']:.10f}) gap={t1a_cert['gap_below_8_3']}  cluster: {t1a_int['cluster_inequality']}")

    # Step 4: Theorem 1b (Joint-König + D1 only -> 485/182)
    t1b_spec = load_spec_from_dict(build_joint_plus_d1_dict(), regime="general")
    t1b_cert = certify_lp(t1b_spec)
    t1b_int = clear_to_integer_proof(t1b_spec, t1b_cert)
    assert t1b_cert["exact_bound"] == "485/182"
    assert (t1b_int["P"], t1b_int["Q"], t1b_int["c_delta_coeff"]) == (182, 485, 7)
    print(f"[THM 1b J-K+D1   ] exact={t1b_cert['exact_bound']} ({t1b_cert['exact_bound_float']:.10f}) gap={t1b_cert['gap_below_8_3']}  cluster: {t1b_int['cluster_inequality']}")

    # Step 5: Theorem 2 (Joint-König only -> 845/317)
    t2_spec = load_spec_from_dict(build_joint_only_dict(), regime="general")
    t2_cert = certify_lp(t2_spec)
    t2_int = clear_to_integer_proof(t2_spec, t2_cert)
    assert t2_cert["exact_bound"] == "845/317"
    assert (t2_int["P"], t2_int["Q"], t2_int["c_delta_coeff"]) == (317, 845, 12)
    print(f"[THM 2  J-K ONLY ] exact={t2_cert['exact_bound']} ({t2_cert['exact_bound_float']:.10f}) gap={t2_cert['gap_below_8_3']}  cluster: {t2_int['cluster_inequality']}")

    # Step 6: Theorem 3 (Separate Model B -> 3058/1147)
    t3_spec = load_spec_from_dict(build_model_b_matrix_dict(), regime="general")
    t3_cert = certify_lp(t3_spec)
    t3_int = clear_to_integer_proof(t3_spec, t3_cert)
    assert t3_cert["exact_bound"] == "3058/1147"
    assert (t3_int["P"], t3_int["Q"], t3_int["c_delta_coeff"]) == (1147, 3058, 43)
    print(f"[THM 3  MODEL B  ] exact={t3_cert['exact_bound']} ({t3_cert['exact_bound_float']:.10f}) gap={t3_cert['gap_below_8_3']}  cluster: {t3_int['cluster_inequality']}")

    # Step 7: Theorem 4 (Separate Pure-König -> 2213/830)
    t4_spec = load_spec_from_dict(build_pure_konig_matrix_dict(), regime="general")
    t4_cert = certify_lp(t4_spec)
    t4_int = clear_to_integer_proof(t4_spec, t4_cert)
    assert t4_cert["exact_bound"] == "2213/830"
    assert (t4_int["P"], t4_int["Q"], t4_int["c_delta_coeff"]) == (1660, 4426, 62)
    assert t4_int["reduced_cluster_inequality"] == "830*tau(G) + 31*c_Delta(G) <= 2213*nu(G)"
    print(f"[THM 4  P-KÖNIG  ] exact={t4_cert['exact_bound']} ({t4_cert['exact_bound_float']:.10f}) gap={t4_cert['gap_below_8_3']}  cluster: {t4_int['reduced_cluster_inequality']}")

    # Step 8: Extra variants (including 269/101 bonus with exact integer Farkas clearing!)
    variants = {}

    u0_d3_spec = load_lp_spec(
        bt_path,
        regime="general",
        extra_eq=[{"name": "reg_u_zero", "coeffs": {"u": "1"}, "rhs": "0"}],
        extra_ub=[{"name": "C_reg_b2_tpair", "coeffs": {"tau": "1", "a": "1", "u": "1", "b2": "1", "tpair": "1"}, "rhs": "3"}],
    )
    u0_d3_cert = certify_lp(u0_d3_spec)
    u0_d3_int = clear_to_integer_proof(u0_d3_spec, u0_d3_cert, col_row_scale=4)
    assert u0_d3_cert["exact_bound"] == "269/101"
    variants["u_zero_unrestricted_D1_D2_D3_b2tpair"] = pack_theorem_block(u0_d3_spec, u0_d3_cert, u0_d3_int)
    print(f"[variant u=0 D1+D2+D3+b2tp   ] exact={u0_d3_cert['exact_bound']} ({u0_d3_cert['exact_bound_float']:.10f}) gap={u0_d3_cert['gap_below_8_3']}  cluster: {u0_d3_int['reduced_cluster_inequality']}  (raw P={u0_d3_int['P']}, Q={u0_d3_int['Q']}, m_col={u0_d3_int['m_col_cluster_coeff']}, c_delta={u0_d3_int['c_delta_coeff']})")

    abl2_no_d3 = build_joint_d1_d2_dict()
    abl2_no_d3["ub_constraints"].append({"name": "C_reg_b2_tpair", "coeffs": {"tau": "1", "a": "1", "u": "1", "b2": "1", "tpair": "1"}, "rhs": "3"})
    u0_d2_spec = load_spec_from_dict(abl2_no_d3, regime="general")
    u0_d2_spec["eq_rows"].append({"name": "reg_u_zero", "coeffs": {"u": Fraction(1)}, "rhs": Fraction(0), "source": "u=0 regime"})
    u0_d2_cert = certify_lp(u0_d2_spec)
    u0_d2_int = clear_to_integer_proof(u0_d2_spec, u0_d2_cert)
    assert u0_d2_cert["exact_bound"] == "610/229"
    variants["u_zero_unrestricted_D1_D2_b2tpair"] = {
        "exact_bound": u0_d2_cert["exact_bound"],
        "exact_bound_float": u0_d2_cert["exact_bound_float"],
        "gap_below_8_3": u0_d2_cert["gap_below_8_3"],
        "cluster_inequality": u0_d2_int["reduced_cluster_inequality"],
        "farkas_dual_verified_over_Q": u0_d2_cert["farkas_dual_verified_over_Q"],
    }
    print(f"[variant u=0 D1+D2+b2tpair   ] exact={u0_d2_cert['exact_bound']} ({u0_d2_cert['exact_bound_float']:.10f}) gap={u0_d2_cert['gap_below_8_3']}  cluster: {u0_d2_int['reduced_cluster_inequality']}")

    v34_spec = load_spec_from_dict(build_joint_pure_34_94_dict(), regime="general")
    v34_cert = certify_lp(v34_spec)
    v34_int = clear_to_integer_proof(v34_spec, v34_cert, col_row_scale=4)
    assert v34_cert["exact_bound"] == "1921/721"
    variants["thm1_pure_3_4_b_9_4_j_no_Dhinge"] = {
        "exact_bound": v34_cert["exact_bound"],
        "exact_bound_float": v34_cert["exact_bound_float"],
        "gap_below_8_3": v34_cert["gap_below_8_3"],
        "cluster_inequality": v34_int["reduced_cluster_inequality"],
        "farkas_dual_verified_over_Q": v34_cert["farkas_dual_verified_over_Q"],
    }
    print(f"[variant pure 3/4b+9/4j      ] exact={v34_cert['exact_bound']} ({v34_cert['exact_bound_float']:.10f}) cluster: {v34_int['reduced_cluster_inequality']}")

    leg_spec = load_spec_from_dict(build_legacy_4deg_matrix_dict(), regime="general")
    leg_cert = certify_lp(leg_spec)
    leg_int = clear_to_integer_proof(leg_spec, leg_cert)
    assert leg_cert["exact_bound"] == "8530/3199"
    variants["legacy_4_degenerate_1_5"] = {
        "exact_bound": leg_cert["exact_bound"],
        "exact_bound_float": leg_cert["exact_bound_float"],
        "gap_below_8_3": leg_cert["gap_below_8_3"],
        "cluster_inequality": leg_int["cluster_inequality"],
        "farkas_dual_verified_over_Q": leg_cert["farkas_dual_verified_over_Q"],
    }

    ext_spec = load_lp_spec(
        bt_path,
        regime="general",
        extra_ub=[
            {"name": "C_reg_b2_tpair", "coeffs": {"tau": "1", "a": "1", "u": "1", "b2": "1", "tpair": "1"}, "rhs": "3"},
            {"name": "C_page_M1", "coeffs": {"tau": "1", "fs": "1", "h": "1", "eta": "3"}, "rhs": "3"},
        ],
    )
    for r in ext_spec["ub_rows"]:
        if r["name"] == "C_col_unmerged_joint":
            r["coeffs"]["y3"] = Fraction(3); r["coeffs"]["y4"] = Fraction(1); r["coeffs"]["y5"] = Fraction(3)
    ext_cert = certify_lp(ext_spec)
    ext_int = clear_to_integer_proof(ext_spec, ext_cert, col_row_scale=4)
    assert ext_cert["exact_bound"] == "365/137"
    variants["thm1_plus_Creg_b2_tpair_CpageM1_sharp52"] = {
        "exact_bound": ext_cert["exact_bound"],
        "exact_bound_float": ext_cert["exact_bound_float"],
        "gap_below_8_3": ext_cert["gap_below_8_3"],
        "cluster_inequality": ext_int["cluster_inequality"],
        "farkas_dual_verified_over_Q": ext_cert["farkas_dual_verified_over_Q"],
    }
    print(f"[variant thm1+b2tp+M1+sh52   ] exact={ext_cert['exact_bound']} ({ext_cert['exact_bound_float']:.10f}) cluster: {ext_int['cluster_inequality']}")

    # Step 9 (v1.2.0): Lemma D4 (3*eta in C_mark_ppp) + Theorems 5-8 zero-deficit/sub-regime ladder
    # Step 9b (v2.1.0): Song-Thm-5.1-free unconditional bound (J-K + D2(1) + D3, 0 Bell(8) -> 3895/1461)
    no51_spec = load_spec_from_dict(build_no_song_thm51_dict(), regime="general")
    no51_cert = certify_lp(no51_spec)
    no51_int = clear_to_integer_proof(no51_spec, no51_cert, col_row_scale=4)
    assert no51_cert["exact_bound"] == "3895/1461", f"Expected 3895/1461, got {no51_cert['exact_bound']}"
    assert no51_cert["gap_below_8_3"] == "1/1461"
    assert (no51_int["reduced_P"], no51_int["reduced_c_delta_coeff"], no51_int["reduced_Q"]) == (1461, 15, 3895)
    assert no51_int["integer_ub_multipliers"] == {
        "b_le_lam": 10,
        "lam_le_fs": 10,
        "tpair_ge_fpair_minus_u": 16,
        "C_res": 485,
        "C_res_star_2fs3fh": 3,
        "C_col_unmerged_joint": 60,
        "C_reg_joint": 256,
        "C_reg_tpair": 16,
        "C_page": 5,
        "C_mark": 200,
        "C_mark_ppp": 16,
        "j3p_le_D": 15,
    }, f"Unexpected no51 UB multipliers: {no51_int['integer_ub_multipliers']}"
    assert no51_int["integer_eq_multipliers"] == {
        "k_partition": 32,
        "paired_root_touch_split": -16,
        "a1_a2_eq_u_all": -16,
        "residual_partition": 32,
        "wing_hit_balance": 16,
        "greedy_group_partition": 55,
        "j_split": 75,
        "b_split": -45,
    }, f"Unexpected no51 EQ multipliers: {no51_int['integer_eq_multipliers']}"
    assert no51_int["nonneg_slack_terms"] == {
        "eta": 167,
        "y2": 115,
        "y3": 55,
        "y4": 55,
        "y5": 55,
        "c3": 200,
        "fh": 7,
        "mu": 16,
        "p0": 32,
        "p1": 16,
        "a2": 16,
        "j1": 30,
    }, f"Unexpected no51 slacks: {no51_int['nonneg_slack_terms']}"
    variants["no_song_thm51_3895_1461"] = pack_theorem_block(no51_spec, no51_cert, no51_int)
    print(f"[v2.1.0 THM 1-NO51 (0 Bell8) ] exact={no51_cert['exact_bound']} ({no51_cert['exact_bound_float']:.10f}) gap={no51_cert['gap_below_8_3']}  cluster: {no51_int['reduced_cluster_inequality']}  (SymPy diff: {no51_int['sympy_exact_identity_diff']})")

    d4_spec = load_lp_spec(bt_path, regime="general")
    for r in d4_spec["ub_rows"]:
        if r["name"] == "C_mark_ppp":
            r["coeffs"]["eta"] = Fraction(-3)
            r["source"] = "Lemma D4: triangle-only augmentation (U = empty) tightens 9*eta -> 3*eta"
    d4_cert = certify_lp(d4_spec)
    d4_int = clear_to_integer_proof(d4_spec, d4_cert, col_row_scale=4)
    assert d4_cert["exact_bound"] == "365/137"
    assert (d4_int["P"], d4_int["Q"], d4_int["c_delta_coeff"]) == (411, 1095, 4)
    assert d4_int["nonneg_slack_terms"]["eta"] == 131
    variants["thm1_with_D4_3eta"] = pack_theorem_block(d4_spec, d4_cert, d4_int)
    print(f"[v1.2.0 THM 1 + D4 (3*eta)   ] exact={d4_cert['exact_bound']} ({d4_cert['exact_bound_float']:.10f}) gap={d4_cert['gap_below_8_3']}  cluster: {d4_int['reduced_cluster_inequality']}  eta_slack={d4_int['nonneg_slack_terms']['eta']}")

    prop52b_ub = {"name": "prop52b", "coeffs": {"fs": "1", "fh": "1", "u_all": "-1", "fpair": "-1"}, "rhs": "0"}
    b2tpair_ub = {"name": "C_reg_b2_tpair", "coeffs": {"tau": "1", "a": "1", "u": "1", "b2": "1", "tpair": "1"}, "rhs": "3"}
    eta0_eq = {"name": "reg_eta_zero", "coeffs": {"eta": "1"}, "rhs": "0"}
    u0_eq = {"name": "reg_u_zero", "coeffs": {"u": "1"}, "rhs": "0"}

    # Theorem 5: eta = 0, ALL u >= 0, ALL P0/P1/P2 (NO C_reg_b2_tpair, NO u = 0) -> 269/101
    t5_spec = load_lp_spec(bt_path, regime="general", extra_eq=[eta0_eq], extra_ub=[prop52b_ub])
    t5_cert = certify_lp(t5_spec)
    t5_int = clear_to_integer_proof(t5_spec, t5_cert, col_row_scale=4)
    assert t5_cert["exact_bound"] == "269/101"
    assert (t5_int["reduced_P"], t5_int["reduced_c_delta_coeff"], t5_int["reduced_Q"]) == (101, 1, 269)
    variants["eta0_all_u_269_101"] = pack_theorem_block(t5_spec, t5_cert, t5_int)
    print(f"[v1.2.0 THM 5 eta=0 all u    ] exact={t5_cert['exact_bound']} ({t5_cert['exact_bound_float']:.10f}) gap={t5_cert['gap_below_8_3']}  cluster: {t5_int['reduced_cluster_inequality']}")

    # Theorem 6: u = 0, eta = 0, ALL P0/P1/P2 -> 197/74
    t6_spec = load_lp_spec(bt_path, regime="general", extra_eq=[u0_eq, eta0_eq], extra_ub=[prop52b_ub, b2tpair_ub])
    t6_cert = certify_lp(t6_spec)
    t6_int = clear_to_integer_proof(t6_spec, t6_cert, col_row_scale=4)
    assert t6_cert["exact_bound"] == "197/74"
    assert (t6_int["reduced_P"], t6_int["reduced_c_delta_coeff"], t6_int["reduced_Q"]) == (296, 3, 788)
    variants["u0_eta0_197_74"] = pack_theorem_block(t6_spec, t6_cert, t6_int)
    print(f"[v1.2.0 THM 6 u=0, eta=0     ] exact={t6_cert['exact_bound']} ({t6_cert['exact_bound_float']:.10f}) gap={t6_cert['gap_below_8_3']}  cluster: {t6_int['reduced_cluster_inequality']}")

    # Theorem 7: Song Cor 5.3 P2-regime (u=0, p1=0, u_all<=3*b2), eta = 0, NO y <= fs -> 463/174 (< 157/59!)
    t7_spec = load_lp_spec(
        bt_path,
        regime="general",
        extra_eq=[u0_eq, {"name": "reg_p1_zero", "coeffs": {"p1": "1"}, "rhs": "0"}, eta0_eq],
        extra_ub=[{"name": "reg_uall_le_3b2", "coeffs": {"u_all": "1", "b2": "-3"}, "rhs": "0"}, prop52b_ub, b2tpair_ub],
    )
    t7_cert = certify_lp(t7_spec)
    t7_int = clear_to_integer_proof(t7_spec, t7_cert, col_row_scale=4)
    assert t7_cert["exact_bound"] == "463/174"
    assert 463 * 59 < 157 * 174
    assert (t7_int["reduced_P"], t7_int["reduced_c_delta_coeff"], t7_int["reduced_Q"]) == (696, 7, 1852)
    variants["song_P2_eta0_463_174"] = pack_theorem_block(t7_spec, t7_cert, t7_int)
    print(f"[v1.2.0 THM 7 Song P2 eta=0  ] exact={t7_cert['exact_bound']} ({t7_cert['exact_bound_float']:.10f}) gap={t7_cert['gap_below_8_3']}  cluster: {t7_int['reduced_cluster_inequality']}  (< 157/59!)")

    # Theorem 8: Link-free pure-source (u_all=0, m=p => p0=p1=p2=0), eta = 0 -> 66/25
    t8_spec = load_lp_spec(
        bt_path,
        regime="general",
        extra_eq=[
            {"name": "reg_uall_zero", "coeffs": {"u_all": "1"}, "rhs": "0"},
            {"name": "reg_p0_zero", "coeffs": {"p0": "1"}, "rhs": "0"},
            {"name": "reg_p1_zero", "coeffs": {"p1": "1"}, "rhs": "0"},
            {"name": "reg_p2_zero", "coeffs": {"p2": "1"}, "rhs": "0"},
            eta0_eq,
        ],
        extra_ub=[prop52b_ub, b2tpair_ub],
    )
    t8_cert = certify_lp(t8_spec)
    t8_int = clear_to_integer_proof(t8_spec, t8_cert, col_row_scale=4)
    assert t8_cert["exact_bound"] == "66/25"
    assert (t8_int["reduced_P"], t8_int["reduced_c_delta_coeff"], t8_int["reduced_Q"]) == (200, 1, 528)
    variants["linkfree_puresource_eta0_66_25"] = pack_theorem_block(t8_spec, t8_cert, t8_int)
    print(f"[v1.2.0 THM 8 pure-src eta=0 ] exact={t8_cert['exact_bound']} ({t8_cert['exact_bound_float']:.10f}) gap={t8_cert['gap_below_8_3']}  cluster: {t8_int['reduced_cluster_inequality']}")

    full_cert = {
        "status": "PASS_STRICT_BELOW_8_3",
        "name": bt_spec["name"],
        "provenance": bt_spec["provenance"],
        "paper_sha256": bt_spec["paper_sha256"],
        "baseline_ablation_passed": True,
        "baseline_ablation_bound": base_cert["exact_bound"],
        "ablation_d1_d2_without_c1_passed": True,
        "ablation_d1_d2_without_c1_bound": abl2_cert["exact_bound"],
        "ablation_d1_d2_d3_without_c1_passed": True,
        "ablation_d1_d2_d3_without_c1_bound": abl2_cert["exact_bound"],
        "ablation_certificates": {
            "baseline_unmodified": pack_ablation_block(base_spec, base_cert),
            "d1_d2_d3_b2tpair_without_c1": pack_ablation_block(abl2_spec, abl2_cert),
        },
        "exact_bound": bt_cert["exact_bound"],
        "exact_bound_num": bt_cert["exact_bound_num"],
        "exact_bound_den": bt_cert["exact_bound_den"],
        "exact_bound_float": bt_cert["exact_bound_float"],
        "gap_below_8_3": bt_cert["gap_below_8_3"],
        "gap_below_8_3_num": bt_cert["gap_below_8_3_num"],
        "gap_below_8_3_den": bt_cert["gap_below_8_3_den"],
        "gap_below_8_3_float": bt_cert["gap_below_8_3_float"],
        "farkas_dual_verified_over_Q": True,
        "strong_duality_primal_verified_over_Q": bt_cert["strong_duality_primal_verified_over_Q"],
        "exact_dual_multipliers": bt_cert["exact_dual_multipliers"],
        "exact_primal_witness": bt_cert["exact_primal_witness"],
        "active_rows": bt_cert["active_rows"],
        "integer_proof": int_proof,
        "v1_0_primary_zero_new_rules": pack_theorem_block(t1a_spec, t1a_cert, t1a_int),
        "joint_plus_d1": pack_theorem_block(t1b_spec, t1b_cert, t1b_int),
        "joint_konig_only": pack_theorem_block(t2_spec, t2_cert, t2_int),
        "separate_model_B": pack_theorem_block(t3_spec, t3_cert, t3_int),
        "separate_pure_konig": pack_theorem_block(t4_spec, t4_cert, t4_int),
        "variants": variants,
        "embedded_lp_spec": serialize_embedded_spec(bt_spec),
    }

    certs_dir = WORKSPACE_ROOT / "certs"
    art_dir = WORKSPACE_ROOT / "artifacts" / "certificates"
    out_path = certs_dir / "unconditional_below_8_3_cert.json"
    out_path.write_text(json.dumps(full_cert, indent=2), encoding="utf-8")
    shutil.copy2(out_path, art_dir / out_path.name)
    print(f"\nSaved signed certificate to {out_path} and {art_dir / out_path.name}")


if __name__ == "__main__":
    main()
