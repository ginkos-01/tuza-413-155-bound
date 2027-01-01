#!/usr/bin/env python3
"""Zero-Dependency Standalone Verifier for the Unconditional Tuza < 8/3 Certificate.

Uses ONLY the Python standard library (fractions.Fraction, hashlib, json, math,
pathlib, sys). No scipy, sympy, numpy, or networkx required.

Independently checks:
  1. All 6 referenced primary-source and proof-audit SHA-256 hashes on disk, plus
     byte-identity between certs/ and artifacts/certificates/ copies.
  2. Both mandatory baseline ablation flags (unmodified baseline -> 8/3;
     baseline + D1 + D2 + D3 + b2tpair without B1-C1 -> 8/3).
  3. All 13 embedded unconditional and sub-regime theorems over Fraction:
       - THM 1  (PRIMARY: J-K + D1 + D2 + D3)     : 411*tau(G)  +  4*c_Delta(G) <= 1095*nu(G) (365/137)
       - THM 1+D4 (J-K + D1 + D2 + D3 + D4 3*eta) : 411*tau(G)  +  4*c_Delta(G) <= 1095*nu(G) (+131*eta)
       - THM 1-NO51 (Song-Thm-5.1-free, 0 Bell(8)): 1461*tau(G) + 15*c_Delta(G) <= 3895*nu(G) (3895/1461)
       - THM 1a (v1.0.0: J-K + D1 + D2, no new r) : 155*tau(G)  +  6*c_Delta(G) <=  413*nu(G) (413/155)
       - THM 1b (Joint-König + D1 only)           : 182*tau(G)  +  7*c_Delta(G) <=  485*nu(G) (485/182)
       - THM 2  (Joint-König only, Lemma C1)      : 317*tau(G)  + 12*c_Delta(G) <=  845*nu(G) (845/317)
       - THM 3  (Separate Model B: M_B + w3)      : 1147*tau(G) + 43*c_Delta(G) <= 3058*nu(G) (3058/1147)
       - THM 4  (Separate Pure-König, /2)         : 830*tau(G)  + 31*c_Delta(G) <= 2213*nu(G) (2213/830)
       - BONUS  (u=0 + D1 + D2 + D3 + b2tpair)    : 101*tau(G)  +  1*c_Delta(G) <=  269*nu(G) (269/101)
       - THM 5  (eta=0, all u >= 0, all P0..P2)   : 101*tau(G)  +  1*c_Delta(G) <=  269*nu(G) (269/101)
       - THM 6  (u=0, eta=0, all P0..P2)          : 296*tau(G)  +  3*c_Delta(G) <=  788*nu(G) (197/74)
       - THM 7  (Song P2-regime, eta=0)           : 696*tau(G)  +  7*c_Delta(G) <= 1852*nu(G) (463/174 < 157/59)
       - THM 8  (link-free pure-source, eta=0)    : 200*tau(G)  +  1*c_Delta(G) <=  528*nu(G) (66/25)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, Tuple


WORKSPACE_ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = WORKSPACE_ROOT / "certs" / "unconditional_below_8_3_cert.json"
ARTIFACT_COPY_PATH = WORKSPACE_ROOT / "artifacts" / "certificates" / "unconditional_below_8_3_cert.json"

HASH_FILE_MAP = {
    "vuong_2612_12882_eprint": WORKSPACE_ROOT / "docs" / "papers" / "2612.12882.eprint",
    "vuong_2612_12882_pdf": WORKSPACE_ROOT / "docs" / "papers" / "2612.12882.pdf",
    "song_2612_00916v1_pdf": WORKSPACE_ROOT / "docs" / "papers" / "2612.00916v1.pdf",
    "uB_geometry_bell_cert_json": WORKSPACE_ROOT / "experiments" / "exp_01_lemma35_u_coupling" / "uB_geometry_bell_cert.json",
    "uB_flip_theorem_audit_json": WORKSPACE_ROOT / "audit" / "uB_flip_theorem_audit.json",
    "baseline_audit_report_json": WORKSPACE_ROOT / "audit" / "baseline_audit_report.json",
}

COL_ROW_NAMES = (
    "C_col_unmerged_joint",
    "C_col_unmerged_refined",
    "C_col_unmerged",
    "C_col_unmerged_konig",
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_frac(value: str | int) -> Fraction:
    if isinstance(value, bool):
        raise TypeError(f"Boolean is not a valid exact rational: {value!r}")
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str):
        return Fraction(value.strip())
    raise TypeError(f"Floating-point or unsupported rational literal rejected: {value!r}")


def verify_theorem_block(
    label: str,
    block: Dict,
    expected_col_rows: Tuple[str, ...],
    expected_raw_triple: Tuple[int, int, int],
    expected_red_triple: Tuple[int, int, int],
    expected_col_row_scale: int = 1,
) -> None:
    assert block["status"] == "PASS_STRICT_BELOW_8_3"
    assert block["farkas_dual_verified_over_Q"] is True
    assert block["strong_duality_primal_verified_over_Q"] is True

    lp = block["embedded_lp_spec"]
    variables = list(lp["variables"])
    var_set = set(variables)
    assert len(variables) == len(var_set), f"[{label}] Duplicate variable"

    objective = {k: parse_frac(v) for k, v in lp["objective"].items()}
    eq_rows = {
        r["name"]: {
            "coeffs": {k: parse_frac(v) for k, v in r["coeffs"].items()},
            "rhs": parse_frac(r["rhs"]),
        }
        for r in lp["eq_rows"]
    }
    ub_rows = {
        r["name"]: {
            "coeffs": {k: parse_frac(v) for k, v in r["coeffs"].items()},
            "rhs": parse_frac(r["rhs"]),
        }
        for r in lp["ub_rows"]
    }
    assert len(eq_rows) == len(lp["eq_rows"]), f"[{label}] Duplicate eq row name"
    assert len(ub_rows) == len(lp["ub_rows"]), f"[{label}] Duplicate ub row name"

    for row_map in (eq_rows, ub_rows):
        for rname, row in row_map.items():
            unknown = set(row["coeffs"]) - var_set
            assert not unknown, f"[{label}] Row {rname} references unknown variables: {unknown}"

    expected_bound = Fraction(int(block["exact_bound_num"]), int(block["exact_bound_den"]))
    assert expected_bound == parse_frac(block["exact_bound"])
    assert math.gcd(expected_bound.numerator, expected_bound.denominator) == 1
    assert expected_bound < Fraction(8, 3)
    expected_gap = Fraction(8, 3) - expected_bound
    assert expected_gap == parse_frac(block["gap_below_8_3"])
    assert expected_gap == Fraction(int(block["gap_below_8_3_num"]), int(block["gap_below_8_3_den"]))

    # Exact rational Farkas dual verification
    y_ub = {k: parse_frac(v) for k, v in block["exact_dual_multipliers"]["ub"].items()}
    y_eq = {k: parse_frac(v) for k, v in block["exact_dual_multipliers"]["eq"].items()}
    assert set(y_ub) <= set(ub_rows)
    assert set(y_eq) <= set(eq_rows)
    for k, val in y_ub.items():
        assert val >= 0, f"[{label}] Negative dual multiplier on ub row {k}: {val}"

    for v in variables:
        col_sum = sum((y_ub[nm] * ub_rows[nm]["coeffs"].get(v, Fraction(0)) for nm in y_ub), Fraction(0))
        col_sum += sum((y_eq[nm] * eq_rows[nm]["coeffs"].get(v, Fraction(0)) for nm in y_eq), Fraction(0))
        obj_v = objective.get(v, Fraction(0))
        assert col_sum >= obj_v, f"[{label}] Farkas dual feasibility failed on {v}: {col_sum} < {obj_v}"

    dual_rhs = sum((y_ub[nm] * ub_rows[nm]["rhs"] for nm in y_ub), Fraction(0))
    dual_rhs += sum((y_eq[nm] * eq_rows[nm]["rhs"] for nm in y_eq), Fraction(0))
    assert dual_rhs == expected_bound, f"[{label}] Dual RHS {dual_rhs} != {expected_bound}"

    # Exact rational primal witness verification (strong duality)
    x = {k: parse_frac(v) for k, v in block["exact_primal_witness"].items()}
    assert set(x) == var_set, f"[{label}] Primal witness variable set mismatch"
    for v in variables:
        assert x[v] >= 0, f"[{label}] Negative primal value on {v}: {x[v]}"
    for nm, row in eq_rows.items():
        lhs = sum((c * x[v] for v, c in row["coeffs"].items()), Fraction(0))
        assert lhs == row["rhs"], f"[{label}] Primal eq row {nm} violated: {lhs} != {row['rhs']}"
    for nm, row in ub_rows.items():
        lhs = sum((c * x[v] for v, c in row["coeffs"].items()), Fraction(0))
        assert lhs <= row["rhs"], f"[{label}] Primal ub row {nm} violated: {lhs} > {row['rhs']}"
    primal_obj = sum((c * x[v] for v, c in objective.items()), Fraction(0))
    assert primal_obj == expected_bound, f"[{label}] Primal obj {primal_obj} != {expected_bound}"

    # Cleared integer proof identity verification
    ip = block["integer_proof"]
    P, Q = ip["P"], ip["Q"]
    assert type(P) is int and type(Q) is int and P > 0 and Q > 0
    assert 3 * Q < 8 * P
    assert Fraction(Q, P) == expected_bound

    M_ub = ip["integer_ub_multipliers"]
    M_eq = ip["integer_eq_multipliers"]
    slacks = ip["nonneg_slack_terms"]

    assert set(M_ub) <= set(ub_rows)
    assert set(M_eq) <= set(eq_rows)
    assert set(slacks) <= (var_set - {"tau"})
    for nm, val in M_ub.items():
        assert type(val) is int and val >= 0
    for nm, val in M_eq.items():
        assert type(val) is int
    for v, val in slacks.items():
        assert type(val) is int and val >= 0

    for v in variables:
        col_sum = sum((Fraction(M_ub[nm]) * ub_rows[nm]["coeffs"].get(v, Fraction(0)) for nm in M_ub), Fraction(0))
        col_sum += sum((Fraction(M_eq[nm]) * eq_rows[nm]["coeffs"].get(v, Fraction(0)) for nm in M_eq), Fraction(0))
        assert col_sum.denominator == 1, f"[{label}] Non-integer column sum on {v}: {col_sum}"
        col_int = int(col_sum.numerator)
        if v == "tau":
            assert col_int == P, f"[{label}] tau column sum {col_int} != P={P}"
        else:
            assert col_int >= 0, f"[{label}] Negative integer slack on {v}: {col_int}"
            assert col_int == slacks.get(v, 0), f"[{label}] Slack mismatch on {v}: {col_int} != {slacks.get(v, 0)}"

    rhs_sum = sum((Fraction(M_ub[nm]) * ub_rows[nm]["rhs"] for nm in M_ub), Fraction(0))
    rhs_sum += sum((Fraction(M_eq[nm]) * eq_rows[nm]["rhs"] for nm in M_eq), Fraction(0))
    assert rhs_sum.denominator == 1 and int(rhs_sum.numerator) == Q

    for nm in expected_col_rows:
        assert nm in M_ub and M_ub[nm] > 0, f"[{label}] Missing positive multiplier on {nm}"
        assert nm in COL_ROW_NAMES
    m_col = sum(M_ub[nm] for nm in expected_col_rows)
    assert m_col == ip["m_col_cluster_coeff"]
    col_row_scale = ip.get("col_row_scale", 1)
    assert col_row_scale == expected_col_row_scale, f"[{label}] col_row_scale {col_row_scale} != {expected_col_row_scale}"
    assert m_col % col_row_scale == 0, f"[{label}] m_col={m_col} not divisible by col_row_scale={col_row_scale}"
    c_delta_coeff = m_col // col_row_scale
    assert c_delta_coeff == ip.get("c_delta_coeff", m_col)
    # Also verify that scaling every coefficient of the coloring row by col_row_scale produces integers
    for nm in expected_col_rows:
        for v, c in ub_rows[nm]["coeffs"].items():
            assert (c * col_row_scale).denominator == 1, (
                f"[{label}] {nm}.{v}={c} is not integer after scaling by {col_row_scale}"
            )
    assert (P, c_delta_coeff, Q) == expected_raw_triple, f"[{label}] Raw triple {(P, c_delta_coeff, Q)} != {expected_raw_triple}"

    expected_cluster_str = f"{P}*tau(G) + {c_delta_coeff}*c_Delta(G) <= {Q}*nu(G)"
    assert ip["cluster_inequality"] == expected_cluster_str

    g_c = math.gcd(P, Q, c_delta_coeff, *slacks.values())
    assert g_c == ip["cluster_gcd_factor"]
    assert P % g_c == 0 and Q % g_c == 0 and c_delta_coeff % g_c == 0
    assert all(sv % g_c == 0 for sv in slacks.values())
    P_red, c_delta_red, Q_red = P // g_c, c_delta_coeff // g_c, Q // g_c
    assert (P_red, c_delta_red, Q_red) == expected_red_triple
    assert 3 * Q_red < 8 * P_red
    assert Fraction(Q_red, P_red) == expected_bound
    expected_red_str = f"{P_red}*tau(G) + {c_delta_red}*c_Delta(G) <= {Q_red}*nu(G)"
    assert ip["reduced_cluster_inequality"] == expected_red_str

    print(f"  [{label}]")
    print(f"    Exact bound : {Q_red}/{P_red} = {expected_bound} ({float(expected_bound):.12f}), gap = {expected_gap} ({float(expected_gap):.6e})")
    print(f"    Cluster thm : {expected_red_str}  (scale={col_row_scale}, m_col={m_col}, raw gcd={g_c})")
    print(f"    Dual & Prim : {len(eq_rows)} eq + {len(ub_rows)} ub rows verified over Q")


def verify_certificate(cert_path: Path, anc_mode: bool = False) -> None:
    assert cert_path.exists(), f"Missing certificate file: {cert_path}"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    if anc_mode:
        print("VERIFIED_OK (zero-dependency stdlib checker, --anc standalone bundle mode)")
        print(f"  Certificate : {cert_path}")
        print("  SHA-256 ok  : external repo source hashes & artifact mirror skipped in --anc mode")
    else:
        assert ARTIFACT_COPY_PATH.exists(), f"Missing artifact copy: {ARTIFACT_COPY_PATH}"
        assert sha256_file(cert_path) == sha256_file(ARTIFACT_COPY_PATH), (
            "certs/ and artifacts/certificates/ copies differ!"
        )
        recorded_hashes: Dict[str, str] = cert["paper_sha256"]
        for key, fpath in HASH_FILE_MAP.items():
            assert key in recorded_hashes, f"Missing SHA-256 key {key}"
            assert fpath.exists(), f"Referenced file missing on disk: {fpath}"
            actual = sha256_file(fpath)
            assert actual == recorded_hashes[key], f"SHA-256 mismatch for {key}: {actual} != {recorded_hashes[key]}"
        print("VERIFIED_OK (zero-dependency stdlib checker)")
        print(f"  Certificate : {cert_path}")
        print(f"  SHA-256 ok  : {len(HASH_FILE_MAP)} referenced files + artifact copy matched")

    assert cert["baseline_ablation_passed"] is True and cert["baseline_ablation_bound"] == "8/3"
    assert cert["ablation_d1_d2_d3_without_c1_passed"] is True and cert["ablation_d1_d2_d3_without_c1_bound"] == "8/3"
    print("  Ablations   : baseline=8/3, baseline+D1+D2+D3+b2tpair(no B1-C1)=8/3")

    verify_theorem_block(
        "THM 1 : J-K + D1 + D2 + D3 [15/32] (PRIMARY)",
        cert,
        expected_col_rows=("C_col_unmerged_joint",),
        expected_raw_triple=(411, 4, 1095),
        expected_red_triple=(411, 4, 1095),
        expected_col_row_scale=4,
    )
    no51_blk = cert["variants"]["no_song_thm51_3895_1461"]
    no51_ub_names = {r["name"] for r in no51_blk["embedded_lp_spec"]["ub_rows"]}
    assert "C_reg_b2" not in no51_ub_names, "Song Theorem 5.1 row C_reg_b2 must be absent in THM 1-NO51!"
    assert "C_reg_b2_tpair" not in no51_ub_names, "C_reg_b2_tpair must be absent in THM 1-NO51!"
    assert "C_res_star_h2fs" not in no51_ub_names, "C_res_star_h2fs must be absent in THM 1-NO51!"
    assert "b2" not in no51_blk["embedded_lp_spec"]["variables"], "b2 must be absent in THM 1-NO51!"
    verify_theorem_block(
        "THM 1-NO51: Song-Thm-5.1-free (J-K + D2(1) + D3, 0 Bell(8))",
        no51_blk,
        expected_col_rows=("C_col_unmerged_joint",),
        expected_raw_triple=(1461, 15, 3895),
        expected_red_triple=(1461, 15, 3895),
        expected_col_row_scale=4,
    )
    print("    No-5.1 chk  : C_reg_b2, C_reg_b2_tpair, C_res_star_h2fs, and b2 confirmed absent")
    verify_theorem_block(
        "THM 1a: J-K + D1 + D2 (v1.0.0, zero new rules)",
        cert["v1_0_primary_zero_new_rules"],
        expected_col_rows=("C_col_unmerged_joint",),
        expected_raw_triple=(155, 6, 413),
        expected_red_triple=(155, 6, 413),
    )
    verify_theorem_block(
        "THM 1b: Joint-König + D1 only",
        cert["joint_plus_d1"],
        expected_col_rows=("C_col_unmerged_joint",),
        expected_raw_triple=(182, 7, 485),
        expected_red_triple=(182, 7, 485),
    )
    verify_theorem_block(
        "THM 2 : Joint-König only (Lemma C1)",
        cert["joint_konig_only"],
        expected_col_rows=("C_col_unmerged_joint",),
        expected_raw_triple=(317, 12, 845),
        expected_red_triple=(317, 12, 845),
    )
    verify_theorem_block(
        "THM 3 : Separate Model B (M_B + Weight-3)",
        cert["separate_model_B"],
        expected_col_rows=("C_col_unmerged_refined",),
        expected_raw_triple=(1147, 43, 3058),
        expected_red_triple=(1147, 43, 3058),
    )
    verify_theorem_block(
        "THM 4 : Separate Pure-König (zero new rules)",
        cert["separate_pure_konig"],
        expected_col_rows=("C_col_unmerged", "C_col_unmerged_konig"),
        expected_raw_triple=(1660, 62, 4426),
        expected_red_triple=(830, 31, 2213),
    )
    verify_theorem_block(
        "BONUS : u=0 unrestricted + D1 + D2 + D3 + b2tpair",
        cert["variants"]["u_zero_unrestricted_D1_D2_D3_b2tpair"],
        expected_col_rows=("C_col_unmerged_joint",),
        expected_raw_triple=(101, 1, 269),
        expected_red_triple=(101, 1, 269),
        expected_col_row_scale=4,
    )
    d4_blk = cert["variants"]["thm1_with_D4_3eta"]
    verify_theorem_block(
        "THM 1+D4: J-K + D1 + D2 + D3 + D4 [3*eta]",
        d4_blk,
        expected_col_rows=("C_col_unmerged_joint",),
        expected_raw_triple=(411, 4, 1095),
        expected_red_triple=(411, 4, 1095),
        expected_col_row_scale=4,
    )
    assert d4_blk["integer_proof"]["nonneg_slack_terms"]["eta"] == 131, (
        f"Expected eta slack 131 with D4, got {d4_blk['integer_proof']['nonneg_slack_terms'].get('eta')}"
    )
    print("    D4 check    : eta remainder slack boosted 89 -> 131 (+42)")
    verify_theorem_block(
        "THM 5 : eta=0, all u >= 0, all P0..P2",
        cert["variants"]["eta0_all_u_269_101"],
        expected_col_rows=("C_col_unmerged_joint",),
        expected_raw_triple=(101, 1, 269),
        expected_red_triple=(101, 1, 269),
        expected_col_row_scale=4,
    )
    verify_theorem_block(
        "THM 6 : u=0, eta=0, all P0..P2",
        cert["variants"]["u0_eta0_197_74"],
        expected_col_rows=("C_col_unmerged_joint",),
        expected_raw_triple=(296, 3, 788),
        expected_red_triple=(296, 3, 788),
        expected_col_row_scale=4,
    )
    verify_theorem_block(
        "THM 7 : Song P2-regime (u=0,p1=0,u_all<=3b2), eta=0",
        cert["variants"]["song_P2_eta0_463_174"],
        expected_col_rows=("C_col_unmerged_joint",),
        expected_raw_triple=(696, 7, 1852),
        expected_red_triple=(696, 7, 1852),
        expected_col_row_scale=4,
    )
    assert Fraction(463, 174) < Fraction(157, 59)
    print("    Song check  : 463/174 < 157/59 (463*59=27317 < 27318=157*174)")
    verify_theorem_block(
        "THM 8 : link-free pure-source (u_all=0,m=p), eta=0",
        cert["variants"]["linkfree_puresource_eta0_66_25"],
        expected_col_rows=("C_col_unmerged_joint",),
        expected_raw_triple=(200, 1, 528),
        expected_red_triple=(200, 1, 528),
        expected_col_row_scale=4,
    )


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Zero-dependency exact rational verifier for Tuza < 8/3 Farkas certificates."
    )
    parser.add_argument(
        "cert_path",
        nargs="?",
        type=Path,
        default=CERT_PATH,
        help="Path to unconditional_below_8_3_cert.json",
    )
    parser.add_argument(
        "--anc",
        action="store_true",
        help="Standalone arXiv ancillary bundle mode (skip external repo source SHA-256 and artifact mirror checks)",
    )
    args = parser.parse_args()
    verify_certificate(args.cert_path, anc_mode=args.anc)


if __name__ == "__main__":
    main()
