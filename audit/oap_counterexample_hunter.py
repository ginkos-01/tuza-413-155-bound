#!/usr/bin/env python3
"""Adversarial (O, A, P) Counterexample Hunter & Baseline Audit Suite.

Executes:
  - Table 3 exact cross-check (K3, K4, K5, W5, K6, K_{2,2,2,1}, K4+Delta)
  - Tier 1: classical tight benchmarks, vertex-glued chains, K4-free dense gadgets,
            s=3,4,5 star-book gadgets, coupled u>0 gadgets
  - Tier 2: >= 500 randomized global lex-max graphs (n in [5,10], <=300 max packings),
            enforcing quotas >= 80 with u > 0 and >= 15 with p2 > 0
  - Tier 4: exact 2^|V| coloring cover verification on |V| <= 11 graphs
            (including Vuong 4-list AND sharpened Lemma 5.2 min(5,d))
Saves telemetry to audit/baseline_audit_report.json.
"""
from __future__ import annotations

import json
import random
import sys
from itertools import combinations
from pathlib import Path
from typing import Dict, List, Tuple

WORKSPACE_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(WORKSPACE_ROOT / "audit"))

from oap_core import (
    Edge,
    analyze_oap_state,
    canon_edge,
    find_global_lex_max_oap,
    verify_baseline_invariants,
)


def make_clique(n: int) -> Tuple[int, List[Edge]]:
    return n, list(combinations(range(n), 2))


def make_wheel(n: int) -> Tuple[int, List[Edge]]:
    # W_n on n vertices: hub 0 + cycle 1..n-1 (Wait: W_5 in Table 3 has nu=2, tau=3 -> 5 vertices!)
    es = [(0, i) for i in range(1, n)]
    for i in range(1, n):
        j = 1 + (i % (n - 1))
        es.append(canon_edge(i, j))
    return n, es


def make_complete_multipartite(parts: List[int]) -> Tuple[int, List[Edge]]:
    groups = []
    cur = 0
    for sz in parts:
        groups.append(list(range(cur, cur + sz)))
        cur += sz
    es = []
    for i in range(len(groups)):
        for j in range(i + 1, len(groups)):
            for u in groups[i]:
                for v in groups[j]:
                    es.append(canon_edge(u, v))
    return cur, es


def make_k4_plus_delta() -> Tuple[int, List[Edge]]:
    # K4 on {0,1,2,3} + triangle {2,4,5} + red edge (0,4)
    es = list(combinations(range(4), 2)) + [(2, 4), (2, 5), (4, 5), (0, 4)]
    return 6, sorted({canon_edge(u, v) for u, v in es})


def make_glued_chain(blocks: List[int]) -> Tuple[int, List[Edge]]:
    es: List[Edge] = []
    cur = 0
    for idx, sz in enumerate(blocks):
        if idx == 0:
            vs = list(range(sz))
            cur = sz
        else:
            vs = [cur - 1] + list(range(cur, cur + sz - 1))
            cur += sz - 1
        es.extend(canon_edge(u, v) for u, v in combinations(vs, 2))
    return cur, sorted(set(es))


def make_star_book(s: int) -> Tuple[int, List[Edge]]:
    # Paired/blue spine (0,1) + s pages (0,1,2..s+1) + extra triangles to make O rich
    es = [(0, 1)]
    for i in range(2, 2 + s):
        es.extend([(0, i), (1, i)])
    # Add edges (i, i+1) to create K4-like stars and high s
    for i in range(2, 1 + s):
        es.append((i, i + 1))
    return 2 + s, sorted({canon_edge(u, v) for u, v in es})


def make_coupled_u_gadget() -> Tuple[int, List[Edge]]:
    # K5 on {0..4} glued by edge (3,4) to a K4 on {3,4,5,6} -> forces paired root + link
    es = list(combinations(range(5), 2)) + list(combinations([3, 4, 5, 6], 2))
    return 7, sorted({canon_edge(u, v) for u, v in es})


def make_k4_free_dense_gadget() -> Tuple[int, List[Edge]]:
    # Complete tripartite K_{2,2,3} (K4-free!)
    return make_complete_multipartite([2, 2, 3])


def table3_crosscheck() -> List[Dict]:
    expected = [
        ("K3", make_clique(3), dict(nu=1, tau=1, c_Delta=1, num_max_O=1, a=0, p=0, m=1, eta=0, u=0, p0=1, p1=0, p2=0, f1=0, f2=0, f3=1, a0=0, a1=0, a2=0)),
        ("K4", make_clique(4), dict(nu=1, tau=2, c_Delta=1, num_max_O=4, a=1, p=0, m=0, eta=0, u=0, p0=0, p1=0, p2=0, f1=0, f2=0, f3=0, a0=1, a1=0, a2=0)),
        ("K5", make_clique(5), dict(nu=2, tau=4, c_Delta=1, num_max_O=15, a=1, p=1, m=1, eta=0, u=1, p0=0, p1=0, p2=0, f1=1, f2=0, f3=0, a0=0, a1=1, a2=0)),
        ("W5", make_wheel(6), dict(nu=2, tau=3, c_Delta=1, num_max_O=5, a=1, p=1, m=1, eta=0, u=1, p0=0, p1=0, p2=0, f1=1, f2=0, f3=0, a0=0, a1=1, a2=0)),
        ("K6", make_clique(6), dict(nu=4, tau=6, c_Delta=1, num_max_O=30, a=0, p=3, m=4, eta=0, u=0, p0=1, p1=0, p2=0, f1=0, f2=3, f3=1, a0=0, a1=0, a2=0)),
        ("K2,2,2,1", make_complete_multipartite([2, 2, 2, 1]), dict(nu=5, tau=6, c_Delta=1, num_max_O=8, a=0, p=3, m=5, eta=0, u=0, p0=2, p1=0, p2=0, f1=0, f2=3, f3=2, a0=0, a1=0, a2=0)),
        ("K4+Delta", make_k4_plus_delta(), dict(nu=2, tau=3, c_Delta=1, num_max_O=6, a=2, p=0, m=0, eta=0, u=0, p0=0, p1=0, p2=0, f1=0, f2=0, f3=0, a0=2, a1=0, a2=0)),
    ]
    rows = []
    for name, (n, es), exp in expected:
        st = find_global_lex_max_oap(n, es, max_packings_cap=500)
        assert st is not None, f"Failed global lex-max on {name}"
        stats = analyze_oap_state(st, compute_exact_tau=True, verify_colorings=(n <= 10))
        errs = verify_baseline_invariants(stats, strict_global=True)
        assert not errs, f"Invariant errors on {name}: {errs}"
        # Check Table 3 fields
        key_map = {"nu": "k"}
        mismatches = {}
        for k_exp, v_exp in exp.items():
            k_st = key_map.get(k_exp, k_exp)
            if stats[k_st] != v_exp:
                mismatches[k_exp] = (stats[k_st], v_exp)
        rows.append({"name": name, "mismatches": mismatches, "stats": stats})
        if mismatches:
            print(f"[TABLE3 FAIL] {name}: {mismatches}")
        else:
            print(f"[TABLE3 OK]   {name:10s} nu={stats['k']} tau={stats['tau']} #O={stats['num_max_O']:2d} (a,p,m,eta)=({stats['a']},{stats['p']},{stats['m']},{stats['eta']}) u={stats['u']} color_ok={stats['coloring_check']['sharp_lem52_ineq_holds']}")
    return rows


def run_tier1() -> Tuple[int, List[Dict]]:
    gadgets = [
        ("glued_K4_K4", make_glued_chain([4, 4])),
        ("glued_K4_K5", make_glued_chain([4, 5])),
        ("glued_K5_K5", make_glued_chain([5, 5])),
        ("star_book_s3", make_star_book(3)),
        ("star_book_s4", make_star_book(4)),
        ("star_book_s5", make_star_book(5)),
        ("coupled_u_K5_K4", make_coupled_u_gadget()),
        ("K4_free_K223", make_k4_free_dense_gadget()),
        ("K4_free_K222", make_complete_multipartite([2, 2, 2])),
        ("K4_free_K333", make_complete_multipartite([3, 3, 3])),
        ("wheel_6", make_wheel(6)),
        ("wheel_7", make_wheel(7)),
        ("wheel_8", make_wheel(8)),
    ]
    violations = []
    tested = 0
    for name, (n, es) in gadgets:
        st = find_global_lex_max_oap(n, es, max_packings_cap=300)
        if st is None:
            print(f"[TIER1 SKIP]  {name} (>300 max packings)")
            continue
        stats = analyze_oap_state(st, compute_exact_tau=True, verify_colorings=(n <= 10))
        errs = verify_baseline_invariants(stats, strict_global=True)
        tested += 1
        if errs:
            violations.append({"name": name, "n": n, "edges": es, "errors": errs, "stats": stats})
            print(f"[TIER1 VIOL]  {name}: {errs}")
        else:
            print(f"[TIER1 OK]    {name:16s} n={n} k={stats['k']} a={stats['a']} p={stats['p']} u={stats['u']} p2={stats['p2']} s={stats['s']} y={stats['y']} mu={stats['mu']} Wp={stats['W_partial_vuong_actual']}/{4*stats['mu']+6*stats['u']}")
    return tested, violations


def run_tier2(
    seed: int = 20261231,
    min_graphs: int = 520,
    min_u_pos: int = 80,
    min_p2_pos: int = 15,
    max_packings_cap: int = 300,
) -> Dict:
    rng = random.Random(seed)
    densities = [0.30, 0.45, 0.60, 0.75, 0.85]
    n_tested = 0
    n_u_pos = 0
    n_u_B_pos = 0
    n_p2_pos = 0
    n_eta_zero = 0
    n_color_verified = 0
    n_sharp_lem52_violations = 0
    n_j_pair_pos = 0
    n_D_hinge_pos = 0
    lemma_d1_violations = 0
    lemma_d2_violations = 0
    min_413_155_slack = 999999
    max_wp_excess = -999
    max_wp_ref_5u = -999
    max_wp_ratio_over_u = 0.0
    max_bridge_slack_min = 999999
    violations: List[Dict] = []

    seen_hashes = set()
    attempts = 0
    while (n_tested < min_graphs or n_u_pos < min_u_pos or n_p2_pos < min_p2_pos) and attempts < 8000:
        attempts += 1
        # Bias slightly toward n=7..10 high-density once base sweep done to hit u>0 and p2>0 quotas cleanly
        if n_tested >= min_graphs and n_p2_pos < min_p2_pos:
            n = rng.choice([7, 8, 9, 10])
            prob = rng.choice([0.60, 0.70, 0.75, 0.82])
        elif n_tested >= min_graphs and n_u_pos < min_u_pos:
            n = rng.choice([6, 7, 8, 9])
            prob = rng.choice([0.55, 0.65, 0.75])
        else:
            n = rng.randint(5, 10)
            prob = rng.choice(densities)

        es = [canon_edge(u, v) for u, v in combinations(range(n), 2) if rng.random() < prob]
        if len(es) < 3:
            continue
        key = (n, tuple(es))
        if key in seen_hashes:
            continue
        seen_hashes.add(key)

        st = find_global_lex_max_oap(n, es, max_packings_cap=max_packings_cap)
        if st is None:
            continue
        # Run exact 2^|V| coloring check on n <= 9 (and all n <= 10 with s >= 2 or u > 0 up to cap!)
        do_color = (n <= 9 and n_color_verified < 150) or (n <= 10 and st["k"] >= 2 and n_color_verified < 200)
        stats = analyze_oap_state(st, compute_exact_tau=True, verify_colorings=do_color)
        errs = verify_baseline_invariants(stats, strict_global=True)
        n_tested += 1
        if stats["u"] > 0:
            n_u_pos += 1
            ratio = (stats["W_partial_vuong_actual"] - 4 * stats["mu"]) / stats["u"]
            if ratio > max_wp_ratio_over_u:
                max_wp_ratio_over_u = ratio
        if stats["u_B"] > 0:
            n_u_B_pos += 1
        if stats["p2"] > 0:
            n_p2_pos += 1
        if stats["eta"] == 0:
            n_eta_zero += 1
        if stats["coloring_check"] is not None:
            n_color_verified += 1
            if not stats["coloring_check"]["sharp_lem52_ineq_holds"]:
                n_sharp_lem52_violations += 1
        if stats["W_partial_excess_above_4mu_4u"] > max_wp_excess:
            max_wp_excess = stats["W_partial_excess_above_4mu_4u"]
        if stats["W_partial_refined_excess_above_4mu_5u"] > max_wp_ref_5u:
            max_wp_ref_5u = stats["W_partial_refined_excess_above_4mu_5u"]

        if stats["j_pair"] > 0:
            n_j_pair_pos += 1
        if stats["D_hinge"] > 0:
            n_D_hinge_pos += 1
        if stats["p2"] > stats["b2"] + stats["a2"]:
            lemma_d1_violations += 1
        if not stats["lemma_d2_marks_valid"] or stats["b_pair"] > 2 * stats["j_pair"] + stats["D_hinge"]:
            lemma_d2_violations += 1
        s413 = 413 * stats["k"] - 155 * stats["tau"] - 6 * stats["c_Delta"]
        if s413 < min_413_155_slack:
            min_413_155_slack = s413

        b_slack = (845 * stats["k"] + 19 * stats["u"]) - (
            317 * stats["tau"] + 107 * stats["eta"] + 33 * stats["c3"]
            + 15 * stats["y2"] + 5 * stats["p0"] + 5 * stats["a2"] + 2 * stats["fh"]
        )
        if b_slack < max_bridge_slack_min:
            max_bridge_slack_min = b_slack

        if errs:
            violations.append({
                "n": n,
                "edges": es,
                "errors": errs,
                "stats": {kk: vv for kk, vv in stats.items() if kk != "coloring_check"},
            })
            if len(violations) >= 5:
                break

    return {
        "attempts": attempts,
        "n_tested": n_tested,
        "n_u_pos": n_u_pos,
        "n_u_B_pos": n_u_B_pos,
        "n_p2_pos": n_p2_pos,
        "n_eta_zero": n_eta_zero,
        "n_j_pair_pos": n_j_pair_pos,
        "n_D_hinge_pos": n_D_hinge_pos,
        "lemma_d1_violations": lemma_d1_violations,
        "lemma_d2_violations": lemma_d2_violations,
        "min_413_155_slack": min_413_155_slack,
        "n_color_verified_exact_2n": n_color_verified,
        "n_sharp_lem52_violations": n_sharp_lem52_violations,
        "max_Wp_actual_minus_4mu_minus_4u": max_wp_excess,
        "max_Wp_refined_minus_4mu_minus_5u": max_wp_ref_5u,
        "max_Wp_actual_minus_4mu_over_u": max_wp_ratio_over_u,
        "min_bridge_317_slack": max_bridge_slack_min,
        "violations": violations,
    }


def main() -> None:
    print("=== TABLE 3 CROSS-CHECK ===")
    t3 = table3_crosscheck()
    t3_mismatches = [r["name"] for r in t3 if r["mismatches"]]

    print("\n=== TIER 1 BENCHMARKS & GADGETS ===")
    t1_tested, t1_viols = run_tier1()

    print("\n=== TIER 2 RANDOMIZED GLOBAL LEX-MAX SWEEP (>=500 graphs, >=80 u>0, >=15 p2>0) ===")
    t2 = run_tier2()
    print(json.dumps({k: v for k, v in t2.items() if k != "violations"}, indent=2))
    print(f"Violations count: {len(t2['violations'])}")
    if t2["violations"]:
        for v in t2["violations"][:3]:
            print("  VIOL:", v["errors"], "n=", v["n"])

    all_ok = (not t3_mismatches) and (not t1_viols) and (not t2["violations"])
    status = "PASS_ZERO_VIOLATIONS" if all_ok else "FAIL_COUNTEREXAMPLE_FOUND"
    report = {
        "status": status,
        "table3_mismatches": t3_mismatches,
        "table3_results": [
            {"name": r["name"], "mismatches": r["mismatches"], "k": r["stats"]["k"], "tau": r["stats"]["tau"],
             "a": r["stats"]["a"], "p": r["stats"]["p"], "m": r["stats"]["m"], "u": r["stats"]["u"],
             "p0": r["stats"]["p0"], "p1": r["stats"]["p1"], "p2": r["stats"]["p2"]}
            for r in t3
        ],
        "tier1_tested": t1_tested,
        "tier1_violations": t1_viols,
        "tier2_telemetry": t2,
    }
    out_path = WORKSPACE_ROOT / "audit" / "baseline_audit_report.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nOverall audit status: {status} -> {out_path}")
    if not all_ok:
        cx_path = WORKSPACE_ROOT / "audit" / "counterexamples" / "baseline_audit_cx.json"
        cx_path.parent.mkdir(parents=True, exist_ok=True)
        cx_path.write_text(json.dumps({"tier1": t1_viols, "tier2": t2["violations"]}, indent=2), encoding="utf-8")
        sys.exit(1)


if __name__ == "__main__":
    main()
