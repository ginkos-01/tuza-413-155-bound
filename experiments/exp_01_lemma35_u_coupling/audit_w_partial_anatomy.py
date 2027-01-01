#!/usr/bin/env python3
"""Track A Adversarial Anatomy of W_partial <= 4*mu + 6*u (Vuong Lemma 3.5).

1. Constructs explicit synthetic gadgets targeting u_B > 0 (a paired-root link q_i
   on (R_i, U_i) whose free page F_i hits an untouched paired root R'_i, with
   set-aside boundary triangle W_i* at R'_i and Type-1/2/3 boundary triangles at R_i)
   and checks whether they survive global lex-max (O, A, P).
2. Runs Tier 2 sweep (>= 520 global lex-max graphs, >= 80 with u > 0) recording
   exact (W_partial - 4*mu)/u distribution, u_A/u_B splits, and Type-1/2/3 counts.
3. Runs Tier 3 Tabu search violation maximizer on n in [8, 16] (budget 90s)
   maximizing:
     - obj1: W_partial_vuong_actual - 4*mu - 4*u
     - obj2: W_partial_refined - 4*mu - 5*u
     - obj3: u_B
Saves full telemetry and extremal witnesses to
experiments/exp_01_lemma35_u_coupling/w_partial_anatomy.json.
"""
from __future__ import annotations

import json
import random
import sys
import time
from itertools import combinations
from pathlib import Path
from typing import Dict, List, Tuple

WORKSPACE_ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(WORKSPACE_ROOT / "audit"))

from oap_core import (
    Edge,
    analyze_oap_state,
    canon_edge,
    compute_local_lex_max_oap,
    find_global_lex_max_oap,
)


def make_synthetic_uB_gadgets() -> List[Tuple[str, int, List[Edge]]]:
    """Construct minimal synthetic graphs attempting to realize u_B > 0 and W_i* + W_touched at R_i.

    Target configuration (7-8+ vertices):
      - Paired root R1 = (0,1,2), outer page A1 = (0,1,3) (spine 0-1)
      - Unpaired root U1 = (2,4,5)
      - Link source q1 = (2,4,6) -> uses wing (2,4)? Wait: wing of R1 is (0,2) or (1,2)!
        So let q1 = (2,0,4) (wing 0-2 of R1, blue edge 4-5? No: 0-2 and 4-5 aren't adjacent!).
        Correct: q1 shares vertex 2 with R1 and U1: R1=(0,1,2), U1=(2,4,5), q1=(0,2,4) -> red base (0,4)!
        Wait: then free page F1 must be (0,4,x) with blue sides (0,x) and (4,x) outside E(K).
        Let (0,x) be on R1? No, (0,2) occupied, (0,1) spine! So (0,x) must be a wing of an untouched
        paired root R2 = (0,6,x), outer page A2 = (6,x,7)!
        Then F1 = (0,4,x) uses blue side (0,x) on R2 and blue side (4,x) on U2 = (4,x,8)...
        OR R2 = (0,6,7) and U1=(4,5,2) -> wait 0-x is wing of R2 if R2=(0,x,6), and 4-x must be blue on U1!
        So set U1 = (4,5,x)! Then q1 = (0,4,2) has blue edges (0,2) on R1 and (2,4) on... wait 2 isn't on U1!
        Actually 4 is on U1, 2 is on R1: so R1=(0,1,2), U1=(4,5,6), share vertex 2=5 -> U1=(2,4,6).
        q1=(0,2,4) has blue (0,2) on R1, blue (2,4) on U1, red base (0,4).
        Free page F1=(0,4,x): blue (0,x) on untouched paired root R2=(0,x,7) (page A2=(x,7,8) or (0,7,8)),
        blue (4,x) on U1? Wait U1=(2,4,6), so x=6! Then F1=(0,4,6), blue (4,6) on U1, blue (0,6) on R2=(0,6,7)!
        YES!! And set-aside boundary triangle W* at R2 uses outer gate (7,0) or (8,0) or (8,6) and e_b = (0,2) or (2,4) (gate of q1)!
        To use e_b=(2,4) (gate of q1) and g=(6,8) (gate of A2=(6,7,8)): triangle (2,4,8) won't work;
        use g=(6,8) and e_b=(2,4) -> share vertex! So let page A2 = (6,7,8) and set vertex 8=4? No, 8 is red.
        Let A2 have gate containing vertex 2 or 4: spine (6,7) on R2=(0,6,7), A2=(6,7,2) -> gate (2,6) shares 2 with (2,4) -> W* = (2,4,6) already in U1!
        Or spine (0,7) on R2=(0,6,7), A2=(0,7,2) -> gate (2,0) = wing of R1 (forbidden).
        Or spine (0,7) on R2=(0,6,7), A2=(0,7,8) -> gate (0,8) shares 0 with q1's gate (0,2) -> W* = (0,2,8) with r(W*)=(2,8)!
    """
    gadgets: List[Tuple[str, int, List[Edge]]] = []

    # Base 9-vertex u_B core (with spine (0,7) on R2, A2=(0,7,8), W*=(0,2,8))
    base_edges = [
        # R1=(0,1,2), A1=(0,1,3)
        (0, 1), (1, 2), (0, 2), (0, 3), (1, 3),
        # U1=(2,4,6)
        (2, 4), (4, 6), (2, 6),
        # q1=(0,2,4) -> red base (0,4)
        (0, 4),
        # R2=(0,6,7), A2=(0,7,8) -> spine (0,7), wing (0,6) hit by F1=(0,4,6)
        (0, 6), (6, 7), (0, 7), (0, 8), (7, 8),
        # W*=(0,2,8) -> r=(2,8)
        (2, 8),
    ]
    gadgets.append(("uB_core_9v", 9, sorted({canon_edge(u, v) for u, v in base_edges})))

    # Variant 2: Add Type-1 boundary triangle at R1=(0,1,2), A1=(0,1,3) using gate (0,3) and red (3,2)? No, (3,2) is Phi!
    # Use gate (0,3) and another source gate (0,9) with unpaired root U2=(0,9,10)
    # Wait: add Type-2 triangle touching q1=(0,2,4): gate (1,3) + (1,4) + (3,4) with extra root containing (1,4)
    v2 = base_edges + [
        # Extra root U2=(1,4,5) -> no, shares 4? Wait edges (1,4),(4,5),(1,5) are disjoint from all above!
        (1, 4), (4, 5), (1, 5),
        # Type-2 boundary tri (1,3,4): g=(1,3), eb=(1,4), r=(3,4)
        (3, 4),
    ]
    gadgets.append(("uB_type2_10v", 9, sorted({canon_edge(u, v) for u, v in v2})))

    # Variant 3: Type-1/Type-2 with W*=(0,2,8) and extra source q2=(4,1,x) touching (1,4)
    v3 = v2 + [(2, 5)]  # q2=(1,2,5) or source (1,4,2) — no (2,4) in U1
    # Instead add vertex 9: U3=(1,9,5) disjoint, q2=(1,4,9)? Make (3,9) for Type-3 at A1=(0,1,3)
    v3b = v2 + [(5, 9), (1, 9), (3, 9)]
    gadgets.append(("uB_type3_10v", 10, sorted({canon_edge(u, v) for u, v in v3b})))

    # Variant 4: Tightened 8-vertex version using spine (6,7) on R2, A2=(6,7,2)? Try A2=(0,7,4) -> gate (0,4) is base of q1 (in B, forbidden).
    # Instead A2=(0,7,8), plus red edge (3,4) and (1,5) and U2=(1,5,8)?
    # Test also adding opposite edges (2,3) and (6,8) (Phi edges)
    v4 = base_edges + [(2, 3), (6, 8)]
    gadgets.append(("uB_core_phi_9v", 9, sorted({canon_edge(u, v) for u, v in v4})))

    # Variant 5: 10-vertex K4-assisted u_B (R1=(0,1,2), A1=(0,1,3), U1=(2,4,6), R2=(0,6,7), A2=(0,7,8), W*=(0,2,8),
    # plus second untouched root/link source q2 donating (1,4) from U2=(1,4,9))
    v5 = base_edges + [(1, 4), (4, 9), (1, 9), (3, 4), (3, 9), (5, 3), (5, 2), (5, 4)]
    gadgets.append(("uB_dense_10v", 10, sorted({canon_edge(u, v) for u, v in v5})))

    # Variant 6: Double-K5 coupled to paired root (known high-u family)
    v6 = list(combinations(range(5), 2)) + list(combinations([4, 5, 6, 7, 8], 2))
    gadgets.append(("double_K5_9v", 9, sorted({canon_edge(u, v) for u, v in v6})))

    # Variant 7: K5 glued to K5 along an edge (8v)
    v7 = list(combinations(range(5), 2)) + list(combinations([3, 4, 5, 6, 7], 2))
    gadgets.append(("edge_glued_K5_K5_8v", 8, sorted({canon_edge(u, v) for u, v in v7})))

    # Variant 8: K5 + K5 sharing vertex + cross edges
    v8 = v6 + [(0, 5), (1, 6), (2, 7)]
    gadgets.append(("double_K5_cross_9v", 9, sorted({canon_edge(u, v) for u, v in v8})))

    return gadgets


def run_tier2_anatomy(seed: int = 1234567, min_graphs: int = 520, min_u_pos: int = 100) -> Dict:
    rng = random.Random(seed)
    n_tested = 0
    n_u_pos = 0
    n_u_B_pos = 0
    n_u_grp_pos = 0
    n_u_set_pos = 0
    n_wp_gt_4mu_4u = 0
    n_wp_ref_gt_4mu_4u = 0
    n_wp_ref_gt_4mu_5u = 0
    max_ratio = 0.0
    max_ratio_ref = 0.0
    type_totals = {"type1": 0, "type2": 0, "type3": 0}
    ratio_hist: Dict[str, int] = {}
    top_witnesses: List[Dict] = []

    seen = set()
    attempts = 0
    while (n_tested < min_graphs or n_u_pos < min_u_pos) and attempts < 10000:
        attempts += 1
        if n_tested >= min_graphs:
            n = rng.choice([7, 8, 9, 10])
            prob = rng.choice([0.55, 0.65, 0.72, 0.80])
        else:
            n = rng.randint(5, 10)
            prob = rng.choice([0.35, 0.48, 0.60, 0.72, 0.82])
        es = [canon_edge(u, v) for u, v in combinations(range(n), 2) if rng.random() < prob]
        if len(es) < 5:
            continue
        key = (n, tuple(es))
        if key in seen:
            continue
        seen.add(key)

        st = find_global_lex_max_oap(n, es, max_packings_cap=300)
        if st is None:
            continue
        stats = analyze_oap_state(st, compute_exact_tau=False, verify_colorings=False)
        n_tested += 1
        if stats["u"] > 0:
            n_u_pos += 1
            if stats["u_B"] > 0:
                n_u_B_pos += 1
            if stats["u_grp"] > 0:
                n_u_grp_pos += 1
            if stats["u_set"] > 0:
                n_u_set_pos += 1
            for tk in ("type1", "type2", "type3"):
                type_totals[tk] += stats["uB_boundary_types"][tk]
            ratio = (stats["W_partial_vuong_actual"] - 4 * stats["mu"]) / stats["u"]
            ratio_ref = (stats["W_partial_refined"] - 4 * stats["mu"]) / stats["u"]
            rkey = f"{ratio:.2f}"
            ratio_hist[rkey] = ratio_hist.get(rkey, 0) + 1
            if stats["W_partial_excess_above_4mu_4u"] > 0:
                n_wp_gt_4mu_4u += 1
            if stats["W_partial_refined_excess_above_4mu_4u"] > 0:
                n_wp_ref_gt_4mu_4u += 1
            if stats["W_partial_refined_excess_above_4mu_5u"] > 0:
                n_wp_ref_gt_4mu_5u += 1
            if ratio > max_ratio:
                max_ratio = ratio
            if ratio_ref > max_ratio_ref:
                max_ratio_ref = ratio_ref
            if ratio >= 2.0 or stats["u_B"] > 0:
                top_witnesses.append({
                    "ratio": ratio,
                    "ratio_refined": ratio_ref,
                    "n": n,
                    "edges": [list(e) for e in es],
                    "k": stats["k"], "a": stats["a"], "p": stats["p"], "m": stats["m"],
                    "u": stats["u"], "u_A": stats["u_A"], "u_B": stats["u_B"],
                    "u_grp": stats["u_grp"], "u_set": stats["u_set"], "mu": stats["mu"],
                    "W_partial_vuong_actual": stats["W_partial_vuong_actual"],
                    "W_partial_refined": stats["W_partial_refined"],
                    "uB_boundary_types": stats["uB_boundary_types"],
                })

    top_witnesses.sort(key=lambda w: (-w["ratio"], -w["ratio_refined"], -w["u_B"], -w["u"]))
    return {
        "n_tested": n_tested,
        "n_u_pos": n_u_pos,
        "n_u_A_only": n_u_pos - n_u_B_pos,
        "n_u_B_pos": n_u_B_pos,
        "n_u_grp_pos": n_u_grp_pos,
        "n_u_set_pos": n_u_set_pos,
        "n_wp_gt_4mu_4u": n_wp_gt_4mu_4u,
        "n_wp_ref_gt_4mu_4u": n_wp_ref_gt_4mu_4u,
        "n_wp_ref_gt_4mu_5u": n_wp_ref_gt_4mu_5u,
        "max_ratio_vuong_actual": max_ratio,
        "max_ratio_refined": max_ratio_ref,
        "uB_boundary_type_totals": type_totals,
        "ratio_histogram": dict(sorted(ratio_hist.items())),
        "top_witnesses": top_witnesses[:10],
    }


def run_tier3_tabu(budget_sec: float = 75.0, seed: int = 99991) -> Dict:
    """Adversarial Tabu search on n in [8, 16] maximizing W_partial excess and u_B."""
    rng = random.Random(seed)
    t0 = time.time()
    # Seed from synthetic u_B gadgets + dense random graphs
    seeds = [(n, set(es)) for _, n, es in make_synthetic_uB_gadgets()]
    for n_s in [10, 12, 14, 16]:
        all_e = [canon_edge(u, v) for u, v in combinations(range(n_s), 2)]
        seeds.append((n_s, {e for e in all_e if rng.random() < 0.55}))

    best_vuong_excess = -999
    best_ref_5u = -999
    best_uB = 0
    best_ratio = 0.0
    best_witness_excess = None
    best_witness_uB = None
    best_witness_ratio = None
    evals = 0
    type_totals = {"type1": 0, "type2": 0, "type3": 0}

    si = 0
    while time.time() - t0 < budget_sec:
        n, eset = seeds[si % len(seeds)]
        si += 1
        cur = set(eset)
        all_pairs = [canon_edge(u, v) for u, v in combinations(range(n), 2)]
        tabu: Dict[Edge, int] = {}
        cur_score = -1e9
        for step in range(25):
            if time.time() - t0 >= budget_sec:
                break
            # Sample 6 candidate edge flips
            best_cand = None
            best_cand_score = -1e9
            best_cand_edge = None
            best_cand_stats = None
            for _ in range(5):
                e = rng.choice(all_pairs)
                if tabu.get(e, -1) > step:
                    continue
                nxt = set(cur)
                if e in nxt:
                    nxt.remove(e)
                else:
                    nxt.add(e)
                if len(nxt) < 6:
                    continue
                try:
                    st = compute_local_lex_max_oap(n, sorted(nxt), max_iters=15)
                    stats = analyze_oap_state(st, compute_exact_tau=False, verify_colorings=False)
                except Exception:
                    continue
                evals += 1
                u = stats["u"]
                exc = stats["W_partial_excess_above_4mu_4u"]
                exc_r5 = stats["W_partial_refined_excess_above_4mu_5u"]
                uB = stats["u_B"]
                ratio = (stats["W_partial_vuong_actual"] - 4 * stats["mu"]) / u if u > 0 else 0.0
                for tk in ("type1", "type2", "type3"):
                    type_totals[tk] += stats["uB_boundary_types"][tk]
                # Combined adversarial score pushing u_B, excess, and ratio
                score = 10.0 * exc + 5.0 * uB + 2.0 * ratio + 0.5 * u + 1.0 * stats["u_grp"] + 1.0 * stats["u_set"]
                if exc > best_vuong_excess:
                    best_vuong_excess = exc
                    best_witness_excess = {
                        "n": n, "edges": [list(x) for x in sorted(nxt)],
                        "exc": exc, "u": u, "u_A": stats["u_A"], "u_B": uB,
                        "u_grp": stats["u_grp"], "u_set": stats["u_set"], "mu": stats["mu"],
                        "W_partial_vuong_actual": stats["W_partial_vuong_actual"],
                        "W_partial_refined": stats["W_partial_refined"],
                        "ratio": ratio,
                        "types": stats["uB_boundary_types"],
                    }
                if exc_r5 > best_ref_5u:
                    best_ref_5u = exc_r5
                if uB > best_uB:
                    best_uB = uB
                    best_witness_uB = {
                        "n": n, "edges": [list(x) for x in sorted(nxt)],
                        "u": u, "u_B": uB, "u_grp": stats["u_grp"], "u_set": stats["u_set"],
                        "mu": stats["mu"], "ratio": ratio,
                        "W_partial_vuong_actual": stats["W_partial_vuong_actual"],
                        "W_partial_refined": stats["W_partial_refined"],
                        "types": stats["uB_boundary_types"],
                    }
                if ratio > best_ratio:
                    best_ratio = ratio
                    best_witness_ratio = {
                        "n": n, "edges": [list(x) for x in sorted(nxt)],
                        "u": u, "u_B": uB, "u_grp": stats["u_grp"], "u_set": stats["u_set"],
                        "mu": stats["mu"], "ratio": ratio,
                        "W_partial_vuong_actual": stats["W_partial_vuong_actual"],
                        "W_partial_refined": stats["W_partial_refined"],
                        "types": stats["uB_boundary_types"],
                    }
                if score > best_cand_score:
                    best_cand_score = score
                    best_cand = nxt
                    best_cand_edge = e
                    best_cand_stats = stats
            if best_cand is not None:
                cur = best_cand
                cur_score = best_cand_score
                tabu[best_cand_edge] = step + 5

    return {
        "elapsed_sec": round(time.time() - t0, 2),
        "evaluations": evals,
        "best_Wp_actual_minus_4mu_4u": best_vuong_excess,
        "best_Wp_refined_minus_4mu_5u": best_ref_5u,
        "best_u_B": best_uB,
        "best_ratio_Wp_actual_minus_4mu_over_u": best_ratio,
        "uB_boundary_type_totals": type_totals,
        "best_witness_excess": best_witness_excess,
        "best_witness_uB": best_witness_uB,
        "best_witness_ratio": best_witness_ratio,
    }


def main() -> None:
    print("=== SYNTHETIC u_B > 0 GADGETS (EXACT GLOBAL LEX-MAX WHERE <=300 PACKINGS) ===")
    synth_res = []
    for name, n, es in make_synthetic_uB_gadgets():
        st = find_global_lex_max_oap(n, es, max_packings_cap=300)
        is_glob = st is not None
        if st is None:
            st = compute_local_lex_max_oap(n, es, max_iters=30)
        stats = analyze_oap_state(st, compute_exact_tau=False, verify_colorings=False)
        ratio = (stats["W_partial_vuong_actual"] - 4 * stats["mu"]) / stats["u"] if stats["u"] > 0 else 0.0
        rec = {
            "name": name, "n": n, "is_global_lex_max": is_glob,
            "k": stats["k"], "a": stats["a"], "p": stats["p"], "m": stats["m"],
            "u": stats["u"], "u_A": stats["u_A"], "u_B": stats["u_B"],
            "u_grp": stats["u_grp"], "u_set": stats["u_set"], "mu": stats["mu"],
            "W_partial_vuong_actual": stats["W_partial_vuong_actual"],
            "W_partial_refined": stats["W_partial_refined"],
            "ratio_minus_4mu_over_u": ratio,
            "uB_boundary_types": stats["uB_boundary_types"],
        }
        synth_res.append(rec)
        print(f"  {name:22s} glob={str(is_glob):5s} k={stats['k']} a={stats['a']} p={stats['p']} u={stats['u']} uA={stats['u_A']} uB={stats['u_B']} ugrp={stats['u_grp']} uset={stats['u_set']} mu={stats['mu']} ratio={ratio:.2f} types={stats['uB_boundary_types']}")

    print("\n=== TIER 2 RANDOMIZED GLOBAL LEX-MAX W_partial ANATOMY ===")
    t2 = run_tier2_anatomy()
    print(json.dumps({k: v for k, v in t2.items() if k != "top_witnesses"}, indent=2))

    print("\n=== TIER 3 ADVERSARIAL TABU SEARCH (n in [8, 16], 75s) ===")
    t3 = run_tier3_tabu(budget_sec=75.0)
    print(json.dumps(t3, indent=2))

    out = {"synthetic_gadgets": synth_res, "tier2_anatomy": t2, "tier3_tabu": t3}
    out_path = WORKSPACE_ROOT / "experiments" / "exp_01_lemma35_u_coupling" / "w_partial_anatomy.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved W_partial anatomy to {out_path}")


if __name__ == "__main__":
    main()
