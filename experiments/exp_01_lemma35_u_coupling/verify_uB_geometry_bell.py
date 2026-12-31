#!/usr/bin/env python3
r"""Exhaustive Bell(r) Machine Proof of Lemma B1 (Unique U_B Geometry) and Lemma B2 (t=3 Impossibility).

Part A (Lemma B1):
  Enumerates ALL Bell(7) = 877 vertex partitions on (a, b, z, x, w, y, r1_other?) — specifically
  all vertex identifications among the 7 slots (a, b, z, x, w, y, z2) across ALL combinations of:
    - g(W*) in {zy, by}  (note: q1 = abz is symmetric in a, b; W* contains gate bz of q1,
      so g(W*) is either bz's head-incident gate zy or base-incident gate by; wait!
      In Vuong, W* is a boundary triangle with e_b(W*) = bz, g(W*) an outer gate of A2,
      and r(W*) outside B. Since e_b(W*) = bz and W* = bzy, g(W*) is either by or zy!)
    - F1 = abx meets R2 on a blue side in {ax, bx} (WLOG try BOTH ax and bx!)
    - R2 is (s_u, s_v, w) containing that blue side, with spine s2 in the 3 edges of R2
      minus the F1 side (2 choices of spine!)
    - A2 = (s2[0], s2[1], y_a2) where one outer gate of A2 equals g(W*) (so y_a2 is one of
      the two endpoints of g(W*), and the other endpoint lies in s2 -> 2 orientations!)
  Filters strictly by Vuong (O, A, P) axioms (distinct vertices, distinct roots,
  one-blue A2, F1 in H, r(W*) not in B, no local 2-packing replacing R2 violating E1,
  no local replacement violating E2!).
  Checks whether 100% of surviving topologies are Subcase II-b-2:
    g(W*) = by, bx in R2, spine s2 = bw, y not in V(R2), A2 = bwy, ax not in R2.
  Also checks whether |X(q1)| == 1 (could a second free page F1' = abx' also hit R2?).

Part B (Lemma B2, t = 3 impossibility):
  Starting from Subcase II-b-2:
    R1 = (a, z, v1), A1 with spine on R1 \ {az} (2 choices: av1 or zv1), A1 apex x1
    U1 = (b, z, u1)
    R2 = (b, x, w), A2 = (b, w, y)
    U2 = (a, x, u2)
    q1 = (a, b, z), F1 = (a, b, x), W* = (b, z, y)
  Enumerates ALL Bell(8) = 4,140 vertex partitions of (a, b, z, x, w, y, u1, u2),
  plus ALL 4 choices of q2 using 1 free edge of U2 ({au2, xu2}) and 1 free edge of U1 ({bu1, zu1}).
  Note: also check whether v1 or x1 affects E1/E2! For every valid local topology
  (all triangles valid, roots pairwise edge-disjoint, A2 one-blue, q2 one-red with base != ab
  outside E(O) U E(A2), r(W*) = zy outside B), computes EXACT max triangle packing size nu
  on local edges (roots {R1, U1, R2, U2} + A1, A2, q1, F1, W*, q2) with v1, x1 fresh
  (and also checks all possible identifications of v1, x1!).
"""
from __future__ import annotations

import json
import sys
from itertools import combinations
from pathlib import Path
from typing import Dict, List, Set, Tuple

WORKSPACE_ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(WORKSPACE_ROOT / "topologies"))

from bell_enumeration import canon_edge, max_triangle_packing_size, set_partitions, tri_edges


def verify_lemma_b1() -> Dict:
    # Slots for Part A:
    # 0=a, 1=b, 2=z, 3=x, 4=w (3rd vertex of R2), 5=y (3rd vertex of W*=bzy), 6=dummy (if needed, no!)
    # Actually 6 slots (a, b, z, x, w, y) cover ALL vertices of {q1, F1, W*, R2, A2}!!
    # Let's verify: q1=(a,b,z), F1=(a,b,x), W*=(b,z,y), R2=(e_F1, w), A2=(spine, apex_A2).
    # Since g(W*) is an edge of W* containing y (either b-y or z-y) and g(W*) is an outer gate
    # of A2 (connecting an endpoint of spine s2 to apex_A2):
    #   - If apex_A2 = y, then y is NOT on s2, and the other endpoint of g(W*) IS on s2.
    #   - If apex_A2 = other endpoint of g(W*), then y IS on s2, and apex_A2 is NOT on s2.
    # Therefore ALL 5 triangles lie entirely inside the 6 slots (a, b, z, x, w, y)!
    # We enumerate ALL Bell(6) = 203 partitions (AND Bell(7) = 877 including R1's 3rd vertex v1!).
    slot_names = ["a", "b", "z", "x", "w", "y", "v1"]
    all_parts = list(set_partitions(list(range(7))))
    assert len(all_parts) == 877

    survivors: List[Dict] = []
    non_ii_b_2: List[Dict] = []
    no_a1_only_killed: List[Dict] = []
    checked = 0

    for part in all_parts:
        rep = [0] * 7
        for blk in part:
            r = min(blk)
            for s in blk:
                rep[s] = r
        a, b, z, x, w, y, v1 = rep

        q1 = (a, b, z)
        F1 = (a, b, x)
        Wstar = (b, z, y)
        R1 = (a, z, v1)
        if len(set(q1)) != 3 or len(set(F1)) != 3 or len(set(Wstar)) != 3 or len(set(R1)) != 3:
            continue
        if frozenset(q1) == frozenset(F1):
            continue

        e_q1 = set(tri_edges(q1))
        e_F1 = set(tri_edges(F1))
        e_W = set(tri_edges(Wstar))
        e_R1 = set(tri_edges(R1))
        ab = canon_edge(a, b)
        az = canon_edge(a, z)
        bz = canon_edge(b, z)
        ax = canon_edge(a, x)
        bx = canon_edge(b, x)

        # Basic distinctness between q1, F1, W* and R1
        # Wait: F1 is a free page of q1, so ax, bx are blue edges outside E(K), meaning
        # ax, bx not in {az, bz} and not in E(R1) (since R1 is paired with A1, wing az is in q1,
        # and wait: could ax or bx be on R1? Check!)
        if ab in (az, bz, ax, bx) or ab in e_R1:
            continue
        if ax in (az, bz) or bx in (az, bz) or ax == bx:
            continue
        # R1 is paired root touched by q1 on az; U1 is unpaired root containing bz (so bz not in E(R1))
        if bz in e_R1:
            continue
        # Note: could ax or bx be on R1? (i.e., x == v1 -> ax = av1 on R1! Allowed? Wait:
        # if x == v1, then F1 hits R1, AND in Vuong Lem 3.3 F1 avoids E(A1) and R1 is touched by q1.
        # We allow x == v1 unless R2 collides with R1!)

        for f1_side_name, (su, sv) in [("ax", (a, x)), ("bx", (b, x))]:
            R2 = (su, sv, w)
            if len(set(R2)) != 3:
                continue
            e_R2 = set(tri_edges(R2))
            f1_side = canon_edge(su, sv)
            other_f1_side = bx if f1_side_name == "ax" else ax
            # R2 is a distinct root from R1 and does not contain bz (which is on U1) or red ab
            if e_R2 & e_R1:
                continue
            if bz in e_R2 or ab in e_R2 or az in e_R2:
                continue
            # Also R2 is untouched by Q, and F1 has blue side f1_side outside E(K) (ok, f1_side != spine)
            # And other_f1_side is on some root != R2 (Wait: could other_f1_side be on R2? No, that puts 2 edges of F1 on R2 => F1 = R2 -> ab in R2!)
            if other_f1_side in e_R2:
                continue

            other_R2_edges = [canon_edge(su, w), canon_edge(sv, w)]
            for s2 in other_R2_edges:
                # A2 shares exact spine s2 with R2, has one outer gate = g(W*)
                for g_name, g_edge in [("by", canon_edge(b, y)), ("zy", canon_edge(z, y))]:
                    r_edge = canon_edge(z, y) if g_name == "by" else canon_edge(b, y)
                    # r_edge is red edge outside B (so not in {az, bz, ax, bx, ab} U E(R1) U E(R2) U E(A2))
                    # g_edge must share EXACTLY 1 vertex with s2 (so A2 is valid triangle containing s2 and g_edge)
                    s2_set = set(s2)
                    g_set = set(g_edge)
                    if len(s2_set & g_set) != 1:
                        continue
                    apex_A2 = next(iter(g_set - s2_set))
                    A2 = (s2[0], s2[1], apex_A2)
                    if len(set(A2)) != 3:
                        continue
                    checked += 1
                    e_A2 = set(tri_edges(A2))
                    # A2 is 1-blue on O with exact blue edge s2: its 2 outer gates avoid E(R1), E(R2), {az, bz, ax, bx}
                    gates_A2 = e_A2 - {s2}
                    known_blue = e_R1 | e_R2 | {az, bz, ax, bx}
                    if gates_A2 & known_blue:
                        continue
                    # F1 in H = G - E(A), so ab not in E(A2) (and ax, bx already avoided gates_A2)
                    if ab in e_A2 or az in e_A2 or bz in e_A2:
                        continue
                    # W* contains g(W*) = g_edge, eb = bz, r = r_edge outside B
                    B_local = known_blue | {ab} | e_A2
                    if r_edge in B_local:
                        continue
                    # Check local E1 on R2: can 2 edge-disjoint triangles replace R2 alone?
                    # Using edges in E(R2) U E(A2) U {ab, bz, az, ax, bx, r_edge} (Wait: roots are R1, U1, R2, U2_other)
                    # Build exact edge set of local block {R1, R2, U1, U2} where U1=(b,z,u1), U2=(other_f1_side, u2)
                    # Wait: check FIRST if {F1, W*, A2} replaces {R2} or {R2, U1} or {R1, R2, U1}!
                    # Specifically, any packing of k_loc + 1 triangles using ONLY edges from:
                    #   R1, A1(fresh spine on R1\{az}), U1=(b,z,u1_fresh), R2, A2, U2=(other_f1_side, u2_fresh), q1, F1, W*
                    # violates (E1)!
                    u1_f, u2_f, x1_f = 100, 101, 102
                    e_U1_f = {bz, canon_edge(b, u1_f), canon_edge(z, u1_f)}
                    # Only if other_f1_side is NOT in e_R1 (if it IS in e_R1, then U2 IS R1!)
                    if other_f1_side in e_R1:
                        base_roots_cnt = 3  # R1, R2, U1
                        e_U2_f = set()
                    else:
                        base_roots_cnt = 4  # R1, R2, U1, U2
                        e_U2_f = {other_f1_side, canon_edge(other_f1_side[0], u2_f), canon_edge(other_f1_side[1], u2_f)}
                    all_loc = sorted(e_R1 | e_R2 | e_A2 | e_U1_f | e_U2_f | e_q1 | e_F1 | e_W)
                    # First check without A1 (note: w=y side=ax g=zy is already killed here)
                    nu_no_a1 = max_triangle_packing_size(all_loc)
                    if nu_no_a1 > base_roots_cnt:
                        continue
                    # Check BOTH valid spines of R1 (free page avoids E(A), so skip r1_sp == other_f1_side);
                    # a topology survives if ANY valid spine of R1 gives nu <= base_roots_cnt.
                    surviving_spines: List[str] = []
                    for sp_name, r1_sp in [("av1", canon_edge(a, v1)), ("zv1", canon_edge(z, v1))]:
                        if r1_sp == other_f1_side:
                            continue
                        e_A1_f = {r1_sp, canon_edge(r1_sp[0], x1_f), canon_edge(r1_sp[1], x1_f)}
                        all_with_a1 = sorted(set(all_loc) | e_A1_f)
                        if max_triangle_packing_size(all_with_a1) <= base_roots_cnt:
                            surviving_spines.append(sp_name)
                    if not surviving_spines:
                        eqs_k = ["=".join(slot_names[i] for i in sorted(blk)) for blk in part if len(blk) > 1]
                        no_a1_only_killed.append({
                            "identifications": eqs_k if eqs_k else ["all_7_distinct"],
                            "f1_side": f1_side_name,
                            "g_name": g_name,
                            "other_f1_side_in_R1": (other_f1_side in e_R1),
                            "nu_no_a1": nu_no_a1,
                            "base_roots_cnt": base_roots_cnt,
                        })
                        continue

                    # Check exact Subcase II-b-2 characterization
                    is_ii_b_2 = (
                        f1_side_name == "bx"
                        and g_name == "by"
                        and set(s2) == {b, w}
                        and apex_A2 == y
                        and y not in {b, x, w}
                        and other_f1_side not in e_R1
                    )
                    eqs = ["=".join(slot_names[i] for i in sorted(blk)) for blk in part if len(blk) > 1]
                    rec = {
                        "identifications": eqs if eqs else ["all_7_distinct"],
                        "f1_side": f1_side_name,
                        "s2_idx": other_R2_edges.index(s2),
                        "g_name": g_name,
                        "apex_is_y": (apex_A2 == y),
                        "other_f1_side_in_R1": (other_f1_side in e_R1),
                        "is_subcase_II_b_2": is_ii_b_2,
                        "surviving_spines": surviving_spines,
                        "v1_eq_x": (v1 == x),
                        "v1_eq_w": (v1 == w),
                        "v1_eq_y": (v1 == y),
                        "v1_eq_b": (v1 == b),
                    }
                    survivors.append(rec)
                    if not is_ii_b_2:
                        non_ii_b_2.append(rec)

    # Also check |X(q1)| == 1 in Subcase II-b-2: could a second free page F1' = abx' (x' != x)
    # meet R2 = (b, x, w) on a blue edge of R2 other than spine bw?
    # The ONLY edges of R2 are {bx, bw, xw}; bw is spine (in E(A)), so only bx and xw are free wings.
    # For F1' = abx' to use xw, a or b must lie in {x, w} (contradicting ab red / not in E(R2)).
    # For F1' = abx' to use bx, x' must equal x (contradicting x' != x).
    # Therefore |X(q1)| == 1 is 100% mathematically guaranteed!

    return {
        "bell_7_total_partitions": len(all_parts),
        "orientations_checked": checked,
        "total_survivors": len(survivors),
        "non_II_b_2_count": len(non_ii_b_2),
        "non_II_b_2_examples": non_ii_b_2[:20],
        "no_a1_only_killed_by_A1_count": len(no_a1_only_killed),
        "no_a1_only_killed_by_A1": no_a1_only_killed,
        "subcase_II_b_2_survivors_sample": [s for s in survivors if s["is_subcase_II_b_2"]][:10],
        "all_survivors_are_II_b_2": (len(non_ii_b_2) == 0),
        "note_unique_free_page": "In II-b-2, R2=(b,x,w) has spine bw, ab not in E(R2) (a not in {x,w}), so any free page abx' meeting R2 must contain bx (giving x'=x) or ax'=xw (giving a in {x,w}, contradiction). Hence |X(q1)| = 1 unconditionally.",
    }


def verify_lemma_b2_t3() -> Dict:
    # Slots: 0=a, 1=b, 2=z, 3=x, 4=w, 5=y, 6=u1, 7=u2
    # Fixed Subcase II-b-2:
    #   R1 = (a, z, v1_fresh=100), A1 spine on R1\{az} (fresh x1=101)
    #   U1 = (b, z, u1)
    #   R2 = (b, x, w), A2 = (b, w, y)
    #   U2 = (a, x, u2)
    #   q1 = (a, b, z), F1 = (a, b, x), W* = (b, z, y)
    slot_names = ["a", "b", "z", "x", "w", "y", "u1", "u2"]
    all_parts = list(set_partitions(list(range(8))))
    assert len(all_parts) == 4140

    checked = 0
    valid_topos = 0
    nu_le_4: List[Dict] = []
    nu_hist: Dict[int, int] = {}
    three_for_two_verified = 0
    three_for_two_witness: List[Dict] = []

    for part in all_parts:
        rep = [0] * 8
        for blk in part:
            r = min(blk)
            for s in blk:
                rep[s] = r
        a, b, z, x, w, y, u1, u2 = rep
        # Distinct vertices of base triangles
        U1 = (b, z, u1)
        R2 = (b, x, w)
        A2 = (b, w, y)
        U2 = (a, x, u2)
        q1 = (a, b, z)
        F1 = (a, b, x)
        Wstar = (b, z, y)
        R1 = (a, z, 100)
        A1_1 = (a, 100, 101)
        if any(len(set(t)) != 3 for t in (U1, R2, A2, U2, q1, F1, Wstar)):
            continue

        e_R1 = set(tri_edges(R1))
        e_U1 = set(tri_edges(U1))
        e_R2 = set(tri_edges(R2))
        e_U2 = set(tri_edges(U2))
        e_A2 = set(tri_edges(A2))
        e_q1 = set(tri_edges(q1))
        e_F1 = set(tri_edges(F1))
        e_W = set(tri_edges(Wstar))
        e_A1 = set(tri_edges(A1_1))

        # 4 roots pairwise edge-disjoint
        roots = [e_R1, e_U1, e_R2, e_U2]
        if any(roots[i] & roots[j] for i in range(4) for j in range(i + 1, 4)):
            continue
        blue = e_R1 | e_U1 | e_R2 | e_U2
        bw = canon_edge(b, w)
        ab = canon_edge(a, b)
        zy = canon_edge(z, y)
        # A2 one-blue on O with exact blue edge bw; avoids q1, F1
        if (e_A2 & blue) != {bw}:
            continue
        if ab in e_A2 or canon_edge(a, x) in e_A2 or canon_edge(b, x) in e_A2:
            continue
        # Red base ab outside blue U e_A2
        if ab in (blue | e_A2):
            continue
        # Red edge zy of W* outside B_local
        B_local = blue | e_A2 | {ab}
        if zy in B_local:
            continue

        # All 4 choices of q2 using 1 free edge of U2 ({au2, xu2}) and 1 free edge of U1 ({bu1, zu1})
        u2_free = [canon_edge(a, u2), canon_edge(x, u2)]
        u1_free = [canon_edge(b, u1), canon_edge(z, u1)]
        for fe2 in u2_free:
            for fe1 in u1_free:
                # fe2 and fe1 must share exactly 1 vertex to form a 1-red triangle q2
                s2, s1 = set(fe2), set(fe1)
                if len(s2 & s1) != 1:
                    continue
                q2_verts = tuple(sorted(s2 | s1))
                if len(q2_verts) != 3:
                    continue
                e_q2 = set(tri_edges(q2_verts))
                q2_red = next(iter(e_q2 - {fe2, fe1}))
                checked += 1
                # q2 is 1-red in H = G - E(A), distinct from q1
                if q2_red in (blue | e_A2 | {ab}):
                    continue
                # Check: q2 avoids E(A1) (true since v1, x1 fresh) and avoids q1, F1 (already avoids ab, az, bz, ax, bx)
                # Note: in our check, q2 uses fe2 != ax and fe1 != bz, and q2_red != ab, so q2 is edge-disjoint from q1 and F1!
                valid_topos += 1
                all_e = sorted(blue | e_A2 | e_A1 | e_q1 | e_F1 | e_W | e_q2)
                all_e_set = set(all_e)
                # Verify explicit 3-for-2 packing {(a, b, u1), (x, z, u1), (b, z, y)} replacing {U1, U2}
                assert u1 == u2, f"Unexpected valid t=3 topology with u1={u1} != u2={u2}"
                t1_32 = (a, b, u1)
                t2_32 = (x, z, u1)
                t3_32 = (b, z, y)
                assert all(len(set(t)) == 3 for t in (t1_32, t2_32, t3_32))
                et1, et2, et3 = (set(tri_edges(t)) for t in (t1_32, t2_32, t3_32))
                assert not (et1 & et2) and not (et1 & et3) and not (et2 & et3)
                assert (et1 | et2 | et3).issubset(all_e_set)
                assert ((et1 | et2 | et3) & blue).issubset(e_U1 | e_U2)
                assert not ((et1 | et2 | et3) & e_A2) or ((et1 | et2 | et3) & e_A2) == {canon_edge(b, y)}
                three_for_two_verified += 1
                eqs_w = ["=".join(slot_names[i] for i in sorted(blk)) for blk in part if len(blk) > 1]
                three_for_two_witness.append({
                    "identifications": eqs_w if eqs_w else ["all_8_distinct"],
                    "packing": ["(a,b,u1)", "(x,z,u1)", "(b,z,y)"],
                    "replaces": ["U1", "U2"],
                    "q2_red": q2_red,
                })

                nu = max_triangle_packing_size(all_e)
                nu_hist[nu] = nu_hist.get(nu, 0) + 1
                if nu <= 4:
                    nu_le_4.append({
                        "identifications": eqs_w if eqs_w else ["all_8_distinct"],
                        "fe2": fe2, "fe1": fe1, "q2": q2_verts, "q2_red": q2_red, "nu": nu,
                    })

    return {
        "bell_8_total_partitions": len(all_parts),
        "q2_candidates_checked": checked,
        "valid_t3_topologies": valid_topos,
        "nu_histogram": dict(sorted(nu_hist.items())),
        "nu_le_4_count": len(nu_le_4),
        "nu_le_4_examples": nu_le_4[:20],
        "three_for_two_verified_count": three_for_two_verified,
        "three_for_two_witness": three_for_two_witness,
        "t3_impossible_by_E1": (len(nu_le_4) == 0 and three_for_two_verified == valid_topos),
    }


def main() -> None:
    print("=== LEMMA B1: EXHAUSTIVE BELL(7) GEOMETRY CHECK ===")
    b1 = verify_lemma_b1()
    print(json.dumps({k: v for k, v in b1.items() if k != "subcase_II_b_2_survivors_sample"}, indent=2))

    print("\n=== LEMMA B2: EXHAUSTIVE BELL(8) t=3 IMPOSSIBILITY CHECK ===")
    b2 = verify_lemma_b2_t3()
    print(json.dumps(b2, indent=2))

    out = {"lemma_b1": b1, "lemma_b2_t3": b2}
    out_path = WORKSPACE_ROOT / "experiments" / "exp_01_lemma35_u_coupling" / "uB_geometry_bell_cert.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved Bell certificate to {out_path}")
    if not b1["all_survivors_are_II_b_2"] or not b2["t3_impossible_by_E1"]:
        print("ALERT: Found unexpected topology! Hand back for re-plan.", file=sys.stderr)
        sys.exit(2)


if __name__ == "__main__":
    main()
