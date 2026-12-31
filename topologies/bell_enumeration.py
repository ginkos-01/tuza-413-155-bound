#!/usr/bin/env python3
"""Exact Bell(r) set-partition enumerator and Song six-face P2 topology reproducer.

Reproduces Song (hexagon:2612.00916v1, Theorem 5.1):
  Bell(8) = 4,140 vertex partitions across 3 spine classes
  -> exactly 3 + 5 + 4 = 12 valid six-face topologies,
  each with worst-case local blue-edge cover <= 6 locking {b1, b2, yz}
  across all admissible extra single red edges.
"""
from __future__ import annotations

import json
from itertools import combinations
from pathlib import Path
from typing import Dict, Iterator, List, Sequence, Tuple

WORKSPACE_ROOT = Path(__file__).resolve().parent.parent


def set_partitions(items: Sequence[int]) -> Iterator[List[List[int]]]:
    """Generate all set partitions of items (exact count = Bell(len(items)))."""
    if not items:
        yield []
        return
    first = items[0]
    for part in set_partitions(items[1:]):
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]
        yield [[first]] + part


def canon_edge(u: int, v: int) -> Tuple[int, int]:
    return (u, v) if u < v else (v, u)


def tri_edges(t: Tuple[int, int, int]) -> Tuple[Tuple[int, int], ...]:
    a, b, c = t
    return (canon_edge(a, b), canon_edge(b, c), canon_edge(a, c))


def max_triangle_packing_size(edges: List[Tuple[int, int]]) -> int:
    eset = set(edges)
    verts = sorted({u for e in edges for u in e})
    tris = []
    for a, b, c in combinations(verts, 3):
        if (a, b) in eset and (a, c) in eset and (b, c) in eset:
            tris.append((canon_edge(a, b), canon_edge(a, c), canon_edge(b, c)))
    eidx = {e: i for i, e in enumerate(edges)}
    tmasks = [(1 << eidx[e0]) | (1 << eidx[e1]) | (1 << eidx[e2]) for e0, e1, e2 in tris]
    best = 0
    m = len(tmasks)

    def dfs(start: int, used: int, cnt: int) -> None:
        nonlocal best
        if cnt > best:
            best = cnt
        if cnt + (m - start) <= best:
            return
        for i in range(start, m):
            tm = tmasks[i]
            if not (used & tm):
                dfs(i + 1, used | tm, cnt + 1)

    dfs(0, 0, 0)
    return best


def min_edge_cover(tris: List[Tuple[Tuple[int, int], ...]], allowed_edges: List[Tuple[int, int]], forced: List[Tuple[int, int]]) -> int:
    """Minimum number of edges from allowed_edges (containing forced) hitting every triangle in tris."""
    forced_set = set(forced)
    rem_tris = [t for t in tris if not any(e in forced_set for e in t)]
    if not rem_tris:
        return len(forced_set)
    cand = [e for e in allowed_edges if e not in forced_set]
    eidx = {e: i for i, e in enumerate(cand)}
    t_sets = [frozenset(eidx[e] for e in t if e in eidx) for t in rem_tris]
    if any(len(s) == 0 for s in t_sets):
        return 999
    # Branch and bound exact minimum hitting set
    best = len(cand) + 1

    def dfs(uncovered: List[frozenset], picked: int) -> None:
        nonlocal best
        if picked >= best:
            return
        if not uncovered:
            best = picked
            return
        # Pick smallest uncovered triangle
        first = min(uncovered, key=len)
        for e in first:
            nxt = [s for s in uncovered if e not in s]
            dfs(nxt, picked + 1)

    # Deduplicate and sort
    uniq = sorted(set(t_sets), key=len)
    dfs(uniq, 0)
    return len(forced_set) + best


def reproduce_song_p2_bell8() -> Dict:
    # Slots: 0=x, 1=y, 2=z, 3=z1, 4=w1, 5=z2, 6=w2, 7=z3
    # T = (x,y,z), o1 = (x,y,z1), o2 = (x,z,z2), o3 = (y,z,z3)
    # t1 = (u1,z1,w1), t2 = (u2,z2,w2)
    slot_names = ["x", "y", "z", "z1", "w1", "z2", "w2", "z3"]
    cases = [
        ("Case I (xz1, xz2)", (0, 3), (0, 5)),
        ("Case II (xz1, zz2)", (0, 3), (2, 5)),
        ("Case III (yz1, zz2)", (1, 3), (2, 5)),
    ]

    all_parts = list(set_partitions(list(range(8))))
    assert len(all_parts) == 4140, f"Expected Bell(8)=4140, got {len(all_parts)}"

    results = []
    case_counts: Dict[str, int] = {}

    for cname, (u1, z1_s), (u2, z2_s) in cases:
        valid_in_case = []
        for part in all_parts:
            rep = [0] * 8
            for block in part:
                r = min(block)
                for s in block:
                    rep[s] = r
            # Map slots
            x, y, z, z1, w1, z2, w2, z3 = [rep[i] for i in range(8)]
            T = (x, y, z)
            o1 = (x, y, z1)
            o2 = (x, z, z2)
            o3 = (y, z, z3)
            t1 = (rep[u1], z1, w1)
            t2 = (rep[u2], z2, w2)
            faces = [T, o1, o2, o3, t1, t2]
            # (a) 6 triangles each have 3 distinct vertices
            if any(len(set(f)) != 3 for f in faces):
                continue
            # (b) o1, o2, o3 pairwise edge-disjoint
            e_o1, e_o2, e_o3 = set(tri_edges(o1)), set(tri_edges(o2)), set(tri_edges(o3))
            if (e_o1 & e_o2) or (e_o1 & e_o3) or (e_o2 & e_o3):
                continue
            blue = e_o1 | e_o2 | e_o3
            # (c) t1, t2 edge-disjoint
            e_t1, e_t2 = set(tri_edges(t1)), set(tri_edges(t2))
            if e_t1 & e_t2:
                continue
            b1 = canon_edge(rep[u1], z1)
            b2 = canon_edge(rep[u2], z2)
            # (d) red edges of t1, t2 disjoint from blue (9 edges)
            red_t = (e_t1 - {b1}) | (e_t2 - {b2})
            if len(e_t1 & blue) != 1 or len(e_t2 & blue) != 1 or (red_t & blue):
                continue
            # Check internal nu == 3 (no 4-packing inside D_R)
            base_edges = sorted(blue | red_t)
            if max_triangle_packing_size(base_edges) != 3:
                continue

            # Admissible single extra red edges preserving local nu == 3 and |A|-maximality
            # (no new 1-blue outer page disjoint from t1, t2; i.e. no 1-blue tri avoiding {b1, b2, yz} and t1, t2!)
            verts = sorted({v for e in base_edges for v in e})
            base_eset = set(base_edges)
            blue_list = sorted(blue)
            yz_edge = canon_edge(y, z)
            extra_reds = []
            for a, b_v in combinations(verts, 2):
                e = canon_edge(a, b_v)
                if e in base_eset:
                    continue
                if max_triangle_packing_size(base_edges + [e]) > 3:
                    continue
                # Check if adding e creates a 1-blue triangle disjoint from {t1, t2}
                all_e_with = base_eset | {e}
                bad = False
                for v3 in verts:
                    if v3 == a or v3 == b_v:
                        continue
                    t_edges = {e, canon_edge(a, v3), canon_edge(b_v, v3)}
                    if not t_edges.issubset(all_e_with):
                        continue
                    nb = len(t_edges & blue)
                    if nb == 0:
                        bad = True
                        break
                    if nb == 1 and not (t_edges & (e_t1 | e_t2)):
                        # A new 1-blue page disjoint from t1, t2 violates local |A|-maximality (or creates external page)
                        # Note: if its blue edge is yz, it's allowed in report check if nu <= 3; check same rule as report!
                        be = next(iter(t_edges & blue))
                        if be not in (b1, b2, yz_edge):
                            bad = True
                            break
                if bad:
                    continue
                extra_reds.append(e)

            # Exact Song Theorem 5.1 5-option anchoring condition:
            # (I_R1 & I_A1) | (I_R2 & I_A2) | (I_U & I_T0) | (I_U & I_A1) | (I_U & I_A2)
            def is_anchored(te_set: set) -> bool:
                i_r1 = bool(te_set & e_o1)
                i_r2 = bool(te_set & e_o2)
                i_u = bool(te_set & e_o3)
                i_t0 = bool(te_set & set(tri_edges(T)))
                i_a1 = bool(te_set & e_t1)
                i_a2 = bool(te_set & e_t2)
                return (
                    (i_r1 and i_a1)
                    or (i_r2 and i_a2)
                    or (i_u and i_t0)
                    or (i_u and i_a1)
                    or (i_u and i_a2)
                )

            # Worst-case anchored triangles (base induced + single admissible extra red edge)
            all_tris = []
            for a, b_v, c_v in combinations(verts, 3):
                te = tuple(sorted((canon_edge(a, b_v), canon_edge(b_v, c_v), canon_edge(a, c_v))))
                if set(te).issubset(base_eset):
                    all_tris.append(te)
            base_tris = sorted(set(all_tris))
            anchored_base = [t for t in base_tris if is_anchored(set(t))]

            # Report check: 6 base faces + single admissible extra red edge 1-red triangles (all blue cover)
            report_tris = list(set(tri_edges(f) for f in faces))
            anchored_with_ext = list(anchored_base)
            all_with_ext = base_eset | set(extra_reds)
            for e in extra_reds:
                a, b_v = e
                for v3 in verts:
                    if v3 in (a, b_v):
                        continue
                    te = tuple(sorted((e, canon_edge(a, v3), canon_edge(b_v, v3))))
                    te_set = set(te)
                    if te_set.issubset(all_with_ext) and len(te_set & set(extra_reds)) == 1:
                        if len(te_set & blue) == 2:
                            report_tris.append(te)
                        if is_anchored(te_set):
                            anchored_with_ext.append(te)
            report_tris = sorted(set(report_tris))
            anchored_with_ext = sorted(set(anchored_with_ext))

            cov_2 = min_edge_cover(report_tris, blue_list, [b1, b2])
            cov_3 = min_edge_cover(report_tris, blue_list, [b1, b2, yz_edge])
            cov_anc_blue = min_edge_cover(anchored_with_ext, blue_list, [b1, b2, yz_edge])
            cov_anc_DR = min_edge_cover(anchored_with_ext, base_edges, [b1, b2, yz_edge])
            base_tau = min_edge_cover(base_tris, base_edges, [])
            # Equivalence description
            eqs = []
            for block in part:
                if len(block) > 1:
                    eqs.append("=".join(slot_names[i] for i in sorted(block)))

            rec = {
                "case": cname,
                "identifications": eqs if eqs else ["all_8_distinct"],
                "n_verts": len(verts),
                "n_edges_DR": len(base_edges),
                "base_nu": 3,
                "base_tau": base_tau,
                "n_admissible_ext_red": len(extra_reds),
                "min_blue_cover_lock_b1_b2": cov_2,
                "min_blue_cover_lock_b1_b2_yz": cov_3,
                "min_anchored_blue_cover_lock_3": cov_anc_blue,
                "min_anchored_DR_cover_lock_3": cov_anc_DR,
                "savings_vs_9_blue": 9 - cov_3,
            }
            valid_in_case.append(rec)
        case_counts[cname] = len(valid_in_case)
        results.extend(valid_in_case)

    return {
        "bell_8_total_partitions": len(all_parts),
        "case_counts": case_counts,
        "total_valid_topologies": len(results),
        "all_le_6_locked_b1_b2_yz": all(r["min_blue_cover_lock_b1_b2_yz"] <= 6 for r in results),
        "topologies": results,
    }


def main() -> None:
    rep = reproduce_song_p2_bell8()
    out_path = WORKSPACE_ROOT / "topologies" / "bell8_p2_reproduction.json"
    out_path.write_text(json.dumps(rep, indent=2), encoding="utf-8")
    print(f"Bell(8) total partitions: {rep['bell_8_total_partitions']}")
    print(f"Case counts: {rep['case_counts']}  (total={rep['total_valid_topologies']})")
    print(f"All <= 6 locking {{b1, b2, yz}}: {rep['all_le_6_locked_b1_b2_yz']}")
    for i, t in enumerate(rep["topologies"], 1):
        print(f"  {i:2d}. {t['case']:20s} |V|={t['n_verts']} |DR|={t['n_edges_DR']:2d} tau={t['base_tau']} extR={t['n_admissible_ext_red']:2d} cov2={t['min_blue_cover_lock_b1_b2']} cov3={t['min_blue_cover_lock_b1_b2_yz']} (save {t['savings_vs_9_blue']})")


if __name__ == "__main__":
    main()
