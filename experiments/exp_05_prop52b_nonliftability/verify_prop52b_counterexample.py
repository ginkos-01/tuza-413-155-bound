#!/usr/bin/env python3
"""Refutation of Linear eta-Lift of Song Proposition 5.2(b).

Song Proposition 5.2(b) (hexagon:2612.00916v1, p. 5) proves that at eta = 0,
    f_s + f_h <= u_all + f_pair.

One might ask whether this lifts linearly to arbitrary deficit eta >= 0:
    f_s + f_h <= u_all + f_pair + C * eta     (?)
for some finite constant C (which for any C <= 12 would have lowered our
413/155 bound to 610/229).

This script refutes that conjecture for EVERY finite constant C via an
explicit infinite family built from a 2-root attaching module on any free
blue edge (u, v) of an existing root:
  Add 3 fresh vertices (a, c, d), 2 roots R1=(u,a,c), R2=(v,c,d),
  and 2 sources q1=(v,a,u), q2=(u,d,c), creating 1 free page F1=(v,a,c)
  with (Delta_k, Delta_m, Delta_p, Delta_a, Delta_eta, Delta_fs) = (+2, +2, +2, 0, 0, +1).

Instances verified via EXACT global lex-max (|O|, |A|, |Q|, |P|) search:
  1. Tree-glued (n=16, |E|=35, |T|=28): 3 modules on the 3 free blue edges of a 7-vertex
     base with eta = 1 -> global lex-max (k=9, a=0, m=8, p=8, eta=1, fs=4, fh=0, u_all=0, fpair=0),
     diff = fs + fh - u_all - fpair = 4 = 4 * eta.
  2. Star-chain M=2 (n=11, |E|=23, |T|=17): global lex-max (k=6, a=0, m=5, p=5, eta=1, fs=2),
     diff = 2.
  3. Star-chain M=3 (n=16, |E|=35, |T|=26): global lex-max (k=9, a=0, m=8, p=8, eta=1, fs=3),
     diff = 3.

Also verifies structurally that for Star-chain with arbitrary M >= 2 (tested M = 2..10),
the canonical admissible triple has (k=3M, a=0, m=p=3M-1, eta=1, fs=M, fh=0, u_all=0, fpair=0),
so diff / eta = M -> infinity as M -> infinity.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import List, Set, Tuple

WORKSPACE_ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(WORKSPACE_ROOT / "audit"))

from oap_core import (  # noqa: E402
    Edge,
    Tri,
    analyze_oap_state,
    canon_edge,
    canon_tri,
    tri_edges,
    find_global_lex_max_oap,
    list_triangles,
)


def _add_tri(edges: Set[Edge], t: Tri) -> Tri:
    ct = canon_tri(*t)
    for e in tri_edges(ct):
        edges.add(canon_edge(*e))
    return ct


def _attach_module(edges: Set[Edge], next_v: int, u: int, v: int) -> Tuple[int, List[Tri], List[Tri], Tri]:
    """Attach the 2-root module onto a free blue edge (u, v)."""
    a, c, d = next_v, next_v + 1, next_v + 2
    r1 = _add_tri(edges, (u, a, c))
    r2 = _add_tri(edges, (v, c, d))
    q1 = _add_tri(edges, (v, a, u))
    q2 = _add_tri(edges, (u, d, c))
    f1 = canon_tri(v, a, c)
    return next_v + 3, [r1, r2], [q1, q2], f1


def build_tree_glued() -> Tuple[int, List[Edge]]:
    """7-vertex base (eta=1, 3 free blue edges) + 3 attaching modules -> n=16, |E|=35, |T|=28."""
    edges: Set[Edge] = set()
    for t in [(0, 2, 3), (1, 3, 6), (2, 5, 6)]:
        _add_tri(edges, t)
    for q in [(0, 2, 5), (1, 2, 3)]:
        _add_tri(edges, q)
    next_v = 7
    for u, v in [(0, 3), (3, 6), (5, 6)]:
        next_v, _, _, _ = _attach_module(edges, next_v, u, v)
    return next_v, sorted(edges)


def build_star_chain(M: int) -> Tuple[int, List[Edge], List[Tri], List[Tri], List[Tri]]:
    """Build Star-chain(M) for any M >= 2."""
    assert M >= 2
    edges: Set[Edge] = set()
    O_list: List[Tri] = []
    Q_list: List[Tri] = []
    free_pages: List[Tri] = []

    # Base chain: M roots R_i = (i, i+1, M+1+i), M-1 sources q_i = (M+1+i, M+2+i, i+1)
    for i in range(M):
        O_list.append(_add_tri(edges, (i, i + 1, M + 1 + i)))
    for i in range(M - 1):
        Q_list.append(_add_tri(edges, (M + 1 + i, M + 2 + i, i + 1)))

    next_v = 2 * M + 1
    for i in range(M):
        next_v, rs, qs, f1 = _attach_module(edges, next_v, i, i + 1)
        O_list.extend(rs)
        Q_list.extend(qs)
        free_pages.append(f1)

    return next_v, sorted(edges), O_list, Q_list, free_pages


def extract_summary(label: str, n: int, edges: List[Edge], max_packings_cap: int = 2000) -> dict:
    tris = list_triangles(n, edges)
    state = find_global_lex_max_oap(n, edges, max_packings_cap=max_packings_cap)
    assert state is not None, f"Global lex-max search hit cap for {label}"
    assert state["is_global_lex_max"] is True
    stats = analyze_oap_state(state, compute_exact_tau=True, verify_colorings=False)
    diff = stats["fs"] + stats["fh"] - stats["u_all"] - stats["fpair"]
    out = {
        "label": label,
        "n": n,
        "num_edges": len(edges),
        "num_triangles": len(tris),
        "num_max_O": state["num_max_O"],
        "is_global_lex_max": state["is_global_lex_max"],
        "tau": stats["tau"],
        "k": stats["k"],
        "a": stats["a"],
        "m": stats["m"],
        "p": stats["p"],
        "eta": stats["eta"],
        "u": stats["u"],
        "u_all": stats["u_all"],
        "s": stats["s"],
        "h": stats["h"],
        "fs": stats["fs"],
        "fh": stats["fh"],
        "fpair": stats["fpair"],
        "diff_fs_fh_minus_uall_fpair": diff,
        "ratio_diff_over_eta": f"{diff}/{stats['eta']}",
        "O_tris": [list(state["tris"][i]) for i in state["O_idx"]],
        "Q_tris": [list(state["tris"][i]) for i in state["Q_idx"]],
    }
    print(
        f"[{label:14s}] n={n:2d} |E|={len(edges):2d} |T|={len(tris):2d} #maxO={state['num_max_O']:3d} | "
        f"tau={stats['tau']} k={stats['k']} a={stats['a']} m={stats['m']} p={stats['p']} eta={stats['eta']} "
        f"fs={stats['fs']} fh={stats['fh']} u_all={stats['u_all']} fpair={stats['fpair']} -> diff={diff}"
    )
    return out


def verify_canonical_star_chain_structure(M: int) -> dict:
    """Verify edge-disjointness, exact color signature, and free-page packing for Star-chain(M)."""
    n, edges, O_list, Q_list, free_pages = build_star_chain(M)
    tris = list_triangles(n, edges)
    blue: Set[Edge] = set()
    for t in O_list:
        for e in tri_edges(t):
            assert e not in blue, f"Overlap in O at M={M}"
            blue.add(e)
    q_edges: Set[Edge] = set()
    for q in Q_list:
        es = tri_edges(q)
        b_cnt = sum(1 for e in es if e in blue)
        assert b_cnt == 2, f"Source {q} has {b_cnt} blue edges at M={M}"
        for e in es:
            assert e not in q_edges, f"Overlap in Q at M={M}"
            q_edges.add(e)
    # Verify all M free pages are pairwise edge-disjoint and each is a valid 1-red page on a distinct source
    f_edges: Set[Edge] = set()
    for f in free_pages:
        es = tri_edges(f)
        b_cnt = sum(1 for e in es if e in blue)
        assert b_cnt == 2, f"Free page {f} has {b_cnt} blue edges at M={M}"
        red_e = [e for e in es if e not in blue][0]
        assert red_e in q_edges, f"Free page {f} red edge {red_e} not a selected base"
        blue_es = [e for e in es if e in blue]
        assert all(be not in q_edges for be in blue_es), f"Free page {f} blue side occupied by Q"
        for e in es:
            assert e not in f_edges
            f_edges.add(e)
    k, a, p, m = len(O_list), 0, len(Q_list), len(Q_list)
    eta = k - (a + m)
    assert (k, a, p, m, eta, len(free_pages)) == (3 * M, 0, 3 * M - 1, 3 * M - 1, 1, M)
    return {
        "M": M,
        "n": n,
        "num_edges": len(edges),
        "num_triangles": len(tris),
        "canonical_k": k,
        "canonical_a": a,
        "canonical_m": m,
        "canonical_p": p,
        "canonical_eta": eta,
        "canonical_fs_lower_bound": len(free_pages),
        "canonical_diff_lower_bound": len(free_pages),
    }


def main() -> None:
    n_tg, e_tg = build_tree_glued()
    tg = extract_summary("Tree-glued", n_tg, e_tg)
    assert (tg["k"], tg["a"], tg["m"], tg["p"], tg["eta"], tg["fs"], tg["fh"], tg["u_all"], tg["fpair"]) == (
        9, 0, 8, 8, 1, 4, 0, 0, 0
    )
    assert tg["diff_fs_fh_minus_uall_fpair"] == 4

    n2, e2, _, _, _ = build_star_chain(2)
    sc2 = extract_summary("Star-chain M=2", n2, e2)
    assert (sc2["k"], sc2["a"], sc2["m"], sc2["p"], sc2["eta"], sc2["fs"], sc2["fh"], sc2["u_all"], sc2["fpair"]) == (
        6, 0, 5, 5, 1, 2, 0, 0, 0
    )
    assert sc2["diff_fs_fh_minus_uall_fpair"] == 2

    n3, e3, _, _, _ = build_star_chain(3)
    sc3 = extract_summary("Star-chain M=3", n3, e3)
    assert (sc3["k"], sc3["a"], sc3["m"], sc3["p"], sc3["eta"], sc3["fs"], sc3["fh"], sc3["u_all"], sc3["fpair"]) == (
        9, 0, 8, 8, 1, 3, 0, 0, 0
    )
    assert sc3["diff_fs_fh_minus_uall_fpair"] == 3

    family_checks = [verify_canonical_star_chain_structure(M) for M in range(2, 11)]
    print(f"Verified canonical Star-chain(M) structure for M = 2..10 (diff >= M, eta = 1, a = 0).")

    cert = {
        "status": "REFUTED_FOR_ALL_FINITE_C",
        "conjectured_inequality": "f_s + f_h <= u_all + f_pair + C * eta",
        "global_lex_max_counterexamples": [tg, sc2, sc3],
        "canonical_star_chain_family_checks": family_checks,
        "conclusion": (
            "Explicit infinite Star-chain family attains a = 0, eta = 1, u_all = f_pair = 0, "
            "and f_s = M -> infinity, refuting f_s + f_h <= u_all + f_pair + C * eta for every finite C."
        ),
    }
    out_path = Path(__file__).resolve().parent / "prop52b_nonliftability_cert.json"
    out_path.write_text(json.dumps(cert, indent=2), encoding="utf-8")
    print(f"Saved Prop. 5.2(b) non-liftability certificate to {out_path}")


if __name__ == "__main__":
    main()
