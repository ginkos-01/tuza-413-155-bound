#!/usr/bin/env python3
"""Exact Global Lex-Max (O, A, P) Engine & Complete Verbatim Vuong-Song Auditor.

Computes:
  - All triangles and exact tau(G), nu(G), c_Delta(G)
  - TRUE global lex-max (|O|, |A|, |Q|, |P|) via exact bitmask enumeration
  - All baseline conservation variables (Table 3 of report)
  - All verbatim Vuong-Song variables (s, h, D1, greedy groups Y/L, y2..y5, b, j,
    c1_pair, c1_unp, c2, c3, F*=(Fs,Fh), fpair, tpair, M2/b2*, mu, u_A, u_B)
  - Exact boundary anatomy (W_partial, Vuong 4*mu+6*u bound vs actual rule weight,
    Type-1/2/3 breakdown at donor links)
  - Exact 2^|V| vertex 2-coloring cover verifier (zero Monte Carlo, |V| <= 12)
"""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import Dict, List, Optional, Sequence, Set, Tuple

import networkx as nx
import numpy as np
from scipy.optimize import LinearConstraint, milp

Edge = Tuple[int, int]
Tri = Tuple[int, int, int]


def canon_edge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


def canon_tri(a: int, b: int, c: int) -> Tri:
    return tuple(sorted((a, b, c)))  # type: ignore[return-value]


def tri_edges(t: Tri) -> Tuple[Edge, Edge, Edge]:
    a, b, c = t
    return ((a, b), (b, c), (a, c))


def graph_from_edges(n: int, edges: Sequence[Edge]) -> Tuple[int, List[Edge]]:
    es = sorted({canon_edge(u, v) for u, v in edges if u != v})
    return n, es


def list_triangles(n: int, edges: Sequence[Edge]) -> List[Tri]:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    tris: List[Tri] = []
    for a in range(n):
        na = sorted(v for v in adj[a] if v > a)
        for i, b in enumerate(na):
            nb = adj[b]
            for c in na[i + 1:]:
                if c in nb:
                    tris.append((a, b, c))
    return tris


def compute_c_delta(tris: Sequence[Tri]) -> int:
    if not tris:
        return 0
    edge_to_tris: Dict[Edge, List[int]] = defaultdict(list)
    for i, t in enumerate(tris):
        for e in tri_edges(t):
            edge_to_tris[e].append(i)
    parent = list(range(len(tris)))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x: int, y: int) -> None:
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry

    for grp in edge_to_tris.values():
        first = grp[0]
        for idx in grp[1:]:
            union(first, idx)
    return len({find(i) for i in range(len(tris))})


def _tri_masks(edges: Sequence[Edge], tris: Sequence[Tri]) -> Tuple[Dict[Edge, int], List[int]]:
    eidx = {e: i for i, e in enumerate(edges)}
    masks = [(1 << eidx[e0]) | (1 << eidx[e1]) | (1 << eidx[e2]) for t in tris for e0, e1, e2 in (tri_edges(t),)]
    return eidx, masks


def compute_tau(edges: Sequence[Edge], tris: Sequence[Tri]) -> Tuple[int, Set[Edge]]:
    if not tris:
        return 0, set()
    eidx = {e: i for i, e in enumerate(edges)}
    m_e = len(edges)
    m_t = len(tris)
    if m_e <= 50 and m_t <= 60:
        # Use MILP for guaranteed fast exact optimum
        A = np.zeros((m_t, m_e), dtype=float)
        for ti, t in enumerate(tris):
            for e in tri_edges(t):
                A[ti, eidx[e]] = 1.0
        c = np.ones(m_e, dtype=float)
        res = milp(c, integrality=np.ones(m_e), bounds=(0, 1), constraints=LinearConstraint(A, 1.0, np.inf))
        if not res.success:
            raise RuntimeError(f"MILP tau failed: {res.message}")
        sol = {edges[i] for i in range(m_e) if res.x[i] > 0.5}
        assert all(any(e in sol for e in tri_edges(t)) for t in tris)
        return len(sol), sol
    A = np.zeros((m_t, m_e), dtype=float)
    for ti, t in enumerate(tris):
        for e in tri_edges(t):
            A[ti, eidx[e]] = 1.0
    c = np.ones(m_e, dtype=float)
    res = milp(c, integrality=np.ones(m_e), bounds=(0, 1), constraints=LinearConstraint(A, 1.0, np.inf))
    sol = {edges[i] for i in range(m_e) if res.x[i] > 0.5}
    assert all(any(e in sol for e in tri_edges(t)) for t in tris)
    return len(sol), sol


def enumerate_max_packings(
    tmasks: Sequence[int],
    cap: Optional[int] = None,
    find_all: bool = True,
) -> Tuple[int, List[Tuple[int, ...]], bool]:
    """Enumerate all maximum edge-disjoint triangle packings (indices into tmasks).

    Returns (nu, packings_list, hit_cap).
    """
    m = len(tmasks)
    if m == 0:
        return 0, [()], False

    # Fast exact nu via MILP first
    # Build edge incidence from bitmasks
    used_bits = 0
    for tm in tmasks:
        used_bits |= tm
    bits = []
    b = used_bits
    while b:
        lsb = b & -b
        bits.append(lsb.bit_length() - 1)
        b ^= lsb
    bmap = {bit: idx for idx, bit in enumerate(bits)}
    A = np.zeros((len(bits), m), dtype=float)
    for ti, tm in enumerate(tmasks):
        x = tm
        while x:
            lsb = x & -x
            A[bmap[lsb.bit_length() - 1], ti] = 1.0
            x ^= lsb
    res = milp(-np.ones(m), integrality=np.ones(m), bounds=(0, 1), constraints=LinearConstraint(A, 0.0, 1.0))
    if not res.success:
        raise RuntimeError(f"MILP nu failed: {res.message}")
    best_nu = int(round(-res.fun))
    witness = tuple(i for i in range(m) if res.x[i] > 0.5)
    if not find_all or best_nu == 0:
        return best_nu, [witness], False

    # Exact DFS collecting all packings of size == best_nu up to cap
    # Suffix conflict-free upper bound? Simple greedy coloring / remaining count
    packings: List[Tuple[int, ...]] = []
    hit_cap = False
    cur: List[int] = []
    nodes = 0
    max_nodes = 25000 if cap is not None else 200000

    def dfs(start: int, used: int, depth: int) -> None:
        nonlocal hit_cap, nodes
        if hit_cap:
            return
        nodes += 1
        if nodes > max_nodes:
            hit_cap = True
            return
        if depth == best_nu:
            packings.append(tuple(cur))
            if cap is not None and len(packings) > cap:
                hit_cap = True
            return
        need = best_nu - depth
        if m - start < need:
            return
        # Quick count of available triangles
        avail = 0
        for j in range(start, m):
            if not (used & tmasks[j]):
                avail += 1
                if avail >= need:
                    break
        if avail < need:
            return
        for i in range(start, m):
            tm = tmasks[i]
            if not (used & tm):
                cur.append(i)
                dfs(i + 1, used | tm, depth + 1)
                cur.pop()
                if hit_cap:
                    return

    dfs(0, 0, 0)
    return best_nu, packings, hit_cap


def max_packing_with_all_solutions(tmasks: Sequence[int], cap: int = 500) -> Tuple[int, List[Tuple[int, ...]]]:
    """Find max packing size and all optimal packings (up to cap) for a small subset of triangles."""
    m = len(tmasks)
    if m == 0:
        return 0, [()]
    best = 0
    sols: List[Tuple[int, ...]] = []
    cur: List[int] = []

    def dfs(start: int, used: int, depth: int) -> None:
        nonlocal best
        if depth > best:
            best = depth
            sols.clear()
            sols.append(tuple(cur))
        elif depth == best and len(sols) < cap:
            sols.append(tuple(cur))
        if depth + (m - start) < best:
            return
        for i in range(start, m):
            tm = tmasks[i]
            if not (used & tm):
                cur.append(i)
                dfs(i + 1, used | tm, depth + 1)
                cur.pop()

    dfs(0, 0, 0)
    return best, sols


def solve_lex_max_AP_for_O(
    tmasks: Sequence[int],
    O_idx: Tuple[int, ...],
    a_cap: int = 400,
    q_cap: int = 200,
    min_a_required: int = 0,
) -> Optional[Tuple[int, int, int, Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]]:
    """Given O, find exact lex-max (|A|, |Q|, |P|) and return (a, p, m, A_idx, Q_idx, P_idx)."""
    blue_mask = 0
    for ti in O_idx:
        blue_mask |= tmasks[ti]

    one_blue = [i for i, tm in enumerate(tmasks) if (tm & blue_mask).bit_count() == 1]
    ob_masks = [tmasks[i] for i in one_blue]
    a_val, a_sols = max_packing_with_all_solutions(ob_masks, cap=a_cap)
    if a_val < min_a_required:
        return None

    best_p = -1
    best_m = -1
    best_A: Tuple[int, ...] = ()
    best_Q: Tuple[int, ...] = ()
    best_P: Tuple[int, ...] = ()

    for a_sub in a_sols:
        A_idx = tuple(one_blue[j] for j in a_sub)
        a_mask = 0
        for ti in A_idx:
            a_mask |= tmasks[ti]
        # Remaining triangles in H = G - E(A)
        one_red = [i for i, tm in enumerate(tmasks) if not (tm & a_mask) and (tm & blue_mask).bit_count() == 2]
        all_blue = [i for i, tm in enumerate(tmasks) if not (tm & a_mask) and (tm & blue_mask).bit_count() == 3]

        or_masks = [tmasks[i] for i in one_red]
        p_val, q_sols = max_packing_with_all_solutions(or_masks, cap=q_cap)
        if p_val < best_p:
            continue
        if p_val > best_p:
            best_p = p_val
            best_m = -1

        for q_sub in q_sols:
            Q_idx = tuple(one_red[j] for j in q_sub)
            q_mask = 0
            for ti in Q_idx:
                q_mask |= tmasks[ti]
            rem_ab = [i for i in all_blue if not (tmasks[i] & q_mask)]
            ab_masks = [tmasks[i] for i in rem_ab]
            ab_val, ab_sols = max_packing_with_all_solutions(ab_masks, cap=1)
            m_val = p_val + ab_val
            if m_val > best_m:
                best_m = m_val
                best_A = A_idx
                best_Q = Q_idx
                ab_pick = tuple(rem_ab[j] for j in ab_sols[0]) if ab_sols else ()
                best_P = Q_idx + ab_pick

    return a_val, best_p, best_m, best_A, best_Q, best_P


def find_global_lex_max_oap(
    n: int,
    edges: Sequence[Edge],
    max_packings_cap: Optional[int] = 300,
    allow_local_only: bool = False,
) -> Optional[Dict]:
    """Find TRUE global lex-max (|O|, |A|, |Q|, |P|).

    Returns None if not allow_local_only and #max_packings > max_packings_cap.
    """
    edges = sorted({canon_edge(u, v) for u, v in edges if u != v})
    tris = list_triangles(n, edges)
    if not tris:
        return None
    eidx, tmasks = _tri_masks(edges, tris)
    k, max_Os, hit_cap = enumerate_max_packings(
        tmasks,
        cap=max_packings_cap,
        find_all=not allow_local_only,
    )
    if hit_cap and not allow_local_only:
        return None

    best_tuple = (-1, -1, -1, -1)
    best_state = None
    for O_idx in max_Os:
        res = solve_lex_max_AP_for_O(tmasks, O_idx, min_a_required=max(0, best_tuple[1]))
        if res is None:
            continue
        a_val, p_val, m_val, A_idx, Q_idx, P_idx = res
        tup = (k, a_val, p_val, m_val)
        if tup > best_tuple:
            best_tuple = tup
            best_state = (O_idx, A_idx, Q_idx, P_idx)

    assert best_state is not None
    O_idx, A_idx, Q_idx, P_idx = best_state
    return {
        "n": n,
        "edges": edges,
        "tris": tris,
        "eidx": eidx,
        "tmasks": tmasks,
        "num_max_O": len(max_Os) if not hit_cap else -1,
        "is_global_lex_max": not hit_cap and not allow_local_only,
        "k": k,
        "O_idx": O_idx,
        "A_idx": A_idx,
        "Q_idx": Q_idx,
        "P_idx": P_idx,
    }


def compute_local_lex_max_oap(
    n: int,
    edges: Sequence[Edge],
    seed_O_idx: Optional[Tuple[int, ...]] = None,
    max_iters: int = 40,
) -> Dict:
    """For larger graphs (n in [8, 16]), saturate (O, A, Q, P) via O-swap, O'-flip, and K-flip moves."""
    edges = sorted({canon_edge(u, v) for u, v in edges if u != v})
    tris = list_triangles(n, edges)
    eidx, tmasks = _tri_masks(edges, tris)
    if seed_O_idx is None:
        k, Os, _ = enumerate_max_packings(tmasks, find_all=False)
        O_idx = Os[0]
    else:
        O_idx = seed_O_idx
        k = len(O_idx)

    res = solve_lex_max_AP_for_O(tmasks, O_idx, a_cap=120, q_cap=60)
    assert res is not None
    a_val, p_val, m_val, A_idx, Q_idx, P_idx = res
    best_tup = (k, a_val, p_val, m_val)

    for _ in range(max_iters):
        improved = False
        # Build candidate alternate maximum packings O' of size k:
        cand_Os: List[Tuple[int, ...]] = []
        O_set = set(O_idx)
        # 1. Global O'-flip: replace paired roots with A
        blue_O = set()
        root_of_edge: Dict[Edge, int] = {}
        for ri, ti in enumerate(O_idx):
            for e in tri_edges(tris[ti]):
                blue_O.add(e)
                root_of_edge[e] = ti
        paired_map: Dict[int, int] = {}
        for ai in A_idx:
            be = next(e for e in tri_edges(tris[ai]) if e in blue_O)
            paired_map[root_of_edge[be]] = ai
        O_prime = tuple(paired_map[ti] if ti in paired_map else ti for ti in O_idx)
        if set(O_prime) != O_set:
            cand_Os.append(O_prime)
        # 2. Single-position flips (paired root <-> outer page)
        for rti, ati in paired_map.items():
            cand_Os.append(tuple(ati if x == rti else x for x in O_idx))
        # 3. K-flip if eta == 0
        if a_val + m_val == k:
            cand_Os.append(tuple(A_idx + P_idx))
        # 4. Random subset of position flips via opposite edge K_4 switches
        eset = set(edges)
        for rti, ati in paired_map.items():
            re = set(tri_edges(tris[rti]))
            ae = set(tri_edges(tris[ati]))
            sp = next(iter(re & ae))
            z = next(v for v in tris[rti] if v not in sp)
            x = next(v for v in tris[ati] if v not in sp)
            opp = canon_edge(z, x)
            if opp in eset:
                u0, v0 = sp
                t1 = canon_tri(u0, z, x)
                t2 = canon_tri(v0, z, x)
                # Switch only if legal (we check indices)
                try:
                    i1 = tris.index(t1)
                    i2 = tris.index(t2)
                    cand_Os.append(tuple(i1 if w == rti else w for w in O_idx))
                    cand_Os.append(tuple(i2 if w == rti else w for w in O_idx))
                except ValueError:
                    pass

        for cO in cand_Os:
            # Verify cO is edge-disjoint of size k
            u_m = 0
            ok = True
            for ti in cO:
                if u_m & tmasks[ti]:
                    ok = False
                    break
                u_m |= tmasks[ti]
            if not ok or len(cO) != k:
                continue
            r2 = solve_lex_max_AP_for_O(tmasks, cO, a_cap=120, q_cap=60, min_a_required=best_tup[1])
            if r2 is None:
                continue
            a2, p2, m2, A2, Q2, P2 = r2
            t2 = (k, a2, p2, m2)
            if t2 > best_tup:
                best_tup = t2
                O_idx, A_idx, Q_idx, P_idx = cO, A2, Q2, P2
                a_val, p_val, m_val = a2, p2, m2
                improved = True
                break
        if not improved:
            break

    return {
        "n": n,
        "edges": edges,
        "tris": tris,
        "eidx": eidx,
        "tmasks": tmasks,
        "num_max_O": -1,
        "is_global_lex_max": False,
        "k": k,
        "O_idx": O_idx,
        "A_idx": A_idx,
        "Q_idx": Q_idx,
        "P_idx": P_idx,
    }


def analyze_oap_state(state: Dict, compute_exact_tau: bool = True, verify_colorings: bool = False) -> Dict:
    """Compute all exact Vuong-Song variables, boundary anatomy, and cover validations."""
    n: int = state["n"]
    edges: List[Edge] = state["edges"]
    tris: List[Tri] = state["tris"]
    eset = set(edges)
    O_idx: Tuple[int, ...] = state["O_idx"]
    A_idx: Tuple[int, ...] = state["A_idx"]
    Q_idx: Tuple[int, ...] = state["Q_idx"]
    P_idx: Tuple[int, ...] = state["P_idx"]

    k = len(O_idx)
    a = len(A_idx)
    p = len(Q_idx)
    m = len(P_idx)
    ell = a + m
    eta = k - ell

    O_tris = [tris[i] for i in O_idx]
    A_tris = [tris[i] for i in A_idx]
    Q_tris = [tris[i] for i in Q_idx]
    P_tris = [tris[i] for i in P_idx]
    Q_set = set(Q_idx)
    PQ_tris = [tris[i] for i in P_idx if i not in Q_set]

    blue_edges: Set[Edge] = set()
    edge_to_root: Dict[Edge, int] = {}
    for ri, t in enumerate(O_tris):
        for e in tri_edges(t):
            blue_edges.add(e)
            edge_to_root[e] = ri

    A_edges: Set[Edge] = {e for t in A_tris for e in tri_edges(t)}
    P_edges: Set[Edge] = {e for t in P_tris for e in tri_edges(t)}
    K_edges: Set[Edge] = A_edges | P_edges

    # Paired roots mapping
    root_to_page: Dict[int, int] = {}
    spine_of_paired: Dict[int, Edge] = {}
    page_to_root: Dict[int, int] = {}
    for ai, t in enumerate(A_tris):
        be = [e for e in tri_edges(t) if e in blue_edges]
        assert len(be) == 1
        ri = edge_to_root[be[0]]
        assert ri not in root_to_page
        root_to_page[ri] = ai
        spine_of_paired[ri] = be[0]
        page_to_root[ai] = ri

    paired_roots = set(root_to_page.keys())
    free_roots = set(range(k)) - paired_roots

    # Root occupancy counts (f1, f2, f3), (a0, a1, a2), (c1_pair, c1_unp, c2, c3)
    f1 = f2 = f3 = 0
    a0 = a1 = a2 = 0
    c1_pair = c1_unp = c2 = c3 = 0
    c1_pair_roots: Set[int] = set()
    for ri, t in enumerate(O_tris):
        te = set(tri_edges(t))
        occ_P = len(te & P_edges)
        occ_K = len(te & K_edges)
        if occ_K == 1:
            if ri in paired_roots:
                c1_pair += 1
                c1_pair_roots.add(ri)
            else:
                c1_unp += 1
        elif occ_K == 2:
            c2 += 1
        elif occ_K == 3:
            c3 += 1
        if ri in paired_roots:
            assert occ_P in (0, 1, 2)
            if occ_P == 0:
                a0 += 1
            elif occ_P == 1:
                a1 += 1
            else:
                a2 += 1
        else:
            assert occ_P in (1, 2, 3)
            if occ_P == 1:
                f1 += 1
            elif occ_P == 2:
                f2 += 1
            else:
                f3 += 1

    # Sources Q classification
    selected_bases: Set[Edge] = set()
    q_info: List[Dict] = []
    touched_paired_by_Q: Set[int] = set()
    link_q_indices: Set[int] = set()
    root_to_link_qi: Dict[int, int] = {}
    for qi, qt in enumerate(Q_tris):
        te = tri_edges(qt)
        reds = [e for e in te if e not in blue_edges]
        blues = [e for e in te if e in blue_edges]
        assert len(reds) == 1 and len(blues) == 2
        base = reds[0]
        selected_bases.add(base)
        apex = next(v for v in qt if v not in base)
        roots_hit = [edge_to_root[e] for e in blues]
        pr_hit = [r for r in roots_hit if r in paired_roots]
        assert len(pr_hit) <= 1
        is_link = len(pr_hit) == 1
        if is_link:
            r_pr = pr_hit[0]
            assert r_pr not in touched_paired_by_Q, "Two sources hit same paired root!"
            touched_paired_by_Q.add(r_pr)
            link_q_indices.add(qi)
            root_to_link_qi[r_pr] = qi
        q_info.append({
            "qi": qi,
            "tri": qt,
            "base": base,
            "apex": apex,
            "gates": tuple(blues),
            "roots_hit": roots_hit,
            "paired_root": pr_hit[0] if is_link else None,
            "is_link": is_link,
        })

    u = len(touched_paired_by_Q)
    u_all = a1 + a2

    # Pure blue residual P \ Q classification (P0, P1, P2)
    p0 = p1 = p2 = 0
    P2_pairs: List[Tuple[int, int]] = []
    for pt in PQ_tris:
        roots_hit = [edge_to_root[e] for e in tri_edges(pt)]
        pr_hit = [r for r in roots_hit if r in paired_roots]
        assert len(pr_hit) <= 2
        if len(pr_hit) == 0:
            p0 += 1
        elif len(pr_hit) == 1:
            p1 += 1
        else:
            p2 += 1
            P2_pairs.append((pr_hit[0], pr_hit[1]))

    # M2 max matching on untouched paired roots outside Q_link
    G_p2 = nx.MultiGraph()
    for r1, r2 in P2_pairs:
        if r1 not in touched_paired_by_Q and r2 not in touched_paired_by_Q:
            G_p2.add_edge(r1, r2)
    # Convert to simple graph for max_weight_matching (parallel edges only allow 1 in matching)
    G_p2_simple = nx.Graph(G_p2)
    M2 = nx.max_weight_matching(G_p2_simple, maxcardinality=True)
    b2 = len(M2)

    # Free pages X(q) for each q in Q
    free_pages_by_q: Dict[int, List[Tuple[int, Tuple[Edge, Edge], Tri]]] = {}
    for qi, qd in enumerate(q_info):
        u0, v0 = qd["base"]
        z0 = qd["apex"]
        fpages = []
        for x in range(n):
            if x in (u0, v0, z0):
                continue
            s1 = canon_edge(u0, x)
            s2 = canon_edge(v0, x)
            if s1 in blue_edges and s2 in blue_edges and s1 not in K_edges and s2 not in K_edges:
                fpages.append((x, (s1, s2), canon_tri(u0, v0, x)))
        free_pages_by_q[qi] = fpages

    single_qs = [qi for qi in range(p) if len(free_pages_by_q[qi]) == 1]
    rep_qs = [qi for qi in range(p) if len(free_pages_by_q[qi]) >= 2]
    no_free_qs = [qi for qi in range(p) if len(free_pages_by_q[qi]) == 0]
    s = len(single_qs)
    h = len(rep_qs)

    # Check triangles T (one-red in H avoiding selected bases and gates of no_free_qs)
    no_free_gates: Set[Edge] = set()
    for qi in no_free_qs:
        for g in q_info[qi]["gates"]:
            no_free_gates.add(g)

    H_edges = eset - A_edges
    gate_to_q: Dict[Edge, int] = {}
    for qi, qd in enumerate(q_info):
        for g in qd["gates"]:
            gate_to_q[g] = qi

    check_tris: List[Dict] = []
    for t in tris:
        te = set(tri_edges(t))
        if not te.issubset(H_edges):
            continue
        blues = [e for e in te if e in blue_edges]
        if len(blues) != 2:
            continue
        red_e = next(e for e in te if e not in blue_edges)
        if red_e in selected_bases:
            continue
        if te & no_free_gates:
            continue
        qs_met = sorted({gate_to_q[e] for e in blues if e in gate_to_q})
        assert len(qs_met) in (1, 2)
        gates_met = [e for e in blues if e in gate_to_q]
        check_tris.append({
            "tri": t,
            "red": red_e,
            "blues": tuple(blues),
            "qs": qs_met,
            "gates_met": gates_met,
        })

    # Private sources (single source with a 1-gate contact)
    private_qs: Set[int] = set()
    hinge_of_q: Dict[int, Edge] = {}
    for ct in check_tris:
        if len(ct["qs"]) == 1:
            qi = ct["qs"][0]
            assert qi in single_qs
            private_qs.add(qi)
            hinge_of_q[qi] = ct["red"]

    # Graph D_1 on blue side edges of single pages
    single_set = set(single_qs)
    D1_edges: Dict[int, Tuple[Edge, Edge]] = {}
    D1_adj: Dict[Edge, Set[int]] = defaultdict(set)
    for qi in single_qs:
        _, (s1, s2), _ = free_pages_by_q[qi][0]
        D1_edges[qi] = (s1, s2)
        D1_adj[s1].add(qi)
        D1_adj[s2].add(qi)

    # Deterministic greedy grouping (Vuong Sec 5)
    rem_qs = set(single_qs)
    groups: List[Tuple[Edge, List[int]]] = []
    while rem_qs:
        deg_map: Dict[Edge, int] = defaultdict(int)
        for qi in rem_qs:
            s1, s2 = D1_edges[qi]
            deg_map[s1] += 1
            deg_map[s2] += 1
        # Deterministic tie break: max deg, then smallest edge tuple
        center = min(deg_map.keys(), key=lambda e: (-deg_map[e], e))
        grp = sorted(qi for qi in rem_qs if center in D1_edges[qi])
        groups.append((center, grp))
        rem_qs -= set(grp)

    Y_centers = [c for c, _ in groups]
    y = len(Y_centers)
    L_qs = [grp[0] for _, grp in groups if len(grp) == 1]
    lam = len(L_qs)
    y2 = sum(1 for _, grp in groups if len(grp) == 2)
    y3 = sum(1 for _, grp in groups if len(grp) == 3)
    y4 = sum(1 for _, grp in groups if len(grp) == 4)
    y5 = sum(1 for _, grp in groups if len(grp) >= 5)

    L_private = [qi for qi in L_qs if qi in private_qs]
    b = len(L_private)
    H_L = {hinge_of_q[qi] for qi in L_private}
    j = len(H_L)

    # Maximal free-page packing F* = F_s U F_h extending L
    F_s: List[Tuple[int, Tri, Tuple[Edge, Edge]]] = []
    used_f: Set[Edge] = set()
    for qi in L_qs:
        _, (s1, s2), ft = free_pages_by_q[qi][0]
        assert s1 not in used_f and s2 not in used_f
        used_f.add(s1)
        used_f.add(s2)
        F_s.append((qi, ft, (s1, s2)))
    L_set = set(L_qs)
    for qi in single_qs:
        if qi in L_set:
            continue
        _, (s1, s2), ft = free_pages_by_q[qi][0]
        if s1 not in used_f and s2 not in used_f:
            used_f.add(s1)
            used_f.add(s2)
            F_s.append((qi, ft, (s1, s2)))
    F_h: List[Tuple[int, Tri, Tuple[Edge, Edge]]] = []
    for qi in rep_qs:
        for _, (s1, s2), ft in free_pages_by_q[qi]:
            if s1 not in used_f and s2 not in used_f:
                used_f.add(s1)
                used_f.add(s2)
                F_h.append((qi, ft, (s1, s2)))
                break

    fs = len(F_s)
    fh = len(F_h)
    F_star = F_s + F_h
    # Strictly use c1_pair_roots (paired roots untouched by ALL of P, matching Song Sec 5.2(iii))
    fpair_roots: Set[int] = set()
    fpair_count = 0
    F_pair_qis: Set[int] = set()
    F_nonpair_tris: List[Tri] = []
    nonlink_untouched_hit: Set[int] = set()
    untouched_root_fstar_hits: Dict[int, int] = defaultdict(int)
    for qi, ft, (s1, s2) in F_star:
        r_hits = {edge_to_root[s1], edge_to_root[s2]} & c1_pair_roots
        if r_hits:
            fpair_count += 1
            F_pair_qis.add(qi)
            for rr in r_hits:
                untouched_root_fstar_hits[rr] += 1
                fpair_roots.add(rr)
                if qi not in link_q_indices:
                    nonlink_untouched_hit.add(rr)
        else:
            F_nonpair_tris.append(ft)
    fpair = fpair_count
    tpair = len(nonlink_untouched_hit)

    # Lemma D2: exact hinge multiplicity slack D_hinge and paired-root tetrahedral marks U_pair
    hinge_counts: Dict[Edge, int] = defaultdict(int)
    hinge_pair_sources: Dict[Edge, List[Tuple[int, Tri, Tuple[Edge, Edge]]]] = defaultdict(list)
    L_priv_set = set(L_private)
    b_pair = 0
    F_s_by_q = {qi: (ft, sides) for qi, ft, sides in F_s}
    for qi in L_private:
        hf = hinge_of_q[qi]
        hinge_counts[hf] += 1
        if qi in F_pair_qis:
            b_pair += 1
            ft, sides = F_s_by_q[qi]
            hinge_pair_sources[hf].append((qi, ft, sides))
    D_hinge = sum(max(0, cnt - 2) for cnt in hinge_counts.values())
    j_pair = len(hinge_pair_sources)

    # Explicitly verify EVERY clause of Vuong Definition 7.1 (def:mark) for (M_pair U F_nonpair*, U_pair)
    M_pair_tris = [O_tris[ri] for ri in sorted(c1_pair_roots)]
    M_all_tris = M_pair_tris + F_nonpair_tris
    M_edge_set: Set[Edge] = set()
    for mt in M_all_tris:
        mte = set(tri_edges(mt))
        assert not (M_edge_set & mte), f"Triangle marks in M_pair U F_nonpair* share edge: {M_edge_set & mte}"
        M_edge_set |= mte
    U_pair_edges_used: Set[Edge] = set()
    eset_chk = set(edges)
    for hf, slist in hinge_pair_sources.items():
        qi, ft, (s1, s2) = slist[0]
        qt = Q_tris[qi]
        base_e = q_info[qi]["base"]
        verts_u = sorted(set(qt) | set(ft))
        assert len(verts_u) == 4, f"Tetrahedral mark U_{hf} is not a K4: {verts_u}"
        k4_edges = {canon_edge(verts_u[i], verts_u[j]) for i in range(4) for j in range(i + 1, 4)}
        assert k4_edges.issubset(eset_chk), f"Tetrahedral mark U_{hf} missing edges in G"
        assert (k4_edges & K_edges) == set(tri_edges(qt)), (
            f"U_{hf} intersection with E(K) != E(q): {k4_edges & K_edges} vs {set(tri_edges(qt))}"
        )
        assert not (U_pair_edges_used & k4_edges), f"Two tetrahedral marks share edge: {U_pair_edges_used & k4_edges}"
        U_pair_edges_used |= k4_edges
        # Specified opposite pair = {base_e, hf}
        assert not (set(base_e) & set(hf)), f"Specified pair {base_e}, {hf} not opposite in U_{hf}"
        assert base_e not in M_edge_set, f"Specified edge base {base_e} hits triangle mark M!"
        assert hf not in M_edge_set, f"Specified edge hinge {hf} hits triangle mark M!"
        # Every triangle mark shares <= 1 edge with U_f
        for mt in M_all_tris:
            assert len(set(tri_edges(mt)) & k4_edges) <= 1, (
                f"Triangle mark {mt} shares >=2 edges with U_{hf}"
            )
    lemma_d2_marks_valid = True

    # Boundary anatomy (Vuong Sec 3.2, 3.3, Lemma 3.4)
    D_set = set(blue_edges) | A_edges | selected_bases
    Phi_set: Set[Edge] = set()
    pos_with_opp: Dict[Edge, List[int]] = defaultdict(list)
    for ri in sorted(paired_roots):
        ai = root_to_page[ri]
        sp = spine_of_paired[ri]
        z = next(v for v in O_tris[ri] if v not in sp)
        x = next(v for v in A_tris[ai] if v not in sp)
        opp = canon_edge(z, x)
        if opp in eset and opp not in D_set:
            Phi_set.add(opp)
            pos_with_opp[opp].append(ri)
    B_set = D_set | Phi_set
    marked_spines: Set[Edge] = set()
    for opp in sorted(Phi_set):
        rep_ri = pos_with_opp[opp][0]
        marked_spines.add(spine_of_paired[rep_ri])
    unmarked_spines: Set[Edge] = {spine_of_paired[ri] for ri in paired_roots} - marked_spines
    all_spines: Set[Edge] = marked_spines | unmarked_spines

    # Boundary triangles W
    boundary_tris: List[Dict] = []
    for t in tris:
        te = set(tri_edges(t))
        if not (te & A_edges):
            continue
        if te & all_spines:
            continue
        if te.issubset(B_set):
            continue
        if te & no_free_gates:
            continue
        # Must be exactly 1 outer gate, 1 blue edge (on unpaired root), 1 red edge not in B
        gates_a = [e for e in te if e in A_edges]
        blues_o = [e for e in te if e in blue_edges]
        reds_nb = [e for e in te if e not in B_set]
        if len(gates_a) == 1 and len(blues_o) == 1 and len(reds_nb) == 1:
            g_w = gates_a[0]
            eb_w = blues_o[0]
            r_w = reds_nb[0]
            # Find position ri of g_w
            pos_ri = next(ri for ri, ai in root_to_page.items() if g_w in tri_edges(A_tris[ai]))
            boundary_tris.append({
                "tri": t,
                "pos_ri": pos_ri,
                "g": g_w,
                "eb": eb_w,
                "r": r_w,
                "is_touched": pos_ri in touched_paired_by_Q,
            })

    # Find donor source q(W) for boundary triangles at untouched paired roots
    W_touched_by_ri: Dict[int, List[Dict]] = defaultdict(list)
    W_set_aside: List[Dict] = []
    W_bipartite: List[Dict] = []
    donor_links_U_B: Set[int] = set()
    for wd in boundary_tris:
        if wd["is_touched"]:
            W_touched_by_ri[wd["pos_ri"]].append(wd)
        else:
            eb = wd["eb"]
            assert eb in gate_to_q, f"Missing donor source for boundary triangle {wd}"
            dq = gate_to_q[eb]
            wd["donor_q"] = dq
            if dq in link_q_indices:
                W_set_aside.append(wd)
                donor_links_U_B.add(q_info[dq]["paired_root"])
            else:
                W_bipartite.append(wd)

    # Bipartite graph (L_partial, R_partial) and max matching mu
    G_bd = nx.Graph()
    for idx_w, wd in enumerate(W_bipartite):
        left_node = ("L", wd["pos_ri"])
        right_node = ("R", wd["r"])
        G_bd.add_edge(left_node, right_node)
    bd_matching = nx.max_weight_matching(G_bd, maxcardinality=True)
    mu = len(bd_matching)

    # Konig minimum vertex cover Z of G_bd (exact Vuong Lemma 3.4 construction)
    matched_l = set()
    matched_r = set()
    partner: Dict = {}
    for x0, y0 in bd_matching:
        if x0[0] == "L":
            ln, rn = x0, y0
        else:
            ln, rn = y0, x0
        matched_l.add(ln)
        matched_r.add(rn)
        partner[ln] = rn
        partner[rn] = ln
    U_L = {v for v in G_bd.nodes if v[0] == "L" and v not in matched_l}
    U_R: Set = set()
    queue = list(U_L)
    while queue:
        cur = queue.pop()
        if cur[0] == "L":
            for nb in G_bd.neighbors(cur):
                if partner.get(cur) != nb and nb not in U_R:
                    U_R.add(nb)
                    queue.append(nb)
        else:
            if cur in partner and partner[cur] not in U_L:
                U_L.add(partner[cur])
                queue.append(partner[cur])
    Z_cover = {v for v in G_bd.nodes if v[0] == "L" and v not in U_L} | U_R
    assert len(Z_cover) == mu

    u_grp = len(W_touched_by_ri)
    u_set = len(W_set_aside)
    u_B = len(donor_links_U_B)
    u_A = u - u_B

    # Vuong Lemma 3.4 upper bound and exact actual rule weight
    W_partial_vuong_bound = 4 * mu + 6 * u
    W_partial_vuong_actual = 4 * mu + 4 * u_grp + 2 * u_set

    # Refined exact boundary group rule weight (best deterministic single-rule weight per touched group)
    # 1 tri: select r(W) when both protected edges cross -> weight 2
    # >=2 tris sharing common edge ce: select ce (if in B, crossing, w=4; if red, noncrossing, w=4);
    # OR union of r(W) rules (weight 2 each) if |group|==1
    W_partial_refined = 4 * mu + 2 * u_set
    for ri, wlist in W_touched_by_ri.items():
        if len(wlist) == 1:
            W_partial_refined += 2
        else:
            # Check exact best sum of per-triangle weight-2 rules vs shared edge weight-4 rule
            W_partial_refined += min(4, 2 * len(wlist))

    # Type-1 / Type-2 / Type-3 breakdown of boundary triangles at R_i for i in U_B
    type_counts = {"type1": 0, "type2": 0, "type3": 0}
    for ri in donor_links_U_B:
        qi = root_to_link_qi[ri]
        q_verts = set(q_info[qi]["tri"])
        r_verts = set(O_tris[ri])
        pr_wing_verts = q_verts & r_verts
        f_verts = {v for _, ft, _ in free_pages_by_q[qi] for v in ft}
        for wd in W_touched_by_ri.get(ri, []):
            gv = set(wd["g"])
            rv = set(wd["r"])
            if (gv & pr_wing_verts) or (set(wd["eb"]) & q_verts):
                type_counts["type1"] += 1
            elif rv & (q_verts | f_verts):
                type_counts["type2"] += 1
            else:
                type_counts["type3"] += 1

    # Tau and c_Delta
    tau_val, _ = compute_tau(edges, tris) if compute_exact_tau else (-1, set())
    c_delta = compute_c_delta(tris)

    # Exact 2^|V| coloring verification (optional, for |V| <= 12)
    coloring_check: Optional[Dict] = None
    if verify_colorings and n <= 12:
        coloring_check = verify_exact_2colorings(
            n, tris, B_set, unmarked_spines, no_free_gates,
            boundary_tris, W_touched_by_ri, W_set_aside, Z_cover,
            q_info, free_pages_by_q, check_tris, groups, private_qs, hinge_of_q,
            k, a, p, s, h, y, y2, y3, y4, y5, lam, b, j, mu, u,
            D_hinge=D_hinge,
        )

    return {
        "k": k, "tau": tau_val, "c_Delta": c_delta,
        "num_max_O": state["num_max_O"],
        "is_global_lex_max": state["is_global_lex_max"],
        "a": a, "m": m, "l": ell, "eta": eta, "p": p,
        "u": u, "u_all": u_all, "u_A": u_A, "u_B": u_B, "u_grp": u_grp, "u_set": u_set,
        "p0": p0, "p1": p1, "p2": p2,
        "f1": f1, "f2": f2, "f3": f3,
        "a0": a0, "a1": a1, "a2": a2,
        "c1_pair": c1_pair, "c1_unp": c1_unp, "c2": c2, "c3": c3,
        "s": s, "h": h, "y": y, "lam": lam, "y2": y2, "y3": y3, "y4": y4, "y5": y5,
        "b": b, "j": j,
        "fs": fs, "fh": fh, "fpair": fpair, "tpair": tpair,
        "D_hinge": D_hinge, "b_pair": b_pair, "j_pair": j_pair,
        "lemma_d2_marks_valid": lemma_d2_marks_valid,
        "max_fstar_hits_per_untouched_paired_root": max(untouched_root_fstar_hits.values(), default=0),
        "b2": b2, "mu": mu,
        "W_partial_vuong_bound": W_partial_vuong_bound,
        "W_partial_vuong_actual": W_partial_vuong_actual,
        "W_partial_refined": W_partial_refined,
        "W_partial_excess_above_4mu_4u": W_partial_vuong_actual - 4 * mu - 4 * u,
        "W_partial_refined_excess_above_4mu_4u": W_partial_refined - 4 * mu - 4 * u,
        "W_partial_refined_excess_above_4mu_5u": W_partial_refined - 4 * mu - 5 * u,
        "uB_boundary_types": type_counts,
        "n_boundary_tris": len(boundary_tris),
        "n_check_tris": len(check_tris),
        "coloring_check": coloring_check,
    }


def _common_edge_of_group(wlist: List[Dict]) -> Edge:
    common = set(wlist[0]["tri"])
    for wd in wlist[1:]:
        common &= set(wd["tri"])
    if len(common) == 2:
        u0, v0 = sorted(common)
        return (u0, v0)
    # All share g(W) or xy per Vuong Sec 3.3
    return wlist[0]["g"]


def _build_group_rules(
    groups: List[Tuple[Edge, List[int]]],
    q_info: List[Dict],
    free_pages_by_q: Dict[int, List],
    check_tris: List[Dict],
    private_qs: Set[int],
    hinge_of_q: Dict[int, Edge],
    max_selected: int,
) -> Tuple[List[Tuple], int]:
    """Build exact rule list Gamma_T selecting min(max_selected, d) sources per D1 group.

    Each rule is a tuple (kind, edge, ref_v, vs, pattern_fn_id, weight).
    Returns (rules, total_weight).
    """
    # Map q -> group index and center
    q_to_g: Dict[int, int] = {}
    for gi, (_, grp) in enumerate(groups):
        for qi in grp:
            q_to_g[qi] = gi

    # Assign each check triangle to earliest group of a source it meets
    assigned: Dict[int, List[Dict]] = defaultdict(list)
    for ct in check_tris:
        gi = min(q_to_g[qi] for qi in ct["qs"])
        assigned[gi].append(ct)

    rules: List[Tuple] = []
    # Collect singleton private sources grouped by hinge edge
    singleton_hinges: Dict[Edge, List[int]] = defaultdict(list)

    for gi, (center_e, grp) in enumerate(groups):
        d = len(grp)
        if d == 1:
            qi = grp[0]
            if qi in private_qs:
                singleton_hinges[hinge_of_q[qi]].append(qi)
            continue

        selected = grp[:min(max_selected, d)]
        sel_set = set(selected)
        unselected = grp[min(max_selected, d):]

        # Unselected sources: select both gates when crossing (weight 4 each = 8 total)
        for qi in unselected:
            for g in q_info[qi]["gates"]:
                rules.append(("cross", g, g[0], g[1]))

        # Selected sources
        for qi in selected:
            if qi in private_qs:
                # Hinge zx selected when z, x same color and at least one of u, v opposite
                hz = hinge_of_q[qi]
                u0, v0 = q_info[qi]["base"]
                z0 = q_info[qi]["apex"]
                x0 = free_pages_by_q[qi][0][0]
                rules.append(("hinge", hz, z0, x0, u0, v0))
            else:
                # Find corresponding gate for the side != center_e
                _, (s1, s2), _ = free_pages_by_q[qi][0]
                other_s = s2 if s1 == center_e else s1
                u0, v0 = q_info[qi]["base"]
                z0 = q_info[qi]["apex"]
                # Gate shares endpoint with other_s on base
                g_other = next(g for g in q_info[qi]["gates"] if (set(g) & set(other_s)))
                ct_other = [ct for ct in assigned[gi] if g_other in ct["gates_met"]]
                if len(ct_other) == 1:
                    # Select g_other when both blue edges of ct_other cross (weight 2)
                    b1, b2 = ct_other[0]["blues"]
                    rules.append(("both_cross", g_other, b1, b2))
                elif len(ct_other) >= 2:
                    rules.append(("cross", g_other, g_other[0], g_other[1]))

        # Step 3: Internal contacts through center_e between two selected sources
        internal_cts = []
        for ct in assigned[gi]:
            if len(ct["qs"]) == 2 and ct["qs"][0] in sel_set and ct["qs"][1] in sel_set:
                # Check if shared side == center_e
                q1, q2 = ct["qs"]
                # Gate of q1 met must be the one matching center_e
                g1 = next(g for g in ct["gates_met"] if g in q_info[q1]["gates"])
                if set(g1) & set(center_e):
                    # Verify both use center_e's base endpoint (common tail)
                    if (set(ct["gates_met"][0]) & set(ct["gates_met"][1])) & set(center_e):
                        internal_cts.append(ct)
        # Partition internal contacts by common gate (if two share a gate, weight-3 rule)
        if internal_cts:
            # Find degree in internal contact graph on selected sources
            adj_ic: Dict[int, List[Dict]] = defaultdict(list)
            for ct in internal_cts:
                q1, q2 = ct["qs"]
                adj_ic[q1].append(ct)
                adj_ic[q2].append(ct)
            # Greedy cover with weight-3 shared-gate stars (2 incident contacts) then weight-2 witness
            uncov = list(internal_cts)
            while uncov:
                # Pick source with max uncovered incident internal contacts
                counts: Dict[int, List[Dict]] = defaultdict(list)
                for ct in uncov:
                    counts[ct["qs"][0]].append(ct)
                    counts[ct["qs"][1]].append(ct)
                best_q = max(counts.keys(), key=lambda qx: len(counts[qx]))
                inc = counts[best_q]
                if len(inc) >= 2:
                    # Common gate of best_q used in all contacts in inc
                    cg_sets = [set(ct["gates_met"]) & set(q_info[best_q]["gates"]) for ct in inc]
                    common_g = next(iter(set.intersection(*cg_sets)))
                    if len(inc) == 2:
                        other_gs = [next(g for g in ct["gates_met"] if g != common_g) for ct in inc]
                        rules.append(("shared_gate_2", common_g, common_g, other_gs[0], other_gs[1]))
                    else:
                        rules.append(("cross", common_g, common_g[0], common_g[1]))
                    inc_ids = {id(ct) for ct in inc}
                    uncov = [ct for ct in uncov if id(ct) not in inc_ids]
                else:
                    ct = uncov.pop(0)
                    b1, b2 = ct["blues"]
                    rules.append(("both_cross", ct["red"], b1, b2))

    # Singleton private hinges
    for hz, qlist in singleton_hinges.items():
        if len(qlist) == 1:
            qi = qlist[0]
            u0, v0 = q_info[qi]["base"]
            z0 = q_info[qi]["apex"]
            x0 = free_pages_by_q[qi][0][0]
            rules.append(("hinge", hz, z0, x0, u0, v0))
        else:
            rules.append(("noncross", hz, hz[0], hz[1]))

    # Exact integer weight of rules
    w_map = {"cross": 4, "noncross": 4, "both_cross": 2, "hinge": 3, "shared_gate_2": 3}
    total_w = sum(w_map[r[0]] for r in rules)
    return rules, total_w


def _eval_rule_fires(rule: Tuple, mask: int) -> bool:
    kind = rule[0]
    if kind == "cross":
        _, _, a, b = rule
        return ((mask >> a) & 1) != ((mask >> b) & 1)
    if kind == "noncross":
        _, _, a, b = rule
        return ((mask >> a) & 1) == ((mask >> b) & 1)
    if kind == "both_cross":
        _, _, (a1, b1), (a2, b2) = rule
        return (((mask >> a1) & 1) != ((mask >> b1) & 1)) and (((mask >> a2) & 1) != ((mask >> b2) & 1))
    if kind == "hinge":
        _, _, z0, x0, u0, v0 = rule
        cz = (mask >> z0) & 1
        cx = (mask >> x0) & 1
        cu = (mask >> u0) & 1
        cv = (mask >> v0) & 1
        return (cz == cx) and ((cu != cz) or (cv != cz))
    if kind == "shared_gate_2":
        _, _, (cg0, cg1), (o10, o11), (o20, o21) = rule
        c_cg = ((mask >> cg0) & 1) != ((mask >> cg1) & 1)
        c_o1 = ((mask >> o10) & 1) != ((mask >> o11) & 1)
        c_o2 = ((mask >> o20) & 1) != ((mask >> o21) & 1)
        return c_cg and (c_o1 or c_o2)
    raise ValueError(f"Unknown rule kind: {kind}")


def verify_exact_2colorings(
    n: int,
    tris: Sequence[Tri],
    B_set: Set[Edge],
    unmarked_spines: Set[Edge],
    no_free_gates: Set[Edge],
    boundary_tris: List[Dict],
    W_touched_by_ri: Dict[int, List[Dict]],
    W_set_aside: List[Dict],
    Z_cover: Set,
    q_info: List[Dict],
    free_pages_by_q: Dict[int, List],
    check_tris: List[Dict],
    groups: List[Tuple[Edge, List[int]]],
    private_qs: Set[int],
    hinge_of_q: Dict[int, Edge],
    k: int, a: int, p: int, s: int, h: int,
    y: int, y2: int, y3: int, y4: int, y5: int,
    lam: int, b: int, j: int, mu: int, u: int,
    D_hinge: int = 0,
) -> Dict:
    """Exact 2^|V| enumeration verifying cover validity and rule weights (Vuong & sharpened Lem 5.2)."""
    base_rules: List[Tuple] = []
    # 1. Initial rules
    for e in B_set:
        base_rules.append(("noncross", e, e[0], e[1]))
    for e in unmarked_spines:
        base_rules.append(("cross", e, e[0], e[1]))
    # 2. Gates of no-free-page sources
    for e in no_free_gates:
        base_rules.append(("cross", e, e[0], e[1]))
    # 3. Boundary rules
    W_partial_list: List[Tuple] = []
    for node in Z_cover:
        if node[0] == "L":
            ri = node[1]
            # Group rule for untouched position ri in G_bd
            wlist = [wd for wd in boundary_tris if not wd["is_touched"] and wd["pos_ri"] == ri and wd.get("donor_q") not in {wd2["donor_q"] for wd2 in W_set_aside}]
            if wlist:
                ce = _common_edge_of_group(wlist)
                if ce in B_set:
                    W_partial_list.append(("cross", ce, ce[0], ce[1]))
                else:
                    W_partial_list.append(("noncross", ce, ce[0], ce[1]))
        else:
            re = node[1]
            W_partial_list.append(("noncross", re, re[0], re[1]))
    for ri, wlist in W_touched_by_ri.items():
        ce = _common_edge_of_group(wlist)
        if ce in B_set:
            W_partial_list.append(("cross", ce, ce[0], ce[1]))
        else:
            W_partial_list.append(("noncross", ce, ce[0], ce[1]))
    for wd in W_set_aside:
        W_partial_list.append(("both_cross", wd["r"], wd["g"], wd["eb"]))
    base_rules.extend(W_partial_list)

    w_map = {"cross": 4, "noncross": 4, "both_cross": 2, "hinge": 3, "shared_gate_2": 3}
    W_partial_actual = sum(w_map[r[0]] for r in W_partial_list)
    assert W_partial_actual <= 4 * mu + 6 * u, f"W_partial violated: {W_partial_actual} > {4*mu+6*u}"

    g_rules_v, W_T_vuong = _build_group_rules(groups, q_info, free_pages_by_q, check_tris, private_qs, hinge_of_q, max_selected=3)
    g_rules_s, W_T_sharp = _build_group_rules(groups, q_info, free_pages_by_q, check_tris, private_qs, hinge_of_q, max_selected=5)

    assert 9 * y + W_T_vuong + y2 + D_hinge <= 8 * s + lam + b + 2 * j, (
        f"Song eq(5)+D_hinge violated: 9*{y}+{W_T_vuong}+{y2}+{D_hinge} > 8*{s}+{lam}+{b}+2*{j}"
    )
    sharp_ok = (9 * y + W_T_sharp + y2 + 3 * y3 + y4 + 3 * y5) <= (8 * s + lam + b + 2 * j)

    # Exact 2^|V| enumeration for both rule lists
    n_masks = 1 << n
    tri_edge_tuples = [tri_edges(t) for t in tris]

    def check_rules(rules_all: List[Tuple]) -> Tuple[bool, int]:
        total_edges = 0
        for mask in range(n_masks):
            sel: Set[Edge] = set()
            for r in rules_all:
                if _eval_rule_fires(r, mask):
                    sel.add(r[1])
            for te in tri_edge_tuples:
                if te[0] not in sel and te[1] not in sel and te[2] not in sel:
                    return False, -1
            total_edges += len(sel)
        return True, total_edges

    ok_v, tot_v = check_rules(base_rules + g_rules_v)
    ok_s, tot_s = check_rules(base_rules + g_rules_s)
    W_vuong = 4 * (3 * k + 3 * a + p) + 8 * (p - s - h) + W_partial_actual + W_T_vuong
    W_sharp = 4 * (3 * k + 3 * a + p) + 8 * (p - s - h) + W_partial_actual + W_T_sharp
    assert ok_v, "Vuong 4-list rule cover missed a triangle!"
    assert 8 * tot_v <= n_masks * W_vuong, f"Vuong averaging failed: 8*{tot_v} > {n_masks}*{W_vuong}"
    assert ok_s, "Sharpened Lemma 5.2 rule cover missed a triangle!"
    assert 8 * tot_s <= n_masks * W_sharp, f"Sharpened averaging failed: 8*{tot_s} > {n_masks}*{W_sharp}"

    return {
        "n_masks": n_masks,
        "vuong_cover_valid": ok_v,
        "vuong_exact_8E": str(Fraction(8 * tot_v, n_masks)),
        "vuong_W_T": W_T_vuong,
        "sharp_cover_valid": ok_s,
        "sharp_exact_8E": str(Fraction(8 * tot_s, n_masks)),
        "sharp_W_T": W_T_sharp,
        "sharp_lem52_ineq_holds": sharp_ok,
        "sharp_lem52_slack": (8 * s + lam + b + 2 * j) - (9 * y + W_T_sharp + y2 + 3 * y3 + y4 + 3 * y5),
    }


def verify_baseline_invariants(stats: Dict, strict_global: bool = True) -> List[str]:
    """Check all 6 conservation identities and all proved verbatim inequalities on one (O, A, P) state."""
    errs: List[str] = []
    k = stats["k"]
    tau = stats["tau"]
    a, m, ell, eta, p = stats["a"], stats["m"], stats["l"], stats["eta"], stats["p"]
    u, u_all = stats["u"], stats["u_all"]
    p0, p1, p2 = stats["p0"], stats["p1"], stats["p2"]
    f1, f2, f3 = stats["f1"], stats["f2"], stats["f3"]
    a0, a1, a2 = stats["a0"], stats["a1"], stats["a2"]
    c1p, c1u, c2, c3 = stats["c1_pair"], stats["c1_unp"], stats["c2"], stats["c3"]
    s, h, y, lam = stats["s"], stats["h"], stats["y"], stats["lam"]
    y2, y3, y4, y5 = stats["y2"], stats["y3"], stats["y4"], stats["y5"]
    b, j = stats["b"], stats["j"]
    fs, fh, fpair, tpair = stats["fs"], stats["fh"], stats["fpair"], stats["tpair"]
    b2, mu = stats["b2"], stats["mu"]

    def chk(cond: bool, msg: str) -> None:
        if not cond:
            errs.append(msg)

    # 6 exact conservation identities
    chk(a + m + eta == k and eta >= 0, f"a+m+eta!=k: {a}+{m}+{eta}!={k}")
    chk(p + p0 + p1 + p2 == m, f"p+p0+p1+p2!=m")
    chk(f1 + f2 + f3 + a == k, f"f1+f2+f3+a!=k")
    chk(a0 + a1 + a2 == a, f"a0+a1+a2!=a")
    chk(2 * f1 + f2 == p + 3 * eta + a1 + 2 * a2, f"blue balance failed")
    chk(a1 + 2 * a2 == u + p1 + 2 * p2, f"wing-hit balance failed")

    # Root occupancy & greedy group identities
    chk(c1p + c1u + c2 + c3 == k, "root occupancy sum != k")
    chk(c1p + c1u + 2 * c2 + 3 * c3 + 2 * a + p + 3 * eta == 3 * k, "blue edge count mismatch")
    chk(c1p == a0 and c1p + u_all == a and a1 + a2 == u_all, "paired root touch split failed")
    chk(lam + y2 + y3 + y4 + y5 == y, "greedy group sum != y")
    chk(lam + 2 * y2 + 3 * y3 + 4 * y4 + 5 * y5 <= s, "group size sum > s")

    # Proved structural & auxiliary inequalities
    if strict_global:
        chk(u + p2 <= a1 + a2 <= a, f"O'-flip failed: u={u}, p2={p2}, a1+a2={a1+a2}")
        if eta == 0:
            chk(f1 <= a1 + a2, f"K-flip failed: f1={f1}, a1+a2={a1+a2}")
            chk(fs + fh <= u_all + fpair, f"Prop 5.2(b) failed: {fs}+{fh} > {u_all}+{fpair}")
    chk(p2 - u <= 3 * b2, f"p2-u<=3b2 failed: {p2}-{u} > 3*{b2}")
    chk(2 * b2 <= a - u and b2 <= p2, "b2 bounds failed")
    chk(fs <= s and fh <= h and lam <= fs, "fs/fh/lam bounds failed")
    chk(stats["max_fstar_hits_per_untouched_paired_root"] <= 1, "E2 violated: >1 F* page hits same untouched paired root")
    chk(fpair <= c1p and fpair <= fs + fh, "fpair bounds failed")
    chk(fpair - u <= tpair <= fpair and tpair <= c1p, f"tpair bounds failed: fpair={fpair}, u={u}, tpair={tpair}, c1p={c1p}")

    # Lemma D1 & Lemma D2 invariants
    D_hinge = stats.get("D_hinge", 0)
    b_pair = stats.get("b_pair", 0)
    j_pair = stats.get("j_pair", 0)
    chk(p2 <= b2 + a2, f"Lemma D1 failed: p2={p2} > b2={b2} + a2={a2}")
    chk(j_pair <= j and b_pair <= b and b_pair <= fpair, "Lemma D2 upper bounds failed")
    chk(b_pair >= fpair - (fs - b) - fh, f"Lemma D2 b_pair lower bound failed: {b_pair} < {fpair}-({fs}-{b})-{fh}")
    chk(b_pair <= 2 * j_pair + D_hinge, f"Lemma D2 hinge bound failed: {b_pair} > 2*{j_pair}+{D_hinge}")
    chk(D_hinge <= b - j, f"Lemma D2 D_hinge bound failed: {D_hinge} > {b}-{j}")
    chk(stats.get("lemma_d2_marks_valid", True) is True, "Lemma D2 Vuong Def 7.1 marks invalid")

    # Cover inequalities (when tau computed)
    if tau >= 0:
        chk(tau + p + 3 * eta <= 3 * k + h + y, "Cres violated")
        chk(tau + p + 3 * eta <= 3 * k + 2 * fs + 3 * fh, "Cres*(2fs+3fh) violated")
        chk(tau + p + 3 * eta <= 3 * k + h + 2 * fs, "Cres*(h+2fs) violated")
        chk(tau + a + u + mu <= 3 * k, "Creg_mu violated")
        chk(tau + a + u + b2 <= 3 * k, "Creg_b2 violated")
        chk(tau + a + u + tpair <= 3 * k, "Creg_tpair violated")
        chk(tau + a + u + b2 + tpair <= 3 * k, "Creg_b2_tpair violated")
        chk(tau + lam + h + b + 3 * eta <= 3 * k + j, "Cpage violated")
        chk(tau + fs + h + 3 * eta <= 3 * k, "Cpage(M1) violated")
        chk(tau + 2 * a + p + j + c3 <= 4 * k + 6 * eta, "Cmark violated")
        chk(tau + 9 * ell + c1p + fs + fh <= 12 * k + fpair, "Cmark''' violated")
        chk(tau + 9 * ell + c1p + fs + fh + j_pair <= 12 * k + fpair, "Cmark'''_U (Lemma D2) violated")
        # Song Theorem 4.1
        chk(27 * tau + 2 * mu + 12 * eta + 3 * c3 + y2 + 1 <= 72 * k, "Song Thm 4.1 violated")
        # Cluster bound
        chk(27 * tau + stats["c_Delta"] <= 72 * k, "Song cluster bound violated")
        # Universal u-bridge theorem
        chk(
            317 * tau + 107 * eta + 33 * c3 + 15 * y2 + 5 * p0 + 5 * a2 + 2 * fh <= 845 * k + 19 * u,
            f"Universal u-bridge violated: u={u}",
        )
        # Phase 3 Theorem 1: 155*tau + 6*c_Delta <= 413*nu
        chk(155 * tau + 6 * stats["c_Delta"] <= 413 * k, f"Theorem 1 (413/155) violated: tau={tau}, c_Delta={stats['c_Delta']}, k={k}")
        # Boundary W_partial bound
        chk(stats["W_partial_vuong_actual"] <= 4 * mu + 6 * u, "W_partial bound violated")

    if stats.get("coloring_check") is not None:
        cc = stats["coloring_check"]
        chk(cc["vuong_cover_valid"], "Vuong coloring cover invalid")
        chk(cc["sharp_cover_valid"], "Sharpened Lem 5.2 cover invalid")
        chk(cc["sharp_lem52_ineq_holds"], f"Sharpened Lem 5.2 inequality violated! slack={cc['sharp_lem52_slack']}")

    return errs
