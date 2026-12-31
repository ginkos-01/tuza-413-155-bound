---
name: oap-counterexample-hunter
description: "Adversarially stress-tests any proposed (O, A, P) structural inequality, cover construction, or regional bound against exact global lex-max MILP benchmarks, high-u/high-star synthetic gadgets, and randomized/tabu graph search to catch false lemmas before LP inclusion."
---

# Skill: Adversarial (O, A, P) Counterexample Hunter

## Purpose

Act as a hostile referee whose sole objective is to construct a finite simple graph $G$ violating a proposed candidate inequality or cover construction.

## Input Contract

- `candidate_evaluator.py`: Python module implementing `evaluate_candidate(graph, oap_state) -> (lhs: Fraction, rhs: Fraction, cover_edges: Optional[set])`.
- `config`: `{ "eta_zero_only": bool, "min_random_graphs": 500, "adversarial_budget_sec": 120, "bell_slots": Optional[int] }`.

## Execution Protocol (Step-by-Step)

1. **Tier 1 — Mandatory Classical & Tight Benchmarks (Exact Global Lex-Max)**:
   - Run exact all-max-packing enumeration on $K_3, K_4, K_5, W_5, K_6, K_{2,2,2,1}$, vertex-glued $K_4/K_5$ chains, $K_4$-free dense gadgets, $s=3,4,5$ star-book gadgets, and coupled $u > 0$ gadgets.
   - Verify all 6 baseline $(O, A, P)$ conservation identities on every instance (sanity check on evaluator).
   - If `cover_edges` is returned, assert `all(tri & cover_edges for tri in triangles)`.
2. **Tier 2 — Randomized Global Lex-Max Sweep**:
   - Generate $\ge 500$ graphs across $n \in [5, 10]$ and edge densities $p \in \{0.30, 0.45, 0.60, 0.75, 0.85\}$, filtered to instances with $\le 300$ max packings for guaranteed TRUE global lex-max $(|O|, |A|, |Q|, |P|)$, explicitly enforcing quota of $\ge 80$ instances with $u > 0$ and $\ge 15$ instances with $p_2 > 0$.
3. **Tier 3 — Adversarial Local-Search Violation Maximizer**:
   - Maximize violation score $V(G) = \text{lhs}(G) - \text{rhs}(G)$ over graphs of order $n \in [8, 16]$ using degree-biased edge flip/add/delete Tabu search seeded from high-$u$ and high-star-degree ($s \ge 3$) gadgets, enforcing local $(O, A, Q, P)$ swap-optimality ($O'$-flip and $K$-flip saturation) before scoring.
4. **Tier 4 — Exact Small-$n$ Coloring / $\mathrm{Bell}(r)$ Exhaustive Audit (Conditional)**:
   - If candidate is a randomized 2-coloring cover, assert exact $2^{|V|}$ mask enumeration (zero Monte Carlo) for all $|V| \le 11$ graphs.
   - If candidate is a local regional cover on $r \le 8$ slots, run full $\mathrm{Bell}(r)$ set-partition sweep and test worst-case admissible extra red edges.
5. **Verdict Output**:
   - On ANY violation ($V(G) > 0$ or uncovered triangle): immediately halt, minimize counterexample by greedy vertex/edge deletion, and dump reproducible JSON edge list + $(O, A, P)$ witness to `audit/counterexamples/<run_id>.json` with status `"FAIL_COUNTEREXAMPLE_FOUND"`.
   - Only if 0 violations across all tiers: emit `"status": "PASS_ZERO_VIOLATIONS"` with instance coverage telemetry (`n_tested`, `n_u_pos`, `n_p2_pos`, `n_eta_zero`, `max_slack_observed`).
