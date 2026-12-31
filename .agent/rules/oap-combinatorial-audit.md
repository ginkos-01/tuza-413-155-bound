---
description: "Enforce strict combinatorial soundness and anti-hallucination graph testing for candidate covers, K-flip bounds, and regional topologies."
globs: ["audit/**/*.py", "topologies/**/*.py", "experiments/**/audit_*.py"]
---

# Combinatorial & Real-Graph Audit Rules

1. **True Global Lex-Max Requirement**:
   - For small graphs ($|V| \le 10$ or $\le 500$ maximum packings), NEVER approximate $(O, A, P)$ via a single arbitrary max packing $O$ when testing inequalities that depend on lexicographic maximality of $|A|$ (such as $u + p_2 \le a_1 + a_2$ or $K$-flip bounds). Enumerate all maximum packings $O$ to find the TRUE global lex-max $(|O|, |A|, |Q|, |P|)$.
   - For larger adversarial graphs where full $O$-enumeration is infeasible, only test properties valid for any locally lex-max $(A, P)$ given $O$, OR explicitly run local $O$-swap / $O'$-flip / $K$-flip improvement loops until no improving $(O, A, Q, P)$ move exists.
2. **Cover Validity Verification**:
   - Every proposed deterministic cover $C$ MUST be verified directly against the complete triangle set $\mathcal{T}(G)$: `assert all(T & C for T in triangles)`.
   - Every proposed randomized 2-coloring cover MUST compute the EXACT expectation over all $2^{|V|}$ colorings for $|V| \le 12$ (and verify cover validity on every single bitmask `0 .. (1<<n)-1`, not Monte Carlo sampling!).
3. **Topology Partition Completeness**:
   - Any regional cover claim over $r$ vertex slots ($r \le 8$) MUST enumerate all $\mathrm{Bell}(r)$ set partitions without hand-pruning symmetry cases prematurely, verify every surviving topology against ALL admissible extra red edges that preserve local $\nu$ and $|A|$-maximality, and log exact counts (e.g., $\mathrm{Bell}(8) = 4,140 \to 12$ for $P_2$).
