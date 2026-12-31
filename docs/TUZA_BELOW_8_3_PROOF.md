# Breaking the $8/3$ Barrier Unconditionally for Tuza's Conjecture

## The $413/155$ Theorem, Zero-New-Rule Joint-König Flip, Exact Integer Cluster Inequalities, and Machine-Verified Certificates

**Main Results (Unconditional for ALL finite simple graphs $G$, using ZERO new vertex-coloring rule templates):**

1. **Theorem 1 (PRIMARY — Joint-König $M_{\mathrm{all}} +$ Lemma D1 $+$ Lemma D2):**
   Every finite simple graph $G$ satisfies
   $$155\,\tau(G) + 6\,c_\Delta(G) \;\le\; 413\,\nu(G),$$
   and hence
   $$\tau(G) \;\le\; \frac{413}{155}\,\nu(G) \;\approx\; 2.6645161290\,\nu(G) \;<\; \frac{8}{3}\,\nu(G), \qquad \text{gap} = \frac{8}{3} - \frac{413}{155} = \frac{1}{465} \approx 2.1505 \times 10^{-3}.$$
   Notice that $413/155 < 845/317$ beats even the unrestricted $u = 0$ Universal Bridge ceiling across **all** finite simple graphs!

2. **Theorem 1b (Joint-König $M_{\mathrm{all}} +$ Lemma D1 only, 0 extra variables):**
   $$182\,\tau(G) + 7\,c_\Delta(G) \;\le\; 485\,\nu(G), \qquad \frac{\tau(G)}{\nu(G)} \le \frac{485}{182} \approx 2.6648351648 < \frac{8}{3} \quad \Bigl(\text{gap } \frac{1}{546}\Bigr).$$

3. **Theorem 2 (Joint-König $M_{\mathrm{all}}$ only — Lemma C1):**
   $$317\,\tau(G) + 12\,c_\Delta(G) \;\le\; 845\,\nu(G), \qquad \frac{\tau(G)}{\nu(G)} \le \frac{845}{317} \approx 2.6656151420 < \frac{8}{3} \quad \Bigl(\text{gap } \frac{1}{951}\Bigr).$$

4. **Independent Fallback Theorems (Separate $M_B$ Flip, Independent of $M_0 \sqcup M_1$):**
   - **Theorem 3 (Separate Model B: König $M_B$ + Weight-3 Boundary Rules):**
     $$1147\,\tau(G) + 43\,c_\Delta(G) \;\le\; 3058\,\nu(G), \qquad \frac{\tau(G)}{\nu(G)} \le \frac{3058}{1147} \approx 2.6660854403 < \frac{8}{3} \quad \Bigl(\text{gap } \frac{2}{3441}\Bigr).$$
   - **Theorem 4 (Separate Pure-König, Zero New Rule Templates):**
     $$830\,\tau(G) + 31\,c_\Delta(G) \;\le\; 2213\,\nu(G), \qquad \frac{\tau(G)}{\nu(G)} \le \frac{2213}{830} \approx 2.6662650602 < \frac{8}{3} \quad \Bigl(\text{gap } \frac{1}{2490}\Bigr).$$

5. **Bonus Corollary (`C_reg_b2_tpair` + $u = 0$ Unrestricted Regime):**
   Combining Song Theorem 5.1 with $F_{\mathrm{tpair}}^*$ gives $|C_{\mathrm{reg}}| + a + u + b_2 + t_{\mathrm{pair}} \le 3k$, which together with Lemmas D1–D2 lowers the unrestricted $u = 0$ regime (arbitrary $\eta \ge 0$, $P_0, P_1, P_2$) from $845/317$ to **`610/229`** ($\approx 2.6637554585$, gap `2/687`).

Here $\nu(G)$ is the maximum size of an edge-disjoint triangle packing, $\tau(G)$ is the minimum size of a triangle edge transversal, and $c_\Delta(G) \ge b_\Delta(G) \ge q(G)$ is the number of connected components (triangle clusters) of the triangle edge-intersection graph $L_\Delta(G)$.

---

## 1. Provenance, Checksums, and Primary-Source Corrections

### 1.1 Upstream Inputs & SHA-256 Digests

All 6 referenced files are checked on disk by `certs/verify_proof_independently.py`:

| Artifact | Path | SHA-256 |
| --- | --- | --- |
| Vuong (2026-12-08), `arXiv:2612.12882` TeX | `docs/papers/2612.12882.eprint` | `61b70f1be75a5b700586919d3542d642835c09c22ef0154fd54d23891a62b40a` |
| Vuong (2026-12-08), `arXiv:2612.12882` PDF (22 pp.) | `docs/papers/2612.12882.pdf` | `4f7e395f9570b1c9c558333dded14a0e80f8f121a3e1fab7ef49829be64b8b3f` |
| Song (2026-12-09), `hexagon:2612.00916v1` PDF (7 pp.) | `docs/papers/2612.00916v1.pdf` | `12d36055208cb57c2597763800e102c75dace4078ac0fb3b9a62b58dd28468e1` |
| Bell(7) & Bell(8) geometry proof certificate | `experiments/exp_01_lemma35_u_coupling/uB_geometry_bell_cert.json` | `a771e96cf15d31b389778416d3aeefa9c3aaf3e64504343264694dd799aff1af` |
| Joint-König, Model B, C1, D2 & $2^{\|V\|}$ audit | `audit/uB_flip_theorem_audit.json` | `c3300bf493a3bdb8173cfafcf26f927327b11824a015e727a0ebef676aba6e0b` |
| Baseline $(O, A, P)$ counterexample hunter report | `audit/baseline_audit_report.json` | `a5e10575d21b51670baac78e17f7644bbc62e68d406b7ca82567e6b614a0e6c2` |

### 1.2 Archive & Primary-Source Corrections

1. **Zenodo unavailable (HTTP 429):** Song's companion archive `doi:10.5281/zenodo.25002372` returned `HTTP 429 Too Many Requests`. We make zero reliance on uninspected external code; every baseline row is independently proved from Vuong `main.tex` and Song `2612.00916v1.pdf`.
2. **Lemma numbering:** Vuong's $W_\partial \le 4\mu + 6u$ boundary lemma is **`Lemma 3.4` (`lem:boundarymatch`)** (cited by Song as `[1, Lemma 3.5, p. 10]`). Vuong's weight-8 truncation on greedy groups in $D_1$ is **`Lemma 5.2` (`lem:groups`)** (`9 + 8(d-3) + 12 + 3 = 8d` for $d \ge 3$, `15 = 8d - 1` for $d = 2$, `9 + b + 2j` for $d = 1$).
3. **Exclusion of unproved $y \le f_s$:** The inequality $y \le f_s$ is **false** on general simple triangle-free graphs $D_1$ (3-legged spider tree: $y = 4, \lambda = 3, s = 6, f_s = 3$; Song Remark 5.4: $y = 2N > N = f_s$) and is **strictly excluded** from all LP matrices; only $\lambda \le f_s$ is used.
4. **Dual mandatory ablation:** Both (a) unmodified `verified_vuong_song_matrix.json` and (b) `verified_vuong_song_matrix.json + Lemma D1 + Lemma D2 + C_reg_b2_tpair` **without** Lemma B1–C1 stay at exact `8/3`, proving Lemma B1–C1 is indispensable.

---

## 2. Extremal Setup and Baseline Verbatim LP System

Fix a finite simple graph $G = (V, E)$ with $k = \nu(G) > 0$. Choose Vuong's admissible triple $(O, A, P)$ maximizing $(|O|, |A|, |Q|, |P|) = (k, a, p, m)$ lexicographically, denoted **(E1)**, **(E2)**, **(E3)**, **(E4)**:
- Blue edges lie in $E(O)$; red edges lie outside $E(O)$. $A$ is a packing of $a$ one-blue outer pages (distinct paired roots in $O$); $H = G - E(A)$; $P$ is a packing of $m$ triangles in $H$; $Q \subseteq P$ are the $p$ one-red sources ($P \setminus Q$ are all-blue).
- $K = A \cup P$, $\ell = a + m$, deficit $\eta = k - \ell \ge 0$. $D = E(O) \cup E(A) \cup \{e(q) : q \in Q\}$, $\Phi$ = present opposite edges outside $D$, $B = D \cup \Phi$.
- Single sources ($|X(q)| = 1$): $s$; repeated sources ($|X(q)| \ge 2$): $h$; $s + h \le p$. Greedy maximum-degree removal in $D_1$ gives $y = \lambda + y_2 + y_3 + y_4 + y_5$ groups; singleton matching $L$ has size $\lambda$; $b \le \lambda$ private sources in $L$; $j = |\mathcal{H}_L| \le b$ distinct unselected red hinge edges (Vuong `main.tex` L1073–1075).
- Inclusion-maximal free-page packing $F^* = F_s \cup F_h$ extending $L$ ($L \subseteq F_s$); $f_s = |F_s| \le s$, $f_h = |F_h| \le h$.
- $u = |Q_{\mathrm{link}}|$ paired roots touched by $Q$; $P_0, P_1, P_2$ partition $P \setminus Q$ by paired-root contact count ($p_i = |P_i|$); $a_0 = c_1^{\mathrm{pair}}, a_1, a_2$ count paired roots with $0, 1, 2$ wings hit by $E(P)$; $u_{\mathrm{all}} = a_1 + a_2$; $c_1^{\mathrm{pair}}, c_1^{\mathrm{unp}}, c_2, c_3$ count roots with $1$ (paired/unpaired), $2$, $3$ edges in $E(K)$ ($c_0 = 0$).
- $F_{\mathrm{pair}}^* \subseteq F^*$ ($f_{\mathrm{pair}} = |F_{\mathrm{pair}}^*|$) are the pages of $F^*$ meeting a $c_1^{\mathrm{pair}}$ root (paired root untouched by all of $P$); $t_{\mathrm{pair}}$ counts $c_1^{\mathrm{pair}}$ roots met by non-link pages of $F^*$.
- $b_2 = |M_2|$ is the maximum matching size in the $P_2$-multigraph $G_{P_2}$ on the $a - u$ $Q$-untouched paired roots.

### 2.1 Exact Equalities & Proved Baseline Inequalities

- **Exact equalities (8):** $a + m + \eta = k$; $c_1^{\mathrm{pair}} + c_1^{\mathrm{unp}} + c_2 + c_3 = k$; $c_1^{\mathrm{pair}} + c_1^{\mathrm{unp}} + 2c_2 + 3c_3 + 2a + p + 3\eta = 3k$; $c_1^{\mathrm{pair}} + u_{\mathrm{all}} = a$; $a_1 + a_2 = u_{\mathrm{all}}$; $p + p_0 + p_1 + p_2 = m$; $a_1 + 2a_2 = u + p_1 + 2p_2$; $\lambda + y_2 + y_3 + y_4 + y_5 = y$.
- **Auxiliary rows:** $s + h \le p$, $b \le \lambda$, $j \le b$, $y \le s$, $\lambda + 2y_2 + 3y_3 + 4y_4 + 5y_5 \le s$, $u \le p$, $u + p_2 \le u_{\mathrm{all}}$ (global $O'$-flip), $p_2 - u \le 3b_2$, $2b_2 \le a - u$, $b_2 \le p_2$, $f_s \le s$, $f_h \le h$, $\lambda \le f_s$, $f_{\mathrm{pair}} \le c_1^{\mathrm{pair}}$, $f_{\mathrm{pair}} \le f_s + f_h$, $f_{\mathrm{pair}} - u \le t_{\mathrm{pair}} \le f_{\mathrm{pair}}$ (at most one $F^*$ page per $c_1^{\mathrm{pair}}$ root by **(E2)**), $t_{\mathrm{pair}} \le c_1^{\mathrm{pair}}$.
- **10 Unmerged Cover Rows:**
  1. $C_{\mathrm{res}}$ (Vuong `pr:residual`): $\tau + p + 3\eta - h - y \le 3k$.
  2. $C_{\mathrm{res},1}^*$ (Song Sec. 5.2(i)): $\tau + p + 3\eta - 2f_s - 3f_h \le 3k$.
  3. $C_{\mathrm{res},2}^*$ (Song Sec. 5.2(i)): $\tau + p + 3\eta - h - 2f_s \le 3k$.
  4. $C_{\mathrm{col}}$ (Vuong `pr:colorcover` L1340 + Song eq. (5)):
     $$8|C_{\mathrm{col}}| \le 4(3k + 3a + p) + 8(p - s - h) + W_\partial + W_{\mathcal{T}},$$
     which combined with $9y + W_{\mathcal{T}} + y_2 + D_{\mathrm{hinge}} \le 8s + \lambda + b + 2j$ (Lemma D2 below) yields
     $$8\tau + 8h + 9y + y_2 + D_{\mathrm{hinge}} - 12a - 12p - W_\partial - \lambda - b - 2j \le 12k. \tag{$*$}$$
  5. $C_{\mathrm{reg},\mu}$ (Vuong `lem:boundarymatch` + `lem:shortregion`): $\tau + a + u + \mu \le 3k$.
  6. $C_{\mathrm{reg},b_2}$ (Song Thm. 5.1): $\tau + a + u + b_2 \le 3k$.
  7. $C_{\mathrm{reg},t}$ (Song Sec. 5.2(ii)): $\tau + a + u + t_{\mathrm{pair}} \le 3k$.
  8. $C_{\mathrm{page}}$ (Vuong `lem:page-cover`): $\tau + \lambda + h + b + 3\eta - j \le 3k$.
  9. $C_{\mathrm{mark}}$ (Vuong `cor:mark-cover` + Song eq. (3)): $\tau + 2a + p + j + c_3 - 6\eta \le 4k$.
  10. $C_{\mathrm{mark}}'''$ (Song Sec. 5.2(iii)): $\tau - 9\eta + c_1^{\mathrm{pair}} + f_s + f_h - f_{\mathrm{pair}} \le 3k$.

---

## 3. Structural Lemmas B1, B0, B2, C1, and Theorem C1 (Joint-König)

*(Full self-contained proofs appear verbatim in `docs/tuza_413_155_preprint.tex` and are summarized here cleanly.)*

- **Lemma B1 (Subcase II-b-2 & $|X(q_1)| = 1$):** For every set-aside donor link $q_1 = abz \in U_B$ ($R_1 = azv_1, U_1 = bzu_1$, boundary triangle $W^* = bzy$ at untouched paired root $R_2$), every free page $F_1 = abx \in X(q_1)$ forces $R_2 = bxw$, $\mathrm{spine}(A_2) = bw$, $A_2 = bwy$, $g(W^*) = by$, $r(W^*) = zy \notin B$, $y \notin \{b, x, w\}$, and $ax \notin E(R_1)$ (else $\{A_1, A_2, F_1\}$ replaces $\{R_1, R_2\}$ by **(E1)**). Every other orientation violates edge-color axioms except Case 1 with $f_1 = ax, y = w, s_2 = xy$, killed by $\{aby, A_2\}$ replacing $R_2$ (**E1**). Hence $|X(q_1)| = 1$ and $u_B \le s$. *(Machine cross-check: `Bell(7) = 877`, 33 orientations, `non_II_b_2_count = 0`.)*

- **Theorem B0 (Paired-Root Tree Theorem):** In $G_{OQ} = (O, Q)$, every connected component $C(R)$ containing a paired root $R$ is a simple tree containing no other paired root (any second paired root or cycle gives a $(v+1)$-for-$v$ packing in $A \cup Q$, violating **(E1)**).

- **Lemma B2 (Unique Unbranched $Q$-Path of Length $t \ge 4$):** For every $q_1 \in U_B$, tracing from the unpaired root $U_2 \ni ax$ gives a unique unbranched sequence of distinct unpaired roots $U_2, \dots, U_{t-1}$ and sources $q_2, \dots, q_{t-1} \in Q \setminus Q_{\mathrm{link}}$ ending at $U_1$: dead end violates **(E3)** via telescoping flip; loop or paired-root hit violates **(E1)**; branching to $V_1, V_2$ violates **(E1)** if $V_1 = V_2$ or **(E2)** if $V_1 \neq V_2$. Moreover $t \ge 4$ (if $t = 3$, unique topology has $u_2 = u_1 = u, q_2 = xzu$, killed by 3-for-2 $\{(a,b,u), (x,z,u), (b,z,y)\}$ replacing $\{U_1, U_2\}$, **(E1)**; cross-checked over `Bell(8) = 4,140`). The third edge of $U_1$ is untouched by $Q$ (**E1**/**E2**). All $S(q_1) = \{R_1, U_1, \dots, U_{t-1}\} \subseteq V(C(R_1))$ are pairwise disjoint across $U_B$ and disjoint from $\{R_{\mathrm{old}}, U_{\mathrm{old}}\}$ for all $q_{\mathrm{old}} \in Q_{\mathrm{link}} \setminus U_B$.

- **Lemma C1 (Zero Collision in Joint Matching $M_{\mathrm{all}} = M_0 \sqcup M_1$):** In the full bipartite multigraph $H_{\mathrm{all}} = (L_\partial, R_\partial)$ on **all** boundary triangles at **all** untouched paired roots (setting aside **nothing**), let $M_{\mathrm{all}} = M_0 \sqcup M_1$ be a maximum matching ($\mu_{\mathrm{all}} = \mu_0 + \mu_1$; $M_0$ non-link donors $q_j$, $M_1$ link donors $q_1^i \in U_B$) and $Z_{\mathrm{all}}$ a minimum König vertex cover ($|Z_{\mathrm{all}}| = \mu_{\mathrm{all}}$). For every $j \in M_0$ ($W_j$ at $R_2^j$, $e_b(W_j)$ on unpaired root $U_j$) and every $i \in M_1$ (chain $S_i, T_i$):
  1. $U_j \neq R_1^i$ ($U_j$ unpaired).
  2. $U_j \neq U_1^i$ (else $\{A_1^i, q_1^i, W_j\}$ replaces $\{R_1^i, U_1^i\}$, 3-for-2 **(E1)**).
  3. $U_j \neq U_r^i$ ($2 \le r \le t_i - 1$): if $e_b(W_j) \neq e_{\mathrm{in}}$, then $\{A_2^i, F_1^i, q_2^i, \dots, q_{r-1}^i, W_j\}$ replaces $\{R_2^i, U_2^i, \dots, U_r^i\}$ (**E1**); if $e_b(W_j) = e_{\mathrm{in}}$ (forcing $r \ge 3$ since $a_i x_i \notin E(K)$), then $\{A_1^i, q_1^i, q_{t_i-1}^i, \dots, q_r^i, W_j\}$ replaces $\{R_1^i, U_1^i, U_{t_i-1}^i, \dots, U_r^i\}$ (**E1**).
  4. $U_j \neq U_{\mathrm{old}}$ for $q_{\mathrm{old}} \in Q_{\mathrm{link}} \setminus M_1$ (else $\{A_{\mathrm{old}}, q_{\mathrm{old}}, W_j\}$ replaces $\{R_{\mathrm{old}}, U_{\mathrm{old}}\}$, **(E1)**).
  Hence $U_j \notin S_i$ and $q_j \notin T_i$.

- **Theorem C1 (Joint Regional Cover & Boundary Weight $4\mu_{\mathrm{all}} + 4u$):**
  1. Applying Vuong's Sec. 3.3 common-edge group rule (weight $4$) at each $R_2 \in Z_{\mathrm{all}} \cap L_\partial$, noncrossing red-edge rule (weight $4$) at each $r \in Z_{\mathrm{all}} \cap R_\partial$, and group rules at touched paired roots ($\le 4u$) gives $W_\partial^{\mathrm{joint}} \le 4\mu_{\mathrm{all}} + 4u$ with **zero new rule templates**.
  2. Simultaneously flipping $R_2^j \leftrightarrow A_2^j$ (inserting $W_j$ into $Q'_{\mathrm{links}}$) for all $j \in M_0$ and $\{R_1^i, U_1^i, R_2^i\} \leftrightarrow \{A_1^i, q_1^i, A_2^i\}$ (inserting $\{R_2^i, q_{t_i-1}^i\}$ into $A'$ and $\{W_i^*, q_{t_i-2}^i\}$ into $Q'_{\mathrm{links}}$) for all $i \in M_1$ yields valid $(O', A', Q'_{\mathrm{links}})$ touching $u + \mu_{\mathrm{all}}$ distinct paired and unpaired roots (no two $j \neq j' \in M_0$ share $U_j = U_{j'}$, else $\{R_2^j, R_2^{j'}, W_j, W_{j'}\}$ in $A' \cup Q'_{\mathrm{links}}$ replaces $\{A_2^j, A_2^{j'}, U_j\}$ inside $O'$, 4-for-3 **(E1)**). Vuong `lem:shortregion` gives $|C_{\mathrm{reg}}^{\mathrm{joint}}| + a + u + \mu_{\mathrm{all}} \le 3k$.

- **Preservation of Song Lemma 3.1 & Theorem 4.2:** Neither $\Gamma_\partial^{\mathrm{joint}}$ nor the fallback lists alter Vuong's initial rule list selecting $B$. Thus $\tau(G) + 1 \le |C(\chi^* \equiv 0)|$ for $\nu(G) > 0$, so summing over edge-disjoint triangle clusters adds $+m_{\mathrm{col}}\,c_\Delta(G)$ on the left-hand side.

---

## 4. Phase 3 Lemmas D1 and D2 (Breaking `845/317` to `413/155`)

### 4.1 Lemma D1 (Exact $P_2$ Matching vs. $a_2$)

**Lemma D1.** *In every Vuong extremal configuration $(O, A, P)$,*
$$p_2 \;\le\; b_2 + a_2.$$

*Proof.* Partition $a_2 = a_{2,Q} + a_{2,P}$, where $a_{2,Q}$ counts $Q$-linked paired roots with both wings hit by $E(P)$, and $a_{2,P}$ counts $Q$-untouched paired roots with both wings hit by $E(P)$. Each $Q$-linked paired root has at most one wing available for $P_2$, so at most $a_{2,Q}$ triangles of $P_2$ touch a $Q$-linked paired root. The remaining $e \ge p_2 - a_{2,Q}$ triangles form the edges of the loopless multigraph $G_{P_2}$ on the $a - u$ $Q$-untouched paired roots, which has maximum degree $\le 2$ (two wings per paired root) and whose degree-2 vertices satisfy $v_2 \le a_{2,P}$.

Every connected component $C$ of $G_{P_2}$ with $e_C \ge 1$ edges, maximum matching size $\nu_C$, and $v_{2,C}$ vertices of degree $2$ satisfies $e_C - \nu_C \le v_{2,C}$:
- If $C$ is a path of length $e_C$: $v_{2,C} = e_C - 1$, $\nu_C = \lceil e_C / 2 \rceil$, and $e_C - \lceil e_C / 2 \rceil = \lfloor e_C / 2 \rfloor \le e_C - 1$ for all $e_C \ge 1$.
- If $C$ is a cycle of length $e_C \ge 2$ (including a double edge): $v_{2,C} = e_C$, $\nu_C = \lfloor e_C / 2 \rfloor \ge 1$, and $e_C - \nu_C \le e_C - 1 < e_C = v_{2,C}$.

Summing over all components gives $(p_2 - a_{2,Q}) - b_2 \le e - b_2 \le v_2 \le a_{2,P}$, so $p_2 \le b_2 + a_{2,Q} + a_{2,P} = b_2 + a_2$. $\square$

### 4.2 Lemma D2 (Exact Hinge-Multiplicity Slack $D_{\mathrm{hinge}}$ & Paired-Root Tetrahedral Marks $\mathcal{U}_{\mathrm{pair}}$)

For each hinge edge $f \in \mathcal{H}_L$ (recall $j = |\mathcal{H}_L|$), let $n_f \ge 1$ be the number of private sources in $L_{\mathrm{priv}}$ ($b = |L_{\mathrm{priv}}| = \sum_f n_f$) with hinge $f$, and let $p_f \le n_f$ be the number of those sources whose unique free page in $L_{\mathrm{priv}} \subseteq F_s \subseteq F^*$ meets a $c_1^{\mathrm{pair}}$ root (i.e., belongs to $F_{\mathrm{pair}}^*$). Define:
$$D_{\mathrm{hinge}} := \sum_{f \in \mathcal{H}_L} \max(0, n_f - 2) \ge 0, \qquad b_{\mathrm{pair}} := \sum_{f \in \mathcal{H}_L} p_f = |L_{\mathrm{priv}} \cap F_{\mathrm{pair}}^*|, \qquad j_{\mathrm{pair}} := |\{f \in \mathcal{H}_L : p_f \ge 1\}|.$$

**Lemma D2.** *Without modifying a single coloring rule of Vuong's construction:*
1. *(Exact hinge weight identity)* $9y + W_{\mathcal{T}} + y_2 + D_{\mathrm{hinge}} \le 8s + \lambda + b + 2j$.
2. *(Exact counting bounds)* $0 \le D_{\mathrm{hinge}} \le b - j$, $j_{\mathrm{pair}} \le j$, $b_{\mathrm{pair}} \le \min(b, f_{\mathrm{pair}})$,
   $$b_{\mathrm{pair}} \;\ge\; f_{\mathrm{pair}} - (f_s - b) - f_h, \qquad\text{and}\qquad b_{\mathrm{pair}} \;\le\; 2j_{\mathrm{pair}} + D_{\mathrm{hinge}}.$$
3. *(Enhanced marked-packing cover $C_{\mathrm{mark},U}'''$)* There exists a triangle cover $C_{\mathrm{mark},U}''' \subseteq E(G)$ satisfying
   $$|C_{\mathrm{mark},U}'''| + 9\ell + c_1^{\mathrm{pair}} + f_s + f_h - f_{\mathrm{pair}} + j_{\mathrm{pair}} \;\le\; 12k,$$
   equivalently $\tau - 9\eta + c_1^{\mathrm{pair}} + f_s + f_h - f_{\mathrm{pair}} + j_{\mathrm{pair}} \le 3k$.

*Proof.*
1. In Vuong `lem:groups` (`main.tex` L1302–1308), the rule weight assigned to hinge $f \in \mathcal{H}_L$ is $w_f = 3$ if $n_f = 1$ and $w_f = 4$ if $n_f \ge 2$. Checking both cases gives the **exact identity** $w_f = n_f + 2 - \max(0, n_f - 2)$ for all $n_f \ge 1$. Summing over $f \in \mathcal{H}_L$ gives $\sum_f w_f = b + 2j - D_{\mathrm{hinge}}$, sharpening Song eq. (5) by $+D_{\mathrm{hinge}}$ on the LHS.
2. Since $\max(0, n_f - 2) \le n_f - 1$ for all $n_f \ge 1$, summing gives $D_{\mathrm{hinge}} \le b - j$. Since $F_{\mathrm{pair}}^* \subseteq F^* = L_{\mathrm{priv}} \sqcup (F_s \setminus L_{\mathrm{priv}}) \sqcup F_h$, we have $f_{\mathrm{pair}} - b_{\mathrm{pair}} \le (f_s - b) + f_h$. Finally, for each $f$ with $p_f \ge 1$, $p_f \le n_f \le 2 + \max(0, n_f - 2)$, so summing over $\{f : p_f \ge 1\}$ yields $b_{\mathrm{pair}} \le 2j_{\mathrm{pair}} + D_{\mathrm{hinge}}$.
3. Apply Vuong `lem:augmentation` (Lemma 7.2, `def:mark`) to $N = K$ ($n = \ell$) with:
   - Triangle marks $\mathcal{M} = \mathcal{M}_{\mathrm{pair}} \cup F_{\mathrm{nonpair}}^*$, where $\mathcal{M}_{\mathrm{pair}}$ are the $c_1^{\mathrm{pair}}$ roots and $F_{\mathrm{nonpair}}^* = F^* \setminus F_{\mathrm{pair}}^*$ ($|\mathcal{M}| = c_1^{\mathrm{pair}} + f_s + f_h - f_{\mathrm{pair}}$).
   - Tetrahedral marks $\mathcal{U}_{\mathrm{pair}}$ ($|\mathcal{U}_{\mathrm{pair}}| = j_{\mathrm{pair}}$): for each hinge $f \in \mathcal{H}_L$ with $p_f \ge 1$, pick one private source $q_f \in L_{\mathrm{priv}} \cap F_{\mathrm{pair}}^*$ with hinge $f$ and its unique free page $F_{q_f} = T(q_f, x_f)$. The four vertices $V(q_f) \cup \{x_f\}$ form a copy $U_f$ of $K_4$ whose intersection with $E(K)$ is exactly the face $q_f$ (owner of $U_f$). Specify the opposite pair $\{e(q_f), f\}$:
     - Both edges are **red** (hence avoid $E(\mathcal{M}_{\mathrm{pair}}) \subseteq E(O)$).
     - $e(q_f)$ is a distinct selected base whose only page in $F^*$ is $F_{q_f} \in F_{\mathrm{pair}}^*$, so $e(q_f) \notin E(F_{\mathrm{nonpair}}^*)$.
     - $f$ is an unselected red edge outside $E(K)$ (Vuong `main.tex` L1073–1075), and cannot equal any blue side of $F_{\mathrm{nonpair}}^*$, so $f \notin E(\mathcal{M})$.
     - The tetrahedra $\{U_f\}$ are pairwise edge-disjoint: their $q_f$-edges come from distinct sources in $Q$, their free blue sides come from distinct pages in the matching $L$, and their hinges $f$ are distinct.
     - Hence every clause of Vuong `Definition 7.1` holds (and a triangle mark automatically shares $\le 1$ edge with each $U_f$, since sharing 2 edges would force a face containing a specified edge).
   Thus $\beta = |\mathcal{M}| + |\mathcal{U}_{\mathrm{pair}}| = c_1^{\mathrm{pair}} + f_s + f_h - f_{\mathrm{pair}} + j_{\mathrm{pair}}$, and Vuong `lem:augmentation` yields the stated inequality. $\square$

### 4.3 Bonus Corollary (`C_reg_b2_tpair` & `u = 0` Regime `610/229`)

Since the $c_1^{\mathrm{pair}}$ roots met by $F_{\mathrm{tpair}}^*$ are untouched by all of $P$, they are completely disjoint from the paired roots touched by $M_2 \subseteq P_2 \subseteq P$ and $Q_{\mathrm{link}} \subseteq Q$. Replacing those $t_{\mathrm{pair}}$ non-link sources by their pages in $F_{\mathrm{tpair}}^*$ yields a valid packing $Q'_{\mathrm{link}}$ touching $u + t_{\mathrm{pair}}$ paired roots whose unpaired ends remain disjoint from those of $M_2$ (by Song Theorem 5.1's Hall argument). Thus Song Theorem 5.1 gives $|C_{\mathrm{reg}}| + a + u + b_2 + t_{\mathrm{pair}} \le 3k$, which together with Lemmas D1–D2 lowers the unrestricted $u = 0$ regime to **`610/229`** ($\approx 2.6637554585$).

---

## 5. Exact Integer Farkas Proofs (All 5 Theorems)

Every theorem is certified over $\mathbb{Q}$ in `certs/unconditional_below_8_3_cert.json` (SymPy exact diff $= 0$) and independently re-verified over `fractions.Fraction` by `certs/verify_proof_independently.py` (exit code `0`).

### 5.1 Theorem 1 (PRIMARY — `155*tau(G) + 6*c_Delta(G) <= 413*nu(G)`)

Exact nonnegative integer multipliers on the 16 active inequality rows (`mu` $= \mu_{\mathrm{all}}$):

| Inequality Row | $M$ | Inequality Row | $M$ |
| --- | ---: | --- | ---: |
| `C_res` | `51` | `C_mark_ppp` | `1` |
| `C_res_star_2fs3fh` | `1` | `C_mark_ppp_U` | `4` |
| `C_col_unmerged_joint` | `6` | `p2_le_b2_plus_a2` | `5` |
| `C_reg_joint` | `24` | `b_pair_ge_fpair_minus_nonL` | `2` |
| `C_reg_b2` | `5` | `b_pair_le_2jpair_plus_D` | `2` |
| `C_reg_tpair` | `3` | `b_le_lam` | `1` |
| `C_page` | `3` | `lam_le_fs` | `1` |
| `C_mark` | `15` | `tpair_ge_fpair_minus_u` | `3` |

with exact equality multipliers: `k_partition: 5`, `paired_root_touch_split: -5`, `a1_a2_eq_u_all: -5`, `residual_partition: 5`, `wing_hit_balance: 5`, `greedy_group_partition: 3`.

All auxiliary terms cancel identically, leaving:
$$155\,\tau + 35\,\eta + 9\,y_2 + 3\,y_3 + 3\,y_4 + 3\,y_5 + 15\,c_3 + 5\,p_0 + 4\,D_{\mathrm{hinge}} \;\le\; 413\,\nu.$$
Retaining Song's $+1$ constant-coloring unit per triangle cluster inside `6 * C_col_unmerged_joint` and dropping the nonnegative slack terms yields:
$$\mathbf{155\,\tau(G) + 6\,c_\Delta(G) \;\le\; 413\,\nu(G)} \quad\Longrightarrow\quad \mathbf{\frac{\tau(G)}{\nu(G)} \;\le\; \frac{413}{155} \approx 2.6645161290 < \frac{8}{3}.}$$
Check: $3 \times 413 = 1239 < 1240 = 8 \times 155$ (gap $1/465$).

### 5.2 Theorem 1b (`182*tau(G) + 7*c_Delta(G) <= 485*nu(G)`)

`60*C_res + 1*C_res_star_2fs3fh + 7*C_col_unmerged_joint + 28*C_reg_joint + 5*C_reg_b2 + 5*C_reg_tpair + 4*C_page + 18*C_mark + 5*C_mark_ppp + 5*p2_le_b2_plus_a2 + 3*b_le_lam + 3*lam_le_fs + 5*tpair_ge_fpair_minus_u` (eq multipliers `k_partition: 5, paired_root_touch_split: -5, a1_a2_eq_u_all: -5, residual_partition: 5, wing_hit_balance: 5, greedy_group_partition: 3`) leaves slacks `47*eta + 10*y2 + 3*y3 + 3*y4 + 3*y5 + 18*c3 + 2*fh + 5*p0` ($3 \times 485 = 1455 < 1456 = 8 \times 182$, gap $1/546$).

### 5.3 Certified Ladder & Ablation Summary

| Variant / Theorem | Exact Bound | Decimal | Gap $< 8/3$ | Cluster Inequality |
| --- | :---: | :---: | :---: | --- |
| Ablation 1: Baseline (no B1–C1, no D1–D2) | `8/3` | `2.6666666667` | `0` | `27*tau + c_Delta <= 72*nu` |
| Ablation 2: Baseline + D1 + D2 + b2tpair (no B1–C1) | `8/3` | `2.6666666667` | `0` | `27*tau + c_Delta <= 72*nu` |
| Legacy 4-degenerate (`\|I\| >= u_Bh/5`) | `8530/3199` | `2.6664582682` | `2/9597` | `6398*tau + 238*c_Delta <= 17060*nu` |
| Theorem 4: Separate Pure-König | `2213/830` | `2.6662650602` | `1/2490` | `830*tau + 31*c_Delta <= 2213*nu` |
| Theorem 3: Separate Model B | `3058/1147` | `2.6660854403` | `2/3441` | `1147*tau + 43*c_Delta <= 3058*nu` |
| Theorem 2: Joint-König only (Lemma C1) | `845/317` | `2.6656151420` | `1/951` | `317*tau + 12*c_Delta <= 845*nu` |
| Theorem 1b: Joint-König + Lemma D1 | `485/182` | `2.6648351648` | `1/546` | `182*tau + 7*c_Delta <= 485*nu` |
| **Theorem 1: Joint-König + D1 + D2 (PRIMARY)** | **`413/155`** | **`2.6645161290`** | **`1/465`** | **`155*tau + 6*c_Delta <= 413*nu`** |
| Variant: `u = 0` unrestricted + D1 + D2 + b2tpair | `610/229` | `2.6637554585` | `2/687` | — |
| Song regime: `u = u_all = 0, m = p` | `149/56` | `2.6607142857` | `1/168` | — |

---

## 6. Computational Audit Summary

- **`certs/verify_proof_independently.py` (zero-dependency Python stdlib):** Exit `0`, `VERIFIED_OK`. Verifies all 6 SHA-256 digests, `artifacts/certificates/` byte-identity, both ablations (`8/3`), and all 5 theorems over `Fraction`.
- **`audit/baseline_audit_report.json`:** `PASS_ZERO_VIOLATIONS`. Table 3 (7/7), Tier 1 (13/13), Tier 2 (520 global lex-max graphs, `attempts = 719`, `n_u_pos = 89`, `n_p2_pos = 33`, `n_eta_zero = 432`, `n_color_verified_exact_2n = 200`, `lemma_d1_violations = 0`, `lemma_d2_violations = 0`, `min_413_155_slack = 97`, `n_sharp_lem52_violations = 0`, `min_bridge_317_slack = 211`).
- **`experiments/exp_01_lemma35_u_coupling/uB_geometry_bell_cert.json`:** Lemma B1 `Bell(7) = 877` (`non_II_b_2_count = 0`); Lemma B2 `t = 3` `Bell(8) = 4,140` (`nu_le_4_count = 0`, 3-for-2 witness verified); run with `python3 -W error` (0 warnings).
- **`audit/uB_flip_theorem_audit.json`:** `PASS_ZERO_VIOLATIONS`. Joint $M_0 \sqcup M_1$ flip (`joint_M0_1_M1_1_20v`: `mu_0=1, mu_1=1, mu_all=2, lemma_c1=True, 22/27`); all 4 Lemma C1 hostile attachments (`true_nu=8>7`); 7 separate $M_B$ flips (`single_c4_11v` confirmed global lex-max `(5,2,3,3)`); 4 weight-3 rules (`missed=0`); exact $2^{11}$ coloring test; and **2 Lemma D2 constructive gadgets**: `j_pair_gadget_11v` (`b=1, j=1, fpair=1, b_pair=1, j_pair=1, lemma_d2_marks_valid=True, exact_2n_coloring_valid=True`) and `D_hinge_gadget_20v` (`b=3, j=1, D_hinge=1, exact_hinge_weight=4==4`).
- **`formal/tuza_lean4/` (Lean 4 `v4.37.1`, Lake `5.0.0`, zero Mathlib, `-DwarningAsError=true`):** `lake build && lake env lean AxiomAudit.lean` exits `0` with `0` warnings, `0` `sorry`/`admit`/`native_decide`/custom axioms. `65` top-level theorems across 5 modules (`FarkasLadder`, `LemmaB1B2_Geometry`, `LemmaD1_P2Matching`, `LemmaD2_HingesAndMarks`, `LemmaB0C1_JointKonig`); `46` major declarations audited via `#print axioms` (`6` axiom-free; all others use only `propext`, `Classical.choice`, `Quot.sound`). Audit record: `audit/lean4_formal_audit.json` (SHA-256: `49737a51acec74e62dc1e46b5f91046156d0ac8807aad6323f26c099f5a96944`).
- **LaTeX preprint:** [tuza_413_155_preprint.tex](tuza_413_155_preprint.tex) contains the publication-ready `amsart` manuscript (including Section 6 on Lean 4 verification and Declaration of AI assistance).
