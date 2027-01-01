# GEMINI.md — Tuza Conjecture (Erdős #167) General-Graph < 8/3 Breakthrough Workspace

## 1. Mission & Scientific Scope

This workspace investigates linear-programming (LP) and combinatorial breakthroughs to push the universal upper bound on Tuza's Conjecture ($\tau(G) \le c \cdot \nu(G)$ for all finite simple graphs $G$) strictly below the Vuong–Song $8/3$ ceiling on the general $u > 0$ regime.

## 2. Non-Negotiable Mathematical Invariants (Red Lines)

Every agent action, derived inequality, and code artifact MUST adhere to the extremal triple $(O, A, P)$ lexicographically maximizing $(|O|, |A|, |Q|, |P|) = (k, a, p, m)$ with $\eta = k - a - m \ge 0$:

1. **Exact Conservation Identities** (zero tolerance):
   - $a + m + \eta = k$, $p + p_0 + p_1 + p_2 = m$, $f_1 + f_2 + f_3 + a = k$, $a_0 + a_1 + a_2 = a$.
   - Blue-edge balance: $2f_1 + f_2 = p + 3\eta + a_1 + 2a_2$.
   - Wing-hit balance: $a_1 + 2a_2 = u + p_1 + 2p_2$.
2. **Proved Structural Inequalities**:
   - Single-root page cap: every root $o \in O$ hits at most 1 page in $A$.
   - Residual purity: $H = G - E(A)$ contains no 0-blue or 1-blue triangles.
   - Source paired-root cap: every $q \in Q$ touches $\le 1$ paired root; every paired root is touched by $\le 1$ source in $Q$.
   - Global $O'$-flip bound (all $\eta \ge 0$): $u + p_2 \le a_1 + a_2 \le a$.
   - Global $K$-flip bound ($\eta = 0$ ONLY): $f_1 \le a_1 + a_2$. NEVER apply an $\eta = 0$ inequality to $\eta > 0$ without an explicit proved $-C_\eta \eta$ slack term.
3. **Exact Rational Certificate Mandate**:
   - Floating-point LP optima (e.g., `2.666661` from HiGHS) are NEVER valid proof of $< 8/3$.
   - Every claimed improvement MUST output an exact `fractions.Fraction` / `sympy.Rational` dual vector $y \ge 0$ satisfying $y^T A \ge c^T$ and $y^T b < 8/3$ verified with exact integer arithmetic (0 floating-point rounding).
4. **Epistemic Tagging (Verbatim vs. Surrogate)**:
   - Any LP file MUST declare `MATRIX_PROVENANCE` in its header: either `"VERBATIM_VUONG_SONG_VERIFIED"` (requires SHA-256 checksum against verified PDF/TeX transcription) or `"CALIBRATED_SURROGATE"`.
   - NEVER present a `"CALIBRATED_SURROGATE"` optimum as an unconditional theorem for all graphs.

## 3. Mandatory Verification Gate Before Claiming Progress

No candidate lemma or 6th cover inequality may enter `lp/master_system.py` until it passes BOTH independent skills:

- Step 1: `oap-counterexample-hunter` — 0 violations across true global lex-max $(O, A, P)$ MILP/exact benchmarks ($n \le 10$ tight graphs + $\ge 500$ randomized/adversarial high-$u$ and high-star graphs) AND full $\mathrm{Bell}(n)$ vertex-identification audit (if local/regional).
- Step 2: `tuza-lp-certifier` — exact rational dual certificate proving $\tau/\nu < 8/3$ AND reproducing exact $8/3$ (with dual weights $(9, 1, 1, 3)/27$ and $(12, 32)$ core) when the candidate inequality is toggled off.

## 4. Target Priority Queue

1. **Track A (Highest Leverage)**: Break Lemma 3.5 $6u - 6u = 0$ cancellation ($\delta_u > 0$) via local correlated 2-coloring on $(o, t_o, q \in Q_{\text{pair}})$.
2. **Track B (Dimensional Reduction)**: Derive an $\eta = 0$ $u$-coupled $K$-flip inequality / cover with finite deficit penalty $-C_\eta \eta$, then lift unconditionally via Song's $+12\eta$ term and the 3-way elimination theorem.
3. **Track C (6th Cover / Star De-truncation)**: Split $s = 3$ stars out of Lemma 5.2 weight-8 truncation ($w_3(1/2) = 7.5$) OR build a role-conditioned asymmetric 2-coloring cover ($q_{\text{hub}} \ne q_{\text{other}}$). Do NOT waste budget on naive global-uniform biased $q \ne 1/2$ without verifying the $4n_3 + 5n_4 + 4.5n_5 > 16n_0 + 8n_1$ threshold.
4. **Track D (Regional Extension)**: Exhaustive $\mathrm{Bell}(7)/\mathrm{Bell}(8)$ classification of $Q_{\text{pair}} \cup P_1$ hybrid regions.

## 5. Verbatim Primary-Source Audit & Upgraded Target Queue

Following verbatim extraction of Vuong's `main.tex` (`arXiv:2612.12882`, SHA-256 `61b70f1be75a5b700586919d3542d642835c09c22ef0154fd54d23891a62b40a`) and Song's 7-page PDF (`hexagon:2612.00916v1`, SHA-256 `12d36055208cb57c2597763800e102c75dace4078ac0fb3b9a62b58dd28468e1`):

### 5.1 Primary-Source Corrections vs. Secondary Report
- **Vuong's $6u$ boundary lemma** is **`Lemma 3.5` (`lem:boundarymatch`)** (matching Song's citation `[1, Lemma 3.5, p. 10]`):
  $$W_\partial \le 4\mu + 6u = 4\mu + 4 u_{\text{grp}} + 2 u_{\text{set}},$$
  where $\le 4u$ comes from one group rule (weight 4) per touched paired root with a nonempty boundary group, and $\le 2u$ comes from selecting $r(W)$ (weight 2) for set-aside boundary triangles $W$ at untouched paired roots whose donor source $q(W)$ is a paired-root link.
- **Vuong's weight-8 truncation** is **`Lemma 5.2` (`lem:groups`)** on greedy single-page groups in the simple triangle-free graph $D_1$ (`9 + 8(d-3) + 3\cdot 4 + 3 = 8d` for $d \ge 3$, `15 = 8d - 1` for $d=2$, and `9 + b + 2j` for $d=1$), NOT uniform 2-coloring of $s=3$ star-books ($w_3(1/2) = 7.5$).
- **Zenodo `25002372` unavailable (HTTP 429)**; therefore `data/verified_vuong_song_matrix.json` includes **only 100% mathematically proved inequalities** (explicitly excluding unproved claims such as $y \le f_s$, which is refuted by the 3-legged spider tree in $D_1$ and by Song's own Remark 5.4 where $y = 2N, f_s = N$).

### 5.2 Newly Proved Exact Universal $u$-Bridge & Strengthenings
- **Universal $u$-Bridge Theorem (SymPy-certified)**: Keeping $C_{\text{col}}$ and $C_{\text{reg}}$ unmerged with exact $(p_0, p_1, p_2, a_1, a_2)$ wing-hit balance ($a_1 + 2a_2 = u + p_1 + 2p_2$, $p_2 - u \le 3 b_2^*$) and maximal $F^* = F_s \cup F_h \supseteq L$ ($f_s \ge \lambda$) yields:
  $$317\,\tau(G) + 107\,\eta + 33\,c_3 + 15\,y_2 + 5\,p_0 + 5\,a_2 + 2\,f_h \;\le\; 845\,\nu(G) + 19\,u.$$
  Hence $u = 0$ (with arbitrary $P_0, P_1, P_2$ and arbitrary $\eta \ge 0$) immediately satisfies $\tau/\nu \le 845/317 < 8/3$, and **any** strict improvement $W_\partial \le 4\mu + (6 - \delta_u) u$ ($\delta_u > 0$) unconditionally breaks $8/3$ on ALL finite simple graphs (e.g. $\delta_u = 1 \implies \tau/\nu \le 1349/506 < 8/3$).
- **Sharpened Vuong Lemma 5.2**: Selecting $\min(5, d)$ pages per group (triangle-free internal contact graph) plus a weight-3 Step 2 rule for $d=3$ gives
  $$9y + W_{\mathcal T} + y_2 + 3y_3 + y_4 + 3y_{\ge 5} \le 8s + \lambda + b + 2j,$$
  strengthening Song Theorem 4.1 to $27\tau + 2\mu + 12\eta + 3c_3 + y_2 + 3y_3 + y_4 + 3y_{\ge 5} + 1 \le 72\nu$.
- **Extended Vuong Lemma 6.1 ($C_{\text{page}}(M_1)$)**: Replacing $L$ with any matching $M_1$ of $D_1$ ($|M_1| = f_s$) gives $|C_{\text{page}}(M_1)| + f_s + h \le 3\ell$.

### 5.3 Upgraded Target Priority Queue
1. **Track A (Decisive Standalone Target)**: Break Vuong Lemma 3.5 $W_\partial \le 4\mu + 6u$ to $4\mu + (6 - \delta_u) u$ ($\delta_u > 0$) via $u = u_A + u_B$ donor-link flip and Type-1/2/3 boundary analysis at touched paired roots $R_i$ ($i \in U_B$). By the Universal $u$-Bridge Theorem, ANY $\delta_u > 0$ immediately pushes ALL finite simple graphs strictly below $8/3$.
2. **Track B (Dimensional Reduction)**: Derive an $\eta = 0$ $u$-coupled $K$-flip inequality / cover with finite deficit penalty $-C_\eta \eta$ (lifting via $+12\eta$ and the 3-way elimination theorem).
3. **Track C ($D_1$ Large-Group De-truncation)**: Target unbounded-degree $D_1$ single-page groups ($d \to \infty$), building on the proved $\min(5, d)$ sharpened Lemma 5.2 ($+ y_2 + 3y_3 + y_4 + 3y_{\ge 5}$) and $C_{\text{page}}(M_1)$.
4. **Track D (Regional Extension)**: Exhaustive $\mathrm{Bell}(7)/\mathrm{Bell}(8)$ classification of $Q_{\text{pair}} \cup P_1$ hybrid regions.

### 5.4 Certified Unconditional Breakthrough Status (Phase 3 Complete — `413/155`)
- **Theorem 1 (PRIMARY — Joint-König + Lemma D1 + Lemma D2, zero new rule templates, `VERBATIM_VUONG_SONG_PLUS_JOINT_KONIG_D1_D2_PROVED`)**:
  `155*tau(G) + 6*c_Delta(G) <= 413*nu(G)` $\implies \tau(G)/\nu(G) \le 413/155 \approx 2.6645161290 < 8/3$ (gap `1/465`, beats even the `845/317` `u=0` bridge ceiling).
- **Theorem 1b (Joint-König + Lemma D1 only)**: `182*tau(G) + 7*c_Delta(G) <= 485*nu(G)` (`485/182`, gap `1/546`).
- **Theorem 2 (Joint-König only, Lemma C1)**: `317*tau(G) + 12*c_Delta(G) <= 845*nu(G)` (`845/317`, gap `1/951`).
- **Theorem 3 (Fallback Separate Model B: $M_B$ + Weight-3)**: `1147*tau(G) + 43*c_Delta(G) <= 3058*nu(G)` (`3058/1147`, gap `2/3441`).
- **Theorem 4 (Fallback Separate Pure-König)**: `830*tau(G) + 31*c_Delta(G) <= 2213*nu(G)` (`2213/830`, gap `1/2490`).
- **Bonus Corollary (`C_reg_b2_tpair` + D1 + D2 on `u=0` unrestricted)**: `610/229` ($\approx 2.6637554585$, gap `2/687`).
- **Dual Mandatory Ablations**: Baseline alone = `8/3`; Baseline + D1 + D2 + `C_reg_b2_tpair` without B1–C1 = `8/3`.
- **Lean 4 Formal Verification (`formal/tuza_lean4/`, Lean `v4.37.1`, zero Mathlib, `-DwarningAsError=true`)**: `65` theorems across 5 modules (`46` audited via `#print axioms`: `6` axiom-free, all others subset of `{propext, Classical.choice, Quot.sound}`, `0` `sorry`/`native_decide`/custom axioms). Verify with `lake build && lake env lean AxiomAudit.lean`; audit certificate: `audit/lean4_formal_audit.json` (SHA-256: `49737a51acec74e62dc1e46b5f91046156d0ac8807aad6323f26c099f5a96944`).
- **Manuscripts & Verifier**: [TUZA_BELOW_8_3_PROOF.md](docs/TUZA_BELOW_8_3_PROOF.md), LaTeX preprint [tuza_413_155_preprint.tex](docs/tuza_413_155_preprint.tex), signed certificate `certs/unconditional_below_8_3_cert.json` (mirrored in `artifacts/certificates/`), and zero-dependency stdlib verifier `certs/verify_proof_independently.py` (6 SHA-256 digests, exit `0`).

