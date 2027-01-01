# Breaking the $8/3$ Barrier Unconditionally for Tuza's Conjecture

## The $365/137$ Theorem (and Zero-New-Rule $413/155$), Joint-König Flip, Lemma D3, Exact Integer Cluster Inequalities, and Machine-Verified Certificates

**Archive DOI (Zenodo):** [`10.5281/zenodo.25836122`](https://doi.org/10.5281/zenodo.25836122) (`v1.0.0` minted; `v1.1.0` upgrades the primary bound from `413/155` to `365/137`; `v2.1.0` adds the Song-Thm-5.1-free `3895/1461` theorem; `v2.1.1` fixes Vuong Sec. 3 numbering, adds bit-for-bit deterministic arXiv tarball, full ablation & canonical core-row verification, C++17 `3895/1461` checks, and hardened Lean 4 checks).

**Main Results (Unconditional for ALL finite simple graphs $G$):**

1. **Theorem 1 (`v1.1.0` PRIMARY — Joint-König $M_{\mathrm{all}} +$ Lemma D1 $+$ Lemma D2 $+$ Lemma D3):**
   Every finite simple graph $G$ satisfies
   $$411\,\tau(G) + 4\,c_\Delta(G) \;\le\; 1095\,\nu(G),$$
   and hence
   $$\tau(G) \;\le\; \frac{365}{137}\,\nu(G) \;\approx\; 2.6642335766\,\nu(G) \;<\; \frac{8}{3}\,\nu(G), \qquad \text{gap} = \frac{8}{3} - \frac{365}{137} = \frac{1}{411} \approx 2.4331 \times 10^{-3}.$$

2. **Theorem 1c (`v2.1.0` Song-Thm-5.1-Free, zero $\mathrm{Bell}(8)$ six-face dependency):**
   Dropping Song's computer-assisted Theorem 5.1 (`C_reg_b2`), `C_reg_b2_tpair`, `C_res_star_h2fs`, `p2_le_b2_plus_a2`, and `b2` completely still yields
   $$1461\,\tau(G) + 15\,c_\Delta(G) \;\le\; 3895\,\nu(G), \qquad \frac{\tau(G)}{\nu(G)} \le \frac{3895}{1461} \approx 2.6659822040 < \frac{8}{3} \quad \Bigl(\text{gap } \frac{1}{1461}\Bigr).$$

3. **Theorem 1a (`v1.0.0` — Joint-König $M_{\mathrm{all}} +$ Lemma D1 $+$ Lemma D2, ZERO new rule templates):**
   $$155\,\tau(G) + 6\,c_\Delta(G) \;\le\; 413\,\nu(G), \qquad \frac{\tau(G)}{\nu(G)} \le \frac{413}{155} \approx 2.6645161290 < \frac{8}{3} \quad \Bigl(\text{gap } \frac{1}{465}\Bigr).$$

4. **Theorem 1b (Joint-König $M_{\mathrm{all}} +$ Lemma D1 only, 0 extra variables):**
   $$182\,\tau(G) + 7\,c_\Delta(G) \;\le\; 485\,\nu(G), \qquad \frac{\tau(G)}{\nu(G)} \le \frac{485}{182} \approx 2.6648351648 < \frac{8}{3} \quad \Bigl(\text{gap } \frac{1}{546}\Bigr).$$

5. **Theorem 2 (Joint-König $M_{\mathrm{all}}$ only — Lemma C1):**
   $$317\,\tau(G) + 12\,c_\Delta(G) \;\le\; 845\,\nu(G), \qquad \frac{\tau(G)}{\nu(G)} \le \frac{845}{317} \approx 2.6656151420 < \frac{8}{3} \quad \Bigl(\text{gap } \frac{1}{951}\Bigr).$$

6. **Independent Fallback Theorems (Separate $M_B$ Flip, Independent of $M_0 \sqcup M_1$):**
   - **Theorem 3 (Separate Model B: König $M_B$ + Weight-3 Boundary Rules):**
     $$1147\,\tau(G) + 43\,c_\Delta(G) \;\le\; 3058\,\nu(G), \qquad \frac{\tau(G)}{\nu(G)} \le \frac{3058}{1147} \approx 2.6660854403 < \frac{8}{3} \quad \Bigl(\text{gap } \frac{2}{3441}\Bigr).$$
   - **Theorem 4 (Separate Pure-König, Zero New Rule Templates):**
     $$830\,\tau(G) + 31\,c_\Delta(G) \;\le\; 2213\,\nu(G), \qquad \frac{\tau(G)}{\nu(G)} \le \frac{2213}{830} \approx 2.6662650602 < \frac{8}{3} \quad \Bigl(\text{gap } \frac{1}{2490}\Bigr).$$

7. **Bonus Corollary (`C_reg_b2_tpair` + $u = 0$ Unrestricted Regime):**
   Combining Song Theorem 5.1 with $F_{\mathrm{tpair}}^*$ gives $|C_{\mathrm{reg}}| + a + u + b_2 + t_{\mathrm{pair}} \le 3k$, which together with Lemmas D1–D3 lowers the unrestricted $u = 0$ regime (arbitrary $\eta \ge 0$, $P_0, P_1, P_2$) to **`269/101`** ($101\,\tau(G) + c_\Delta(G) \le 269\,\nu(G)$, $\approx 2.6633663366$, gap `1/303`), improving `v1.0.0`'s `610/229` (`229*tau + 9*c_Delta <= 610*nu`).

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

1. **Zenodo unavailable (HTTP 429):** Song's companion archive `doi:10.5281/zenodo.25002372` returned `HTTP 429 Too Many Requests`. We make zero reliance on uninspected external code; every baseline row is independently proved from Vuong `main.tex` and Song `2612.00916v1.pdf`. Our own repository is permanently archived at `10.5281/zenodo.25836122`.
2. **Lemma numbering:** Vuong's Section 3 numbering is **`Lemma 3.3` (`simp:spine`)**, **`Lemma 3.4` (`lem:donor`)**, and **`Lemma 3.5` (`lem:boundarymatch`)** (matching Song's citation `[1, Lemma 3.5, p. 10]`). Vuong's weight-8 truncation on greedy groups in $D_1$ is **`Lemma 5.2` (`lem:groups`)**.
3. **Exclusion of unproved $y \le f_s$:** False on general simple triangle-free graphs $D_1$ (3-legged spider tree: $y = 4, \lambda = 3, s = 6, f_s = 3$; Song Remark 5.4: $y = 2N > N = f_s$) and **strictly excluded**; only $\lambda \le f_s$ is used.
4. **Refutation of linear $\eta$-lift of Song Proposition 5.2(b):** `fs + fh <= u_all + fpair + C * eta` is **false** for every finite constant $C$ (Section 4.5 below; proved analytically for all $M \ge 2$ in `tuza_413_155_preprint.tex` Proposition `prop:nonlift`).
5. **Dual mandatory ablation:** Both (a) unmodified `verified_vuong_song_matrix.json` and (b) `verified_vuong_song_matrix.json + D1 + D2 + D3 + C_reg_b2_tpair` **without** Lemma B1–C1 stay at exact `8/3`, proving Lemma B1–C1 is indispensable.

---

## 2. Extremal Setup and Baseline Verbatim LP System

Fix a finite simple graph $G = (V, E)$ with $k = \nu(G) > 0$. Choose Vuong's admissible triple $(O, A, P)$ maximizing $(|O|, |A|, |Q|, |P|) = (k, a, p, m)$ lexicographically, denoted **(E1)**–**(E4)**. Construct $F^* = F_s \cup F_h$ in **two stages**: first extend $L$ to a maximal matching $F_s$ in $D_1$, then extend $F_s$ to an inclusion-maximal packing $F^* = F_s \cup F_h$ of pairwise edge-disjoint free pages; this simultaneously ensures both $C_{\mathrm{res},1}^*$ (`2*fs + 3*fh`) and $C_{\mathrm{res},2}^*$ (`h + 2*fs`, used only in Theorem 8). All 8 exact equalities, auxiliary bounds, and 10 unmerged cover rows match `docs/tuza_413_155_preprint.tex` Section 2 and `data/verified_vuong_song_matrix.json` verbatim.

---

## 3. Structural Lemmas B1, B0, B2, C1, and Theorem C1 (Joint-König)

Full self-contained proofs appear verbatim in `docs/tuza_413_155_preprint.tex` Section 3:
- **Lemma B1:** Subcase II-b-2 uniqueness and $|X(q_1)| = 1$ (machine cross-check: `Bell(7) = 877`, 0 exceptions; Lean 4 symbolic universal-type proof).
- **Theorem B0:** Every component of $G_{OQ}$ containing a paired root is a simple tree with no other paired root.
- **Lemma B2:** Unique unbranched $Q$-path of length $t \ge 4$ (`Bell(8) = 4,140`, 0 exceptions; `t = 3` symbolic Lean 4 proof).
- **Lemma C1:** Zero collision between $M_0$ and $M_1$ in the full bipartite multigraph $H_{\mathrm{all}}$.
- **Theorem C1:** $|C_{\mathrm{reg}}^{\mathrm{joint}}| + a + u + \mu_{\mathrm{all}} \le 3k$ and $W_\partial^{\mathrm{joint}} \le 4\mu_{\mathrm{all}} + 4u$ (including Vuong Lemma 3.4 distinct-$e_b$ 4-for-3 exclusion for $j \neq j' \in M_0$).

---

## 4. Tightening Lemmas D1, D2, D3, and Non-Liftability of Song Prop. 5.2(b)

### 4.1 Lemma D1 ($p_2 \le b_2 + a_2$)
Every component $C$ of the loopless max-degree-$2$ multigraph $G_{P_2}$ satisfies $e_C - \nu_C \le v_{2,C}$; summing gives $p_2 \le b_2 + a_2$.

### 4.2 Lemma D2 ($D_{\mathrm{hinge}}$ and $\mathcal{U}_{\mathrm{pair}}$)
For each $f \in \mathcal{H}_L$, let $n_f \ge 1$ count private sources in $L_{\mathrm{priv}}$ with hinge $f$ and $p_f \le n_f$ count those in $F_{\mathrm{pair}}^*$:
- $D_{\mathrm{hinge}} := \sum_f \max(0, n_f - 2)$, $b_{\mathrm{pair}} := \sum_f p_f$, $j_{\mathrm{pair}} := |\{f : p_f \ge 1\}|$.
- $9y + W_{\mathcal{T}} + y_2 + D_{\mathrm{hinge}} \le 8s + \lambda + b + 2j$.
- $0 \le D_{\mathrm{hinge}} \le b - j$, $j_{\mathrm{pair}} \le j$, $b_{\mathrm{pair}} \le \min(b, f_{\mathrm{pair}})$, $b_{\mathrm{pair}} \ge f_{\mathrm{pair}} - (f_s - b) - f_h$, $b_{\mathrm{pair}} \le 2j_{\mathrm{pair}} + D_{\mathrm{hinge}}$.
- $|C_{\mathrm{mark},U}'''| + 9\ell + c_1^{\mathrm{pair}} + f_s + f_h - f_{\mathrm{pair}} + j_{\mathrm{pair}} \le 12k$ (Vuong Def. 7.1 + Lem. 7.2).

### 4.3 Bonus Corollary (`C_reg_b2_tpair` & `u = 0` Regime)
Song Theorem 5.1 gives $|C_{\mathrm{reg}}| + a + u + b_2 + t_{\mathrm{pair}} \le 3k$, which lowers the unrestricted $u = 0$ regime to **`610/229`** (with D1–D2) and **`269/101`** (`101*tau + c_Delta <= 269*nu`, with D1–D3).

### 4.4 Lemma D3 (Exact $15/32$ Firing Probability for $n_f = 2$ Hinges & Strict Weight-$32$ Averaging)
Partition $\mathcal{H}_L$ by multiplicity $n_f$ into $j_1 = |\{n_f = 1\}|$, $j_2 = |\{n_f = 2\}|$, and $j_{\ge 3} = |\{n_f \ge 3\}|$:
1. **Exact partitions:** $j_1 + j_2 + j_{\ge 3} = j$, $j_1 + 2j_2 + 2j_{\ge 3} + D_{\mathrm{hinge}} = b$, and $j_{\ge 3} \le D_{\mathrm{hinge}}$.
2. **Exact weight-$32$ rule for $n_f = 2$:** Replace Vuong's weight-$4$ rule (``select $f = zx$ when $\chi(z) = \chi(x)$'') by ``select $f = zx$ when $\chi(z) = \chi(x)$ and at least one vertex in $u_1 v_1 \cup u_2 v_2$ has color opposite to $\chi(z)$.'' Since $r = |\{u_1, v_1, u_2, v_2\}| \le 4$ is disjoint from $\{z, x\}$:
   - Covers all 4 one-gate check triangles on $f$.
   - Does not fire on either constant coloring $\chi \equiv 0, 1$ (preserving Song Lemma 3.1).
   - Fires with probability $\frac{1}{2}(1 - 2^{-r}) \le \frac{15}{32} = \frac{3.75}{8}$ (in 32-units: `12` for $r=2$, `14` for $r=3$, `15` for $r=4$; all axiom-free `decide` proofs in Lean 4!).
3. **Weight-$32$ sum & strict averaging:** Summing $w_{32}(n_f) + 4\max(0, n_f - 2) + \mathbf{1}_{n_f = 2} \le 4n_f + 8$ (equality at $r = 4$; $14 < 15$ when $r = 3$, $12 < 15$ when $r = 2$) gives $\sum_f w_{32}(n_f) \le 4b + 8j - 4D_{\mathrm{hinge}} - j_2$. Since $32 N \tau(G) + 32 \le N W_{32}$ for $N = 2^{|V|} > 0$, integrality yields $32\tau(G) + 1 \le W_{32}$, i.e.,
   $$32\tau + 1 + 32h + 36y + 4y_2 + 4D_{\mathrm{hinge}} + j_2 - 48a - 48p - 16\mu_{\mathrm{all}} - 16u - 4\lambda - 4b - 8j \;\le\; 48k.$$

### 4.5 Disproof of Linear $\eta$-Lift of Song Proposition 5.2(b)
`fs + fh <= u_all + fpair + C * eta` is **false** for every finite constant $C \ge 0$. Attaching the $2$-root module $(R_1 = uac, R_2 = vcd, q_1 = vau, q_2 = udc, F_1 = vac)$ onto each free blue edge $(i, i+1)$ of a base chain of $M \ge 2$ roots and $M - 1$ sources yields the **Star-chain($M$)** family with $k = 3M, a = 0, m = p = 3M - 1, \eta = 1, u_{\mathrm{all}} = f_{\mathrm{pair}} = 0, f_s = M$, so $(f_s + f_h - u_{\mathrm{all}} - f_{\mathrm{pair}})/\eta = M \to \infty$. Exact global lex-max verification in `experiments/exp_05_prop52b_nonliftability/prop52b_nonliftability_cert.json`:
- `Tree-glued` (`n=16, |E|=35, |T|=28`): `k=9, a=0, m=8, p=8, eta=1, fs=4, fh=0, u_all=0, fpair=0 -> diff=4`.
- `Star-chain M=2` (`n=11, |E|=23, |T|=17`): `k=6, a=0, m=5, p=5, eta=1, fs=2, fh=0, u_all=0, fpair=0 -> diff=2`.
- `Star-chain M=3` (`n=16, |E|=35, |T|=26`): `k=9, a=0, m=8, p=8, eta=1, fs=3, fh=0, u_all=0, fpair=0 -> diff=3`.
- Canonical `Star-chain(M)` structure verified for `M = 2..10`.

---

## 5. Exact Integer Farkas Proofs

### 5.1 Theorem 1 (`v1.1.0` PRIMARY — `411*tau(G) + 4*c_Delta(G) <= 1095*nu(G)`)

Exact nonnegative integer multipliers (`C_col^(32)` multiplier `4` equals `16` in 8-units):

| Inequality Row | $M$ | Inequality Row | $M$ |
| --- | ---: | --- | ---: |
| `C_res` | `135` | `C_mark_ppp` | `7` |
| `C_res_star_2fs3fh` | `3` | `C_mark_ppp_U` | `4` |
| `C_col^(32)` (Lemma D3, `= 16` in 8-units) | `4` | `p2_le_b2_plus_a2` | `11` |
| `C_reg_joint` | `64` | `b_pair_ge_fpair_minus_nonL` | `2` |
| `C_reg_b2` | `11` | `b_pair_le_2jpair_plus_D` | `2` |
| `C_reg_tpair` | `9` | `b_le_lam` | `3` |
| `C_page` | `7` | `lam_le_fs` | `3` |
| `C_mark` | `43` | `tpair_ge_fpair_minus_u` | `9` |
| | | `j3p_le_D` | `10` |

Exact equality multipliers: `k_partition: 11`, `paired_root_touch_split: -11`, `a1_a2_eq_u_all: -11`, `residual_partition: 11`, `wing_hit_balance: 11`, `greedy_group_partition: 9`, `j_split: 4`, `b_split: -4`.

Exact integer identity (SymPy diff `0`):
$$411\,\tau + 4 + 89\,\eta + 25\,y_2 + 9\,y_3 + 9\,y_4 + 9\,y_5 + 43\,c_3 + 11\,p_0 + 6\,j_{\ge 3} \;\le\; 1095\,\nu,$$
yielding **`411*tau(G) + 4*c_Delta(G) <= 1095*nu(G)`**, i.e., **`tau(G)/nu(G) <= 365/137`** ($3 \cdot 365 = 1095 < 1096 = 8 \cdot 137$, gap `1/411`).

### 5.1b Theorem 1c (`v2.1.0` Song-Thm-5.1-Free, zero $\mathrm{Bell}(8)$ — `1461*tau(G) + 15*c_Delta(G) <= 3895*nu(G)`)

Omitting `C_reg_b2`, `C_reg_b2_tpair`, `C_res_star_h2fs`, `p2_le_b2_plus_a2`, `p2_minus_u_le_3b2`, and `b2` entirely, exact integer multipliers: `C_res: 485`, `C_res_star_2fs3fh: 3`, `C_col^(32): 15` (`= 60` in 8-units), `C_reg_joint: 256`, `C_reg_tpair: 16`, `C_page: 5`, `C_mark: 200`, `C_mark_ppp: 16`, `b_le_lam: 10`, `lam_le_fs: 10`, `tpair_ge_fpair_minus_u: 16`, `j3p_le_D: 15`, with equality multipliers `k_partition: 32`, `paired_root_touch_split: -16`, `a1_a2_eq_u_all: -16`, `residual_partition: 32`, `wing_hit_balance: 16`, `greedy_group_partition: 55`, `j_split: 75`, `b_split: -45`. Exact identity (SymPy diff `0`):
$$1461\,\tau + 15 + 167\,\eta + 115\,y_2 + 55(y_3 + y_4 + y_5) + 200\,c_3 + 7\,f_h + 16\,\mu_{\mathrm{all}} + 32\,p_0 + 16\,p_1 + 16\,a_2 + 30\,j_1 \;\le\; 3895\,\nu,$$
giving **`tau(G)/nu(G) <= 3895/1461`** ($3 \cdot 3895 + 3 = 8 \cdot 1461$, gap `1/1461`).

### 5.2 Theorem 1a (`v1.0.0`, zero new coloring rules — `155*tau(G) + 6*c_Delta(G) <= 413*nu(G)`)
`51*C_res + C_res_star_2fs3fh + 6*C_col_unmerged_joint + 24*C_reg_joint + 5*C_reg_b2 + 3*C_reg_tpair + 3*C_page + 15*C_mark + C_mark_ppp + 4*C_mark_ppp_U + 5*p2_le_b2_plus_a2 + 2*b_pair_ge_fpair_minus_nonL + 2*b_pair_le_2jpair_plus_D + b_le_lam + lam_le_fs + 3*tpair_ge_fpair_minus_u` (eq multipliers `5, -5, -5, 5, 5, 3`) leaves slacks `35*eta + 9*y2 + 3*y3 + 3*y4 + 3*y5 + 15*c3 + 5*p0 + 4*D_hinge`.

### 5.3 Certified Ladder & Ablation Summary

| Variant / Theorem | Exact Bound | Decimal | Gap $< 8/3$ | Cluster Inequality |
| --- | :---: | :---: | :---: | --- |
| Ablation 1: Baseline (no B1–C1, no D1–D3) | `8/3` | `2.6666666667` | `0` | `27*tau + c_Delta <= 72*nu` |
| Ablation 2: Baseline + D1 + D2 + D3 + `b2tpair` (no B1–C1) | `8/3` | `2.6666666667` | `0` | `27*tau + c_Delta <= 72*nu` |
| Legacy 4-degenerate (`\|I\| >= u_Bh/5`) | `8530/3199` | `2.6664582682` | `2/9597` | `6398*tau + 238*c_Delta <= 17060*nu` |
| Theorem 4: Separate Pure-König (App. A) | `2213/830` | `2.6662650602` | `1/2490` | `830*tau + 31*c_Delta <= 2213*nu` |
| Theorem 3: Separate Model B (App. A) | `3058/1147` | `2.6660854403` | `2/3441` | `1147*tau + 43*c_Delta <= 3058*nu` |
| **Theorem 1c (`v2.1.0`): Song-Thm-5.1-free (0 Bell(8))** | **`3895/1461`** | **`2.6659822040`** | **`1/1461`** | **`1461*tau + 15*c_Delta <= 3895*nu`** |
| Theorem 2: Joint-König only (Lemma C1, App. A) | `845/317` | `2.6656151420` | `1/951` | `317*tau + 12*c_Delta <= 845*nu` |
| Theorem 1b: Joint-König + Lemma D1 | `485/182` | `2.6648351648` | `1/546` | `182*tau + 7*c_Delta <= 485*nu` |
| Theorem 1a (`v1.0.0`): J-K + D1 + D2 (no new rules) | `413/155` | `2.6645161290` | `1/465` | `155*tau + 6*c_Delta <= 413*nu` |
| Variant: Pure `3/4*b + 9/4*j` (no `D_hinge` in `C_col`) | `1921/721` | `2.6643550624` | `1/2163` | `721*tau + 7*c_Delta <= 1921*nu` |
| **Theorem 1 (`v1.1.0` PRIMARY): J-K + D1 + D2 + D3** | **`365/137`** | **`2.6642335766`** | **`1/411`** | **`411*tau + 4*c_Delta <= 1095*nu`** |
| Bonus (`v1.1.0`): `u = 0` + D1 + D2 + D3 + `b2tpair` | `269/101` | `2.6633663366` | `1/303` | `101*tau + c_Delta <= 269*nu` |
| Bonus (`v1.0.0`): `u = 0` + D1 + D2 + `b2tpair` | `610/229` | `2.6637554585` | `2/687` | `229*tau + 9*c_Delta <= 610*nu` |
| **Theorem 1 + D4 (`v1.2.0`): `3*eta` marking** | **`365/137`** | **`2.6642335766`** | **`1/411`** | **`411*tau + 4*c_Delta <= 1095*nu` (`+131*eta` slack)** |
| **Theorem 5 (`v1.2.0`): `eta = 0`, all `u >= 0`, all `P0..P2`** | `269/101` | `2.6633663366` | `1/303` | `101*tau + c_Delta <= 269*nu` |
| **Theorem 6 (`v1.2.0`): `u = 0, eta = 0`, all `P0..P2`** | `197/74` | `2.6621621622` | `1/222` | `296*tau + 3*c_Delta <= 788*nu` |
| **Theorem 7 (`v1.2.0`): Song `P2`-regime (`u=0, p1=0, eta=0`)** | **`463/174`** | **`2.6609195402`** | **`1/174`** | `696*tau + 7*c_Delta <= 1852*nu` (`< 157/59`) |
| **Theorem 8 (`v1.2.0`): Link-free pure-source, `eta = 0`** | `66/25` | `2.6400000000` | `2/75` | `200*tau + c_Delta <= 528*nu` |

---

## 6. Computational & Formal Audit Summary

- **`certs/verify_proof_independently.py` (zero-dependency Python stdlib):** Exit `0`, `VERIFIED_OK`. Verifies all 6 SHA-256 digests, `artifacts/certificates/` byte-identity, canonical core-row coefficient assertions (`verify_canonical_core_rows`), both full primal/dual ablation certificates (`8/3`), and all **13 theorem blocks** over `Fraction` (including Song-Thm-5.1-free `3895/1461`, `col_row_scale = 4`, Lemma D4 `+131*eta` slack, and `463/174 < 157/59`). Supports zero-argument standalone arXiv bundle verification via `--anc` (defaulting to the sibling certificate JSON).
- **`experiments/exp_05_prop52b_nonliftability/prop52b_nonliftability_cert.json`:** Global lex-max counterexamples (`Tree-glued`, `Star-chain M=2`, `Star-chain M=3`) plus `M = 2..10` canonical family checks cross-checking the analytical all-$M \ge 2$ proof of Proposition `prop:nonlift`.
- **`experiments/exp_06_exhaustive_n7_cpp/exhaustive_tuza_365_137.cpp` (zero-dependency C++17, `-O3 -std=c++17 -Wall -Wextra -Werror`):** Exhaustively verifies all **`2,131,019`** labeled graphs on `n <= 7` (`517,301` strict drops, `269,995` strict `c_Delta > q` exact match to Song Sec. 6, `0` violations across Tuza, Song, `3895/1461`, `413/155`, and `365/137`), plus windmill benchmarks (`W_{9,1}`, `W_{100,1}`, `W_{1000,1}`) and single-cluster `c_Delta=1` first strict drop `364 < 365` at `nu = 137`. Note that on `n <= 7`, `nu(G) <= 7` so Tuza's `tau <= 2*nu` already holds; this validates exact cluster-count and bound consistency with Song Sec. 6. Deterministic output: `audit/exhaustive_n7_verification.json` (checked by `diff -u` in CI).
- **`audit/baseline_audit_report.json`:** `PASS_ZERO_VIOLATIONS` across 520 global lex-max graphs (`200` exact $2^{|V|}$ colorings, 0 violations). Note that the rare regimes `u_B > 0`, `j_pair > 0`, and `D_hinge > 0` received `0` random hits in those 520 samples and were explicitly exercised via constructive gadgets in `audit/uB_flip_theorem_audit.json`.
- **`experiments/exp_01_lemma35_u_coupling/uB_geometry_bell_cert.json`:** `Bell(7) = 877` & `Bell(8) = 4,140` exhaustive checks (`0` exceptions).
- **`audit/uB_flip_theorem_audit.json`:** `PASS_ZERO_VIOLATIONS` for joint $M_0 \sqcup M_1$, separate $M_B$, all 4 Lemma C1 refutations, and constructive Lemma D2 gadgets.
- **`formal/tuza_lean4/` (Lean 4 `v4.37.1`, Lake `5.0.0`, zero Mathlib, `-DwarningAsError=true`):** `140` public top-level theorems across **`10` modules** (`111` audited declarations; `13` axiom-free; all others use only `propext`, `Classical.choice`, `Quot.sound`). Includes `PureVuongSong52State` / `thm_no_song_thm51_3895_1461` (zero `b2`/`C_reg_b2`), genuine 2-hitting `double_covered_single_edge_deletion` / `song_lemma31_a0_strict_drop`, non-circular `x ≠ v1` derivation in `LemmaB1B2_Geometry.lean`, `ValidMarkSystem inK M []` edge uniqueness in `LemmaD4_MarkingBound.lean`, `thm_optimal_face_365_137_collapse`, exhaustive `FinGraph 11` kernel checks on `Star-chain(2)` (`|T|=17`, `a=0`, `|E_red|=5`, all-blue blockage including explicit zero-shared-blue-edge check between `F*` and `Q`), protected-edge wording clarified in `ColoringAveraging.lean`, and finite-list 2-coloring strict averaging. Abstract extremality/counting bridges (`LemmaB0C1_JointKonig.lean`) are clearly separated from graph-level formalizations. Audit record: `audit/lean4_formal_audit.json` (SHA-256: `9708d95b151f7a01fe9f7ecb81c25d5a39ab10ea92ddc87818f84afda4ce902b`).
- **arXiv submission bundle (`scripts/build_arxiv_bundle.py`) & 4-job CI (`.github/workflows/verify.yml`):** Generates a **bit-for-bit deterministic** `.tar.gz` bundle (`gzip.GzipFile(filename="", mtime=0)` + `PAX_FORMAT`, no `.lake` caches/binaries) and verifies Lean 4, Python exact rationals (including zero-arg standalone `--anc` inside the unpacked arXiv bundle), C++17 exhaustive `n <= 7`, and 2-pass `pdflatex` compilation (both repo and unpacked arXiv tarball, plus CI two-run determinism assertion `ARXIV_BUNDLE_DETERMINISTIC_OK`).
- **LaTeX preprint:** [tuza_413_155_preprint.tex](tuza_413_155_preprint.tex) (compiled in CI to [tuza_413_155_preprint.pdf](tuza_413_155_preprint.pdf)).
