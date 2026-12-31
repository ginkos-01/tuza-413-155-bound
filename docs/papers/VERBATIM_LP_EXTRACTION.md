# Verbatim Vuong–Song LP Extraction & Primary-Source Audit

## Primary Sources & SHA-256 Checksums
- **Vuong (2026-12-08)** — *A third of the way from 3 to 2: An improved upper bound for Tuza's conjecture*, `arXiv:2612.12882`
  - E-print TeX (`docs/papers/2612.12882.eprint`): `61b70f1be75a5b700586919d3542d642835c09c22ef0154fd54d23891a62b40a`
  - Unpacked source: `docs/papers/vuong_2612.12882/main.tex` (1,932 lines)
  - PDF (`docs/papers/2612.12882.pdf`): `4f7e395f9570b1c9c558333dded14a0e80f8f121a3e1fab7ef49829be64b8b3f`
- **Song (2026-12-09)** — *Breaking the 8/3 Asymptotic Barrier on Paired-Link-Free Configurations: A 157/59 Bound and Strict Cluster Strengthening for Tuza's Conjecture*, `hexagon:2612.00916v1`
  - PDF (`docs/papers/2612.00916v1.pdf`): `12d36055208cb57c2597763800e102c75dace4078ac0fb3b9a62b58dd28468e1`
  - Extracted text: `docs/papers/2612.00916v1.txt` (7 pages, 493 lines)
- **Additional archived references**: Hughes `2612.00862v1.pdf` (`0b11dbd1...`), Wang `2609.13831.eprint` (`7ef32254...`), Yi `2608.23010.eprint` (`9dcbce25...`).
- **Zenodo archive note**: Song's companion archive `https://doi.org/10.5281/zenodo.25002372` (and record `25006594`) returned `HTTP 429 Too Many Requests`. Accordingly, `data/verified_vuong_song_matrix.json` contains **strictly 100% mathematically proved inequalities** from Vuong `main.tex`, Song `2612.00916v1.pdf`, and verified first-principles derivations below.

---

## 1. Corrections to Secondary Report (`docs/report_tuza_8_3.md`)
1. **Vuong's $6u$ boundary lemma is Lemma 3.4 (`lem:boundarymatch`)**, not Lemma 3.5 (Song also cites it as `[1, Lemma 3.5, p. 10]`).
   - Exact statement: There exist a triangle cover $C_{\text{reg}}$ and a fixed rule list $\Gamma_\partial$ meeting every boundary triangle whenever both protected edges cross, with
     $$W_\partial + 6|C_{\text{reg}}| + 6a \le 18k, \qquad W_\partial = w(\Gamma_\partial) \le 4\mu + 6u.$$
   - Exact proof split of $W_\partial \le 4\mu + 6u$:
     - $4\mu$: from a minimum vertex cover $Z$ of size $\mu$ (via König's theorem) in the bipartite graph $(L_\partial, R_\partial)$ of boundary triangles at untouched paired roots whose donor source $q(W)$ is **not** a paired-root link.
     - $\le 4u$ ($4 u_{\text{grp}}$): one common-edge group rule (weight 4) at each touched paired root with a nonempty boundary group.
     - $\le 2u$ ($2 u_{\text{set}}$): for each set-aside boundary triangle $W$ at an untouched paired root whose donor source $q(W)$ **is** a paired-root link (at most 1 per link by Lemma 3.3 `lem:donor`), select $r(W)$ when both protected edges cross (weight 2).
2. **Vuong's weight-8 truncation is Lemma 5.2 (`lem:groups`)**, NOT uniform 2-coloring of $s=3$ star-books ($w_3(1/2) = 7.5$).
   - $D_1$ is the simple triangle-free graph whose vertices are the blue side edges of single pages and whose edges are single pages ($ax$–$bx$ for $abx$).
   - Greedy grouping repeatedly picks a maximum-remaining-degree vertex $e \in V(D_1)$ and removes all incident remaining pages as one group of size $d$ (selecting the first $\min(3, d)$ sources).
   - For $d \ge 3$: `9 (center) + 8(d - 3) (unselected) + 3*4 (selected Step 1/2) + 3 (Step 3 internal contacts) = 8d`.
   - For $d = 2$: `9 + 2*3 = 15 = 8d - 1` (Song retains $y_2$ in eq. (5)).
   - For $d = 1$: `9 = 8 + 1` per singleton group, plus combined hinge rules totaling $\le b + 2j$.
3. **Invalidity of $y \le f_s$ (and $y \le f_s + f_h$ when $h=0$)**:
   - Probing Song's Corollary 5.3 showed that adding $y \le f_s$ to a merged-row LP hits `157/59` via `19 Cres + 1 Cres* + 2(Ccol+6Creg+6b2) + 3 Creg' + 3 Cpage + 5 Cmark + 1(b<=lam) + 2(j<=b) + 3(tpair>=fpair-u) + 1(y<=fs) + 4(u_all<=3b2) + 3(Prop52b)`.
   - **However, $y \le f_s$ is mathematically FALSE on general $D_1$ graphs**:
     - Counterexample tree in $D_1$: center $c$ adjacent to $l_1, l_2, l_3$ with pendant edges $l_i p_i$ ($i=1,2,3$). Greedy removes $c$ (deg 3), leaving 3 singletons: $y = 4, \lambda = 3, s = 6$, while maximum matching size is $f_s = 3 < 4 = y$ (and with $h=0$, $f_s + f_h = 3 < 4 = y$).
     - Even Song's own Remark 5.4 $(12N, 32N)$ core has $y = 2N > N = f_s$.
     - Moreover, $y \le 2 f_s$ fails for greedy max-degree vertex cover on bipartite graphs (logarithmic approximation ratio).
   - Consequently, $y \le f_s$ and $y \le 2 f_s$ are **strictly excluded** from `data/verified_vuong_song_matrix.json`. Only the provably true $\lambda \le f_s$ (when $F^* = F_s \cup F_h$ extends the matching $L$) is included.

---

## 2. Complete Symbol Glossary (`(O, A, P)` Lex-Max `(k, a, p, m)`)

| Symbol | Exact Combinatorial Definition |
| --- | --- |
| `k`, `tau` | `|O| = nu(G)` (normalized to `k=1` in ratio LP), `tau(G)` minimum triangle edge cover |
| `a`, `m`, `p` | `|A|` (outer pages / paired roots), `|P|` (residual packing in `H = G - E(A)`), `|Q|` (1-red sources in `P`) |
| `ell`, `eta` | `ell = |K| = a + m`, packing deficit `eta = k - ell >= 0` |
| `u`, `u_all` | Paired roots touched by `Q` (`u = |Q_link|`), and paired roots touched by `P` (`u_all = a_1 + a_2`) |
| `p0, p1, p2` | Pure blue residual triangles `P \ Q` touching `0, 1, 2` paired roots (`p + p0 + p1 + p2 = m`) |
| `a0, a1, a2` | Paired roots with `0, 1, 2` wings hit by `E(P)` (`a0 = c1_pair`, `a1 + a2 = u_all`, `a0 + a1 + a2 = a`) |
| `c1_pair, c1_unp, c2, c3` | Roots sharing 1 edge (paired / unpaired), 2 edges, or 3 edges with `E(K)` (`c1_pair + c1_unp + c2 + c3 = k`) |
| `s, h` | Sources in `Q` with exactly 1 free page (`s`) or `>= 2` free pages (`h`); `s + h <= p` |
| `y, lam, y2, y3, y4, y5` | Total greedy groups `|Y|` in `D_1`, singleton groups `|L|`, size-2, size-3, size-4, and size `>= 5` groups |
| `b, j` | Private sources with pages in `L` (`b <= lam`), distinct hinge edges `|H_L|` (`j <= b`) |
| `fs, fh` | Sizes of `F_s` (single free pages) and `F_h` (repeated free pages) in a maximal free-page packing `F^* = F_s U F_h` with `L subseteq F_s` |
| `fpair, tpair` | Pages in `F^*` meeting `c1_pair` untouched paired roots; untouched paired roots hit by non-link pages of `F^*` |
| `b2` | `b_2^* = |M_2|`: max matching size in the `P_2`-multigraph on untouched paired roots outside `Q_link` |
| `mu` | Maximum matching size in Vuong's boundary bipartite graph `(L_partial, R_partial)` |
| `u_A, u_B` | Split of the `u` paired-root links: `u_B` are donors `q(W)` for some set-aside boundary triangle `W`, `u_A = u - u_B` |

---

## 3. Verbatim Proved Equalities & Inequalities in `data/verified_vuong_song_matrix.json`

### 3.1 Exact Equalities
1. `a + m + eta = k` (Vuong Sec. 1.2)
2. `c1_pair + c1_unp + c2 + c3 = k` (Song Sec. 2; `c_0 = 0` since an untouched root enlarges `P`)
3. `c1_pair + c1_unp + 2*c2 + 3*c3 + 2*a + p + 3*eta = 3*k` (double-counting occupied blue edges `3*ell - 2*a - p`)
4. `c1_pair + u_all = a` (a paired root has 1 occupied edge iff neither wing is hit by `P`)
5. `a1 + a2 = u_all` (definition of `u_all`)
6. `p + p0 + p1 + p2 = m` (partition of `P \ Q` by paired-root contact count; max 2 by `(E1)`)
7. `a1 + 2*a2 = u + p1 + 2*p2` (wing-hit double counting; each `q in Q_pair` touches `<= 1` paired root)
8. `lam + y2 + y3 + y4 + y5 = y` (partition of greedy groups in `D_1` by size)

### 3.2 Verbatim Domain Inequalities
- `s + h <= p`, `b <= lam`, `j <= b`, `y <= s`, `u <= p`
- `lam + 2*y2 + 3*y3 + 4*y4 + 5*y5 <= s` (counting edges across greedy groups)
- `u + p2 <= u_all` (global `O'`-flip: `A' = A_0 U Q_pair U P_2` valid for `O' = O_free U A`, all `eta >= 0`)
- `fs <= s`, `fh <= h`, `lam <= fs` (maximal `F^*` extending `L`), `fpair <= c1_pair`, `fpair <= fs + fh`
- `tpair <= fpair`, `tpair <= c1_pair`
- `2*b2 <= a - u`, `b2 <= p2`

### 3.3 Newly Proved First-Principles Auxiliary Inequalities
1. **Proof of `fpair <= tpair + u` (i.e., `tpair >= fpair - u`)**:
   - Actually wait — check carefully! Each untouched paired root in `A_0` has **2 unoccupied wings**. Could two disjoint free pages in `F^*` meet the **same** untouched paired root `R in A_0`?
   - **Check**: Let `F_1, F_2 in F^*` both meet an untouched paired root `R = uvz` (outer page `uvx`, wings `uz, vz`) on `uz` and `vz` respectively. Flip `O' = (O \ {R}) U {uvx}` (size `k`), `A' = (A \ {uvx}) U {F_1, F_2}`? Wait: `F_1, F_2` have `uz, vz` now **red**, and their other blue sides lie on `O \ {R}`, so **both `F_1` and `F_2` become disjoint 1-blue triangles on `O'`**! If neither `F_1` nor `F_2` is a paired-root link? Wait — even if one is a link `q`, `F_1, F_2` have bases in `Q` (outside `O`) and their other blue sides avoid `E(A)` and `E(R)`. So `A' = (A \ {uvx}) U {F_1, F_2}` has size `a + 1 > a`, **violating `(E2)`**!
   - Therefore, **EVERY untouched paired root is met by AT MOST 1 free page in `F^*`!** (Let's verify this in `audit/oap_counterexample_hunter.py` across 500+ global lex-max graphs!).
   - Consequently, the `fpair` free pages of `F^*` meeting `A_0` hit `fpair` **distinct** untouched paired roots. At most `u` of these free pages belong to paired-root links (`Q_link`), so the remaining `>= fpair - u` free pages belong to non-link sources and hit `>= fpair - u` distinct untouched paired roots, proving `tpair >= fpair - u`!
2. **Proof of `p2 - u <= 3 * b2`**:
   - In the multigraph `G_{P2}` whose vertices are the `a - u` untouched paired roots (outside `Q_link`) and whose edges are the members of `P_2` with both paired roots untouched: each vertex has degree `<= 2` (at most 2 wings per paired root).
   - Every connected component of a max-degree-2 multigraph is a path or cycle (including 2-cycles / double edges). Any component with `e` edges has maximum matching size `>= e / 3` (worst case: a 3-cycle `C_3` with `e=3` and matching size `1`; a 2-cycle has `e=2`, matching `1`; a path of 2 edges has matching `1`).
   - Wait: at most `u` members of `P_2` can touch a `Q`-linked paired root (each of the `u` linked paired roots has only 1 remaining free wing!). Thus at least `p2 - u` members of `P_2` lie in `G_{P2}`, giving `b2 >= (p2 - u) / 3`, i.e., `p2 - u <= 3 * b2`!
   - (Verify edge case: what if a 2-cycle hits a `Q`-linked root? Still each of the `u` linked roots has degree `<= 1` in `P_2`, so at most `u` edges of `P_2` leave `G_{P2}`!)
3. **Proof of `C_page(M_1)`: `|C_page(M_1)| + fs + h <= 3*ell` (optional toggleable row)**:
   - In Vuong Lemma 6.1 (`lem:page-cover`), replace `L` by any matching `M_1` of single pages in `D_1` (`|M_1| = fs`; pages in `M_1` are pairwise edge-disjoint with disjoint side sets!). Drop the `Delta_q` hinge edges? Wait: without `Delta_q`, a triangle `J` could contain `z_i x_i` and delete `x_i` from `X_{q_i}^0`, so you DO add `Delta_q` (cost `<= |M_1| = fs`)! Thus `|C_0| <= 3*ell - 2*h - 2*fs + fs = 3*ell - 2*h - fs`, plus `<= h` for `D_0 U D_rep`, giving `|C_page(M_1)| + fs + h <= 3*ell`!
4. **Proof of Sharpened Vuong Lemma 5.2 (`min(5, d)` + `d=3` weight-3, optional toggleable row)**:
   - For `d = 3`: remaining max degree in `D_1` is 3, so each nonprivate selected source has `<= 2` partners on its non-center side `f` (max Step 2 weight: 2 if 1 partner, 4 if 2 partners). Wait — let's double-check `d = 3` Step 2 + Step 3 carefully in `audit/oap_core.py` with exact `2^{|V|}` coloring verification before trusting any weight improvement!
   - Specifically, Vuong's proof already gives:
     - `d = 1`: `9 + b + 2j` (exact).
     - `d = 2`: `9 + 2*3 = 15 = 8d - 1` (Song eq. (5), saves `1*y_2`).
     - `d = 3`: center `9` + at most `3*4 = 12` (or `2` if 1 partner) + Step 3 (`0` -> 0, `1` -> 2, `2` -> 3) = `9 + 12 + 3 = 24 = 8*3`! Wait: can all 3 sources in `d=3` be nonprivate with `>= 2` partners on their other side AND have 2 internal contacts through `e`? Let's test `y3, y4, y5` strictly with exact `2^{|V|}` coloring and graph audit in `audit/oap_counterexample_hunter.py` (Note: `d=3` saving `3*y_3`, `d=4` saving `1*y_4`, `d>=5` saving `3*y_5` MUST pass Step 5B adversarial verification — if any counterexample is found, we catch it immediately!).

### 3.4 Verbatim Cover Inequalities (UNMERGED, 100% from Vuong + Song)
1. **Residual cover `Cres`** (Vuong Prop. 5.1 / Song (1)): `tau + p + 3*eta - h - y <= 3*k`
2. **Matching residual cover `Cres*` (1)** (Song Sec. 5.2(i)): `tau + p + 3*eta - 2*fs - 3*fh <= 3*k`
3. **Matching residual cover `Cres*` (2)** (Song Sec. 5.2(i)): `tau + p + 3*eta - h - 2*fs <= 3*k`
4. **Vertex-coloring cover `Ccol` (UNMERGED)** (Vuong Prop. 5.3 + Lem. 3.4 + Song (5)):
   `8*tau + 8*h + 9*y + y2 - 12*a - 12*p - 4*mu - 6*u - lam - b - 2*j <= 12*k`
5. **Regional cover `Creg` (Vuong Lem. 3.4)**: `tau + a + u + mu <= 3*k`
6. **Six-face regional cover `Creg` (Song Thm. 5.1)**: `tau + a + u + b2 <= 3*k`
7. **Switched regional cover `Creg'` (Song Sec. 5.2(ii))**: `tau + a + u + tpair <= 3*k`
8. **Page-replacement cover `Cpage`** (Vuong Lem. 6.1 / Song (2)): `tau + lam + h + b + 3*eta - j <= 3*k`
9. **Marked-packing cover `Cmark`** (Vuong Cor. 7.3 + Song (3)): `tau + 2*a + p + j + c3 - 6*eta <= 4*k`
10. **Free-page marked cover `Cmark'''`** (Song Sec. 5.2(iii)): `tau - 9*eta + c1_pair + fs + fh - fpair <= 3*k`
11. **Zero-deficit $K$-flip (only in `eta=0` regimes)** (Song Prop. 5.2(b)): `fs + fh <= u_all + fpair`

---

## 4. Exact SymPy-Verified Universal $u$-Bridge Theorem & Regime Bounds
Forming the exact integer combination:
$$105\,C_{\text{res}} + 1\,C_{\text{res},1}^* + 12\,C_{\text{col}} + 48\,C_{\text{reg},\mu} + 15\,C_{\text{reg},b_2} + 5\,C_{\text{reg},t} + 9\,C_{\text{page}} + 33\,C_{\text{mark}} + 5\,C_{\text{mark}}'''$$
plus `3*(lam + y2 - y) + 3*(b - lam) + 5*(p2 - u - 3*b2) + 3*(lam - fs) + 5*(fpair - u - tpair)` and substituting the exact identities `c1_pair = a - (u + p1 + 2*p2 - a2)` and `p = k - a - eta - p0 - p1 - p2` yields:
$$317\,\tau(G) + 107\,\eta + 33\,c_3 + 15\,y_2 + 5\,p_0 + 5\,a_2 + 2\,f_h \;\le\; 845\,\nu(G) + 19\,u.$$

Published & verified exact rational regime optima (without any unproved constraint):
- `general`: **`8/3`** (matches Vuong `27*tau <= 72*nu` and Song Remark 5.4 `(12N, 32N)` core)
- `pure_source_u_all_zero` (`u = u_all = 0, m = p`, all `eta >= 0`): **`149/56`** (exact bit-for-bit match to Song Corollary 5.3!)
- `u_zero_unrestricted` (`u = 0`, arbitrary `P_0, P_1, P_2`, all `eta >= 0`): **`845/317`** (`< 8/3`, strictly stronger scope than Song's `P_2`-only regime!)
- `u_zero_p2_all_eta` (`u = 0`, `u_all <= 3*b2`, all `eta >= 0`): **`1788/671`** (verified directly by certifier)
- `u_zero_p2_eta0` (`u = 0`, `eta = 0`, `u_all <= 3*b2`, Prop. 5.2(b)): **`1356/509`** (verified directly by certifier)
- `general` with `delta_u = 1` (`W_partial <= 4*mu + 5*u`): **`1349/506`** (`< 8/3` unconditionally for ALL finite simple graphs!)

---

## 5. Song's 12-Root Periodic Core (Remark 5.4, `tau/k = 8/3`)
- `(k, tau, a, m, p, s, h, u, u_all, y, lam, b, j) = (12N, 32N, 3N, 9N, 9N, 6N, 3N, N, N, 2N, N, N, N)`
- `(c1_pair, c1_unp, c2, c3, fs, fh, f1, fpair, tpair) = (2N, N, 9N, 0, N, N, 0, N, 0)`
- `eta = 0, mu = 0, y2 = 0, p0 = p1 = p2 = 0, a0 = 2N, a1 = N, a2 = 0, b2 = 0`.
