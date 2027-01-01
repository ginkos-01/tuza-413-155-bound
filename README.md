# Unconditionally Breaking the $8/3$ Barrier for Tuza's Conjecture ($365/137$)

[![Verify Proof & Build Preprint](https://github.com/ginkos-01/tuza-413-155-bound/actions/workflows/verify.yml/badge.svg)](https://github.com/ginkos-01/tuza-413-155-bound/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25836122.svg)](https://doi.org/10.5281/zenodo.25836122)

**Author:** Chun Kwok (郭鎮 / Ginkos) · **License:** MIT (code) / CC-BY-4.0 (preprint) · **Zenodo DOI:** [`10.5281/zenodo.25836122`](https://doi.org/10.5281/zenodo.25836122)

This repository accompanies the preprint [docs/tuza_413_155_preprint.pdf](docs/tuza_413_155_preprint.pdf) ([LaTeX source](docs/tuza_413_155_preprint.tex)) proving an **unconditional** sub-$8/3$ upper bound and cluster inequality for Tuza's conjecture across **all finite simple graphs $G$**:

$$411\,\tau(G) + 4\,c_\Delta(G) \;\le\; 1095\,\nu(G) \quad\Longrightarrow\quad \tau(G) \;\le\; \frac{365}{137}\,\nu(G) \;\approx\; 2.6642335766\,\nu(G) \;<\; \frac{8}{3}\,\nu(G)$$

with strict gap $8/3 - 365/137 = 1/411 \approx 2.4331 \times 10^{-3}$. With **zero** new vertex-coloring rule templates (`v1.0.0`, archived at `10.5281/zenodo.25836122`), the same framework proves $155\,\tau(G) + 6\,c_\Delta(G) \le 413\,\nu(G)$ (`413/155 ≈ 2.6645161290`, gap `1/465`). Crucially, dropping Song's computer-assisted Theorem 5.1 ($\mathrm{Bell}(8)$ six-face regional cover) completely still yields an unconditional sub-$8/3$ bound: $1461\,\tau(G) + 15\,c_\Delta(G) \le 3895\,\nu(G)$ (`3895/1461 ≈ 2.6659822040`, gap `1/1461`).

Building on Vuong's breakthrough $\tau(G) \le \frac{8}{3}\nu(G)$ (`arXiv:2612.12882`) and Song's cluster strengthening $27\tau(G) + c_\Delta(G) \le 72\nu(G)$ (`hexagon:2612.00916v1`), the bound combines four structural results:
1. **Joint-König Matching Theorem** (Lemma B1, Theorem B0, Lemma B2, Lemma C1, Theorem C1): reintegrates set-aside paired-root-link boundary triangles into Vuong's full bipartite graph $H_{\mathrm{all}}$, eliminating the $2u$ penalty ($W_\partial^{\mathrm{joint}} \le 4\mu_{\mathrm{all}} + 4u$) to reach `845/317`.
2. **Lemma D1** ($p_2 \le b_2 + a_2$): exact matching bound on the loopless max-degree-$2$ multigraph $G_{P_2}$, tightening `845/317` to `485/182`.
3. **Lemma D2** (hinge slack $D_{\mathrm{hinge}}$ and paired-root tetrahedral marks $\mathcal{U}_{\mathrm{pair}}$): sharpens Song eq. (5) and Vuong Definition 7.1 marks with zero coloring rule changes, reaching `413/155`.
4. **Lemma D3** (exact $15/32$ firing probability for $n_f = 2$ singleton hinges + strict weight-$32$ averaging $32\tau + 1 \le W_{32}$): lowers the unconditional bound to **`365/137`** (`411*tau + 4*c_Delta <= 1095*nu`) and the unrestricted $u = 0$ regime to **`269/101`** (`101*tau + c_Delta <= 269*nu`).
5. **Lemma D4** (triangle-only augmentation marking strengthening, `9*eta -> 3*eta`): when $\mathcal{U} = \varnothing$ (Song's $C_{\mathrm{mark}}'''$), pairwise edge-disjointness caps every $f$-for-$(f+1)$ augmentation loss at $f + 0 + (3 - f) = 3$, tightening the deficit penalty $3\times$ (`tau - 3*eta + c1_pair + fs + fh - fpair <= 3*k`) and boosting the exact $\eta$ remainder slack in `365/137` from `+89*eta` to **`+131*eta`**.

We also prove a **sharp non-liftability obstruction** ([experiments/exp_05_prop52b_nonliftability/](experiments/exp_05_prop52b_nonliftability/)): Song Proposition 5.2(b) (`fs + fh <= u_all + fpair` at $\eta = 0$) does **not** lift linearly to `fs + fh <= u_all + fpair + C*eta` for any finite constant $C$ (analytical all-$M \ge 2$ global lex-max proof on the infinite `Star-chain(M)` family attaining $a = 0, \eta = 1, f_s = M \to \infty$, cross-checked by exact search for $M = 2, 3$ and `Tree-glued` $n = 16$).

---

## Certified Unconditional & Sub-Regime Ladder

Every theorem below is verified over $\mathbb{Q}$ (exact integer Farkas multipliers, SymPy diff `0`), re-verified by a zero-dependency Python standard-library checker, and kernel-checked in Lean 4:

| Theorem / Variant | Exact Bound | Decimal | Gap Below $8/3$ | Cluster Inequality |
| :--- | :---: | :---: | :---: | :---: |
| Ablation 1 (baseline unmodified) | `8/3` | `2.6666666667` | `0` | $27\tau + c_\Delta \le 72\nu$ |
| Ablation 2 (baseline + D1 + D2 + D3 + `b2tpair`, no B1–C1) | `8/3` | `2.6666666667` | `0` | $27\tau + c_\Delta \le 72\nu$ |
| Theorem 4 (Separate Pure-König, zero new rules, App. A) | `2213/830` | `2.6662650602` | `1/2490` | $830\tau + 31c_\Delta \le 2213\nu$ |
| Theorem 3 (Separate Model B: $M_B$ + weight-3 rules, App. A) | `3058/1147` | `2.6660854403` | `2/3441` | $1147\tau + 43c_\Delta \le 3058\nu$ |
| **Theorem 1c (Song-Thm-5.1-free, zero $\mathrm{Bell}(8)$)** | **`3895/1461`** | **`2.6659822040`** | **`1/1461`** | **$1461\tau + 15c_\Delta \le 3895\nu$** |
| Theorem 2 (Joint-König only, Lemma C1, App. A) | `845/317` | `2.6656151420` | `1/951` | $317\tau + 12c_\Delta \le 845\nu$ |
| Theorem 1b (Joint-König + Lemma D1) | `485/182` | `2.6648351648` | `1/546` | $182\tau + 7c_\Delta \le 485\nu$ |
| Theorem 1a (`v1.0.0`: Joint-König + D1 + D2, zero new rules) | `413/155` | `2.6645161290` | `1/465` | $155\tau + 6c_\Delta \le 413\nu$ |
| **Theorem 1 (PRIMARY: J-K + D1 + D2 + D3; `+131*eta` w/ D4)** | **`365/137`** | **`2.6642335766`** | **`1/411`** | **$411\tau + 4c_\Delta \le 1095\nu$** |
| Bonus ($u = 0$ unrestricted + D1 + D2 + D3 + `b2tpair`) | `269/101` | `2.6633663366` | `1/303` | $101\tau + c_\Delta \le 269\nu$ |
| Bonus (`v1.0.0`: $u = 0$ unrestricted + D1 + D2 + `b2tpair`) | `610/229` | `2.6637554585` | `2/687` | $229\tau + 9c_\Delta \le 610\nu$ |
| **Theorem 5** ($\eta = 0$, all $u \ge 0$, all $P_0..P_2$, no `b2tpair`) | `269/101` | `2.6633663366` | `1/303` | $101\tau + c_\Delta \le 269\nu$ |
| **Theorem 6** ($u = 0, \eta = 0$, all $P_0..P_2$) | `197/74` | `2.6621621622` | `1/222` | $296\tau + 3c_\Delta \le 788\nu$ |
| **Theorem 7** (Song $P_2$-regime, $p_1 = 0, \eta = 0$, no $y \le f_s$) | **`463/174`** | **`2.6609195402`** | **`1/174`** | $696\tau + 7c_\Delta \le 1852\nu$ |
| **Theorem 8** (Link-free pure-source $u_{\mathrm{all}}=0, m=p, \eta=0$) | `66/25` | `2.6400000000` | `2/75` | $200\tau + c_\Delta \le 528\nu$ |

Note: Theorem 7 strictly improves Song's headline $157/59 \approx 2.6610169492$ ($463 \cdot 59 = 27317 < 27318 = 157 \cdot 174$). Theorem 1c (`3895/1461`) removes Song's computer-assisted Theorem 5.1 ($\mathrm{Bell}(8)$ six-face case analysis) entirely. The unproved inequality $y \le f_s$ is **strictly excluded** everywhere (only $\lambda \le f_s$ is used), and `fs + fh <= u_all + fpair + C*eta` is refuted for all finite $C$ and never assumed.

---

## Quick-Start Verification

### 1. Lean 4 Formal Verification (zero Mathlib, seconds to build)

Project located in [formal/tuza_lean4/](formal/tuza_lean4/), pinned to Lean `v4.37.1` / Lake `5.0.0`, built with `-DwarningAsError=true`. Contains **140 public top-level theorems** across **10 modules** (**111 audited declarations** in `AxiomAudit.lean`: **13** depend on *no axioms at all*, all others only on subsets of `{propext, Classical.choice, Quot.sound}`), with **0** `sorry`, **0** `admit`, **0** `native_decide`, and **0** custom axioms:

```bash
cd formal/tuza_lean4
lake build
lake env lean AxiomAudit.lean
```

**Structural, symbolic, kernel-`decide`, and exact-Farkas modules:**
- `FarkasLadder.lean` (50 theorems): faithful `+1` constant-coloring unit encoding (Song Prop. 3.2 verbatim), exact integer Farkas certificates for Theorem 1 (`365/137` + D4 `+131*eta` slack), Song-Thm-5.1-free Theorem 1c (`PureVuongSong52State`, omitting `b2` and `C_reg_b2` at the type level, `3895/1461`), Theorems 1a–4, both `u=0` bonuses (`269/101`, `610/229`), Theorems 5–8 (`463/174 < 157/59`), cluster summation, Song Remark 5.4 `(12N, 32N)` ablation witness, primal tightness witnesses, and `thm_optimal_face_365_137_collapse`.
- `GraphClusterFoundations.lean` (14 theorems): finite simple graphs (`FinGraph n`), canonical ordered edges (`StdEdge n`) and triangles (`StdTri n`), subgraph-removal cover union (`edge_deletion_cover_valid`), genuine 2-hitting single-edge deletion for Song Lemma 3.1's `a = 0` branch (`double_covered_single_edge_deletion`, `song_lemma31_a0_strict_drop`), cluster cover subadditivity, cluster packing superadditivity, `graph_tuza_365_137_from_clusters`, and component monotonicity `q(G) ≤ c_Δ(G)`.
- `LemmaB1B2_Geometry.lean` (14 theorems): symbolic universal-type (`∀ V`) proofs of Lemma B1 (unique Subcase II-b-2 geometry, with `x ≠ v₁` genuinely derived from `A₁`'s spine `s₁` and the `(E1)` 3-for-2 exclusion for `{A₁, A₂, F₁}`), `|X(q₁)| = 1`, and Lemma B2 `t = 3` impossibility, plus axiom-free `decide` proofs of all 4 fallback weight-3 coloring rules for Theorem 3.
- `LemmaD1_P2Matching.lean` (5 theorems): strong-induction proof of `|E(G)| ≤ |M| + v₂(G)` on loopless max-degree-$2$ multigraphs, yielding Lemma D1 (`p₂ ≤ b₂ + a₂`).
- `LemmaD2_HingesAndMarks.lean` (9 theorems): exact hinge weight identity, summed bounds, faithful Vuong Definition 7.1 `ValidMarkSystem`, proof of Lemma D2(3), and the at-most-one-edge intersection corollary.
- `LemmaD3_ExactHingeWeight.lean` (11 theorems): 4 axiom-free `decide` proofs (`6/16`, `14/32`, `30/64 = 15/32`, monochromatic zero-firing), universal-type (`∀ V`) coverage across all 4 one-gate check triangles, exact weight-32 partition & sum identities, and strict weight-32 averaging (`32*tau + 1 <= W_32`).
- `Prop52b_Counterexample.lean` (14 theorems): kernel-checked `FinGraph 11` encoding of the 23-edge `Star-chain(2)` witness (`O`, `Q`, `F*` packings, explicitly checking zero shared blue edges between `F*` and `Q`) plus exhaustive `decide` checks across all 165 canonical triples and 55 edges proving `|T| = 17` (axiom-free), zero one-blue triangles (`a = 0`), exactly 5 red edges (`p ≤ 5`), and zero all-blue triangles avoiding `E(Q)` (`m = p = 5, η = 1`). Global lex-max optimality for all `M ≥ 2` is proved analytically in the preprint (`prop:nonlift`).
- `ColoringAveraging.lean` (6 theorems): finite-list 2-coloring strict averaging (`song_prop32_strict_avg_8`, `lemma_D3_strict_avg_32`), plus axiom-free `decide` `boundary_type2_weight3_exact` (`6/16 = 3/8`, common protected edge `xy`, `cx ≠ cy`).

**Structural edge-uniqueness and abstract counting bridges:**
- `LemmaD4_MarkingBound.lean` (5 theorems): structural uniqueness of mark occupancy on triangle-only `ValidMarkSystem inK M []` (`triangle_only_edge_unique_mark`, `triangle_only_edge_count_le_one`), plus the algebraic lexicographic score contradiction and cover deduction (`tau - 3*eta + c1_pair + fs + fh - fpair ≤ 3*k`). The graph-level augmentation loop itself follows Vuong Lemma 7.2 with `U = ∅` in prose.
- `LemmaB0C1_JointKonig.lean` (12 theorems): abstract extremality and counting bridges parameterized over non-vacuous packing-size predicates `E1Maximality`/`E2Maximality` (concrete graph-level replacement packings are proved in Section 3 of the preprint and audited in `audit/uB_flip_theorem_audit.json`).

Machine-readable audit record: [audit/lean4_formal_audit.json](audit/lean4_formal_audit.json) (SHA-256: `9708d95b151f7a01fe9f7ecb81c25d5a39ab10ea92ddc87818f84afda4ce902b`).

> **Scope note:** Upstream results from Vuong (`arXiv:2612.12882`: Lemmas 2.3, 3.1–3.5, 5.2, 6.1, 7.2, Propositions 5.1 and 5.3, Corollary 7.3) and Song (`hexagon:2612.00916v1`: Lemma 3.1, Theorems 4.2 and 5.1, Section 5.2) are passed as explicit Lean `structure` hypotheses rather than global axioms, and are not re-formalized end-to-end here. Notably, `thm_no_song_thm51_3895_1461` eliminates even Song's computer-assisted Theorem 5.1 ($\mathrm{Bell}(8)$ six-face case analysis) at the Lean type level via `PureVuongSong52State`.

### 2. Zero-Dependency Exact Rational Certificate Checker (Python stdlib only)

Verifies all 6 SHA-256 source/audit digests, byte-identity with `artifacts/certificates/`, **both `8/3` ablation certificates** (primal + dual + canonical core rows over `Fraction`), and exact primal/dual/canonical-row feasibility for **all 13 certified theorem blocks** (including Song-Thm-5.1-free `3895/1461`, Lemma D4 `+131*eta` slack, and `463/174 < 157/59`):

```bash
python3 certs/verify_proof_independently.py
# Standalone mode inside an unpacked arXiv ancillary bundle (auto-finds sibling JSON, skips external repo hashes):
python3 anc/verify_proof_independently.py --anc
```

### 3. Exhaustive C++17 Verification (`n <= 7`, `2,131,019` Labeled Graphs)

Zero-dependency C++17 verifier confirming `269,995` strict `c_Δ > q` graphs (exact match to Song Sec. 6), `517,301` strict drops, `0` violations across Tuza/Song/`3895/1461`/`413/155`/`365/137`, and single-cluster `c_Δ = 1` first strict drop `364 < 365` at `ν = 137`:

```bash
g++ -O3 -std=c++17 -Wall -Wextra -Werror experiments/exp_06_exhaustive_n7_cpp/exhaustive_tuza_365_137.cpp -o /tmp/exhaustive_tuza
/tmp/exhaustive_tuza --json /tmp/n7_check.json
diff -u audit/exhaustive_n7_verification.json /tmp/n7_check.json
```

### 4. Build Bit-for-Bit Deterministic arXiv Submission Bundle & Full Audit Suite

```bash
python3 scripts/build_arxiv_bundle.py --out /tmp/tuza_365_137_arxiv_v2.1.1.tar.gz
python3 -W error -u experiments/exp_01_lemma35_u_coupling/verify_uB_geometry_bell.py
python3 -u audit/oap_counterexample_hunter.py
python3 -u experiments/exp_01_lemma35_u_coupling/test_uB_simultaneous_flip.py
python3 -u experiments/exp_05_prop52b_nonliftability/verify_prop52b_counterexample.py
python3 -u lp/master_system.py
python3 -u lp/certify_unconditional_breakthrough.py
python3 certs/verify_proof_independently.py
```

---

## Repository Layout

```text
docs/
  tuza_413_155_preprint.pdf         # Compiled preprint PDF (CI pdflatex, 2 passes)
  tuza_413_155_preprint.tex         # Publication-ready amsart LaTeX preprint (365/137 + 3895/1461 + Appendix A)
  TUZA_BELOW_8_3_PROOF.md           # Full proof write-up, Farkas tables, SHA-256 digests
  papers/                           # Archived primary sources & VERBATIM_LP_EXTRACTION.md
formal/tuza_lean4/                  # Self-contained Lean 4.37.1 project (zero Mathlib)
  Tuza413/                          # 10 proof modules (140 public theorems, 0 sorry)
  AxiomAudit.lean                   # #print axioms audit on 111 declarations (13 axiom-free)
certs/
  unconditional_below_8_3_cert.json # Signed exact rational & Farkas certificate (13 blocks + 2 ablations)
  verify_proof_independently.py     # Zero-dependency Python stdlib verifier (--anc & canonical row guards)
artifacts/certificates/             # Byte-identical mirror of certs/
audit/
  lean4_formal_audit.json           # Lean 4 build & axiom audit certificate
  exhaustive_n7_verification.json   # Deterministic C++17 n<=7 output (2,131,019 graphs)
  baseline_audit_report.json        # 520 global lex-max graphs (0 violations; 0 random u_B/j_pair/D_hinge hits)
  uB_flip_theorem_audit.json        # Constructive flips, C1 refutations & D2 gadgets
  oap_core.py, oap_counterexample_hunter.py
experiments/
  exp_01_lemma35_u_coupling/        # Bell(7)=877, Bell(8)=4,140, M_0 u M_1, C1 & D2 audits
  exp_05_prop52b_nonliftability/    # Star-chain & Tree-glued Prop. 5.2(b) counterexamples
  exp_06_exhaustive_n7_cpp/         # Zero-dependency C++17 exhaustive n<=7 verifier
scripts/
  build_arxiv_bundle.py             # Bit-for-bit deterministic arXiv submission tarball builder (mtime=0 gzip)
lp/
  master_system.py                  # Verbatim baseline & bridge LP verifier
  certify_unconditional_breakthrough.py
topologies/                         # Bell partition & exact triangle packing utilities
data/                               # Certified LP matrices
config/                             # Experiment configuration
```

---

## Declaration of AI Assistance

AI systems assisted with literature auditing, primal–dual LP certification, exhaustive combinatorial checks, drafting, and Lean 4 formalization. Every proof step, certificate, and verification script is deterministic, self-contained, and independently reproducible.

---

## Citation

Machine-readable citation metadata is provided in [CITATION.cff](CITATION.cff) (CFF 1.2.0):

```bibtex
@misc{kwok2027tuza365,
  author       = {Kwok, Chun},
  title        = {Unconditionally Breaking the $8/3$ Barrier for Tuza's Conjecture: A $365/137$ Upper Bound and Cluster Inequality},
  year         = {2027},
  doi          = {10.5281/zenodo.25836122},
  url          = {https://doi.org/10.5281/zenodo.25836122},
  howpublished = {\url{https://github.com/ginkos-01/tuza-413-155-bound}},
  note         = {Lean 4.37.1 formalization, exact rational Farkas certificates, and C++17 n<=7 exhaustive audit (v2.1.1: Vuong Sec. 3 numbering fix, bit-for-bit deterministic arXiv bundle, ablation & core-row verification, 140 Lean thms / 111 audited; v2.1.0: Song-Thm-5.1-free 3895/1461; v2.0.0: 2,131,019 graphs; v1.1.0: 365/137; v1.0.0: 413/155)}
}
```
