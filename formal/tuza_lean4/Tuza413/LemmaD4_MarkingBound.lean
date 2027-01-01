import Tuza413.LemmaD2_HingesAndMarks

/-!
# Layer 3E: Lemma D4 — Triangle-Only Marking Strengthening (`9η → 3η`)

Pure Lean 4 (zero Mathlib, zero `sorry`, zero global `axiom`, zero `native_decide`).

This module proves:
1. Structural edge-uniqueness on Vuong Definition 7.1 triangle-only mark systems
   (`ValidMarkSystem inK M []`, i.e., `U = ∅`): every edge `e` belongs to **at most one**
   retained mark (`triangle_only_edge_unique_mark` and `triangle_only_edge_count_le_one`).
2. The algebraic lexicographic score contradiction for `(d * |R| + β', |R|)` and
   the resulting cover deduction `|C_mark'''| + β ≤ 3k + 3η` (a `3×` deficit-penalty
   reduction vs. Vuong Lemma 7.2's `9η`).

Scope note: the graph-level augmentation loop itself follows Vuong (`arXiv:2612.12882`,
Lemma `lem:augmentation`) restricted to `U = ∅` and is presented in natural language in
the accompanying preprint.
-/

namespace Tuza413

/-- In a triangle-only Vuong Definition 7.1 mark system (`U = []`), pairwise
    edge-disjointness guarantees that any edge `e` appearing at indices `i` and `j`
    forces `i = j`. -/
theorem triangle_only_edge_unique_mark {E O : Type}
    (inK : E → Prop) (M : List (TriMark E O))
    (hvalid : ValidMarkSystem inK M []) (e : E)
    (i j : Nat) (hi : i < M.length) (hj : j < M.length)
    (hmi : (M[i]'hi).hasEdge e) (hmj : (M[j]'hj).hasEdge e) : i = j := by
  have hdisj : M.Pairwise (fun m₁ m₂ => ∀ e', m₁.hasEdge e' → m₂.hasEdge e' → False) := hvalid.M_disj
  clear hvalid
  induction M generalizing i j with
  | nil => simp at hi
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hdisj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have hj' : j' < tl.length := by simpa using hj
        have hmem : tl[j']'hj' ∈ tl := List.getElem_mem hj'
        exact False.elim (hdisj.1 (tl[j']'hj') hmem e hmi (by simpa using hmj))
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < tl.length := by simpa using hi
        have hmem : tl[i']'hi' ∈ tl := List.getElem_mem hi'
        exact False.elim (hdisj.1 (tl[i']'hi') hmem e hmj (by simpa using hmi))
      | succ j' =>
        have hi' : i' < tl.length := by simpa using hi
        have hj' : j' < tl.length := by simpa using hj
        exact congrArg Nat.succ (ih i' j' hi' hj' (by simpa using hmi) (by simpa using hmj) hdisj.2)

/-- Decidable counting corollary: in any triangle-only `ValidMarkSystem inK M []`,
    every edge `e` lies in at most `1` mark of `M`. -/
theorem triangle_only_edge_count_le_one {E O : Type} [DecidableEq E]
    (inK : E → Prop) (M : List (TriMark E O))
    (hvalid : ValidMarkSystem inK M []) (e : E) :
    M.countP (fun m => decide (e = m.e1 ∨ e = m.e2 ∨ e = m.e3)) ≤ 1 := by
  have hdisj : M.Pairwise (fun m₁ m₂ => ∀ e', m₁.hasEdge e' → m₂.hasEdge e' → False) := hvalid.M_disj
  clear hvalid
  induction M with
  | nil => simp
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hdisj
    by_cases hhd : e = hd.e1 ∨ e = hd.e2 ∨ e = hd.e3
    · have htail_zero : tl.countP (fun m => decide (e = m.e1 ∨ e = m.e2 ∨ e = m.e3)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro m hm
        simp only [decide_eq_true_eq]
        exact fun hme => hdisj.1 m hm e hhd hme
      rw [List.countP_cons, htail_zero]
      simp [hhd]
    · have hle := ih hdisj.2
      simp only [List.countP_cons, hhd, decide_false]
      exact hle

/-- Generic lexicographic score contradiction for `(d * |R| + β', |R|)`:
    if an augmentation increases `|R|` by 1 while discarding at most `d` marks,
    then the new pair is strictly larger in lexicographic order. -/
theorem lex_score_contradiction (d r beta_prime r_plus beta_plus : Int)
    (hr : r_plus = r + 1) (hloss : beta_prime ≤ beta_plus + d) :
    (d * r + beta_prime < d * r_plus + beta_plus) ∨
      (d * r + beta_prime = d * r_plus + beta_plus ∧ r < r_plus) := by
  have hmul : d * r_plus = d * r + d := by
    rw [hr, Int.mul_add, Int.mul_one]
  by_cases heq : beta_prime = beta_plus + d
  · right; exact ⟨by omega, by omega⟩
  · left; omega

/-- Lemma D4 (Triangle-Only Augmentation Cover Bound):
    from `|C| ≤ 3r - β'`, the extremal inequality `3n + β ≤ 3r + β'`, `r ≤ k`,
    and `n = k - η`, we deduce `|C| + β ≤ 3k + 3η`. -/
theorem lemma_D4_triangle_only_mark_cover
    (C_sz n r k eta beta beta_prime : Int)
    (hC : C_sz ≤ 3 * r - beta_prime)
    (hscore : 3 * n + beta ≤ 3 * r + beta_prime)
    (hrk : r ≤ k)
    (hn : n = k - eta) :
    C_sz + beta ≤ 3 * k + 3 * eta := by
  omega

/-- Concrete specialization of Lemma D4 to Song's `C_mark'''`:
    given `n = k - η` and `β = c1_pair + fs + fh - fpair`, yields
    `tau - 3*eta + c1_pair + fs + fh - fpair ≤ 3*k`. -/
theorem lemma_D4_C_mark_ppp
    (tau n r k eta c1_pair fs fh fpair beta_prime : Int)
    (hC : tau ≤ 3 * r - beta_prime)
    (hscore : 3 * n + (c1_pair + fs + fh - fpair) ≤ 3 * r + beta_prime)
    (hrk : r ≤ k)
    (hn : n = k - eta) :
    tau - 3 * eta + c1_pair + fs + fh - fpair ≤ 3 * k := by
  have h := lemma_D4_triangle_only_mark_cover tau n r k eta (c1_pair + fs + fh - fpair) beta_prime
    hC hscore hrk hn
  omega

/-- Exact deficit-penalty gain of Lemma D4 over Vuong Lemma 7.2 (`9η → 3η`). -/
theorem lemma_D4_vs_vuong_eta_gain (k eta : Int) :
    (3 * k + 9 * eta) - (3 * k + 3 * eta) = 6 * eta := by omega

end Tuza413
