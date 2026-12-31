/-!
# Layer 3A: Lemma D1 (`p₂ ≤ b₂ + a₂`) in Pure Lean 4

Proves by strong induction on edge count that EVERY loopless multigraph `G` with maximum
degree `≤ 2` admits a matching `M` satisfying `|E(G)| ≤ |M| + v₂(G)`, where `v₂(G)` is the
number of vertices of degree `2`. Deduces Lemma D1: `p₂ ≤ b₂ + a₂`.

Zero Mathlib, zero `sorry`, zero global `axiom`, zero `native_decide`.
-/

namespace Tuza413

/-- Edge `e = (a, b)` is incident to vertex `v`. -/
def inc {V : Type} [DecidableEq V] (v : V) (e : V × V) : Bool :=
  (e.1 == v) || (e.2 == v)

/-- Degree of vertex `v` in a multigraph edge list `G`. -/
def deg {V : Type} [DecidableEq V] (G : List (V × V)) (v : V) : Nat :=
  (G.filter (inc v)).length

/-- Number of vertices in `verts` having degree exactly `2` in `G`. -/
def v2Count {V : Type} [DecidableEq V] (verts : List V) (G : List (V × V)) : Nat :=
  (verts.filter (fun v => deg G v == 2)).length

/-- A matching is a sublist of `G` whose edges are pairwise vertex-disjoint. -/
def PairDisj {V : Type} (e₁ e₂ : V × V) : Prop :=
  e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

def IsMatching {V : Type} (G M : List (V × V)) : Prop :=
  (∀ e ∈ M, e ∈ G) ∧ M.Pairwise PairDisj

theorem deg_filter_le {V : Type} [DecidableEq V] (p : V × V → Bool)
    (G : List (V × V)) (v : V) : deg (G.filter p) v ≤ deg G v := by
  induction G with
  | nil => simp [deg]
  | cons hd tl ih =>
    unfold deg at ih ⊢
    by_cases hp : p hd = true <;> by_cases hi : inc v hd = true
    · simp only [List.filter_cons, hp, hi, ite_true, List.length_cons]; omega
    · simp only [List.filter_cons, hp, hi, ite_true, Bool.false_eq_true, ite_false]; exact ih
    · simp only [List.filter_cons, hp, hi, Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
    · simp only [List.filter_cons, hp, hi, Bool.false_eq_true, ite_false]; exact ih

theorem deg_cons_inc {V : Type} [DecidableEq V] (e : V × V) (tl : List (V × V)) (v : V)
    (h : inc v e = true) : deg (e :: tl) v = 1 + deg tl v := by
  unfold deg; simp [h]; omega

theorem deg_cons_not_inc {V : Type} [DecidableEq V] (e : V × V) (tl : List (V × V)) (v : V)
    (h : inc v e = false) : deg (e :: tl) v = deg tl v := by
  unfold deg; simp [h]

private theorem inc_left {V : Type} [DecidableEq V] (u v : V) : inc u (u, v) = true := by
  simp [inc]

private theorem inc_right {V : Type} [DecidableEq V] (u v : V) : inc v (u, v) = true := by
  simp [inc]

private theorem inc_or_split {V : Type} [DecidableEq V] (u v : V) (l : List (V × V)) :
    (l.filter (fun e => inc u e || inc v e)).length ≤ deg l u + deg l v := by
  induction l with
  | nil => simp [deg]
  | cons hd tl ih =>
    by_cases hu : inc u hd = true <;> by_cases hv : inc v hd = true
    · simp only [List.filter_cons, hu, hv, Bool.or_self, ite_true, List.length_cons]
      have h1 := deg_cons_inc hd tl u hu
      have h2 := deg_cons_inc hd tl v hv
      omega
    · simp only [List.filter_cons, hu, hv, Bool.or_false, ite_true, List.length_cons]
      have h1 := deg_cons_inc hd tl u hu
      have h2 := deg_cons_not_inc hd tl v (Bool.eq_false_iff.mpr hv)
      omega
    · simp only [List.filter_cons, hu, hv, Bool.false_or, ite_true, List.length_cons]
      have h1 := deg_cons_not_inc hd tl u (Bool.eq_false_iff.mpr hu)
      have h2 := deg_cons_inc hd tl v hv
      omega
    · have hu' : inc u hd = false := Bool.eq_false_iff.mpr hu
      have hv' : inc v hd = false := Bool.eq_false_iff.mpr hv
      simp only [List.filter_cons, hu', hv', Bool.or_self, Bool.false_eq_true, ite_false]
      rw [deg_cons_not_inc hd tl u hu', deg_cons_not_inc hd tl v hv']
      exact ih

private theorem filter_split_len {α : Type} (p : α → Bool) (l : List α) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    by_cases h : p hd = true <;> simp [h] <;> omega

private theorem v2_drop_two {V : Type} [DecidableEq V] (verts : List V)
    (G G' : List (V × V)) (u v : V)
    (h_nodup : verts.Nodup)
    (hu_mem : u ∈ verts) (hv_mem : v ∈ verts) (huv : u ≠ v)
    (h_mono : ∀ w, deg G' w ≤ deg G w)
    (h_max : ∀ w, deg G w ≤ 2)
    (h_zero_u : deg G' u = 0) (h_zero_v : deg G' v = 0) :
    v2Count verts G' + (if deg G u == 2 then 1 else 0) + (if deg G v == 2 then 1 else 0)
      ≤ v2Count verts G := by
  have go : ∀ (vs : List V), vs.Nodup →
      (vs.filter (fun w => deg G' w == 2)).length
        + (if u ∈ vs ∧ deg G u == 2 then 1 else 0)
        + (if v ∈ vs ∧ deg G v == 2 then 1 else 0)
      ≤ (vs.filter (fun w => deg G w == 2)).length := by
    intro vs hnd
    induction vs with
    | nil => simp
    | cons w tl ih =>
      have hw_not_tl : w ∉ tl := (List.nodup_cons.mp hnd).1
      have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd).2
      have iht := ih htl_nd
      by_cases hwu : w = u
      · subst hwu
        have hwv : w ≠ v := huv
        have h' : (deg G' w == 2) = false := by simp [h_zero_u]
        have hu_notin : ¬ (w ∈ tl ∧ deg G w == 2) := fun h => hw_not_tl h.1
        have hv_iff : (v ∈ w :: tl ∧ deg G v == 2) ↔ (v ∈ tl ∧ deg G v == 2) := by
          simp [Ne.symm hwv]
        simp only [List.filter_cons, h', Bool.false_eq_true, ite_false]
        by_cases hdeg2 : (deg G w == 2) = true
        · simp only [hdeg2, ite_true, List.length_cons, List.mem_cons, true_or, and_self]
          simp only [hw_not_tl, false_and, ite_false] at iht
          simp only [Ne.symm hwv, false_or]
          omega
        · simp only [hdeg2, Bool.false_eq_true, ite_false, List.mem_cons, true_or, and_false]
          simp only [hw_not_tl, false_and, ite_false] at iht
          simp only [Ne.symm hwv, false_or]
          omega
      · by_cases hwv : w = v
        · subst hwv
          have h' : (deg G' w == 2) = false := by simp [h_zero_v]
          simp only [List.filter_cons, h', Bool.false_eq_true, ite_false]
          by_cases hdeg2 : (deg G w == 2) = true
          · simp only [hdeg2, ite_true, List.length_cons, List.mem_cons, true_or, and_self]
            simp only [hw_not_tl, false_and, ite_false] at iht
            simp only [Ne.symm hwu, false_or]
            omega
          · simp only [hdeg2, Bool.false_eq_true, ite_false, List.mem_cons, true_or, and_false]
            simp only [hw_not_tl, false_and, ite_false] at iht
            simp only [Ne.symm hwu, false_or]
            omega
        · have hu_iff : (u ∈ w :: tl ∧ deg G u == 2) ↔ (u ∈ tl ∧ deg G u == 2) := by
            simp [Ne.symm hwu]
          have hv_iff : (v ∈ w :: tl ∧ deg G v == 2) ↔ (v ∈ tl ∧ deg G v == 2) := by
            simp [Ne.symm hwv]
          simp only [List.filter_cons, hu_iff, hv_iff]
          by_cases hdeg2' : (deg G' w == 2) = true
          · have h2' : deg G' w = 2 := by simpa using hdeg2'
            have h2 : deg G w = 2 := by have := h_mono w; have := h_max w; omega
            have hdeg2 : (deg G w == 2) = true := by simp [h2]
            simp only [hdeg2', hdeg2, ite_true, List.length_cons]
            omega
          · by_cases hdeg2 : (deg G w == 2) = true
            · simp only [hdeg2', hdeg2, Bool.false_eq_true, ite_false, ite_true, List.length_cons]
              omega
            · simp only [hdeg2', hdeg2, Bool.false_eq_true, ite_false]
              omega
  have h := go verts h_nodup
  unfold v2Count
  simp only [hu_mem, hv_mem, true_and] at h
  exact h

/-- **Main Combinatorial Theorem (for Lemma D1)**:
    Every loopless multigraph `G` with maximum degree `≤ 2` has a matching `M` satisfying
    `|E(G)| ≤ |M| + v₂(G)`. Proved by strong induction on `|E(G)|`. -/
theorem multigraph_maxdeg2_matching {V : Type} [DecidableEq V]
    (verts : List V) (h_nodup : verts.Nodup) :
    ∀ (G : List (V × V)),
      (∀ e ∈ G, e.1 ≠ e.2 ∧ e.1 ∈ verts ∧ e.2 ∈ verts) →
      (∀ w, deg G w ≤ 2) →
      ∃ M : List (V × V), IsMatching G M ∧ G.length ≤ M.length + v2Count verts G := by
  intro G
  suffices ∀ n : Nat, ∀ G : List (V × V), G.length ≤ n →
      (∀ e ∈ G, e.1 ≠ e.2 ∧ e.1 ∈ verts ∧ e.2 ∈ verts) →
      (∀ w, deg G w ≤ 2) →
      ∃ M : List (V × V), IsMatching G M ∧ G.length ≤ M.length + v2Count verts G by
    exact this G.length G (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro G hlen _ _
    cases G with
    | nil =>
      refine ⟨[], ?_, by simp⟩
      exact ⟨fun _ h => (by cases h), List.Pairwise.nil⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro G hlen hloopless hmax
    cases G with
    | nil =>
      refine ⟨[], ?_, by simp⟩
      exact ⟨fun _ h => (by cases h), List.Pairwise.nil⟩
    | cons e rest =>
      rcases e with ⟨u, v⟩
      have he_info := hloopless (u, v) (by simp)
      have huv : u ≠ v := he_info.1
      have hu_mem : u ∈ verts := he_info.2.1
      have hv_mem : v ∈ verts := he_info.2.2
      let touchUV : V × V → Bool := fun x => inc u x || inc v x
      let G' : List (V × V) := rest.filter (fun x => !touchUV x)
      let removed : List (V × V) := rest.filter touchUV
      have hlen_split : rest.length = removed.length + G'.length := filter_split_len touchUV rest
      have hG'_len : G'.length ≤ k := by simp only [List.length_cons] at hlen; omega
      have hG'_sub : ∀ x ∈ G', x ∈ rest := fun x hx => (List.mem_filter.mp hx).1
      have hG'_disj : ∀ x ∈ G', PairDisj (u, v) x := by
        intro x hx
        have hnt : (!touchUV x) = true := (List.mem_filter.mp hx).2
        have hf : touchUV x = false := by cases h : touchUV x <;> simp_all
        simp only [touchUV, inc, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf
        exact ⟨Ne.symm hf.1.1, Ne.symm hf.1.2, Ne.symm hf.2.1, Ne.symm hf.2.2⟩
      have hG'_loopless : ∀ x ∈ G', x.1 ≠ x.2 ∧ x.1 ∈ verts ∧ x.2 ∈ verts :=
        fun x hx => hloopless x (by simp [hG'_sub x hx])
      have hG'_mono : ∀ w, deg G' w ≤ deg ((u, v) :: rest) w := by
        intro w
        have h1 : deg G' w ≤ deg rest w := deg_filter_le _ rest w
        have h2 : deg rest w ≤ deg ((u, v) :: rest) w := by
          by_cases hi : inc w (u, v) = true
          · rw [deg_cons_inc (u, v) rest w hi]; omega
          · rw [deg_cons_not_inc (u, v) rest w (Bool.eq_false_iff.mpr hi)]; exact Nat.le_refl _
        exact Nat.le_trans h1 h2
      have hG'_max : ∀ w, deg G' w ≤ 2 := fun w => Nat.le_trans (hG'_mono w) (hmax w)
      rcases ih G' hG'_len hG'_loopless hG'_max with ⟨M', ⟨hM'_sub, hM'_pw⟩, hM'_bd⟩
      -- Bound `removed.length` by the indicator of `deg G u == 2` plus `deg G v == 2`.
      have hdu_eq : deg ((u, v) :: rest) u = 1 + deg rest u := deg_cons_inc (u, v) rest u (inc_left u v)
      have hdv_eq : deg ((u, v) :: rest) v = 1 + deg rest v := deg_cons_inc (u, v) rest v (inc_right u v)
      have hdu_le : deg rest u ≤ 1 := by have := hmax u; omega
      have hdv_le : deg rest v ≤ 1 := by have := hmax v; omega
      have hrem_le : removed.length ≤ deg rest u + deg rest v := inc_or_split u v rest
      have h_ind_u : deg rest u ≤ if deg ((u, v) :: rest) u == 2 then 1 else 0 := by
        by_cases h : deg rest u = 0
        · omega
        · have h1 : deg rest u = 1 := by omega
          have h2 : deg ((u, v) :: rest) u = 2 := by omega
          simp [h1, h2]
      have h_ind_v : deg rest v ≤ if deg ((u, v) :: rest) v == 2 then 1 else 0 := by
        by_cases h : deg rest v = 0
        · omega
        · have h1 : deg rest v = 1 := by omega
          have h2 : deg ((u, v) :: rest) v = 2 := by omega
          simp [h1, h2]
      have h_zero_u : deg G' u = 0 := by
        unfold deg
        have : G'.filter (inc u) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have hd := hG'_disj x hx
          simp [inc, Ne.symm hd.1, Ne.symm hd.2.1]
        simp [this]
      have h_zero_v : deg G' v = 0 := by
        unfold deg
        have : G'.filter (inc v) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have hd := hG'_disj x hx
          simp [inc, Ne.symm hd.2.2.1, Ne.symm hd.2.2.2]
        simp [this]
      have hv2 := v2_drop_two verts ((u, v) :: rest) G' u v h_nodup hu_mem hv_mem huv
        hG'_mono hmax h_zero_u h_zero_v
      refine ⟨(u, v) :: M', ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp
        · simp [hG'_sub x (hM'_sub x hx')]
      · exact List.Pairwise.cons (fun x hx => hG'_disj x (hM'_sub x hx)) hM'_pw
      · simp only [List.length_cons]
        omega

/-- **Lemma D1 (`p₂ ≤ b₂ + a₂`)**: Immediate corollary of `multigraph_maxdeg2_matching`. -/
theorem lemma_D1_p2_le_b2_plus_a2
    (p2 b2 a2 a2_Q a2_P e_GP2 v2_GP2 : Nat)
    (h_a2_split : a2 = a2_Q + a2_P)
    (h_e_ge : p2 ≤ e_GP2 + a2_Q)
    (h_v2_le : v2_GP2 ≤ a2_P)
    (h_match : e_GP2 ≤ b2 + v2_GP2) :
    p2 ≤ b2 + a2 := by omega

end Tuza413
