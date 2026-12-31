/-!
# Layer 3B: Lemma D2 (Hinge Multiplicity Slack & Paired-Root Tetrahedral Marks)

Proves:
1. Exact hinge weight identity `w_f + max(0, n_f - 2) = n_f + 2` and summed inequalities:
   `sumWeight + D_hinge = b + 2 * j`, `D_hinge ≤ b - j`, `j_pair ≤ j`, `b_pair ≤ b`,
   `b_pair ≤ 2 * j_pair + D_hinge`, and `f_pair ≤ b_pair + (f_s - b) + f_h`.
2. Faithful formalization of Vuong's **Definition 7.1 (`def:mark`)** (`ValidMarkSystem`)
   and proof that `(M_pair ++ F_nonpair, U_pair)` satisfies every clause, with
   `β = |M_pair| + |F_nonpair| + |U_pair|`, plus the automatic corollary that every
   triangle mark meets every tetrahedral mark in at most one edge.

Zero Mathlib, zero `sorry`, zero global `axiom`, zero `native_decide`.
-/

namespace Tuza413

/-! ## Parts (1) and (2): Hinge Multiplicity Accounting -/

/-- A single hinge `f ∈ H_L` with `n_f ≥ 1` private sources and `p_f ≤ n_f` of them in `F_pair`. -/
structure HingeEntry where
  n_f : Nat
  p_f : Nat
  hn : 1 ≤ n_f
  hp : p_f ≤ n_f

/-- Vuong Lemma 5.2 hinge rule weight: `3` if `n_f = 1`, `4` if `n_f ≥ 2`. -/
def hingeWeight (n : Nat) : Nat := if n ≤ 1 then 3 else 4

/-- Excess multiplicity slack `max(0, n_f - 2)` (truncated subtraction in `Nat`). -/
def hingeSlack (n : Nat) : Nat := n - 2

theorem hinge_weight_identity (n : Nat) (hn : 1 ≤ n) :
    hingeWeight n + hingeSlack n = n + 2 := by
  unfold hingeWeight hingeSlack
  by_cases h : n ≤ 1 <;> simp [h] <;> omega

def sumB : List HingeEntry → Nat
  | [] => 0
  | h :: tl => h.n_f + sumB tl

def sumWeight : List HingeEntry → Nat
  | [] => 0
  | h :: tl => hingeWeight h.n_f + sumWeight tl

def sumD : List HingeEntry → Nat
  | [] => 0
  | h :: tl => hingeSlack h.n_f + sumD tl

def sumBPair : List HingeEntry → Nat
  | [] => 0
  | h :: tl => h.p_f + sumBPair tl

def sumJPair : List HingeEntry → Nat
  | [] => 0
  | h :: tl => (if 1 ≤ h.p_f then 1 else 0) + sumJPair tl

/-- **Lemma D2(1)**: `sumWeight + D_hinge = b + 2 * j`. -/
theorem lemma_D2_part1_sum (hs : List HingeEntry) :
    sumWeight hs + sumD hs = sumB hs + 2 * hs.length := by
  induction hs with
  | nil => simp [sumWeight, sumD, sumB]
  | cons hd tl ih =>
    have hw := hinge_weight_identity hd.n_f hd.hn
    simp only [sumWeight, sumD, sumB, List.length_cons]
    omega

/-- **Lemma D2(2a)**: `D_hinge + j ≤ b` (i.e., `0 ≤ D_hinge ≤ b - j`). -/
theorem lemma_D2_D_le_b_minus_j (hs : List HingeEntry) :
    sumD hs + hs.length ≤ sumB hs := by
  induction hs with
  | nil => simp [sumD, sumB]
  | cons hd tl ih =>
    have hh := hd.hn
    simp only [sumD, sumB, hingeSlack, List.length_cons]
    omega

/-- **Lemma D2(2b)**: `j_pair ≤ j`. -/
theorem lemma_D2_jpair_le_j (hs : List HingeEntry) :
    sumJPair hs ≤ hs.length := by
  induction hs with
  | nil => simp [sumJPair]
  | cons hd tl ih =>
    simp only [sumJPair, List.length_cons]
    by_cases h : 1 ≤ hd.p_f <;> simp [h] <;> omega

/-- **Lemma D2(2c)**: `b_pair ≤ b`. -/
theorem lemma_D2_bpair_le_b (hs : List HingeEntry) :
    sumBPair hs ≤ sumB hs := by
  induction hs with
  | nil => simp [sumBPair, sumB]
  | cons hd tl ih =>
    have hp := hd.hp
    simp only [sumBPair, sumB]
    omega

/-- **Lemma D2(2d)**: `b_pair ≤ 2 * j_pair + D_hinge`. -/
theorem lemma_D2_bpair_le_2jpair_plus_D (hs : List HingeEntry) :
    sumBPair hs ≤ 2 * sumJPair hs + sumD hs := by
  induction hs with
  | nil => simp [sumBPair, sumJPair, sumD]
  | cons hd tl ih =>
    have hp := hd.hp
    simp only [sumBPair, sumJPair, sumD, hingeSlack]
    by_cases h : 1 ≤ hd.p_f <;> simp [h] <;> omega

/-- **Lemma D2(2e)**: `f_pair ≤ b_pair + (f_s - b) + f_h`, from the partition
    `F_pair ⊆ (L_priv ∩ F_pair) ⊔ (F_s \ L_priv) ⊔ F_h`. -/
theorem lemma_D2_bpair_ge_fpair_minus_nonL
    (fpair bpair fs b fh nonL_s_in_Fpair h_in_Fpair : Nat)
    (h_cover : fpair ≤ bpair + nonL_s_in_Fpair + h_in_Fpair)
    (h_s : nonL_s_in_Fpair + b ≤ fs)
    (h_h : h_in_Fpair ≤ fh) :
    fpair + b ≤ bpair + fs + fh := by omega

/-! ## Part (3): Vuong Definition 7.1 (`def:mark`) & Valid Paired-Root Tetrahedral Marks -/

/-- A triangle mark: 3 edges `e1, e2, e3` with an owner id `owner`. -/
structure TriMark (E O : Type) where
  e1 : E
  e2 : E
  e3 : E
  owner : O

def TriMark.hasEdge {E O : Type} (m : TriMark E O) (e : E) : Prop :=
  e = m.e1 ∨ e = m.e2 ∨ e = m.e3

/-- A tetrahedral (`K_4`) mark on 4 vertices `(v0, v1, v2, v3)` with specified opposite pair
    `{(v0, v1), (v2, v3)}` and owner face `{(v0, v1), (v0, v2), (v1, v2)}` (represented as 6 edges:
    owner edges `o1, o2, o3`, free blue sides `b1, b2`, and unselected red hinge `h`). -/
structure TetMark (E O : Type) where
  ownerEdge1 : E  -- e(q_f), red base of source q_f (SPECIFIED edge 1)
  ownerEdge2 : E  -- blue gate 1 of q_f
  ownerEdge3 : E  -- blue gate 2 of q_f
  freeBlue1 : E   -- blue side 1 of F_{q_f}
  freeBlue2 : E   -- blue side 2 of F_{q_f}
  hinge : E       -- unselected red hinge zx (SPECIFIED edge 2, opposite to ownerEdge1)
  owner : O

def TetMark.hasEdge {E O : Type} (u : TetMark E O) (e : E) : Prop :=
  e = u.ownerEdge1 ∨ e = u.ownerEdge2 ∨ e = u.ownerEdge3 ∨
  e = u.freeBlue1 ∨ e = u.freeBlue2 ∨ e = u.hinge

def TetMark.isOwnerEdge {E O : Type} (u : TetMark E O) (e : E) : Prop :=
  e = u.ownerEdge1 ∨ e = u.ownerEdge2 ∨ e = u.ownerEdge3

def TetMark.isSpecified {E O : Type} (u : TetMark E O) (e : E) : Prop :=
  e = u.ownerEdge1 ∨ e = u.hinge

/-- Faithful formalization of Vuong's **Definition 7.1 (`def:mark`)** with respect to
    edge-set `inK : E → Prop` of packing `K`. -/
structure ValidMarkSystem {E O : Type} (inK : E → Prop)
    (M : List (TriMark E O)) (U : List (TetMark E O)) : Prop where
  /-- (i) Triangle marks are pairwise edge-disjoint. -/
  M_disj : M.Pairwise (fun m₁ m₂ => ∀ e, m₁.hasEdge e → m₂.hasEdge e → False)
  /-- (i) Every triangle mark has exactly one edge in `E(K)` (its spine `e1`). -/
  M_one_in_K : ∀ m ∈ M, inK m.e1 ∧ ¬ inK m.e2 ∧ ¬ inK m.e3
  /-- (ii) Tetrahedral marks are pairwise edge-disjoint. -/
  U_disj : U.Pairwise (fun u₁ u₂ => ∀ e, u₁.hasEdge e → u₂.hasEdge e → False)
  /-- (ii) For every tetrahedral mark `u`, `E(u) ∩ E(K)` is exactly its owner face. -/
  U_owner_in_K : ∀ u ∈ U, ∀ e, u.hasEdge e → (inK e ↔ u.isOwnerEdge e)
  /-- (ii) Both specified opposite edges of every `u ∈ U` avoid `E(M)`. -/
  U_spec_avoids_M : ∀ u ∈ U, ∀ m ∈ M, ∀ e, u.isSpecified e → m.hasEdge e → False

/-- **Lemma D2(3)**: Combining `M_pair` (untouched paired roots, all edges blue),
    `F_nonpair` (non-paired-root free pages in `F*`, spine red base outside `F_pair`,
    both sides free blue), and `U_pair` (one tetrahedral mark per hinge with `p_f ≥ 1`,
    specified opposite pair `{e(q_f), f}`), yields a valid Vuong Definition 7.1 mark system
    with total mark count `β = M_pair.length + F_nonpair.length + U_pair.length`. -/
theorem lemma_D2_part3_valid_marks {E O : Type}
    (inK isBlue isUnselectedRed : E → Prop)
    (M_pair F_nonpair : List (TriMark E O)) (U_pair : List (TetMark E O))
    -- Disjointness of edge roles: blue edges are not unselected red; unselected red ∉ E(K)
    (h_blue_not_unred : ∀ e, isBlue e → isUnselectedRed e → False)
    (h_unred_not_K : ∀ e, isUnselectedRed e → inK e → False)
    -- M_pair: pairwise edge-disjoint, all 3 edges blue, exactly e1 ∈ E(K)
    (h_Mpair_disj : M_pair.Pairwise (fun m₁ m₂ => ∀ e, m₁.hasEdge e → m₂.hasEdge e → False))
    (h_Mpair_blue : ∀ m ∈ M_pair, isBlue m.e1 ∧ isBlue m.e2 ∧ isBlue m.e3)
    (h_Mpair_K : ∀ m ∈ M_pair, inK m.e1 ∧ ¬ inK m.e2 ∧ ¬ inK m.e3)
    -- F_nonpair: pairwise edge-disjoint, spine e1 is red (not blue, not unselected red),
    -- sides e2, e3 are free blue (∉ E(K)), and edge-disjoint from M_pair
    (h_Fnonp_disj : F_nonpair.Pairwise (fun m₁ m₂ => ∀ e, m₁.hasEdge e → m₂.hasEdge e → False))
    (h_Fnonp_roles : ∀ m ∈ F_nonpair, ¬ isBlue m.e1 ∧ ¬ isUnselectedRed m.e1 ∧
      isBlue m.e2 ∧ ¬ isUnselectedRed m.e2 ∧ isBlue m.e3 ∧ ¬ isUnselectedRed m.e3)
    (h_Fnonp_K : ∀ m ∈ F_nonpair, inK m.e1 ∧ ¬ inK m.e2 ∧ ¬ inK m.e3)
    (h_MF_disj : ∀ m₁ ∈ M_pair, ∀ m₂ ∈ F_nonpair, ∀ e, m₁.hasEdge e → m₂.hasEdge e → False)
    -- U_pair: pairwise edge-disjoint, owner face in E(K), free blue sides ∉ E(K),
    -- hinge is unselected red, ownerEdge1 is red (not blue) and avoids F_nonpair spines
    -- (since q_f ∈ L_priv ∩ F_pair while F_nonpair is disjoint from F_pair).
    (h_U_disj : U_pair.Pairwise (fun u₁ u₂ => ∀ e, u₁.hasEdge e → u₂.hasEdge e → False))
    (h_U_K : ∀ u ∈ U_pair, inK u.ownerEdge1 ∧ inK u.ownerEdge2 ∧ inK u.ownerEdge3 ∧
      ¬ inK u.freeBlue1 ∧ ¬ inK u.freeBlue2)
    (h_U_roles : ∀ u ∈ U_pair, ¬ isBlue u.ownerEdge1 ∧ isUnselectedRed u.hinge)
    (h_U_base_not_Fnonp : ∀ u ∈ U_pair, ∀ m ∈ F_nonpair, u.ownerEdge1 ≠ m.e1) :
    ValidMarkSystem inK (M_pair ++ F_nonpair) U_pair ∧
    (M_pair ++ F_nonpair).length + U_pair.length = M_pair.length + F_nonpair.length + U_pair.length := by
  refine ⟨⟨?_, ?_, h_U_disj, ?_, ?_⟩, by simp [List.length_append]⟩
  · -- Pairwise disjointness of M_pair ++ F_nonpair
    apply List.pairwise_append.mpr
    exact ⟨h_Mpair_disj, h_Fnonp_disj, h_MF_disj⟩
  · -- Exactly one edge in E(K)
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact h_Mpair_K m h
    · exact h_Fnonp_K m h
  · -- Owner face characterization for U_pair
    intro u hu e he
    have hk := h_U_K u hu
    have hhr := (h_U_roles u hu).2
    constructor
    · intro hK
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (hk.2.2.2.1 hK)
      · exact False.elim (hk.2.2.2.2 hK)
      · exact False.elim (h_unred_not_K _ hhr hK)
    · intro ho
      rcases ho with rfl | rfl | rfl
      · exact hk.1
      · exact hk.2.1
      · exact hk.2.2.1
  · -- Specified opposite pair `{ownerEdge1, hinge}` avoids `M_pair ++ F_nonpair`
    intro u hu m hm e hspec hme
    have ⟨h_o1_not_blue, h_h_unred⟩ := h_U_roles u hu
    rcases List.mem_append.mp hm with hmp | hfn
    · have hb := h_Mpair_blue m hmp
      have he_blue : isBlue e := by
        rcases hme with rfl | rfl | rfl
        · exact hb.1
        · exact hb.2.1
        · exact hb.2.2
      rcases hspec with rfl | rfl
      · exact h_o1_not_blue he_blue
      · exact h_blue_not_unred _ he_blue h_h_unred
    · have hr := h_Fnonp_roles m hfn
      rcases hspec with rfl | rfl
      · rcases hme with h1 | h2 | h3
        · exact h_U_base_not_Fnonp u hu m hfn h1
        · exact h_o1_not_blue (h2 ▸ hr.2.2.1)
        · exact h_o1_not_blue (h3 ▸ hr.2.2.2.2.1)
      · rcases hme with h1 | h2 | h3
        · exact hr.2.1 (h1 ▸ h_h_unred)
        · exact hr.2.2.2.1 (h2 ▸ h_h_unred)
        · exact hr.2.2.2.2.2 (h3 ▸ h_h_unred)

/-- Automatic consequence of Vuong Definition 7.1 (last sentence):
    Any triangle mark `m` sharing two edges of a `K_4` forms one of its 4 faces, which
    necessarily contains a specified opposite edge, contradicting `U_spec_avoids_M`. -/
theorem triangle_meets_tet_at_most_one_edge {E O : Type}
    (u : TetMark E O) (m : TriMark E O)
    (h_avoids : ∀ e, u.isSpecified e → m.hasEdge e → False)
    (h_face_has_spec : ∀ e₁ e₂, m.hasEdge e₁ → m.hasEdge e₂ → u.hasEdge e₁ → u.hasEdge e₂ →
      e₁ ≠ e₂ → ∃ e₃, m.hasEdge e₃ ∧ u.isSpecified e₃) :
    ∀ e₁ e₂, m.hasEdge e₁ → m.hasEdge e₂ → u.hasEdge e₁ → u.hasEdge e₂ → e₁ = e₂ := by
  intro e₁ e₂ hm1 hm2 hu1 hu2
  by_cases h : e₁ = e₂
  · exact h
  · rcases h_face_has_spec e₁ e₂ hm1 hm2 hu1 hu2 h with ⟨e₃, hm3, hs3⟩
    exact False.elim (h_avoids e₃ hs3 hm3)

end Tuza413
