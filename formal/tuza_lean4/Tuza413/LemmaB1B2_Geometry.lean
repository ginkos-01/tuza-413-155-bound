/-!
# Layer 2: Symbolic Universal-Type Geometry Proofs for Lemma B1, `|X(q₁)| = 1`, Lemma B2 (`t = 3`),
and Kernel-Checked Fallback Weight-3 Coloring Rules

Pure Lean 4 (zero Mathlib, zero `sorry`, zero global `axiom`, zero `native_decide`).
Lemma B1 and Lemma B2 (`t = 3`) are proved symbolically for ANY vertex type `V`
(not merely for a finite enumeration).
The 4 fallback weight-3 coloring rules for Theorem 3 are verified exhaustively by Lean's kernel (`decide`).
-/

namespace Tuza413

/-- Symmetric equality of unordered vertex pairs (edges). -/
def edgeEq {V : Type} (u₁ v₁ u₂ v₂ : V) : Prop :=
  (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)

/-- An unordered pair `(u, v)` belongs to the edge set of triangle `(x, y, z)`. -/
def inTri {V : Type} (u v x y z : V) : Prop :=
  edgeEq u v x y ∨ edgeEq u v x z ∨ edgeEq u v y z

/-- Validity of a triangle (3 pairwise distinct vertices). -/
structure ValidTri {V : Type} (x y z : V) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

/-- Two triangles are edge-disjoint (no shared unordered edge). -/
def TriDisj {V : Type} (a₁ a₂ a₃ b₁ b₂ b₃ : V) : Prop :=
  ¬ inTri a₁ a₂ b₁ b₂ b₃ ∧ ¬ inTri a₁ a₃ b₁ b₂ b₃ ∧ ¬ inTri a₂ a₃ b₁ b₂ b₃

theorem edgeEq_refl {V : Type} (u v : V) : edgeEq u v u v := Or.inl ⟨rfl, rfl⟩
theorem edgeEq_symm_pair {V : Type} (u v : V) : edgeEq u v v u := Or.inr ⟨rfl, rfl⟩

theorem edgeEq_symm {V : Type} {u₁ v₁ u₂ v₂ : V} (h : edgeEq u₁ v₁ u₂ v₂) :
    edgeEq u₂ v₂ u₁ v₁ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

theorem edgeEq_trans {V : Type} {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (h1 : edgeEq u₁ v₁ u₂ v₂) (h2 : edgeEq u₂ v₂ u₃ v₃) : edgeEq u₁ v₁ u₃ v₃ := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

theorem edgeEq_mem_left {V : Type} {u₁ v₁ u₂ v₂ : V} (h : edgeEq u₁ v₁ u₂ v₂) :
    u₁ = u₂ ∨ u₁ = v₂ := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h1
  · exact Or.inr h1

theorem edgeEq_mem_right {V : Type} {u₁ v₁ u₂ v₂ : V} (h : edgeEq u₁ v₁ u₂ v₂) :
    v₁ = u₂ ∨ v₁ = v₂ := by
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact Or.inr h2
  · exact Or.inl h2

/-- Helper: if `p ∉ {u, v}`, then `edgeEq p q u v` is impossible. -/
private theorem edge_pin_right {V : Type} {p q u v : V}
    (h : edgeEq p q u v) (hp : p ≠ u ∧ p ≠ v) : False := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hp.1 h1
  · exact hp.2 h1

private theorem edge_pin_other {V : Type} {p q u v : V}
    (h : edgeEq p q u v) (hpu : p ≠ u) (hpv : p ≠ v) : False :=
  edge_pin_right h ⟨hpu, hpv⟩

private theorem edge_match_pair {V : Type} {p q u v : V}
    (h : edgeEq p q u v) (hnu : p ≠ u) : p = v ∧ q = u := by
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact False.elim (hnu h1)
  · exact ⟨h1, h2⟩

private theorem edge_match_second {V : Type} {p q u v : V}
    (h : edgeEq p q u v) (hpu : q ≠ u) : q = v ∧ p = u := by
  rcases h with ⟨h1, h2⟩ | ⟨_, h2⟩
  · exact ⟨h2, h1⟩
  · exact False.elim (hpu h2)

/-! ## Lemma B1: Unique Subcase II-b-2 Geometry of `U_B` (Universal Vertex Type `V`) -/

/-- Exact hypotheses from Vuong's Lemma 3.4 (`lem:donor`) and extremality (E1) for a link
    `q1 = (a, b, z) ∈ U_B` with free page `F1 = (a, b, x)`, boundary triangle `W* = (b, z, y)`,
    paired root `R1 = (a, z, v1)`, and untouched paired root `R2 = (f1_u, f1_v, w)` with
    outer page `A2 = (s2_u, s2_v, y')`. -/
structure LemmaB1Setup (V : Type) where
  a : V
  b : V
  z : V
  x : V
  w : V
  y : V
  v1 : V
  f1_u : V
  f1_v : V
  s2_u : V
  s2_v : V
  y' : V
  -- Basic triangle validity
  h_q1 : ValidTri a b z
  h_F1 : ValidTri a b x
  h_W : ValidTri b z y
  h_R1 : ValidTri a z v1
  h_R2 : ValidTri f1_u f1_v w
  h_A2 : ValidTri s2_u s2_v y'
  -- F1 ≠ q1, blue sides avoid {az, bz} and red base ab
  h_ax_ne_az : ¬ edgeEq a x a z
  h_ax_ne_bz : ¬ edgeEq a x b z
  h_bx_ne_az : ¬ edgeEq b x a z
  h_bx_ne_bz : ¬ edgeEq b x b z
  h_ab_not_R1 : ¬ inTri a b a z v1
  h_bz_not_R1 : ¬ inTri b z a z v1
  -- f1 ∈ {ax, bx} is the blue side of F1 on R2, and the other side avoids R2
  h_f1_choice : edgeEq f1_u f1_v a x ∨ edgeEq f1_u f1_v b x
  h_other_not_R2 :
    (edgeEq f1_u f1_v a x → ¬ inTri b x f1_u f1_v w) ∧
    (edgeEq f1_u f1_v b x → ¬ inTri a x f1_u f1_v w)
  -- R2 avoids {ab, az, bz} and is edge-disjoint from R1
  h_ab_not_R2 : ¬ inTri a b f1_u f1_v w
  h_az_not_R2 : ¬ inTri a z f1_u f1_v w
  h_bz_not_R2 : ¬ inTri b z f1_u f1_v w
  h_R2_disj_R1 : TriDisj f1_u f1_v w a z v1
  -- Spine s2 of A2 is an edge of R2 other than f1
  h_s2_choice : edgeEq s2_u s2_v f1_u w ∨ edgeEq s2_u s2_v f1_v w
  -- A2 is one-blue on O: its outer gates avoid known blue edges and {ab, az, bz}
  h_gates_avoid_R2 : ¬ inTri s2_u y' f1_u f1_v w ∧ ¬ inTri s2_v y' f1_u f1_v w
  h_gates_avoid_q1 :
    ¬ edgeEq s2_u y' a b ∧ ¬ edgeEq s2_v y' a b ∧
    ¬ edgeEq s2_u y' a z ∧ ¬ edgeEq s2_v y' a z ∧
    ¬ edgeEq s2_u y' b z ∧ ¬ edgeEq s2_v y' b z
  h_gates_avoid_F1 :
    ¬ edgeEq s2_u y' a x ∧ ¬ edgeEq s2_v y' a x ∧
    ¬ edgeEq s2_u y' b x ∧ ¬ edgeEq s2_v y' b x
  -- Vuong Lemma 3.4 (`lem:donor`): g(W*) ∈ {by, zy} is an outer gate of A2, and the other edge r(W*) ∉ B
  h_g_is_gate :
    ((edgeEq b y s2_u y' ∨ edgeEq b y s2_v y') ∧
       ¬ inTri z y f1_u f1_v w ∧ ¬ edgeEq z y a b ∧ ¬ edgeEq z y a x ∧ ¬ edgeEq z y b x ∧
       ¬ edgeEq z y a z ∧ ¬ edgeEq z y b z ∧ ¬ inTri z y a z v1 ∧
       ¬ edgeEq z y s2_u y' ∧ ¬ edgeEq z y s2_v y') ∨
    ((edgeEq z y s2_u y' ∨ edgeEq z y s2_v y') ∧
       ¬ inTri b y f1_u f1_v w ∧ ¬ edgeEq b y a b ∧ ¬ edgeEq b y a x ∧ ¬ edgeEq b y b x ∧
       ¬ edgeEq b y a z ∧ ¬ edgeEq b y b z ∧ ¬ inTri b y a z v1 ∧
       ¬ edgeEq b y s2_u y' ∧ ¬ edgeEq b y s2_v y')
  -- (E1) 2-for-1: Case 1's `{a,b,y}` and `A2` cannot both be valid edge-disjoint replacing R2
  h_E1_no_aby_A2 :
    ¬ (ValidTri a b y ∧
       ¬ edgeEq a b s2_u s2_v ∧ ¬ edgeEq a y s2_u s2_v ∧ ¬ edgeEq b y s2_u s2_v ∧
       ¬ edgeEq a b s2_u y' ∧ ¬ edgeEq a y s2_u y' ∧ ¬ edgeEq b y s2_u y' ∧
       ¬ edgeEq a b s2_v y' ∧ ¬ edgeEq a y s2_v y' ∧ ¬ edgeEq b y s2_v y')
  -- Spine `s1` of `A1` on `R1 = (a, z, v1)`: avoids `az ∈ E(q1) ⊆ E(H)` and free edge `ax ∈ E(F1)`.
  -- If `x = v1`, then `R1 = (a, z, x)` forces `s1 = zx`, and under Subcase II-b-2 (`f1 = bx`),
  -- `{A1, A2, F1}` is a valid 3-for-2 replacement for `{R1, R2}`, violating (E1).
  s1_u : V
  s1_v : V
  h_s1_in_R1 : inTri s1_u s1_v a z v1
  h_s1_ne_az : ¬ edgeEq s1_u s1_v a z
  h_s1_ne_ax : ¬ edgeEq s1_u s1_v a x
  h_E1_no_A1_A2_F1 : edgeEq s1_u s1_v z x → edgeEq f1_u f1_v b x → False

/-- Helper: in any `LemmaB1Setup`, `z` cannot equal `w`. -/
theorem lemma_B1_z_ne_w {V : Type} (s : LemmaB1Setup V) : s.z ≠ s.w := by
  intro hzw
  rcases s.h_f1_choice with hf | hf
  · rcases edgeEq_mem_left hf with ha | hx
    · apply s.h_az_not_R2; unfold inTri; right; left
      rw [ha, hzw]; exact Or.inl ⟨rfl, rfl⟩
    · have hb : s.f1_v = s.a := (edge_match_pair hf (by rw [hx]; exact s.h_F1.xz.symm)).2
      apply s.h_az_not_R2; unfold inTri; right; right
      rw [hb, hzw]; exact Or.inl ⟨rfl, rfl⟩
  · rcases edgeEq_mem_left hf with hb | hx
    · apply s.h_bz_not_R2; unfold inTri; right; left
      rw [hb, hzw]; exact Or.inl ⟨rfl, rfl⟩
    · have hb : s.f1_v = s.b := (edge_match_pair hf (by rw [hx]; exact s.h_F1.yz.symm)).2
      apply s.h_bz_not_R2; unfold inTri; right; right
      rw [hb, hzw]; exact Or.inl ⟨rfl, rfl⟩

/-- **Lemma B1 (Unique Geometry of `U_B`)**: Every valid setup is forced into Subcase II-b-2:
    `f1 = bx`, `s2 = bw`, `y' = y`, `y ∉ {b, x, w}`, `g(W*) = by`, `r(W*) = zy`, and `x ≠ v1`. -/
theorem lemma_B1_unique_geometry {V : Type} (s : LemmaB1Setup V) :
    edgeEq s.f1_u s.f1_v s.b s.x ∧
    edgeEq s.s2_u s.s2_v s.b s.w ∧
    s.y' = s.y ∧
    s.y ≠ s.b ∧ s.y ≠ s.x ∧ s.y ≠ s.w ∧
    (edgeEq s.b s.y s.s2_u s.y' ∨ edgeEq s.b s.y s.s2_v s.y') ∧
    s.x ≠ s.v1 := by
  have hzw : s.z ≠ s.w := lemma_B1_z_ne_w s
  have h_z_ne_x : s.z ≠ s.x := fun h => s.h_ax_ne_az (by rw [h]; exact Or.inl ⟨rfl, rfl⟩)
  -- Extract `z ∉ {f1_u, f1_v}`
  have hz_ne_f1 : s.z ≠ s.f1_u ∧ s.z ≠ s.f1_v := by
    constructor <;> intro h
    · rcases s.h_f1_choice with hf | hf
      · rcases hf with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact s.h_q1.xz (h1.symm.trans h.symm)
        · exact h_z_ne_x (h.trans h1)
      · rcases hf with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact s.h_q1.yz (h1.symm.trans h.symm)
        · exact h_z_ne_x (h.trans h1)
    · rcases s.h_f1_choice with hf | hf
      · rcases hf with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h_z_ne_x (h.trans h2)
        · exact s.h_q1.xz (h2.symm.trans h.symm)
      · rcases hf with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h_z_ne_x (h.trans h2)
        · exact s.h_q1.yz (h2.symm.trans h.symm)
  -- Helper: Case 1 (g(W*) = zy, r(W*) = by) is impossible for ALL vertex types V
  have h_not_case1 :
      ¬ ((edgeEq s.z s.y s.s2_u s.y' ∨ edgeEq s.z s.y s.s2_v s.y') ∧
         ¬ inTri s.b s.y s.f1_u s.f1_v s.w ∧ ¬ edgeEq s.b s.y s.a s.b ∧
         ¬ edgeEq s.b s.y s.a s.x ∧ ¬ edgeEq s.b s.y s.b s.x ∧
         ¬ edgeEq s.b s.y s.a s.z ∧ ¬ edgeEq s.b s.y s.b s.z ∧
         ¬ inTri s.b s.y s.a s.z s.v1 ∧
         ¬ edgeEq s.b s.y s.s2_u s.y' ∧ ¬ edgeEq s.b s.y s.s2_v s.y') := by
    rintro ⟨hg, hby_R2, hby_ab, _hby_ax, hby_bx, _hby_az, _hby_bz, _hby_R1, _hby_g1, _hby_g2⟩
    have hz_ne_s2 : s.z ≠ s.s2_u ∧ s.z ≠ s.s2_v := by
      rcases s.h_s2_choice with hs | hs
      · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨fun h => hz_ne_f1.1 (h.trans h1), fun h => hzw (h.trans h2)⟩
        · exact ⟨fun h => hzw (h.trans h1), fun h => hz_ne_f1.1 (h.trans h2)⟩
      · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨fun h => hz_ne_f1.2 (h.trans h1), fun h => hzw (h.trans h2)⟩
        · exact ⟨fun h => hzw (h.trans h1), fun h => hz_ne_f1.2 (h.trans h2)⟩
    have ⟨hy_in_s2, hy'_eq_z⟩ : (s.y = s.s2_u ∨ s.y = s.s2_v) ∧ s.y' = s.z := by
      rcases hg with h | h
      · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact False.elim (hz_ne_s2.1 h1)
        · exact ⟨Or.inl h2, h1.symm⟩
      · rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact False.elim (hz_ne_s2.2 h1)
        · exact ⟨Or.inr h2, h1.symm⟩
    have hy_in_R2 : s.y = s.f1_u ∨ s.y = s.f1_v ∨ s.y = s.w := by
      rcases hy_in_s2 with hy | hy <;> rcases s.h_s2_choice with hs | hs
      · rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl (hy.trans h1)
        · exact Or.inr (Or.inr (hy.trans h1))
      · rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inl (hy.trans h1))
        · exact Or.inr (Or.inr (hy.trans h1))
      · rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inr (hy.trans h2))
        · exact Or.inl (hy.trans h2)
      · rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inr (hy.trans h2))
        · exact Or.inr (Or.inl (hy.trans h2))
    have hy_ne_a : s.y ≠ s.a := by
      intro h; exact hby_ab (by rw [h]; exact Or.inr ⟨rfl, rfl⟩)
    have hy_ne_x : s.y ≠ s.x := by
      intro h; exact hby_bx (by rw [h]; exact Or.inl ⟨rfl, rfl⟩)
    have hy_eq_w : s.y = s.w := by
      rcases hy_in_R2 with hy | hy | hy
      · rcases s.h_f1_choice with hf | hf
        · rcases hf with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact False.elim (hy_ne_a (hy.trans h1))
          · exact False.elim (hy_ne_x (hy.trans h1))
        · rcases hf with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact False.elim (s.h_W.xz (hy.trans h1).symm)
          · exact False.elim (hy_ne_x (hy.trans h1))
      · rcases s.h_f1_choice with hf | hf
        · rcases hf with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact False.elim (hy_ne_x (hy.trans h2))
          · exact False.elim (hy_ne_a (hy.trans h2))
        · rcases hf with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact False.elim (hy_ne_x (hy.trans h2))
          · exact False.elim (s.h_W.xz (hy.trans h2).symm)
      · exact hy
    -- Branch on f1 = ax vs f1 = bx
    rcases s.h_f1_choice with hf | hf
    · -- f1 = ax: s2 cannot be aw (puts az ∈ E(A2)), so s2 = xw = xy, A2 = (x, y, z)
      have hs2_eq_xw : edgeEq s.s2_u s.s2_v s.x s.w := by
        rcases s.h_s2_choice with hs | hs
        · rcases hf with ⟨hfu, hfv⟩ | ⟨hfu, hfv⟩
          · exfalso
            rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact s.h_gates_avoid_q1.2.2.1 (by rw [h1, hfu, hy'_eq_z]; exact Or.inl ⟨rfl, rfl⟩)
            · exact s.h_gates_avoid_q1.2.2.2.1 (by rw [h2, hfu, hy'_eq_z]; exact Or.inl ⟨rfl, rfl⟩)
          · exact edgeEq_trans hs (by rw [hfu]; exact Or.inl ⟨rfl, rfl⟩)
        · rcases hf with ⟨hfu, hfv⟩ | ⟨hfu, hfv⟩
          · exact edgeEq_trans hs (by rw [hfv]; exact Or.inl ⟨rfl, rfl⟩)
          · exfalso
            rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact s.h_gates_avoid_q1.2.2.1 (by rw [h1, hfv, hy'_eq_z]; exact Or.inl ⟨rfl, rfl⟩)
            · exact s.h_gates_avoid_q1.2.2.2.1 (by rw [h2, hfv, hy'_eq_z]; exact Or.inl ⟨rfl, rfl⟩)
      have ha_ne_y : s.a ≠ s.y := hy_ne_a.symm
      have ha_ne_x : s.a ≠ s.x := s.h_F1.xz
      have hb_ne_x : s.b ≠ s.x := s.h_F1.yz
      have h_s2_mem : (s.s2_u = s.x ∧ s.s2_v = s.y) ∨ (s.s2_u = s.y ∧ s.s2_v = s.x) := by
        rw [← hy_eq_w] at hs2_eq_xw; exact hs2_eq_xw
      apply s.h_E1_no_aby_A2
      refine ⟨⟨s.h_q1.xy, ha_ne_y, s.h_W.xz⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        rcases h_s2_mem with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        simp only [hu, hv, hy'_eq_z, edgeEq] <;>
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      all_goals
        first
        | exact ha_ne_x h1 | exact ha_ne_x h2 | exact ha_ne_x h1.symm | exact ha_ne_x h2.symm
        | exact hb_ne_x h1 | exact hb_ne_x h2 | exact hb_ne_x h1.symm | exact hb_ne_x h2.symm
        | exact ha_ne_y h1 | exact ha_ne_y h2 | exact ha_ne_y h1.symm | exact ha_ne_y h2.symm
        | exact s.h_q1.xz h1 | exact s.h_q1.xz h2 | exact s.h_q1.xz h1.symm | exact s.h_q1.xz h2.symm
        | exact s.h_q1.yz h1 | exact s.h_q1.yz h2 | exact s.h_q1.yz h1.symm | exact s.h_q1.yz h2.symm
        | exact s.h_W.xz h1 | exact s.h_W.xz h2 | exact s.h_W.xz h1.symm | exact s.h_W.xz h2.symm
        | exact s.h_W.yz h1 | exact s.h_W.yz h2 | exact s.h_W.yz h1.symm | exact s.h_W.yz h2.symm
    · -- f1 = bx, y = w -> r = by = bw ∈ E(R2), contradiction!
      apply hby_R2
      rcases hf with ⟨hfu, _⟩ | ⟨_, hfv⟩
      · unfold inTri; right; left; rw [hy_eq_w, hfu]; exact Or.inl ⟨rfl, rfl⟩
      · unfold inTri; right; right; rw [hy_eq_w, hfv]; exact Or.inl ⟨rfl, rfl⟩
  -- Case 2 MUST hold: g(W*) = by, r(W*) = zy
  rcases s.h_g_is_gate with ⟨hg, _⟩ | hc1
  · -- First prove f1 = bx (if f1 = ax, then b ∉ V(R2) => y' = b => ab or bx ∈ E(A2))
    have hf1_eq_bx : edgeEq s.f1_u s.f1_v s.b s.x := by
      rcases s.h_f1_choice with hf | hf
      · exfalso
        have h_b_ne_a : s.b ≠ s.a := s.h_q1.xy.symm
        have h_b_ne_x : s.b ≠ s.x := s.h_F1.yz
        have h_b_ne_w : s.b ≠ s.w := by
          intro hbw
          apply s.h_ab_not_R2
          rcases hf with ⟨hfu, _⟩ | ⟨_, hfv⟩
          · unfold inTri; right; left; rw [hfu, hbw]; exact Or.inl ⟨rfl, rfl⟩
          · unfold inTri; right; right; rw [hfv, hbw]; exact Or.inl ⟨rfl, rfl⟩
        have hb_ne_s2 : s.b ≠ s.s2_u ∧ s.b ≠ s.s2_v := by
          rcases s.h_s2_choice with hs | hs
          · rcases hf with ⟨hfu, _⟩ | ⟨hfu, _⟩
            · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨fun h => h_b_ne_a (h.trans (h1.trans hfu)), fun h => h_b_ne_w (h.trans h2)⟩
              · exact ⟨fun h => h_b_ne_w (h.trans h1), fun h => h_b_ne_a (h.trans (h2.trans hfu))⟩
            · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨fun h => h_b_ne_x (h.trans (h1.trans hfu)), fun h => h_b_ne_w (h.trans h2)⟩
              · exact ⟨fun h => h_b_ne_w (h.trans h1), fun h => h_b_ne_x (h.trans (h2.trans hfu))⟩
          · rcases hf with ⟨_, hfv⟩ | ⟨_, hfv⟩
            · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨fun h => h_b_ne_x (h.trans (h1.trans hfv)), fun h => h_b_ne_w (h.trans h2)⟩
              · exact ⟨fun h => h_b_ne_w (h.trans h1), fun h => h_b_ne_x (h.trans (h2.trans hfv))⟩
            · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨fun h => h_b_ne_a (h.trans (h1.trans hfv)), fun h => h_b_ne_w (h.trans h2)⟩
              · exact ⟨fun h => h_b_ne_w (h.trans h1), fun h => h_b_ne_a (h.trans (h2.trans hfv))⟩
        have hy'_eq_b : s.y' = s.b := by
          rcases hg with h | h
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact False.elim (hb_ne_s2.1 h1)
            · exact h1.symm
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact False.elim (hb_ne_s2.2 h1)
            · exact h1.symm
        have h_nonw_in_s2 : (s.a = s.s2_u ∨ s.a = s.s2_v) ∨ (s.x = s.s2_u ∨ s.x = s.s2_v) := by
          rcases s.h_s2_choice with hs | hs <;> rcases hf with ⟨hfu, hfv⟩ | ⟨hfu, hfv⟩
          · rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl (Or.inl (hfu.symm.trans h1.symm))
            · exact Or.inl (Or.inr (hfu.symm.trans h2.symm))
          · rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inr (Or.inl (hfu.symm.trans h1.symm))
            · exact Or.inr (Or.inr (hfu.symm.trans h2.symm))
          · rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inr (Or.inl (hfv.symm.trans h1.symm))
            · exact Or.inr (Or.inr (hfv.symm.trans h2.symm))
          · rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl (Or.inl (hfv.symm.trans h1.symm))
            · exact Or.inl (Or.inr (hfv.symm.trans h2.symm))
        rcases h_nonw_in_s2 with (h | h) | (h | h)
        · exact s.h_gates_avoid_q1.1 (by rw [← h, hy'_eq_b]; exact Or.inl ⟨rfl, rfl⟩)
        · exact s.h_gates_avoid_q1.2.1 (by rw [← h, hy'_eq_b]; exact Or.inl ⟨rfl, rfl⟩)
        · exact s.h_gates_avoid_F1.2.2.1 (by rw [← h, hy'_eq_b]; exact Or.inr ⟨rfl, rfl⟩)
        · exact s.h_gates_avoid_F1.2.2.2 (by rw [← h, hy'_eq_b]; exact Or.inr ⟨rfl, rfl⟩)
      · exact hf
    -- Next prove s2 = bw (cannot be xw, since then b ∉ s2 => y' = b => bx ∈ E(A2))
    have hs2_eq_bw : edgeEq s.s2_u s.s2_v s.b s.w := by
      rcases s.h_s2_choice with hs | hs
      · rcases hf1_eq_bx with ⟨hfu, hfv⟩ | ⟨hfu, hfv⟩
        · exact edgeEq_trans hs (by rw [hfu]; exact Or.inl ⟨rfl, rfl⟩)
        · exfalso
          have h_b_ne_x : s.b ≠ s.x := s.h_F1.yz
          have h_b_ne_w : s.b ≠ s.w := fun h => s.h_R2.yz (by rw [hfv, ← h])
          have hb_ne_s2 : s.b ≠ s.s2_u ∧ s.b ≠ s.s2_v := by
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨fun h => h_b_ne_x (h.trans (h1.trans hfu)), fun h => h_b_ne_w (h.trans h2)⟩
            · exact ⟨fun h => h_b_ne_w (h.trans h1), fun h => h_b_ne_x (h.trans (h2.trans hfu))⟩
          have hy'_eq_b : s.y' = s.b := by
            rcases hg with h | h
            · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact False.elim (hb_ne_s2.1 h1)
              · exact h1.symm
            · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact False.elim (hb_ne_s2.2 h1)
              · exact h1.symm
          rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact s.h_gates_avoid_F1.2.2.1 (by rw [h1, hfu, hy'_eq_b]; exact Or.inr ⟨rfl, rfl⟩)
          · exact s.h_gates_avoid_F1.2.2.2 (by rw [h2, hfu, hy'_eq_b]; exact Or.inr ⟨rfl, rfl⟩)
      · rcases hf1_eq_bx with ⟨hfu, hfv⟩ | ⟨hfu, hfv⟩
        · exfalso
          have h_b_ne_x : s.b ≠ s.x := s.h_F1.yz
          have h_b_ne_w : s.b ≠ s.w := fun h => s.h_R2.xz (by rw [hfu, ← h])
          have hb_ne_s2 : s.b ≠ s.s2_u ∧ s.b ≠ s.s2_v := by
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨fun h => h_b_ne_x (h.trans (h1.trans hfv)), fun h => h_b_ne_w (h.trans h2)⟩
            · exact ⟨fun h => h_b_ne_w (h.trans h1), fun h => h_b_ne_x (h.trans (h2.trans hfv))⟩
          have hy'_eq_b : s.y' = s.b := by
            rcases hg with h | h
            · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact False.elim (hb_ne_s2.1 h1)
              · exact h1.symm
            · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact False.elim (hb_ne_s2.2 h1)
              · exact h1.symm
          rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact s.h_gates_avoid_F1.2.2.1 (by rw [h1, hfv, hy'_eq_b]; exact Or.inr ⟨rfl, rfl⟩)
          · exact s.h_gates_avoid_F1.2.2.2 (by rw [h2, hfv, hy'_eq_b]; exact Or.inr ⟨rfl, rfl⟩)
        · exact edgeEq_trans hs (by rw [hfv]; exact Or.inl ⟨rfl, rfl⟩)
    -- Since b ∈ {s2_u, s2_v} and b ≠ y', g = by forces y' = y.
    have hy'_eq_y : s.y' = s.y := by
      rcases hg with h | h
      · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2.symm
        · exfalso
          rcases hs2_eq_bw with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact (s.h_A2.xz (hu.trans h1)).elim
          · exact (s.h_A2.yz (hv.trans h1)).elim
      · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2.symm
        · exfalso
          rcases hs2_eq_bw with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact (s.h_A2.xz (hu.trans h1)).elim
          · exact (s.h_A2.yz (hv.trans h1)).elim
    have hy_ne_b : s.y ≠ s.b := s.h_W.xz.symm
    have hy_ne_w : s.y ≠ s.w := by
      intro hyw
      rcases hs2_eq_bw with ⟨_, hv⟩ | ⟨hu, _⟩
      · exact s.h_A2.yz (hv.trans (hyw.symm.trans hy'_eq_y.symm))
      · exact s.h_A2.xz (hu.trans (hyw.symm.trans hy'_eq_y.symm))
    have hy_ne_x : s.y ≠ s.x := by
      intro hyx
      have : edgeEq s.s2_u s.y' s.b s.x ∨ edgeEq s.s2_v s.y' s.b s.x := by
        rcases hs2_eq_bw with ⟨hu, _⟩ | ⟨_, hv⟩
        · exact Or.inl (by rw [hu, hy'_eq_y, hyx]; exact Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (by rw [hv, hy'_eq_y, hyx]; exact Or.inl ⟨rfl, rfl⟩)
      rcases this with h | h
      · exact s.h_gates_avoid_F1.2.2.1 h
      · exact s.h_gates_avoid_F1.2.2.2 h
    -- Derive `x ≠ v1` genuinely from `A1`'s spine `s1` on `R1 = (a, z, v1)` and Subcase II-b-2 (`f1 = bx`).
    have hxne : s.x ≠ s.v1 := by
      intro hxv
      have hs1_R1 : inTri s.s1_u s.s1_v s.a s.z s.x := hxv.symm ▸ s.h_s1_in_R1
      rcases hs1_R1 with h1 | h2 | h3
      · exact s.h_s1_ne_az h1
      · exact s.h_s1_ne_ax h2
      · exact s.h_E1_no_A1_A2_F1 h3 hf1_eq_bx
    exact ⟨hf1_eq_bx, hs2_eq_bw, hy'_eq_y, hy_ne_b, hy_ne_x, hy_ne_w, hg, hxne⟩
  · exact False.elim (h_not_case1 hc1)

/-- **Corollary (`|X(q1)| = 1`)**: Under Subcase II-b-2 (`R2 = (b, x, w)`, spine `bw`, `ab ∉ E(R2)`),
    any free page `F1' = (a, b, x')` meeting `R2` on a non-spine edge (`bx` or `xw`) satisfies `x' = x`. -/
theorem lemma_B1_unique_free_page {V : Type} (a b x w x' : V)
    (h_R2 : ValidTri b x w)
    (h_F1' : ValidTri a b x')
    (h_ab_not_R2 : ¬ inTri a b b x w)
    (h_meet_or : edgeEq a x' b x ∨ edgeEq b x' b x ∨ edgeEq a x' x w ∨ edgeEq b x' x w) :
    x' = x := by
  have h_a_ne_x : a ≠ x := by
    intro h; apply h_ab_not_R2; unfold inTri; left; rw [h]; exact Or.inr ⟨rfl, rfl⟩
  have h_a_ne_w : a ≠ w := by
    intro h; apply h_ab_not_R2; unfold inTri; right; left; rw [h]; exact Or.inr ⟨rfl, rfl⟩
  rcases h_meet_or with h | h | h | h
  · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact False.elim (h_F1'.xy h1)
    · exact False.elim (h_a_ne_x h1)
  · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact False.elim (h_R2.xy.symm h1.symm)
  · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact False.elim (h_a_ne_x h1)
    · exact False.elim (h_a_ne_w h1)
  · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact False.elim (h_R2.xy h1)
    · exact False.elim (h_R2.xz h1)

/-! ## Lemma B2 (`t = 3` Impossibility): Universal Vertex Type `V` -/

/-- **Lemma B2 (`t = 3` Impossibility)**: Under Subcase II-b-2 (`U1 = (b, z, u1)`, `U2 = (a, x, u2)`,
    `W* = (b, z, y)` with `r(W*) = zy ∉ B`), any 1-red triangle `q2` combining one free edge of `U2`
    (`au2` or `xu2`) with one free edge of `U1` (`bu1` or `zu1`) forces `u1 = u2` and `q2 = (x, z, u1)`,
    yielding three valid pairwise edge-disjoint triangles `{(a, b, u1), (x, z, u1), (b, z, y)}`
    whose blue edges lie strictly inside `E(U1) ∪ E(U2)` — contradicting (E1). -/
theorem lemma_B2_t3_impossible {V : Type} (a b z x u1 u2 y : V)
    (h_F1 : ValidTri a b x)
    (h_q1 : ValidTri a b z)
    (h_z_ne_x : z ≠ x)
    (h_U1 : ValidTri b z u1)
    (h_U2 : ValidTri a x u2)
    (h_W : ValidTri b z y)
    (h_ab_not_U1 : ¬ inTri a b b z u1)
    (h_ab_not_U2 : ¬ inTri a b a x u2)
    (h_bx_not_U1 : ¬ inTri b x b z u1)
    (h_az_not_U2 : ¬ inTri a z a x u2)
    (h_y_ne_a : y ≠ a)
    (h_y_ne_x : y ≠ x)
    (h_y_ne_u1 : y ≠ u1)
    (q2_e1_u q2_e1_v q2_e2_u q2_e2_v : V)
    (h_e1 : edgeEq q2_e1_u q2_e1_v a u2 ∨ edgeEq q2_e1_u q2_e1_v x u2)
    (h_e2 : edgeEq q2_e2_u q2_e2_v b u1 ∨ edgeEq q2_e2_u q2_e2_v z u1)
    (h_share : q2_e1_u = q2_e2_u ∨ q2_e1_u = q2_e2_v ∨ q2_e1_v = q2_e2_u ∨ q2_e1_v = q2_e2_v)
    (h_q2_not_ab : ¬ (edgeEq q2_e1_u q2_e1_v a u2 ∧ edgeEq q2_e2_u q2_e2_v b u1))
    (h_q2_not_az : ¬ (edgeEq q2_e1_u q2_e1_v a u2 ∧ edgeEq q2_e2_u q2_e2_v z u1))
    (h_q2_not_bx : ¬ (edgeEq q2_e1_u q2_e1_v x u2 ∧ edgeEq q2_e2_u q2_e2_v b u1))
    (h_no_3_for_2 :
      ¬ (ValidTri a b u1 ∧ ValidTri x z u1 ∧ ValidTri b z y ∧
         TriDisj a b u1 x z u1 ∧ TriDisj a b u1 b z y ∧ TriDisj x z u1 b z y)) :
    False := by
  have _ := h_U2
  have h_a_ne_u1 : a ≠ u1 := by
    intro h; apply h_ab_not_U1; unfold inTri; right; left; rw [h]; exact Or.inr ⟨rfl, rfl⟩
  have h_x_ne_u1 : x ≠ u1 := by
    intro h; apply h_bx_not_U1; unfold inTri; right; left; rw [h]; exact Or.inl ⟨rfl, rfl⟩
  have h_b_ne_u2 : b ≠ u2 := by
    intro h; apply h_ab_not_U2; unfold inTri; right; left; rw [h]; exact Or.inl ⟨rfl, rfl⟩
  have h_z_ne_u2 : z ≠ u2 := by
    intro h; apply h_az_not_U2; unfold inTri; right; left; rw [h]; exact Or.inl ⟨rfl, rfl⟩
  have h_a_ne_b : a ≠ b := h_q1.xy
  have h_a_ne_z : a ≠ z := h_q1.xz
  have h_x_ne_b : x ≠ b := h_F1.yz.symm
  have h_x_ne_z : x ≠ z := h_z_ne_x.symm
  have h_only_xz : edgeEq q2_e1_u q2_e1_v x u2 ∧ edgeEq q2_e2_u q2_e2_v z u1 := by
    rcases h_e1 with h1 | h1 <;> rcases h_e2 with h2 | h2
    · exact False.elim (h_q2_not_ab ⟨h1, h2⟩)
    · exact False.elim (h_q2_not_az ⟨h1, h2⟩)
    · exact False.elim (h_q2_not_bx ⟨h1, h2⟩)
    · exact ⟨h1, h2⟩
  have hu_eq : u2 = u1 := by
    have hmem1 : ∀ v, (v = q2_e1_u ∨ v = q2_e1_v) → (v = x ∨ v = u2) := by
      intro v hv
      rcases h_only_xz.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hv with rfl | rfl
        · exact Or.inl h1
        · exact Or.inr h2
      · rcases hv with rfl | rfl
        · exact Or.inr h1
        · exact Or.inl h2
    have hmem2 : ∀ v, (v = q2_e2_u ∨ v = q2_e2_v) → (v = z ∨ v = u1) := by
      intro v hv
      rcases h_only_xz.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hv with rfl | rfl
        · exact Or.inl h1
        · exact Or.inr h2
      · rcases hv with rfl | rfl
        · exact Or.inr h1
        · exact Or.inl h2
    have hcom : ∃ v, (v = x ∨ v = u2) ∧ (v = z ∨ v = u1) := by
      rcases h_share with h | h | h | h
      · exact ⟨q2_e1_u, hmem1 _ (Or.inl rfl), hmem2 _ (Or.inl h)⟩
      · exact ⟨q2_e1_u, hmem1 _ (Or.inl rfl), hmem2 _ (Or.inr h)⟩
      · exact ⟨q2_e1_v, hmem1 _ (Or.inr rfl), hmem2 _ (Or.inl h)⟩
      · exact ⟨q2_e1_v, hmem1 _ (Or.inr rfl), hmem2 _ (Or.inr h)⟩
    rcases hcom with ⟨v, hv1, hv2⟩
    rcases hv1 with rfl | rfl <;> rcases hv2 with hvz | hvu
    · exact False.elim (h_x_ne_z hvz)
    · exact False.elim (h_x_ne_u1 hvu)
    · exact False.elim (h_z_ne_u2 hvz.symm)
    · exact hvu
  have _ := hu_eq; have _ := h_b_ne_u2
  have h_b_ne_u1 : b ≠ u1 := h_U1.xz
  have h_z_ne_u1 : z ≠ u1 := h_U1.yz
  have h_b_ne_z : b ≠ z := h_q1.yz
  have h_a_ne_x : a ≠ x := h_F1.xz
  have h_y_ne_b : y ≠ b := h_W.xz.symm
  have h_y_ne_z : y ≠ z := h_W.yz.symm
  apply h_no_3_for_2
  refine ⟨⟨h_a_ne_b, h_a_ne_u1, h_b_ne_u1⟩,
          ⟨h_x_ne_z, h_x_ne_u1, h_z_ne_u1⟩,
          h_W, ?_, ?_, ?_⟩
  all_goals
    unfold TriDisj inTri edgeEq
    refine ⟨?_, ?_, ?_⟩ <;>
    rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
  all_goals
    solve
    | exact h_a_ne_b h1 | exact h_a_ne_b h2 | exact h_a_ne_b h1.symm | exact h_a_ne_b h2.symm
    | exact h_a_ne_z h1 | exact h_a_ne_z h2 | exact h_a_ne_z h1.symm | exact h_a_ne_z h2.symm
    | exact h_a_ne_x h1 | exact h_a_ne_x h2 | exact h_a_ne_x h1.symm | exact h_a_ne_x h2.symm
    | exact h_a_ne_u1 h1 | exact h_a_ne_u1 h2 | exact h_a_ne_u1 h1.symm | exact h_a_ne_u1 h2.symm
    | exact h_b_ne_z h1 | exact h_b_ne_z h2 | exact h_b_ne_z h1.symm | exact h_b_ne_z h2.symm
    | exact h_x_ne_b h1 | exact h_x_ne_b h2 | exact h_x_ne_b h1.symm | exact h_x_ne_b h2.symm
    | exact h_b_ne_u1 h1 | exact h_b_ne_u1 h2 | exact h_b_ne_u1 h1.symm | exact h_b_ne_u1 h2.symm
    | exact h_x_ne_z h1 | exact h_x_ne_z h2 | exact h_x_ne_z h1.symm | exact h_x_ne_z h2.symm
    | exact h_x_ne_u1 h1 | exact h_x_ne_u1 h2 | exact h_x_ne_u1 h1.symm | exact h_x_ne_u1 h2.symm
    | exact h_z_ne_u1 h1 | exact h_z_ne_u1 h2 | exact h_z_ne_u1 h1.symm | exact h_z_ne_u1 h2.symm
    | exact h_y_ne_a h1 | exact h_y_ne_a h2 | exact h_y_ne_a h1.symm | exact h_y_ne_a h2.symm
    | exact h_y_ne_b h1 | exact h_y_ne_b h2 | exact h_y_ne_b h1.symm | exact h_y_ne_b h2.symm
    | exact h_y_ne_x h1 | exact h_y_ne_x h2 | exact h_y_ne_x h1.symm | exact h_y_ne_x h2.symm
    | exact h_y_ne_z h1 | exact h_y_ne_z h2 | exact h_y_ne_z h1.symm | exact h_y_ne_z h2.symm
    | exact h_y_ne_u1 h1 | exact h_y_ne_u1 h2 | exact h_y_ne_u1 h1.symm | exact h_y_ne_u1 h2.symm

/-! ## Kernel-Checked Verification of the 4 Fallback Weight-3 Coloring Rules (Theorem 3)
    Verified by Lean's kernel via `decide` (NO `native_decide`). -/

/-- Check bit `i` of coloring mask `m`. -/
private def bitAt (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1

/-- Count how many masks in `[0, n)` satisfy predicate `p`. -/
private def countMasks (n : Nat) (p : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => (if p k then 1 else 0) + countMasks k p

/-- Check whether `p` covers every dangerous mask in `[0, n)`. -/
private def coversAll (n : Nat) (danger fire : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => (!danger k || fire k) && coversAll k danger fire

private def fireCaseI (m : Nat) : Bool :=
  (bitAt m 0 != bitAt m 1) && ((bitAt m 3 != bitAt m 0) || (bitAt m 4 != bitAt m 0))
private def dangerCaseI (m : Nat) : Bool :=
  ((bitAt m 0 != bitAt m 1) && (bitAt m 0 != bitAt m 3)) ||
  ((bitAt m 0 != bitAt m 1) && (bitAt m 0 != bitAt m 4))

private def fireCaseII (m : Nat) : Bool :=
  (bitAt m 0 != bitAt m 1) && ((bitAt m 3 != bitAt m 0) || (bitAt m 4 != bitAt m 1))
private def dangerCaseII (m : Nat) : Bool :=
  ((bitAt m 0 != bitAt m 1) && (bitAt m 0 != bitAt m 3)) ||
  ((bitAt m 0 != bitAt m 1) && (bitAt m 1 != bitAt m 4))

private def fireCaseIII (m : Nat) : Bool :=
  (bitAt m 1 == bitAt m 3) && ((bitAt m 0 != bitAt m 1) || (bitAt m 2 != bitAt m 1))
private def dangerCaseIII (m : Nat) : Bool :=
  ((bitAt m 0 != bitAt m 1) && (bitAt m 0 != bitAt m 3)) ||
  ((bitAt m 2 != bitAt m 1) && (bitAt m 2 != bitAt m 3))

private def fireCaseIV (m : Nat) : Bool :=
  (bitAt m 0 == bitAt m 1) && ((bitAt m 2 != bitAt m 0) || (bitAt m 3 != bitAt m 0))
private def dangerCaseIV (m : Nat) : Bool :=
  ((bitAt m 2 != bitAt m 1) && (bitAt m 2 != bitAt m 0)) ||
  ((bitAt m 3 != bitAt m 0) && (bitAt m 3 != bitAt m 1))

theorem weight3_case_i_valid :
    coversAll 32 dangerCaseI fireCaseI = true ∧ 8 * countMasks 32 fireCaseI = 3 * 32 := by decide

theorem weight3_case_ii_valid :
    coversAll 32 dangerCaseII fireCaseII = true ∧ 8 * countMasks 32 fireCaseII = 3 * 32 := by decide

theorem weight3_case_iii_valid :
    coversAll 16 dangerCaseIII fireCaseIII = true ∧ 8 * countMasks 16 fireCaseIII = 3 * 16 := by decide

theorem weight3_case_iv_valid :
    coversAll 16 dangerCaseIV fireCaseIV = true ∧ 8 * countMasks 16 fireCaseIV = 3 * 16 := by decide

end Tuza413
