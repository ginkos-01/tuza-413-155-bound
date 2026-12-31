import Tuza413.LemmaD2_HingesAndMarks

/-!
# Layer 3D: Lemma D3 (Exact `15/32` Hinge Weight for `n_f = 2` & Strict Weight-32 Averaging)

Proves (zero Mathlib, zero `sorry`, zero global `axiom`, zero `native_decide`):
1. Axiom-free exact coloring counts via kernel `decide`:
   - `n_f = 1` (`r = 2` base vertices): `6 / 16 = 12 / 32 = 3 / 8`
   - `n_f = 2`, shared base vertex (`r = 3`): `14 / 32 < 15 / 32`
   - `n_f = 2`, disjoint bases (`r = 4`): `30 / 64 = 15 / 32`
   - Constant colorings `χ ≡ false` and `χ ≡ true` never fire the `n_f = 2` rule.
2. Symbolic universal-type (`∀ V : Type`) coverage theorem: the `n_f = 2` rule fires
   whenever any of the 4 one-gate check triangles across the two private sources
   sharing hinge `{z, x}` (in either orientation) has both blue edges crossing `χ`.
3. Exact weight-32 per-hinge identity & summed `List HingeEntry` partition identities:
   - `j1 + j2 + j3p = j`
   - `j1 + 2 * j2 + 2 * j3p + D_hinge = b`
   - `j3p ≤ D_hinge`
   - `sumWeight32 + 4 * D_hinge + j2 = 4 * b + 8 * j`
4. Strict weight-32 averaging (`32 * N * tau + 32 ≤ N * W32 → 32 * tau + 1 ≤ W32`).
-/

namespace Tuza413

/-! ## Part (1): Exact Firing Counts (Axiom-Free Kernel `decide`) -/

/-- `n_f = 2` hinge rule: hinge `z, x` is monochromatic and at least one base vertex differs. -/
def hingeRule4 (cz cx cu1 cv1 cu2 cv2 : Bool) : Bool :=
  (cz == cx) && ((cu1 != cz) || (cv1 != cz) || (cu2 != cz) || (cv2 != cz))

/-- `n_f = 2` hinge rule with 1 shared base vertex (`u1 = u2`). -/
def hingeRule3 (cz cx cu1 cv1 cv2 : Bool) : Bool :=
  (cz == cx) && ((cu1 != cz) || (cv1 != cz) || (cv2 != cz))

/-- `n_f = 1` hinge rule (`r = 2` base vertices). -/
def hingeRule2 (cz cx cu1 cv1 : Bool) : Bool :=
  (cz == cx) && ((cu1 != cz) || (cv1 != cz))

def countBool2 (f : Bool → Bool → Bool) : Nat :=
  [false, true].foldl (fun acc a =>
    [false, true].foldl (fun acc b =>
      if f a b then acc + 1 else acc) acc) 0

def countHinge2 : Nat :=
  [false, true].foldl (fun acc cz =>
    [false, true].foldl (fun acc cx =>
      [false, true].foldl (fun acc cu1 =>
        [false, true].foldl (fun acc cv1 =>
          if hingeRule2 cz cx cu1 cv1 then acc + 1 else acc) acc) acc) acc) 0

def countHinge3 : Nat :=
  [false, true].foldl (fun acc cz =>
    [false, true].foldl (fun acc cx =>
      [false, true].foldl (fun acc cu1 =>
        [false, true].foldl (fun acc cv1 =>
          [false, true].foldl (fun acc cv2 =>
            if hingeRule3 cz cx cu1 cv1 cv2 then acc + 1 else acc) acc) acc) acc) acc) 0

def countHinge4 : Nat :=
  [false, true].foldl (fun acc cz =>
    [false, true].foldl (fun acc cx =>
      [false, true].foldl (fun acc cu1 =>
        [false, true].foldl (fun acc cv1 =>
          [false, true].foldl (fun acc cu2 =>
            [false, true].foldl (fun acc cv2 =>
              if hingeRule4 cz cx cu1 cv1 cu2 cv2 then acc + 1 else acc) acc) acc) acc) acc) acc) 0

theorem hinge_n1_exact_count_6_of_16 : countHinge2 = 6 := by decide

theorem hinge_n2_shared_base_count_14_of_32 : countHinge3 = 14 := by decide

theorem hinge_n2_disjoint_base_count_30_of_64 : countHinge4 = 30 := by decide

/-- Both constant colorings fail to fire the `n_f = 2` rule (preserves Song Lemma 3.1). -/
theorem hinge_n2_monochromatic_zero :
    hingeRule4 false false false false false false = false ∧
    hingeRule4 true true true true true true = false ∧
    hingeRule3 false false false false false = false ∧
    hingeRule3 true true true true true = false := by decide

/-! ## Part (2): Symbolic Universal-Type Coverage Theorem (`∀ V : Type`) -/

/-- A one-gate check triangle `(u, z, x)` is dangerous under `χ` when both blue edges
    `uz` and `ux` cross `χ` (i.e., `χ u ≠ χ z` and `χ u ≠ χ x`). -/
def isDangerousCheck {V : Type} (χ : V → Bool) (u z x : V) : Prop :=
  χ u ≠ χ z ∧ χ u ≠ χ x

/-- **Lemma D3 (Coverage)**: For any vertex type `V`, any 2-coloring `χ : V → Bool`,
    and any two private sources `(u1, v1, z1, x1)` and `(u2, v2, z2, x2)` whose hinges
    both equal `{z, x}` (in either endpoint orientation), if ANY of their four one-gate
    check triangles is dangerous, then the single `n_f = 2` weight-32 rule fires. -/
theorem lemma_D3_n2_rule_covers_all_four_contacts
    {V : Type} (χ : V → Bool)
    (z x u1 v1 z1 x1 u2 v2 z2 x2 : V)
    (hh1 : (z1 = z ∧ x1 = x) ∨ (z1 = x ∧ x1 = z))
    (hh2 : (z2 = z ∧ x2 = x) ∨ (z2 = x ∧ x2 = z))
    (hbad : isDangerousCheck χ u1 z1 x1 ∨ isDangerousCheck χ v1 z1 x1 ∨
            isDangerousCheck χ u2 z2 x2 ∨ isDangerousCheck χ v2 z2 x2) :
    hingeRule4 (χ z) (χ x) (χ u1) (χ v1) (χ u2) (χ v2) = true := by
  unfold hingeRule4 isDangerousCheck at *
  rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hh1 with ⟨hz1, hx1⟩ | ⟨hz1, hx1⟩ <;> (rw [hz1] at h1; rw [hx1] at h2) <;>
      cases hz : χ z <;> cases hx : χ x <;> cases hu : χ u1 <;> simp_all
  · rcases hh1 with ⟨hz1, hx1⟩ | ⟨hz1, hx1⟩ <;> (rw [hz1] at h1; rw [hx1] at h2) <;>
      cases hz : χ z <;> cases hx : χ x <;> cases hv : χ v1 <;> simp_all
  · rcases hh2 with ⟨hz2, hx2⟩ | ⟨hz2, hx2⟩ <;> (rw [hz2] at h1; rw [hx2] at h2) <;>
      cases hz : χ z <;> cases hx : χ x <;> cases hu : χ u2 <;> simp_all
  · rcases hh2 with ⟨hz2, hx2⟩ | ⟨hz2, hx2⟩ <;> (rw [hz2] at h1; rw [hx2] at h2) <;>
      cases hz : χ z <;> cases hx : χ x <;> cases hv : χ v2 <;> simp_all

/-! ## Part (3): Exact Weight-32 Per-Hinge & Summed List Accounting -/

/-- Exact hinge rule weight in 32-units (`12 = 3 * 4` for `n = 1`, `15` for `n = 2`,
    `16 = 4 * 4` for `n ≥ 3`). -/
def hingeWeight32 (n : Nat) : Nat :=
  if n ≤ 1 then 12 else if n = 2 then 15 else 16

theorem hinge_weight32_identity (n : Nat) (hn : 1 ≤ n) :
    hingeWeight32 n + 4 * hingeSlack n + (if n = 2 then 1 else 0) = 4 * n + 8 := by
  unfold hingeWeight32 hingeSlack
  by_cases h1 : n ≤ 1
  · have hne2 : n ≠ 2 := by omega
    simp [h1, hne2]; omega
  · by_cases h2 : n = 2
    · simp [h2]
    · simp [h1, h2]; omega

def sumJ1 : List HingeEntry → Nat
  | [] => 0
  | h :: tl => (if h.n_f = 1 then 1 else 0) + sumJ1 tl

def sumJ2 : List HingeEntry → Nat
  | [] => 0
  | h :: tl => (if h.n_f = 2 then 1 else 0) + sumJ2 tl

def sumJ3p : List HingeEntry → Nat
  | [] => 0
  | h :: tl => (if 3 ≤ h.n_f then 1 else 0) + sumJ3p tl

def sumWeight32 : List HingeEntry → Nat
  | [] => 0
  | h :: tl => hingeWeight32 h.n_f + sumWeight32 tl

/-- **Lemma D3 (j-partition)**: `j_1 + j_2 + j_{≥3} = j`. -/
theorem lemma_D3_j_partition (hs : List HingeEntry) :
    sumJ1 hs + sumJ2 hs + sumJ3p hs = hs.length := by
  induction hs with
  | nil => simp [sumJ1, sumJ2, sumJ3p]
  | cons hd tl ih =>
    have hn := hd.hn
    simp only [sumJ1, sumJ2, sumJ3p, List.length_cons]
    by_cases h1 : hd.n_f = 1
    · simp [h1]; omega
    · by_cases h2 : hd.n_f = 2
      · simp [h2]; omega
      · have h3 : 3 ≤ hd.n_f := by omega
        simp [h1, h2, h3]; omega

/-- **Lemma D3 (b-partition)**: `j_1 + 2 * j_2 + 2 * j_{≥3} + D_hinge = b`. -/
theorem lemma_D3_b_partition (hs : List HingeEntry) :
    sumJ1 hs + 2 * sumJ2 hs + 2 * sumJ3p hs + sumD hs = sumB hs := by
  induction hs with
  | nil => simp [sumJ1, sumJ2, sumJ3p, sumD, sumB]
  | cons hd tl ih =>
    have hn := hd.hn
    simp only [sumJ1, sumJ2, sumJ3p, sumD, sumB, hingeSlack]
    by_cases h1 : hd.n_f = 1
    · simp [h1]; omega
    · by_cases h2 : hd.n_f = 2
      · simp [h2]; omega
      · have h3 : 3 ≤ hd.n_f := by omega
        simp [h1, h2, h3]; omega

/-- **Lemma D3 (`j_{≥3} ≤ D_hinge`)**: each hinge with `n_f ≥ 3` contributes at least `1` to `D_hinge`. -/
theorem lemma_D3_j3p_le_D (hs : List HingeEntry) :
    sumJ3p hs ≤ sumD hs := by
  induction hs with
  | nil => simp [sumJ3p, sumD]
  | cons hd tl ih =>
    simp only [sumJ3p, sumD, hingeSlack]
    by_cases h3 : 3 ≤ hd.n_f <;> simp [h3] <;> omega

/-- **Lemma D3 (Exact Weight-32 Sum)**:
    `sumWeight32 + 4 * D_hinge + j_2 = 4 * b + 8 * j`. -/
theorem lemma_D3_weight32_sum (hs : List HingeEntry) :
    sumWeight32 hs + 4 * sumD hs + sumJ2 hs = 4 * sumB hs + 8 * hs.length := by
  induction hs with
  | nil => simp [sumWeight32, sumD, sumJ2, sumB]
  | cons hd tl ih =>
    have hid := hinge_weight32_identity hd.n_f hd.hn
    simp only [sumWeight32, sumD, sumJ2, sumB, List.length_cons]
    omega

/-! ## Part (4): Strict Weight-32 Averaging (Song Lemma 3.1 at Denominator 32) -/

/-- If `32 * N * tau + 32 ≤ N * W32` for `N = 2^|V| > 0`, then `32 * tau + 1 ≤ W32`. -/
theorem strict_weight32_averaging (N tau W32 : Nat) (_hN : 0 < N)
    (h : 32 * N * tau + 32 ≤ N * W32) :
    32 * tau + 1 ≤ W32 := by
  have hlt : N * (32 * tau) < N * W32 := by
    have heq : N * (32 * tau) = 32 * N * tau := by
      rw [← Nat.mul_assoc, Nat.mul_comm N 32]
    omega
  have hlt2 : 32 * tau < W32 := Nat.lt_of_mul_lt_mul_left hlt
  omega

end Tuza413
