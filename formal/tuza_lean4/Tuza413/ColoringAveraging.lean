/-!
# Layer 6: Finite-List 2-Coloring Strict Averaging & Boundary Rule Verification

Pure Lean 4 (zero Mathlib, zero `sorry`, zero global `axiom`, zero `native_decide`).

Formalizes directly on finite coloring lists `Ω : List α`:
- `list_avg_strict_one_witness`: if `∀ x ∈ Ω, tau ≤ cost x` and some `x0 ∈ Ω`
  satisfies `tau + 1 ≤ cost x0` (Song Lemma 3.1, e.g., constant coloring `χ* ≡ 0`),
  then `Ω.length * tau + 1 ≤ sumCost cost Ω`.
- `song_prop32_strict_avg_8`: yields `8 * tau + 1 ≤ W8` verbatim.
- `lemma_D3_strict_avg_32`: yields `32 * tau + 1 ≤ W32` verbatim.
- `boundary_type2_weight3_exact` (**axiom-free `decide`!**): verifies over all `16`
  Boolean colorings `(cu, cv, cx, cy)` the weight-3 rule for two boundary triangles
  sharing a common protected edge `xy` (`cx ≠ cy`, e.g., blue edge, distinct from
  Theorem 3 Case (iii) where `xy` is a shared external red edge and `cx == cy`,
  proved in `LemmaB1B2_Geometry.lean` as `weight3_case_iii_valid`): fires on `6/16`
  (`3/8`) colorings, `0` times on constant colorings, covering `uxy` and `vxy`.
-/

namespace Tuza413

/-- Sum of integer-valued cover costs over a finite list of colorings. -/
def sumCost {α : Type} (cost : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => cost x + sumCost cost xs

/-- Elementary lower bound: if every coloring covers at least `tau` edges,
    then `|Ω| * tau ≤ ∑_{χ ∈ Ω} cost(χ)`. -/
theorem list_avg_lower_bound {α : Type} (cost : α → Nat) (tau : Nat) (Ω : List α)
    (hall : ∀ x, x ∈ Ω → tau ≤ cost x) :
    Ω.length * tau ≤ sumCost cost Ω := by
  induction Ω with
  | nil => simp [sumCost]
  | cons hd tl ih =>
    have hhd : tau ≤ cost hd := hall hd (by simp)
    have htl : tl.length * tau ≤ sumCost cost tl :=
      ih (fun x hx => hall x (by simp [hx]))
    simp only [List.length_cons, sumCost, Nat.succ_mul]
    omega

/-- Strict lower bound with one witness `x0 ∈ Ω` attaining `cost(x0) ≥ tau + 1`
    (Song Lemma 3.1: constant coloring `χ* ≡ 0` satisfies `|C(χ*)| ≥ τ(G) + 1`). -/
theorem list_avg_strict_one_witness {α : Type} (cost : α → Nat) (tau : Nat)
    (Ω : List α) (x0 : α)
    (hmem : x0 ∈ Ω)
    (hwit : tau + 1 ≤ cost x0)
    (hall : ∀ x, x ∈ Ω → tau ≤ cost x) :
    Ω.length * tau + 1 ≤ sumCost cost Ω := by
  induction Ω with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.length_cons, sumCost, Nat.succ_mul]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      have hhd : tau + 1 ≤ cost hd := heq ▸ hwit
      have htl : tl.length * tau ≤ sumCost cost tl :=
        list_avg_lower_bound cost tau tl (fun x hx => hall x (by simp [hx]))
      omega
    | inr htl_mem =>
      have hhd : tau ≤ cost hd := hall hd (by simp)
      have htl : tl.length * tau + 1 ≤ sumCost cost tl :=
        ih htl_mem (fun x hx => hall x (by simp [hx]))
      omega

/-- Generic strict integer averaging: from `|Ω| * tau + 1 ≤ sumCost`, `|Ω| > 0`,
    and `S * sumCost ≤ |Ω| * W`, deduce `S * tau + 1 ≤ W` (pure `Nat` arithmetic). -/
theorem strict_avg_scaled {α : Type} (S : Nat) (cost : α → Nat) (tau W : Nat)
    (Ω : List α) (x0 : α)
    (hS : 1 ≤ S)
    (hmem : x0 ∈ Ω)
    (hwit : tau + 1 ≤ cost x0)
    (hall : ∀ x, x ∈ Ω → tau ≤ cost x)
    (hweight : S * sumCost cost Ω ≤ Ω.length * W) :
    S * tau + 1 ≤ W := by
  have hlow := list_avg_strict_one_witness cost tau Ω x0 hmem hwit hall
  have hmul : S * (Ω.length * tau + 1) ≤ S * sumCost cost Ω :=
    Nat.mul_le_mul_left S hlow
  have hcomb : Ω.length * (S * tau) + S ≤ Ω.length * W := by
    have h1 : S * (Ω.length * tau + 1) = Ω.length * (S * tau) + S := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm S Ω.length, Nat.mul_assoc]
    omega
  have hlt : Ω.length * (S * tau) < Ω.length * W := by omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- **Song Proposition 3.2 verbatim (`8 * τ + 1 ≤ W8`)** derived from finite-list
    strict 2-coloring averaging. -/
theorem song_prop32_strict_avg_8 {α : Type} (cost : α → Nat) (tau W8 : Nat)
    (Ω : List α) (x0 : α)
    (hmem : x0 ∈ Ω)
    (hwit : tau + 1 ≤ cost x0)
    (hall : ∀ x, x ∈ Ω → tau ≤ cost x)
    (hweight : 8 * sumCost cost Ω ≤ Ω.length * W8) :
    8 * tau + 1 ≤ W8 :=
  strict_avg_scaled 8 cost tau W8 Ω x0 (by omega) hmem hwit hall hweight

/-- **Lemma D3 strict weight-32 averaging verbatim (`32 * τ + 1 ≤ W32`)** derived
    from finite-list strict 2-coloring averaging. -/
theorem lemma_D3_strict_avg_32 {α : Type} (cost : α → Nat) (tau W32 : Nat)
    (Ω : List α) (x0 : α)
    (hmem : x0 ∈ Ω)
    (hwit : tau + 1 ≤ cost x0)
    (hall : ∀ x, x ∈ Ω → tau ≤ cost x)
    (hweight : 32 * sumCost cost Ω ≤ Ω.length * W32) :
    32 * tau + 1 ≤ W32 :=
  strict_avg_scaled 32 cost tau W32 Ω x0 (by omega) hmem hwit hall hweight

/-- Exhaustive list of all 16 Boolean 4-colorings `(cu, cv, cx, cy)`. -/
def allBool4 : List (Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun cu =>
  [false, true].flatMap fun cv =>
  [false, true].flatMap fun cx =>
  [false, true].map fun cy => (cu, cv, cx, cy)

/-- Weight-3 boundary rule for two boundary triangles `{uxy, vxy}` sharing a common
    protected edge `xy` (e.g., blue edge, distinct from Theorem 3 Case (iii) external red
    edge `xy` where `cx == cy`): select `xy` when `cx ≠ cy` and at least one of `{cu, cv}`
    equals `cy` (opposite to `cx`). -/
def boundaryType2Rule (c : Bool × Bool × Bool × Bool) : Bool :=
  let (cu, cv, cx, cy) := c
  (cx != cy) && (cu == cy || cv == cy)

/-- Axiom-free kernel verification: `boundaryType2Rule` (common protected edge `xy`,
    `cx ≠ cy`) fires on exactly `6/16` (`3/8`) colorings, vanishes on both constant
    colorings, and covers every dangerous coloring of `uxy` (`cu ≠ cx ∧ cx ≠ cy`) and
    `vxy` (`cv ≠ cx ∧ cx ≠ cy`). For Theorem 3 Case (iii) (shared external red edge `xy`,
    `cx == cy`), see `weight3_case_iii_valid` in `LemmaB1B2_Geometry.lean`. -/
theorem boundary_type2_weight3_exact :
    (allBool4.length == 16) &&
    (allBool4.countP boundaryType2Rule == 6) &&
    (!boundaryType2Rule (false, false, false, false)) &&
    (!boundaryType2Rule (true, true, true, true)) &&
    allBool4.all (fun c =>
      let (cu, cv, cx, cy) := c
      let dangU := (cu != cx) && (cx != cy)
      let dangV := (cv != cx) && (cx != cy)
      (!(dangU || dangV)) || boundaryType2Rule c) = true := by
  decide

end Tuza413
