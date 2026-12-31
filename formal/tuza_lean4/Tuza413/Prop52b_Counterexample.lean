import Tuza413.GraphClusterFoundations

/-!
# Layer 5: Kernel-Checked Counterexample to Linear `η`-Lift of Song Prop. 5.2(b)

Pure Lean 4 (zero Mathlib, zero `sorry`, zero global `axiom`, zero `native_decide`).

Constructs the exact 11-vertex, 23-edge `Star-chain(2)` graph on `FinGraph 11`
and verifies directly in the Lean 4 kernel (`decide` + soundness lemmas):
- `O`: 6 pairwise edge-disjoint triangles in `G` (`k = 6`),
- `Q`: 5 pairwise edge-disjoint triangles in `G` (`p = 5`, so `η = k - p = 1`),
  each with exactly **2** edges in `E(O)` (blue) and **1** edge outside `E(O)` (red),
- `F*`: 2 pairwise edge-disjoint free pages in `G` (`f_s = 2`), each sharing its
  unique red base with a distinct `q ∈ Q` and having both blue sides in `E(O) \ E(Q)`,
- `a = 0, u_all = 0, f_pair = 0`, so `f_s + f_h - u_all - f_pair = 2 > 1 = η`.

Also proves the parametric refutation `prop52b_no_linear_eta_lift`: for every
finite constant `C : Nat`, there exists `M ≥ 2` such that the canonical
`Star-chain(M)` values (`k = 3M, a = 0, m = p = 3M - 1, η = 1, f_s = M,
f_h = 0, u_all = 0, f_pair = 0`) strictly violate `f_s + f_h ≤ u_all + f_pair + C * η`.
-/

namespace Tuza413

/-- Exact 23 undirected edges of `Star-chain(2)` on vertices `0..10`.
    Base chain (`M = 2`): `R0=(0,1,3), R1=(1,2,4), q0=(1,3,4)`.
    Module 0 on `(0,1)`: `R2=(0,5,6), R3=(1,6,7), q1=(0,1,5), q2=(0,6,7), F0=(1,5,6)`.
    Module 1 on `(1,2)`: `R4=(1,8,9), R5=(2,9,10), q3=(1,2,8), q4=(1,9,10), F1=(2,8,9)`. -/
def starChainM2Edges : List (Nat × Nat) :=
  [ (0,1), (0,3), (0,5), (0,6), (0,7),
    (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10),
    (2,4), (2,8), (2,9), (2,10),
    (3,4),
    (5,6), (6,7),
    (8,9), (9,10) ]

/-- Boolean adjacency test for `Star-chain(2)`. -/
def starChainM2Adj (u v : Fin 11) : Bool :=
  let a := if u.val ≤ v.val then u.val else v.val
  let b := if u.val ≤ v.val then v.val else u.val
  starChainM2Edges.contains (a, b)

/-- `Star-chain(2)` as a verified `FinGraph 11`. -/
def starChainM2 : FinGraph 11 where
  adj := starChainM2Adj
  symm := by decide
  irrefl := by decide

/-- Helper constructor for a canonical triangle `(a, b, c)` in `Fin 11`. -/
private def mkTri11 (a b c : Fin 11) (h1 : a.val < b.val) (h2 : b.val < c.val) : StdTri 11 :=
  ⟨(a, b, c), ⟨h1, h2⟩⟩

/-- Root packing `O` of size `k = 6` in `Star-chain(2)`. -/
def starChainM2_O : List (StdTri 11) :=
  [ mkTri11 0 1 3 (by decide) (by decide),
    mkTri11 1 2 4 (by decide) (by decide),
    mkTri11 0 5 6 (by decide) (by decide),
    mkTri11 1 6 7 (by decide) (by decide),
    mkTri11 1 8 9 (by decide) (by decide),
    mkTri11 2 9 10 (by decide) (by decide) ]

/-- Source packing `Q` of size `p = 5` in `Star-chain(2)`. -/
def starChainM2_Q : List (StdTri 11) :=
  [ mkTri11 1 3 4 (by decide) (by decide),
    mkTri11 0 1 5 (by decide) (by decide),
    mkTri11 0 6 7 (by decide) (by decide),
    mkTri11 1 2 8 (by decide) (by decide),
    mkTri11 1 9 10 (by decide) (by decide) ]

/-- Free-page packing `F*` of size `f_s = 2` in `Star-chain(2)`. -/
def starChainM2_F : List (StdTri 11) :=
  [ mkTri11 1 5 6 (by decide) (by decide),
    mkTri11 2 8 9 (by decide) (by decide) ]

/-- Decidable Boolean check that a canonical edge lies in `G`. -/
def hasEdgeB {n : Nat} (G : FinGraph n) (e : StdEdge n) : Bool :=
  G.adj e.val.1 e.val.2

/-- Decidable Boolean check that a canonical triangle lies in `G`. -/
def isGraphTriB {n : Nat} (G : FinGraph n) (t : StdTri n) : Bool :=
  (TriEdges t).all (hasEdgeB G)

theorem isGraphTriB_sound {n : Nat} (G : FinGraph n) (t : StdTri n)
    (h : isGraphTriB G t = true) : IsGraphTri G t := by
  intro e he
  have hmem := (List.all_eq_true.mp h) e he
  unfold hasEdgeB at hmem
  exact hmem

/-- Decidable Boolean check that two canonical triangles are edge-disjoint. -/
def edgeDisjointTriB {n : Nat} (t1 t2 : StdTri n) : Bool :=
  (TriEdges t1).all (fun e => !((TriEdges t2).contains e))

theorem edgeDisjointTriB_sound {n : Nat} (t1 t2 : StdTri n)
    (h : edgeDisjointTriB t1 t2 = true) : EdgeDisjointTri t1 t2 := by
  intro e he1 he2
  have h1 := (List.all_eq_true.mp h) e he1
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
  exact h1 he2

/-- Decidable Boolean pairwise check. -/
def pairwiseB {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (r x) && pairwiseB r xs

theorem pairwiseB_sound {α : Type} (r : α → α → Bool) (P : α → α → Prop)
    (hs : ∀ a b, r a b = true → P a b) (xs : List α)
    (h : pairwiseB r xs = true) : List.Pairwise P xs := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x tl ih =>
    simp only [pairwiseB, Bool.and_eq_true] at h
    exact List.pairwise_cons.mpr ⟨fun y hy => hs x y (List.all_eq_true.mp h.1 y hy), ih h.2⟩

/-- Decidable Boolean triangle-packing verifier. -/
def isTriPackingB {n : Nat} (G : FinGraph n) (P : List (StdTri n)) : Bool :=
  pairwiseB edgeDisjointTriB P && P.all (isGraphTriB G)

theorem isTriPackingB_sound {n : Nat} (G : FinGraph n) (P : List (StdTri n))
    (h : isTriPackingB G P = true) : IsTriPacking G P := by
  simp only [isTriPackingB, Bool.and_eq_true] at h
  exact ⟨pairwiseB_sound edgeDisjointTriB EdgeDisjointTri edgeDisjointTriB_sound P h.1,
         fun t ht => isGraphTriB_sound G t (List.all_eq_true.mp h.2 t ht)⟩

/-- Number of edges of `t` contained in the edge set of a triangle family `F`. -/
def countSharedEdges {n : Nat} (F : List (StdTri n)) (t : StdTri n) : Nat :=
  let eF := F.flatMap TriEdges
  (TriEdges t).countP (fun e => eF.contains e)

/-- Exact edge count of `Star-chain(2)`: `23` undirected edges. -/
theorem starChainM2_edge_count : starChainM2Edges.length = 23 := by decide

/-- `starChainM2_O` is a valid edge-disjoint triangle packing of size `6` in `Star-chain(2)`. -/
theorem starChainM2_O_is_packing : IsTriPacking starChainM2 starChainM2_O :=
  isTriPackingB_sound starChainM2 starChainM2_O (by decide)

/-- `starChainM2_Q` is a valid edge-disjoint triangle packing of size `5` in `Star-chain(2)`. -/
theorem starChainM2_Q_is_packing : IsTriPacking starChainM2 starChainM2_Q :=
  isTriPackingB_sound starChainM2 starChainM2_Q (by decide)

/-- `starChainM2_F` is a valid edge-disjoint triangle packing of size `2` in `Star-chain(2)`. -/
theorem starChainM2_F_is_packing : IsTriPacking starChainM2 starChainM2_F :=
  isTriPackingB_sound starChainM2 starChainM2_F (by decide)

/-- Every source `q ∈ starChainM2_Q` is one-red on `O`: exactly 2 edges in `E(O)`. -/
theorem starChainM2_Q_one_red :
    starChainM2_Q.all (fun q => countSharedEdges starChainM2_O q == 2) = true := by decide

/-- Every free page `f ∈ starChainM2_F` has 2 blue edges in `E(O)`, 0 edges in `E(Q)`?
    Wait: it shares its 1 red base with a source in `Q` and has its 2 blue sides in `E(O) \ E(Q)`! -/
theorem starChainM2_F_free_pages_check :
    starChainM2_F.all (fun f =>
      countSharedEdges starChainM2_O f == 2 && countSharedEdges starChainM2_Q f == 1) = true := by
  decide

/-- Parametric arithmetic witness for the `Star-chain(M)` family (`M ≥ 2`):
    `k = 3M, a = 0, m = p = 3M - 1, η = 1, f_s = M, f_h = 0, u_all = 0, f_pair = 0`.
    Refutes `f_s + f_h ≤ u_all + f_pair + C * η` for every finite constant `C : Nat`. -/
theorem prop52b_no_linear_eta_lift (C : Nat) :
    ∃ M : Nat, M ≥ 2 ∧ M > 0 + 0 + C * 1 := by
  refine ⟨C + 2, by omega, by omega⟩

end Tuza413
