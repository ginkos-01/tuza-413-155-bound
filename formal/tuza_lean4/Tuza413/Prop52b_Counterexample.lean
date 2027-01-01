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

Also kernel-checks via `decide` across all `165` canonical triples and `55` canonical
edges on `Fin 11` that:
- `Star-chain(2)` has exactly `17` triangles (`starChainM2_tri_count`),
- relative to `O`, there are **zero** one-blue triangles (`starChainM2_no_one_blue_tri`, forcing `a = 0`),
- relative to `O`, there are exactly `5` red edges (`starChainM2_red_edge_count`, forcing `p ≤ 5`),
- **zero** all-blue triangles avoid `E(Q)` (`starChainM2_no_all_blue_avoids_Q`, forcing `m = p = 5, η = 1`).

The general-`M` global lexicographic optimality proof for all `M ≥ 2` is proved analytically
in Proposition `prop:nonlift` of the accompanying preprint.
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

/-- Every free page `f ∈ starChainM2_F` shares its 1 red base with `Q` and has both blue sides in `E(O) \ E(Q)`. -/
theorem starChainM2_F_free_pages_check :
    let eO := starChainM2_O.flatMap TriEdges
    let eQ := starChainM2_Q.flatMap TriEdges
    starChainM2_F.all (fun f =>
      countSharedEdges starChainM2_O f == 2 &&
      countSharedEdges starChainM2_Q f == 1 &&
      (TriEdges f).all (fun e => !(eO.contains e && eQ.contains e))) = true := by
  decide

/-- All `55` canonical undirected edges on `Fin 11`. -/
def allStdEdge11 : List (StdEdge 11) :=
  (List.finRange 11).flatMap fun u =>
    (List.finRange 11).filterMap fun v =>
      if h : u.val < v.val then some ⟨(u, v), h⟩ else none

/-- All `165` canonical triangles on `Fin 11`. -/
def allStdTri11 : List (StdTri 11) :=
  (List.finRange 11).flatMap fun a =>
    (List.finRange 11).flatMap fun b =>
      (List.finRange 11).filterMap fun c =>
        if h : a.val < b.val ∧ b.val < c.val then some ⟨(a, b, c), h⟩ else none

/-- `Star-chain(2)` contains exactly `17` triangles (checked exhaustively over all `165` triples). -/
theorem starChainM2_tri_count :
    (allStdTri11.filter (isGraphTriB starChainM2)).length = 17 := by decide

/-- Relative to `O`, `Star-chain(2)` has **zero** one-blue triangles (forcing `a = 0`). -/
theorem starChainM2_no_one_blue_tri :
    let eO := starChainM2_O.flatMap TriEdges
    (allStdTri11.filter (fun t =>
      isGraphTriB starChainM2 t && (TriEdges t).countP (fun e => eO.contains e) == 1)).length = 0 := by
  decide

/-- Relative to `O`, `Star-chain(2)` has exactly `5` red edges (forcing `p ≤ 5`). -/
theorem starChainM2_red_edge_count :
    let eO := starChainM2_O.flatMap TriEdges
    (allStdEdge11.filter (fun e => hasEdgeB starChainM2 e && !(eO.contains e))).length = 5 := by
  decide

/-- Zero all-blue triangles of `(Star-chain(2), O)` are edge-disjoint from `Q`
    (forcing `m = p = 5, η = 1` for `O`). -/
theorem starChainM2_no_all_blue_avoids_Q :
    let eO := starChainM2_O.flatMap TriEdges
    let eQ := starChainM2_Q.flatMap TriEdges
    (allStdTri11.filter (fun t =>
      isGraphTriB starChainM2 t &&
      (TriEdges t).countP (fun e => eO.contains e) == 3 &&
      (TriEdges t).countP (fun e => eQ.contains e) == 0)).length = 0 := by
  decide

end Tuza413
