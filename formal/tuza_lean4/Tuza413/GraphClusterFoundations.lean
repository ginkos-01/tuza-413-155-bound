import Tuza413.FarkasLadder

/-!
# Layer 4: Finite Graph & Triangle-Cluster Foundations (Zero Mathlib)

Pure Lean 4 formalization of finite simple graphs (`FinGraph n`), canonical
ordered edges (`StdEdge n`) and triangles (`StdTri n`), triangle covers,
edge-disjoint triangle packings, subgraph-removal cover union, genuine
2-hitting single-edge deletion (Song Lemma 3.1 `a = 0` branch),
triangle-cluster decomposition subadditivity/superadditivity
(Song Theorem 4.2), direct bridge to `tuza_365_137_cluster_theorem`, and
component-to-cluster monotonicity `q(G) ≤ c_Δ(G)`.

Zero Mathlib, zero `sorry`, zero global `axiom`, zero `native_decide`.
-/

namespace Tuza413

/-- A finite simple graph on vertex set `Fin n`, represented by a symmetric,
    irreflexive Boolean adjacency matrix. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  irrefl : ∀ u : Fin n, adj u u = false

/-- Canonical ordered undirected edge `{u, v}` with `u < v`. -/
abbrev StdEdge (n : Nat) := { p : Fin n × Fin n // p.1.val < p.2.val }

/-- Canonical ordered triangle `{u, v, w}` with `u < v < w`. -/
abbrev StdTri (n : Nat) :=
  { t : Fin n × Fin n × Fin n // t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val }

/-- Membership of a canonical edge in a finite simple graph. -/
def HasEdge {n : Nat} (G : FinGraph n) (e : StdEdge n) : Prop :=
  G.adj e.val.1 e.val.2 = true

/-- The three canonical edges of a canonical triangle `{u, v, w}` (`u < v < w`). -/
def TriEdges {n : Nat} (t : StdTri n) : List (StdEdge n) :=
  let u := t.val.1
  let v := t.val.2.1
  let w := t.val.2.2
  [ ⟨(u, v), t.property.1⟩,
    ⟨(v, w), t.property.2⟩,
    ⟨(u, w), Nat.lt_trans t.property.1 t.property.2⟩ ]

/-- A canonical triangle is present in `G` iff all three of its edges lie in `G`. -/
def IsGraphTri {n : Nat} (G : FinGraph n) (t : StdTri n) : Prop :=
  ∀ e : StdEdge n, e ∈ TriEdges t → HasEdge G e

/-- Edge set `C` hits triangle `t` iff some edge of `t` lies in `C`. -/
def HitsTri {n : Nat} (C : List (StdEdge n)) (t : StdTri n) : Prop :=
  ∃ e : StdEdge n, e ∈ TriEdges t ∧ e ∈ C

/-- `C` is a triangle cover (transversal) of `G`. -/
def IsTriCover {n : Nat} (G : FinGraph n) (C : List (StdEdge n)) : Prop :=
  ∀ t : StdTri n, IsGraphTri G t → HitsTri C t

/-- Two canonical triangles are edge-disjoint iff they share no canonical edge. -/
def EdgeDisjointTri {n : Nat} (t1 t2 : StdTri n) : Prop :=
  ∀ e : StdEdge n, e ∈ TriEdges t1 → e ∉ TriEdges t2

/-- `P` is a pairwise edge-disjoint triangle packing in `G`. -/
def IsTriPacking {n : Nat} (G : FinGraph n) (P : List (StdTri n)) : Prop :=
  List.Pairwise EdgeDisjointTri P ∧ ∀ t : StdTri n, t ∈ P → IsGraphTri G t

/-- `H` is a subgraph of `G`. -/
def IsSubgraph {n : Nat} (H G : FinGraph n) : Prop :=
  ∀ u v : Fin n, H.adj u v = true → G.adj u v = true

/-- Two subgraphs on `Fin n` are edge-disjoint iff they share no adjacent pair. -/
def EdgeDisjointGraphs {n : Nat} (H1 H2 : FinGraph n) : Prop :=
  ∀ u v : Fin n, ¬(H1.adj u v = true ∧ H2.adj u v = true)

/-- Edge-disjoint triangle-cluster decomposition of `G`: every cluster is a
    subgraph of `G`, distinct clusters are pairwise edge-disjoint, and every
    triangle of `G` belongs to at least one cluster. -/
structure IsClusterDecomposition {n : Nat} (G : FinGraph n) (Cs : List (FinGraph n)) : Prop where
  subgraphs : ∀ H, H ∈ Cs → IsSubgraph H G
  pairwise_disjoint : List.Pairwise EdgeDisjointGraphs Cs
  covers_triangles : ∀ t : StdTri n, IsGraphTri G t → ∃ H, H ∈ Cs ∧ IsGraphTri H t

/-- Helper: two triangles in edge-disjoint subgraphs are automatically edge-disjoint. -/
theorem edgeDisjointTri_of_disjoint_subgraphs {n : Nat} {H1 H2 : FinGraph n}
    (hd : EdgeDisjointGraphs H1 H2) {t1 t2 : StdTri n}
    (h1 : IsGraphTri H1 t1) (h2 : IsGraphTri H2 t2) : EdgeDisjointTri t1 t2 := by
  intro e he1 he2
  exact hd e.val.1 e.val.2 ⟨h1 e he1, h2 e he2⟩

/-- Helper: a triangle present in a subgraph is present in the ambient graph. -/
theorem isGraphTri_of_subgraph {n : Nat} {H G : FinGraph n}
    (hsub : IsSubgraph H G) {t : StdTri n} (ht : IsGraphTri H t) : IsGraphTri G t := by
  intro e he
  exact hsub e.val.1 e.val.2 (ht e he)

/-- Subgraph-removal cover union: if `G'` removes only edges in `D` from `G` and
    `C'` covers `G'`, then `D ++ C'` covers `G` with length `D.length + C'.length`. -/
theorem edge_deletion_cover_valid {n : Nat} (G G' : FinGraph n)
    (D C' : List (StdEdge n))
    (hdel : ∀ e : StdEdge n, HasEdge G e → HasEdge G' e ∨ e ∈ D)
    (hcov : IsTriCover G' C') :
    IsTriCover G (D ++ C') ∧ (D ++ C').length = D.length + C'.length := by
  refine ⟨?_, List.length_append⟩
  intro t ht
  by_cases hG' : IsGraphTri G' t
  · obtain ⟨e, heT, heC⟩ := hcov t hG'
    exact ⟨e, heT, List.mem_append_right D heC⟩
  · -- Some edge of `t` is in `G` but not in `G'`, hence must lie in `D`.
    have hnot : ∃ e, e ∈ TriEdges t ∧ ¬HasEdge G' e := by
      unfold IsGraphTri at hG'
      have h1 : ∀ e, e ∈ TriEdges t → HasEdge G' e ∨ ¬HasEdge G' e := fun e _ => Classical.em _
      apply Classical.byContradiction
      intro hnone
      apply hG'
      intro e he
      cases h1 e he with
      | inl hy => exact hy
      | inr hn => exfalso; exact hnone ⟨e, he, hn⟩
    obtain ⟨e, heT, hneG'⟩ := hnot
    cases hdel e (ht e heT) with
    | inl hyes => exact absurd hyes hneG'
    | inr heD => exact ⟨e, heT, List.mem_append_left C' heD⟩

/-- `C` is a 2-hitting triangle cover of `G`: every triangle of `G` contains at least
    two distinct edges in `C`. In the `a = 0` branch of Song's Lemma 3.1, maximality of
    `(|O|, |A|)` implies every triangle has at least two blue edges in `E(O) ⊆ B ⊆ C(χ*)`. -/
def IsDoubleTriCover {n : Nat} (G : FinGraph n) (C : List (StdEdge n)) : Prop :=
  ∀ t : StdTri n, IsGraphTri G t →
    ∃ e1 e2 : StdEdge n, e1 ≠ e2 ∧ e1 ∈ TriEdges t ∧ e2 ∈ TriEdges t ∧ e1 ∈ C ∧ e2 ∈ C

/-- Genuine Song Lemma 3.1 (`a = 0` branch): deleting any single edge `e0 ∈ C` from a
    2-hitting triangle cover `C` leaves a valid triangle cover `C.erase e0` of size `|C| - 1`. -/
theorem double_covered_single_edge_deletion {n : Nat} (G : FinGraph n)
    (C : List (StdEdge n)) (e0 : StdEdge n)
    (h2 : IsDoubleTriCover G C) (hmem : e0 ∈ C) :
    IsTriCover G (C.erase e0) ∧ (C.erase e0).length + 1 = C.length := by
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨e1, e2, hne, he1T, he2T, he1C, he2C⟩ := h2 t ht
    by_cases h1 : e1 = e0
    · have h2ne : e2 ≠ e0 := fun h2eq => hne (h1.trans h2eq.symm)
      exact ⟨e2, he2T, (List.mem_erase_of_ne h2ne).mpr he2C⟩
    · exact ⟨e1, he1T, (List.mem_erase_of_ne h1).mpr he1C⟩
  · have hlen := List.length_erase_of_mem hmem
    have hpos := List.length_pos_of_mem hmem
    omega

/-- Corollary (`a = 0` branch of Song Lemma 3.1): if `C` is a 2-hitting triangle cover of `G`
    containing at least one edge `e0` and `tau_G` lower-bounds every cover, then `tau_G + 1 ≤ |C|`. -/
theorem song_lemma31_a0_strict_drop {n : Nat} (G : FinGraph n)
    (C : List (StdEdge n)) (e0 : StdEdge n) (tau_G : Int)
    (h2 : IsDoubleTriCover G C) (hmem : e0 ∈ C)
    (htau : ∀ C', IsTriCover G C' → tau_G ≤ (C'.length : Int)) :
    tau_G + 1 ≤ (C.length : Int) := by
  obtain ⟨hcov, hlen⟩ := double_covered_single_edge_deletion G C e0 h2 hmem
  have hle := htau (C.erase e0) hcov
  omega

/-- Sum of list lengths along a list of witness lists. -/
def sumListLengths {α β : Type} (f : α → List β) : List α → Nat
  | [] => 0
  | x :: xs => (f x).length + sumListLengths f xs

theorem length_flatMap_eq_sumListLengths {α β : Type} (f : α → List β) (xs : List α) :
    (xs.flatMap f).length = sumListLengths f xs := by
  induction xs with
  | nil => simp [sumListLengths]
  | cons x tl ih =>
    simp [List.flatMap_cons, List.length_append, sumListLengths, ih]

/-- Subadditivity of triangle covers over a triangle-cluster decomposition (`τ(G) ≤ ∑ τ(H)`). -/
theorem cluster_cover_subadditivity {n : Nat} (G : FinGraph n) (Cs : List (FinGraph n))
    (hdec : IsClusterDecomposition G Cs)
    (coverOf : FinGraph n → List (StdEdge n))
    (hcov : ∀ H, H ∈ Cs → IsTriCover H (coverOf H)) :
    IsTriCover G (Cs.flatMap coverOf) ∧
      (Cs.flatMap coverOf).length = sumListLengths coverOf Cs := by
  refine ⟨?_, length_flatMap_eq_sumListLengths coverOf Cs⟩
  intro t ht
  obtain ⟨H, hHmem, htH⟩ := hdec.covers_triangles t ht
  obtain ⟨e, heT, heC⟩ := hcov H hHmem t htH
  refine ⟨e, heT, ?_⟩
  exact List.mem_flatMap.mpr ⟨H, hHmem, heC⟩

/-- Superadditivity of edge-disjoint triangle packings over a triangle-cluster
    decomposition (`∑ ν(H) ≤ ν(G)`). -/
theorem cluster_packing_superadditivity {n : Nat} (G : FinGraph n) (Cs : List (FinGraph n))
    (hdec : IsClusterDecomposition G Cs)
    (packOf : FinGraph n → List (StdTri n))
    (hpack : ∀ H, H ∈ Cs → IsTriPacking H (packOf H)) :
    IsTriPacking G (Cs.flatMap packOf) ∧
      (Cs.flatMap packOf).length = sumListLengths packOf Cs := by
  refine ⟨⟨?_, ?_⟩, length_flatMap_eq_sumListLengths packOf Cs⟩
  · -- Pairwise edge-disjointness of the concatenated packings
    have hsub : ∀ H, H ∈ Cs → IsSubgraph H G := hdec.subgraphs
    have hpd : List.Pairwise EdgeDisjointGraphs Cs := hdec.pairwise_disjoint
    clear hsub hdec
    induction Cs with
    | nil => simp
    | cons H tl ih =>
      rw [List.pairwise_cons] at hpd
      rw [List.flatMap_cons, List.pairwise_append]
      have hHpack := hpack H (by simp)
      have htl_pack : ∀ H', H' ∈ tl → IsTriPacking H' (packOf H') :=
        fun H' hm => hpack H' (by simp [hm])
      refine ⟨hHpack.1, ih htl_pack hpd.2, ?_⟩
      intro t1 ht1 t2 ht2
      obtain ⟨H', hH'mem, ht2H'⟩ := List.mem_flatMap.mp ht2
      have hdisj : EdgeDisjointGraphs H H' := hpd.1 H' hH'mem
      exact edgeDisjointTri_of_disjoint_subgraphs hdisj
        (hHpack.2 t1 ht1) ((htl_pack H' hH'mem).2 t2 ht2H')
  · -- Every triangle in the concatenated packing is a triangle of `G`
    intro t ht
    obtain ⟨H, hHmem, htH⟩ := List.mem_flatMap.mp ht
    exact isGraphTri_of_subgraph (hdec.subgraphs H hHmem) ((hpack H hHmem).2 t htH)

/-- Extract integer `(cover_size, packing_size)` pairs from cluster witnesses. -/
def clusterPairs {n : Nat}
    (coverOf : FinGraph n → List (StdEdge n))
    (packOf : FinGraph n → List (StdTri n))
    (Cs : List (FinGraph n)) : List (Int × Int) :=
  Cs.map (fun H => (((coverOf H).length : Int), ((packOf H).length : Int)))

theorem sumFst_clusterPairs {n : Nat}
    (coverOf : FinGraph n → List (StdEdge n))
    (packOf : FinGraph n → List (StdTri n))
    (Cs : List (FinGraph n)) :
    sumFst (clusterPairs coverOf packOf Cs) = (sumListLengths coverOf Cs : Int) := by
  induction Cs with
  | nil => simp [clusterPairs, sumFst, sumListLengths]
  | cons H tl ih =>
    simp only [clusterPairs, List.map_cons, sumFst, sumListLengths] at ih ⊢
    omega

theorem sumSnd_clusterPairs {n : Nat}
    (coverOf : FinGraph n → List (StdEdge n))
    (packOf : FinGraph n → List (StdTri n))
    (Cs : List (FinGraph n)) :
    sumSnd (clusterPairs coverOf packOf Cs) = (sumListLengths packOf Cs : Int) := by
  induction Cs with
  | nil => simp [clusterPairs, sumSnd, sumListLengths]
  | cons H tl ih =>
    simp only [clusterPairs, List.map_cons, sumSnd, sumListLengths] at ih ⊢
    omega

theorem length_clusterPairs {n : Nat}
    (coverOf : FinGraph n → List (StdEdge n))
    (packOf : FinGraph n → List (StdTri n))
    (Cs : List (FinGraph n)) :
    (clusterPairs coverOf packOf Cs).length = Cs.length := by
  simp [clusterPairs]

/-- End-to-end graph-level bridge: for any `FinGraph n` with a triangle-cluster
    decomposition `Cs`, if `tau_G` lower-bounds every cover of `G`, `nu_G` upper-bounds
    every packing of `G`, and every cluster `H ∈ Cs` has witnessed cover/packing sizes
    satisfying `411 * |C_H| + 4 ≤ 1095 * |P_H|`, then
    `411 * tau_G + 4 * c_Δ(G) ≤ 1095 * nu_G`. -/
theorem graph_tuza_365_137_from_clusters {n : Nat}
    (G : FinGraph n) (Cs : List (FinGraph n))
    (hdec : IsClusterDecomposition G Cs)
    (coverOf : FinGraph n → List (StdEdge n))
    (packOf : FinGraph n → List (StdTri n))
    (hcov : ∀ H, H ∈ Cs → IsTriCover H (coverOf H))
    (hpack : ∀ H, H ∈ Cs → IsTriPacking H (packOf H))
    (tau_G nu_G : Int)
    (htau_min : ∀ C, IsTriCover G C → tau_G ≤ (C.length : Int))
    (hnu_max : ∀ P, IsTriPacking G P → (P.length : Int) ≤ nu_G)
    (hcluster : ∀ H, H ∈ Cs →
      411 * ((coverOf H).length : Int) + 4 ≤ 1095 * ((packOf H).length : Int)) :
    411 * tau_G + 4 * (Cs.length : Int) ≤ 1095 * nu_G := by
  have hc := cluster_cover_subadditivity G Cs hdec coverOf hcov
  have hp := cluster_packing_superadditivity G Cs hdec packOf hpack
  have htau_le : tau_G ≤ sumFst (clusterPairs coverOf packOf Cs) := by
    rw [sumFst_clusterPairs, ← hc.2]
    exact htau_min (Cs.flatMap coverOf) hc.1
  have hnu_ge : sumSnd (clusterPairs coverOf packOf Cs) ≤ nu_G := by
    rw [sumSnd_clusterPairs, ← hp.2]
    exact hnu_max (Cs.flatMap packOf) hp.1
  have hpairs : ∀ p, p ∈ clusterPairs coverOf packOf Cs → 411 * p.1 + 4 ≤ 1095 * p.2 := by
    intro p hp_mem
    obtain ⟨H, hHmem, rfl⟩ := List.mem_map.mp hp_mem
    exact hcluster H hHmem
  have hsum := tuza_365_137_cluster_theorem tau_G nu_G (clusterPairs coverOf packOf Cs)
    htau_le hnu_ge hpairs
  rwa [length_clusterPairs] at hsum

/-- Elementary list-dedup helper: a list of elements drawn from `ys` whose
    members cover every element of a duplicate-free list `xs` has length `≥ xs.length`. -/
theorem length_ge_of_nodup_subset {α : Type} [DecidableEq α]
    (xs ys : List α) (hnd : xs.Nodup) (hsub : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x tl ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∈ ys := hsub x (by simp)
    have htl_sub : ∀ z, z ∈ tl → z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := fun heq => hnd.1 (heq ▸ hz)
      have hz_ys : z ∈ ys := hsub z (by simp [hz])
      exact (List.mem_erase_of_ne hne).mpr hz_ys
    have hle := ih (ys.erase x) hnd.2 htl_sub
    have herase_len : (ys.erase x).length + 1 = ys.length := by
      have hlen := List.length_erase_of_mem hx
      have hpos := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

/-- Component monotonicity `q(G) ≤ c_Δ(G)`: if a finite list of triangle-bearing
    components `comps` admits a surjective assignment from the list of clusters `Cs`,
    then `comps.length ≤ Cs.length`. -/
theorem component_le_cluster_count (q c : Nat) (compOf : Fin c → Fin q)
    (hsurj : ∀ j : Fin q, ∃ i : Fin c, compOf i = j) :
    q ≤ c := by
  let xs : List (Fin q) := List.finRange q
  let ys : List (Fin q) := (List.finRange c).map compOf
  have hnd : xs.Nodup := List.nodup_finRange q
  have hsub : ∀ j, j ∈ xs → j ∈ ys := by
    intro j _
    obtain ⟨i, hi⟩ := hsurj j
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, hi⟩
  have hle := length_ge_of_nodup_subset xs ys hnd hsub
  simpa [xs, ys, List.length_finRange, List.length_map] using hle

end Tuza413
