module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumud Singh Porte, RB Sandeep, Kamal
   Santra, "Improved upper bounds on color reversal by local inversions", arXiv:2510.00149
   (v1), https://arxiv.org/abs/2510.00149v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Odd Trees, Perfect Forests, and Rooted $P_3$ Partitions

This module formalizes the structural graph-theoretic prerequisites on odd trees, perfect forests,
and rooted edge partitions of odd trees from Porte, Sandeep, and Santra, *Improved upper bounds on
color reversal by local inversions* (`arXiv:2510.00149v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_00149.IsOddTree`: predicate that a finite simple graph is a tree in which
  every vertex has odd degree.
- `Papers.arxiv_2510_00149.IsPerfectForest`: predicate that `F` is a spanning forest of `G` in
  which every connected component of `F` is an induced subgraph of `G` and an odd tree.
- `Papers.arxiv_2510_00149.exists_isPerfectForest`: Scott's Perfect Forest Theorem (combinatorial
  existence statement), proved via minimum-edge parity toggling along walks.
- `Papers.arxiv_2510_00149.IsTreeChild`: parent-child relation in a graph with respect to a fixed
  root vertex `r`.
- `Papers.arxiv_2510_00149.IsOddTreeP3Partition`: edge partition of a rooted odd tree on `n`
  vertices into `(n - 2) / 2` child-pair $P_3$ pieces and one root-incident $K_2$ piece such that
  every vertex is an endvertex of a unique piece.
- `Papers.arxiv_2510_00149.exists_isOddTreeP3Partition`: existence of a rooted $P_3$-and-$K_2$
  partition for every finite odd tree and chosen root.
- `Papers.arxiv_2510_00149.fig4Tree_isOddTree` and
  `Papers.arxiv_2510_00149.fig4Tree_isOddTreeP3Partition`: concrete verification on the
  6-vertex rooted odd tree benchmark illustrated in the source paper.

## Source correspondence

- Odd trees and perfect forests (Section 2): `IsOddTree`, `IsPerfectForest`, `isPerfectForest_iff`.
- `\label{perfect_forest_theo}` (combinatorial part): `exists_isPerfectForest`,
  `exists_isPerfectForest_of_even_natCard`.
- `\label{lem_p3_partition}` (items i–iii): `IsOddTreeP3Partition`,
  `exists_isOddTreeP3Partition`, `exists_isOddTreeP3Partition_fintype`.
- `\label{partition}` (diagram benchmark): `fig4Tree`, `fig4Tree_isOddTree`,
  `fig4Tree_isOddTreeP3Partition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00149

/-! ### Odd trees and perfect forests -/

section OddTree

/-- An *odd tree* is a tree in which every vertex has finite odd degree (`Odd (T.neighborSet
v).ncard`, noting `Set.ncard` is `0` on infinite sets). -/
def IsOddTree {V : Type*} (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ v : V, Odd (T.neighborSet v).ncard

/-- Definitional unfolding of `IsOddTree`. -/
theorem isOddTree_def {V : Type*} (T : SimpleGraph V) :
    IsOddTree T = (T.IsTree ∧ ∀ v : V, Odd (T.neighborSet v).ncard) := rfl

@[simp, grind =]
theorem isOddTree_iff {V : Type*} {T : SimpleGraph V} :
    IsOddTree T ↔ T.IsTree ∧ ∀ v : V, Odd (T.neighborSet v).ncard := Iff.rfl

/-- Characterization of `IsOddTree` in terms of `SimpleGraph.degree` on a `Fintype`. -/
theorem isOddTree_iff_degree {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] :
    IsOddTree T ↔ T.IsTree ∧ ∀ v : V, Odd (T.degree v) := by
  simp [IsOddTree]

/-- Underlying tree structure of an odd tree. -/
theorem IsOddTree.isTree {V : Type*} {T : SimpleGraph V} (hT : IsOddTree T) :
    T.IsTree := hT.1

/-- Every vertex in an odd tree has an odd number of neighbors. -/
theorem IsOddTree.odd_ncard_neighborSet {V : Type*} {T : SimpleGraph V}
    (hT : IsOddTree T) (v : V) : Odd (T.neighborSet v).ncard := hT.2 v

/-- Every odd tree has an even number of vertices (`Fintype.card` form). -/
theorem IsOddTree.even_card {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : IsOddTree T) :
    Even (Fintype.card V) := by
  classical
  have hodd : ∀ v : V, Odd (T.degree v) := by
    intro v
    simpa [SimpleGraph.ncard_neighborSet] using hT.odd_ncard_neighborSet v
  have hfilter : Finset.univ.filter (fun v : V ↦ Odd (T.degree v)) = Finset.univ := by
    ext v
    simp [hodd v]
  simpa [hfilter] using T.even_card_odd_degree_vertices

/-- Every odd tree has an even number of vertices (`Nat.card` form). -/
theorem IsOddTree.even_natCard {V : Type*} [Finite V] {T : SimpleGraph V} (hT : IsOddTree T) :
    Even (Nat.card V) := by
  cases nonempty_fintype V
  simpa [Nat.card_eq_fintype_card] using hT.even_card

/-- Every odd tree has at least two vertices (`Fintype.card` form). -/
theorem IsOddTree.two_le_card {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : IsOddTree T) :
    2 ≤ Fintype.card V := by
  have hne : Nonempty V := hT.isTree.connected.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rcases hT.even_card with ⟨k, hk⟩
  lia

/-- Every odd tree has at least two vertices (`Nat.card` form). -/
theorem IsOddTree.two_le_natCard {V : Type*} [Finite V] {T : SimpleGraph V} (hT : IsOddTree T) :
    2 ≤ Nat.card V := by
  cases nonempty_fintype V
  simpa [Nat.card_eq_fintype_card] using hT.two_le_card

private lemma isOddTree_of_iso {V W : Type*}
    {T : SimpleGraph V} {T' : SimpleGraph W} (e : T ≃g T') (hT : IsOddTree T) :
    IsOddTree T' := by
  refine ⟨e.isTree_iff.mp hT.isTree, fun w ↦ ?_⟩
  have heq : (T'.neighborSet w).ncard = (T.neighborSet (e.symm w)).ncard :=
    Nat.card_congr (e.symm.mapNeighborSet w)
  rw [heq]
  exact hT.odd_ncard_neighborSet (e.symm w)

/-- Graph isomorphisms preserve the `IsOddTree` property. -/
theorem IsOddTree.congr {V W : Type*}
    {T : SimpleGraph V} {T' : SimpleGraph W} (e : T ≃g T') :
    IsOddTree T ↔ IsOddTree T' :=
  ⟨isOddTree_of_iso e, isOddTree_of_iso e.symm⟩

/-- A *perfect forest* of a graph `G` is a spanning forest `F ≤ G` whose connected components each
induce the same subgraph in `F` and `G` and are odd trees. -/
def IsPerfectForest {V : Type*} (G F : SimpleGraph V) : Prop :=
  F ≤ G ∧ F.IsAcyclic ∧
    ∀ C : F.ConnectedComponent, F.induce C.supp = G.induce C.supp ∧ IsOddTree (F.induce C.supp)

/-- Definitional unfolding of `IsPerfectForest`. -/
theorem isPerfectForest_def {V : Type*} (G F : SimpleGraph V) :
    IsPerfectForest G F =
      (F ≤ G ∧ F.IsAcyclic ∧
        ∀ C : F.ConnectedComponent,
          F.induce C.supp = G.induce C.supp ∧ IsOddTree (F.induce C.supp)) := rfl

/-- A perfect forest of `G` is a spanning subgraph of `G`. -/
theorem IsPerfectForest.le {V : Type*} {G F : SimpleGraph V}
    (hF : IsPerfectForest G F) : F ≤ G := hF.1

/-- A perfect forest is acyclic. -/
theorem IsPerfectForest.isAcyclic {V : Type*} {G F : SimpleGraph V}
    (hF : IsPerfectForest G F) : F.IsAcyclic := hF.2.1

private lemma ncard_neighborSet_induce_supp {V : Type*} (F : SimpleGraph V)
    (C : F.ConnectedComponent) (v : C.supp) :
    ((F.induce C.supp).neighborSet v).ncard = (F.neighborSet v.1).ncard := by
  have himg : Subtype.val '' ((F.induce C.supp).neighborSet v) = F.neighborSet v.1 := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj, Subtype.exists]
    refine ⟨fun ⟨u, _, hadj, hu⟩ ↦ hu ▸ hadj, fun hadj ↦ ?_⟩
    exact ⟨w, C.mem_supp_of_adj_mem_supp v.2 hadj, hadj, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Edgewise characterization of `IsPerfectForest`: `F` is a perfect forest of `G` if and only if
`F ≤ G`, `F` is acyclic, every `G`-edge between `F`-reachable vertices belongs to `F`, and every
vertex has odd degree in `F`. -/
theorem isPerfectForest_iff {V : Type*} {G F : SimpleGraph V} :
    IsPerfectForest G F ↔
      F ≤ G ∧ F.IsAcyclic ∧ (∀ ⦃u v : V⦄, F.Reachable u v → G.Adj u v → F.Adj u v) ∧
        ∀ v : V, Odd (F.neighborSet v).ncard := by
  refine ⟨fun ⟨hle, hacyc, hcomp⟩ ↦ ⟨hle, hacyc, ?_, ?_⟩,
    fun ⟨hle, hacyc, hind, hodd⟩ ↦ ⟨hle, hacyc, fun C ↦ ⟨?_, ?_⟩⟩⟩
  · intro u v hreach hadj
    let C : F.ConnectedComponent := F.connectedComponentMk u
    have hu : u ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    have hv : v ∈ C.supp := by
      simpa [C, SimpleGraph.ConnectedComponent.mem_supp_iff, eq_comm] using
        SimpleGraph.ConnectedComponent.sound hreach
    have hG : (G.induce C.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    rw [← (hcomp C).1] at hG
    exact hG
  · intro v
    let C : F.ConnectedComponent := F.connectedComponentMk v
    have hv : v ∈ C.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    have hoddC := (hcomp C).2.odd_ncard_neighborSet ⟨v, hv⟩
    rwa [ncard_neighborSet_induce_supp] at hoddC
  · ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj]
    exact ⟨fun h ↦ hle h, fun h ↦ hind (C.reachable_of_mem_supp hu hv) h⟩
  · refine ⟨hacyc.isTree_connectedComponent C, fun v ↦ ?_⟩
    rw [ncard_neighborSet_induce_supp]
    exact hodd v.1

end OddTree

/-! ### Scott's Perfect Forest Theorem -/

section PerfectForestTheorem

open scoped symmDiff

/-- Toggle the single undirected edge between `a` and `b` in `H`. -/
private def toggleEdge {V : Type*} (H : SimpleGraph V) (a b : V) : SimpleGraph V :=
  H ∆ SimpleGraph.edge a b

private lemma toggleEdge_le {V : Type*} {G H : SimpleGraph V} {a b : V}
    (hH : H ≤ G) (hab : G.Adj a b) : toggleEdge H a b ≤ G := by
  have hedge : SimpleGraph.edge a b ≤ G := (SimpleGraph.edge_le_iff G).mpr (.inr hab)
  exact symmDiff_le_sup.trans (sup_le hH hedge)

private lemma toggleEdge_edgeSet {V : Type*} (H : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    (toggleEdge H a b).edgeSet = H.edgeSet ∆ {s(a, b)} := by
  simp [toggleEdge, symmDiff_def, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sdiff,
    SimpleGraph.edgeSet_edge_of_ne hab]

private lemma toggleEdge_adj_iff {V : Type*} (H : SimpleGraph V) {a b x y : V} (hab : a ≠ b) :
    (toggleEdge H a b).Adj x y ↔
      (H.Adj x y ∧ s(x, y) ≠ s(a, b)) ∨ (¬ H.Adj x y ∧ s(x, y) = s(a, b)) := by
  by_cases hxy : x = y
  · subst hxy
    have hne : s(x, x) ≠ s(a, b) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hab rfl
    simp [hne]
  · rw [← SimpleGraph.mem_edgeSet, toggleEdge_edgeSet H hab, symmDiff_def, Set.mem_union,
      Set.mem_sdiff, Set.mem_sdiff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]
    tauto

private lemma toggleEdge_comm {V : Type*} (H : SimpleGraph V) (a b : V) :
    toggleEdge H a b = toggleEdge H b a := by
  simp [toggleEdge, SimpleGraph.edge_comm]

private lemma toggleEdge_ncard_neighborSet_left_mod_two {V : Type*} [Finite V]
    (H : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    ((toggleEdge H a b).neighborSet a).ncard % 2 = ((H.neighborSet a).ncard + 1) % 2 := by
  by_cases hadj : H.Adj a b
  · have hset : (toggleEdge H a b).neighborSet a = H.neighborSet a \ {b} := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff,
        toggleEdge_adj_iff H hab]
      by_cases hwb : w = b
      · subst hwb; simp [hadj]
      · have hne : s(a, w) ≠ s(a, b) := by simp [hwb, hab]
        simp [hne, hwb]
    have hcard : ((toggleEdge H a b).neighborSet a).ncard + 1 = (H.neighborSet a).ncard := by
      rw [hset]
      exact Set.ncard_sdiff_singleton_add_one hadj
    lia
  · have hset : (toggleEdge H a b).neighborSet a = insert b (H.neighborSet a) := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, toggleEdge_adj_iff H hab]
      by_cases hwb : w = b
      · subst hwb; simp [hadj]
      · have hne : s(a, w) ≠ s(a, b) := by simp [hwb, hab]
        simp [hne, hwb]
    rw [hset, Set.ncard_insert_of_notMem hadj]

private lemma toggleEdge_ncard_neighborSet_mod_two {V : Type*} [Finite V]
    (H : SimpleGraph V) {a b : V} (hab : a ≠ b) [DecidableEq V] (z : V) :
    ((toggleEdge H a b).neighborSet z).ncard % 2 =
      ((H.neighborSet z).ncard + (if z = a then 1 else 0) + (if z = b then 1 else 0)) % 2 := by
  by_cases hza : z = a
  · subst hza
    rw [toggleEdge_ncard_neighborSet_left_mod_two H hab]
    simp [hab]
  · by_cases hzb : z = b
    · subst hzb
      rw [toggleEdge_comm, toggleEdge_ncard_neighborSet_left_mod_two H hab.symm]
      simp [hza]
    · have hset : (toggleEdge H a b).neighborSet z = H.neighborSet z := by
        ext w
        simp only [SimpleGraph.mem_neighborSet, toggleEdge_adj_iff H hab]
        have hne : s(z, w) ≠ s(a, b) := by simp [hza, hzb]
        simp [hne]
      rw [hset]
      simp [hza, hzb]

private lemma toggleEdge_ncard_edgeSet_of_mem {V : Type*} [Finite V] (H : SimpleGraph V)
    {a b : V} (hab : a ≠ b) (hmem : s(a, b) ∈ H.edgeSet) :
    (toggleEdge H a b).edgeSet.ncard + 1 = H.edgeSet.ncard := by
  have hset : (toggleEdge H a b).edgeSet = H.edgeSet \ {s(a, b)} := by
    ext e
    simp only [toggleEdge_edgeSet H hab, symmDiff_def, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff]
    grind
  rw [hset]
  exact Set.ncard_sdiff_singleton_add_one hmem

private lemma toggleEdge_ncard_edgeSet_of_notMem {V : Type*} [Finite V] (H : SimpleGraph V)
    {a b : V} (hab : a ≠ b) (hnot : s(a, b) ∉ H.edgeSet) :
    (toggleEdge H a b).edgeSet.ncard = H.edgeSet.ncard + 1 := by
  have hset : (toggleEdge H a b).edgeSet = insert s(a, b) H.edgeSet := by
    ext e
    simp only [toggleEdge_edgeSet H hab, symmDiff_def, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff]
    grind
  rw [hset, Set.ncard_insert_of_notMem hnot]

/-- Fold `toggleEdge` along all edges of a walk in `G`. -/
private def toggleWalk {V : Type*} {G : SimpleGraph V} (H : SimpleGraph V) :
    {u v : V} → G.Walk u v → SimpleGraph V
  | _, _, .nil => H
  | x, _, @SimpleGraph.Walk.cons _ _ _ y _ _ p => toggleWalk (toggleEdge H x y) p

@[simp]
private lemma toggleWalk_nil {V : Type*} {G : SimpleGraph V} (H : SimpleGraph V) (u : V) :
    toggleWalk H (.nil : G.Walk u u) = H := rfl

@[simp]
private lemma toggleWalk_cons {V : Type*} {G : SimpleGraph V} (H : SimpleGraph V)
    {x y v : V} (hxy : G.Adj x y) (p : G.Walk y v) :
    toggleWalk H (.cons hxy p) = toggleWalk (toggleEdge H x y) p := rfl

private lemma toggleWalk_le {V : Type*} {G H : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (hH : H ≤ G) : toggleWalk H w ≤ G := by
  induction w generalizing H with
  | nil => exact hH
  | cons hab p ih =>
    rw [toggleWalk_cons]
    exact ih (toggleEdge_le hH hab)

private lemma toggleWalk_ncard_neighborSet_mod_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (H : SimpleGraph V) {u v : V} (w : G.Walk u v) [DecidableEq V] (z : V) :
    ((toggleWalk H w).neighborSet z).ncard % 2 =
      ((H.neighborSet z).ncard + (if z = u then 1 else 0) + (if z = v then 1 else 0)) % 2 := by
  induction w generalizing H with
  | @nil u =>
    rw [toggleWalk_nil]
    split_ifs <;> lia
  | @cons x y v hxy p ih =>
    rw [toggleWalk_cons, ih (toggleEdge H x y)]
    have h2 := toggleEdge_ncard_neighborSet_mod_two H hxy.ne z
    split_ifs at h2 ⊢ <;> lia

private lemma toggleWalk_ncard_edgeSet_of_edges_subset {V : Type*} [Finite V]
    {G : SimpleGraph V} (H : SimpleGraph V) {u v : V} (w : G.Walk u v)
    (hnodup : w.edges.Nodup) (hsub : ∀ e ∈ w.edges, e ∈ H.edgeSet) :
    (toggleWalk H w).edgeSet.ncard + w.length = H.edgeSet.ncard := by
  induction w generalizing H with
  | nil => simp
  | @cons x y v hxy p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have hmem_xy : s(x, y) ∈ H.edgeSet := hsub s(x, y) (by simp)
    have hsub' : ∀ e ∈ p.edges, e ∈ (toggleEdge H x y).edgeSet := by
      intro e he
      have hne : e ≠ s(x, y) := fun h ↦ hnodup.1 (h ▸ he)
      rw [toggleEdge_edgeSet H hxy.ne]
      exact Or.inl ⟨hsub e (by simp [he]), hne⟩
    have hcard1 := toggleEdge_ncard_edgeSet_of_mem H hxy.ne hmem_xy
    have hcard2 := ih (toggleEdge H x y) hnodup.2 hsub'
    rw [toggleWalk_cons, SimpleGraph.Walk.length_cons]
    lia

private lemma exists_odd_spanning_subgraph_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (heven : Even (Fintype.card V)) :
    ∀ (k : ℕ) (H : SimpleGraph V), H ≤ G →
      {v : V | Even (H.neighborSet v).ncard}.ncard = k →
      ∃ H' : SimpleGraph V, H' ≤ G ∧ ∀ v : V, Odd (H'.neighborSet v).ncard := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro H hHG hk_eq
    classical
    by_cases hk0 : k = 0
    · refine ⟨H, hHG, fun v ↦ ?_⟩
      rw [← Nat.not_even_iff_odd]
      intro hev
      have hne : {x : V | Even (H.neighborSet x).ncard}.Nonempty := ⟨v, hev⟩
      have hpos : 0 < {x : V | Even (H.neighborSet x).ncard}.ncard := (Set.ncard_pos).mpr hne
      lia
    · have hcompl : {v : V | Even (H.neighborSet v).ncard}ᶜ =
          {v : V | Odd (H.neighborSet v).ncard} := by
        ext v
        simp [Nat.not_even_iff_odd]
      have hpart : {v : V | Even (H.neighborSet v).ncard}.ncard +
          {v : V | Odd (H.neighborSet v).ncard}.ncard = Fintype.card V := by
        rw [← hcompl, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
      have hodd_finset : {v : V | Odd (H.neighborSet v).ncard}.ncard =
          (Finset.univ.filter fun v : V ↦ Odd (H.degree v)).card := by
        have hto : {v : V | Odd (H.neighborSet v).ncard} =
            ↑(Finset.univ.filter fun v : V ↦ Odd (H.degree v)) := by
          ext v
          simp
        rw [hto, Set.ncard_coe_finset]
      have heven_k : Even k := by
        rcases heven with ⟨m, hm⟩
        rcases H.even_card_odd_degree_vertices with ⟨r, hr⟩
        rw [hk_eq, hodd_finset, hr, hm] at hpart
        refine ⟨m - r, ?_⟩
        lia
      have hk2 : 1 < {v : V | Even (H.neighborSet v).ncard}.ncard := by
        rw [hk_eq]
        rcases heven_k with ⟨t, rfl⟩
        lia
      obtain ⟨u, v, hu, hv, huv⟩ := (Set.one_lt_ncard_iff).mp hk2
      simp only [Set.mem_ofPred_eq] at hu hv
      obtain ⟨w⟩ := hconn.preconnected u v
      let H₁ := toggleWalk H w
      have hH₁G : H₁ ≤ G := toggleWalk_le w hHG
      have hset : {z : V | Even (H₁.neighborSet z).ncard} =
          {z : V | Even (H.neighborSet z).ncard} \ {u, v} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
          not_or]
        have hmod := toggleWalk_ncard_neighborSet_mod_two H w z
        rw [Nat.even_iff, Nat.even_iff]
        by_cases hzu : z = u
        · subst hzu
          have h0 : (H.neighborSet z).ncard % 2 = 0 := Nat.even_iff.mp hu
          simp only [H₁, hmod, h0, ite_true, huv, ite_false]
          lia
        · by_cases hzv : z = v
          · subst hzv
            have h0 : (H.neighborSet z).ncard % 2 = 0 := Nat.even_iff.mp hv
            simp only [H₁, hmod, h0, hzu, ite_false, ite_true]
            lia
          · simp only [H₁, hmod, hzu, hzv, ite_false, add_zero]
            tauto
      have hsub_uv : ({u, v} : Set V) ⊆ {z : V | Even (H.neighborSet z).ncard} := by
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hzv
        · exact hu
        · rw [Set.mem_singleton_iff.mp hzv]; exact hv
      have hcard₁ : {z : V | Even (H₁.neighborSet z).ncard}.ncard = k - 2 := by
        have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub_uv
        rw [← hset, Set.ncard_pair huv, hk_eq] at hsum
        lia
      exact ih (k - 2) (by lia) H₁ hH₁G hcard₁

/-- **Scott's Perfect Forest Theorem** (combinatorial existence statement): every finite connected
graph of even order admits a perfect forest. -/
theorem exists_isPerfectForest {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (heven : Even (Fintype.card V)) :
    ∃ F : SimpleGraph V, IsPerfectForest G F := by
  classical
  have hbot : {v : V | Even ((⊥ : SimpleGraph V).neighborSet v).ncard}.ncard = Fintype.card V := by
    have : {v : V | Even ((⊥ : SimpleGraph V).neighborSet v).ncard} = Set.univ := by
      ext v
      simp
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card]
  obtain ⟨H₀, hH₀G, hH₀odd⟩ :=
    exists_odd_spanning_subgraph_aux hconn heven (Fintype.card V) ⊥ bot_le hbot
  let P : SimpleGraph V → Prop := fun H ↦ H ≤ G ∧ ∀ v : V, Odd (H.neighborSet v).ncard
  obtain ⟨F, hFmin⟩ :=
    exists_minimalFor_of_wellFoundedLT P (fun H ↦ H.edgeSet.ncard) ⟨H₀, hH₀G, hH₀odd⟩
  have hFG : F ≤ G := hFmin.prop.1
  have hFodd : ∀ v : V, Odd (F.neighborSet v).ncard := hFmin.prop.2
  have hmin : ∀ H : SimpleGraph V, P H → F.edgeSet.ncard ≤ H.edgeSet.ncard := by
    intro H hPH
    by_contra hlt
    push Not at hlt
    exact not_le_of_gt hlt (hFmin.le_of_le hPH hlt.le)
  refine ⟨F, isPerfectForest_iff.mpr ⟨hFG, ?_, ?_, hFodd⟩⟩
  · -- Acyclicity of `F`
    rw [SimpleGraph.IsAcyclic]
    intro u c hc
    let cG : G.Walk u u := c.map (SimpleGraph.Hom.ofLE hFG)
    let F' := toggleWalk F cG
    have hF'G : F' ≤ G := toggleWalk_le cG hFG
    have hF'odd : ∀ v : V, Odd (F'.neighborSet v).ncard := by
      intro v
      rw [Nat.odd_iff]
      have hmod := toggleWalk_ncard_neighborSet_mod_two F cG v
      have hvodd : (F.neighborSet v).ncard % 2 = 1 := Nat.odd_iff.mp (hFodd v)
      change ((toggleWalk F cG).neighborSet v).ncard % 2 = 1
      rw [hmod]
      by_cases hvu : v = u <;> simp only [hvu, ite_true, ite_false] <;> lia
    have hnodup : cG.edges.Nodup := by
      simpa [cG, SimpleGraph.Walk.edges_map] using hc.edges_nodup
    have hsub : ∀ e ∈ cG.edges, e ∈ F.edgeSet := by
      intro e he
      have he' : e ∈ c.edges := by simpa [cG, SimpleGraph.Walk.edges_map] using he
      exact c.edges_subset_edgeSet he'
    have hcard := toggleWalk_ncard_edgeSet_of_edges_subset F cG hnodup hsub
    have hlen : 3 ≤ cG.length := by simpa [cG] using hc.three_le_length
    have hmle : F.edgeSet.ncard ≤ F'.edgeSet.ncard := hmin F' ⟨hF'G, hF'odd⟩
    lia
  · -- Induced components of `F` in `G`
    intro u v hreach hadjG
    by_contra hnotF
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    have huv : u ≠ v := hadjG.ne
    have hplen : 2 ≤ p.length := by
      rcases p with _ | ⟨h1, p1⟩
      · exact False.elim (huv rfl)
      · rcases p1 with _ | ⟨h2, p2⟩
        · exact False.elim (hnotF h1)
        · simp
    let pG : G.Walk u v := p.map (SimpleGraph.Hom.ofLE hFG)
    let cG : G.Walk u u := .cons hadjG pG.reverse
    let F' := toggleWalk F cG
    have hF'G : F' ≤ G := toggleWalk_le cG hFG
    have hF'odd : ∀ x : V, Odd (F'.neighborSet x).ncard := by
      intro x
      rw [Nat.odd_iff]
      have hmod := toggleWalk_ncard_neighborSet_mod_two F cG x
      have hxodd : (F.neighborSet x).ncard % 2 = 1 := Nat.odd_iff.mp (hFodd x)
      change ((toggleWalk F cG).neighborSet x).ncard % 2 = 1
      rw [hmod]
      by_cases hxu : x = u <;> simp only [hxu, ite_true, ite_false] <;> lia
    have hnotmem_uv : s(u, v) ∉ F.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using hnotF
    let F₁ := toggleEdge F u v
    have hcard₁ : F₁.edgeSet.ncard = F.edgeSet.ncard + 1 :=
      toggleEdge_ncard_edgeSet_of_notMem F huv hnotmem_uv
    have hnodup_rev : pG.reverse.edges.Nodup := by
      simpa [pG, SimpleGraph.Walk.edges_reverse, SimpleGraph.Walk.edges_map] using
        hp.isTrail.edges_nodup
    have hsub_rev : ∀ e ∈ pG.reverse.edges, e ∈ F₁.edgeSet := by
      intro e he
      have he_p : e ∈ p.edges := by
        simpa [pG, SimpleGraph.Walk.edges_reverse, SimpleGraph.Walk.edges_map] using he
      have heF : e ∈ F.edgeSet := p.edges_subset_edgeSet he_p
      have hne_uv : e ≠ s(u, v) := fun h ↦ hnotmem_uv (h ▸ heF)
      rw [toggleEdge_edgeSet F huv]
      exact Or.inl ⟨heF, hne_uv⟩
    have hF'_eq : F' = toggleWalk F₁ pG.reverse := rfl
    have hcard₂ := toggleWalk_ncard_edgeSet_of_edges_subset F₁ pG.reverse hnodup_rev hsub_rev
    have hrev_len : pG.reverse.length = p.length := by simp [pG]
    have hmle : F.edgeSet.ncard ≤ F'.edgeSet.ncard := hmin F' ⟨hF'G, hF'odd⟩
    rw [← hF'_eq, hrev_len, hcard₁] at hcard₂
    lia

/-- **Scott's Perfect Forest Theorem** (`Nat.card` form): every finite connected graph of even
order admits a perfect forest. -/
theorem exists_isPerfectForest_of_even_natCard {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (heven : Even (Nat.card V)) :
    ∃ F : SimpleGraph V, IsPerfectForest G F := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at heven
  exact exists_isPerfectForest hconn heven

end PerfectForestTheorem

/-! ### Rooted odd-tree $P_3$-and-$K_2$ partitions -/

section OddTreeP3Partition

/-- In a graph `T` rooted at `r`, vertex `u` is a *child* of `c` if `c` and `u` are adjacent and
`u` lies at distance `T.dist r c + 1` from `r`. -/
def IsTreeChild {V : Type*} (T : SimpleGraph V) (r c u : V) : Prop :=
  T.Adj c u ∧ T.dist r u = T.dist r c + 1

/-- Definitional unfolding of `IsTreeChild`. -/
theorem isTreeChild_def {V : Type*} (T : SimpleGraph V) (r c u : V) :
    IsTreeChild T r c u = (T.Adj c u ∧ T.dist r u = T.dist r c + 1) := rfl

@[simp, grind =]
theorem isTreeChild_iff {V : Type*} {T : SimpleGraph V} {r c u : V} :
    IsTreeChild T r c u ↔ T.Adj c u ∧ T.dist r u = T.dist r c + 1 := Iff.rfl

/-- Edge set of each piece in a rooted $P_3$-and-$K_2$ partition indexed by `Option (Fin k)`,
where `none` represents the root $K_2$ `{r, v}` and `some i` represents the $P_3$ `(u, c, w) = p3 i`
with center `c` and endvertices `u, w`. -/
def p3PartitionPieceEdges {V : Type*} {k : ℕ} (r v : V) (p3 : Fin k → V × V × V) :
    Option (Fin k) → Set (Sym2 V)
  | none => {s(r, v)}
  | some i => {s((p3 i).2.1, (p3 i).1), s((p3 i).2.1, (p3 i).2.2)}

/-- Definitional unfolding of `p3PartitionPieceEdges`. -/
theorem p3PartitionPieceEdges_def {V : Type*} {k : ℕ} (r v : V) (p3 : Fin k → V × V × V)
    (p : Option (Fin k)) :
    p3PartitionPieceEdges r v p3 p =
      match p with
      | none => {s(r, v)}
      | some i => {s((p3 i).2.1, (p3 i).1), s((p3 i).2.1, (p3 i).2.2)} := by
  cases p <;> rfl

@[simp, grind =]
theorem p3PartitionPieceEdges_none {V : Type*} {k : ℕ} (r v : V) (p3 : Fin k → V × V × V) :
    p3PartitionPieceEdges r v p3 none = {s(r, v)} := rfl

@[simp, grind =]
theorem p3PartitionPieceEdges_some {V : Type*} {k : ℕ} (r v : V) (p3 : Fin k → V × V × V)
    (i : Fin k) :
    p3PartitionPieceEdges r v p3 (some i) =
      {s((p3 i).2.1, (p3 i).1), s((p3 i).2.1, (p3 i).2.2)} := rfl

/-- Endvertex set of each piece in a rooted $P_3$-and-$K_2$ partition indexed by `Option (Fin k)`,
where `none` has endvertices `{r, v}` and `some i` has endvertices `{(p3 i).1, (p3 i).2.2}`. -/
def p3PartitionPieceEnds {V : Type*} {k : ℕ} (r v : V) (p3 : Fin k → V × V × V) :
    Option (Fin k) → Set V
  | none => {r, v}
  | some i => {(p3 i).1, (p3 i).2.2}

/-- Definitional unfolding of `p3PartitionPieceEnds`. -/
theorem p3PartitionPieceEnds_def {V : Type*} {k : ℕ} (r v : V) (p3 : Fin k → V × V × V)
    (p : Option (Fin k)) :
    p3PartitionPieceEnds r v p3 p =
      match p with
      | none => {r, v}
      | some i => {(p3 i).1, (p3 i).2.2} := by
  cases p <;> rfl

@[simp, grind =]
theorem p3PartitionPieceEnds_none {V : Type*} {k : ℕ} (r v : V) (p3 : Fin k → V × V × V) :
    p3PartitionPieceEnds r v p3 none = {r, v} := rfl

@[simp, grind =]
theorem p3PartitionPieceEnds_some {V : Type*} {k : ℕ} (r v : V) (p3 : Fin k → V × V × V)
    (i : Fin k) :
    p3PartitionPieceEnds r v p3 (some i) = {(p3 i).1, (p3 i).2.2} := rfl

/-- Predicate that `v` (forming the root edge `{r, v}`) together with the `(n - 2) / 2` triples
`p3 i = (u_i, c_i, w_i)` form a valid rooted $P_3$-and-$K_2$ edge partition of `T` rooted at `r`:
1. `{r, v}` is an edge of `T`;
2. in each triple `(u_i, c_i, w_i)`, `u_i ≠ w_i` and both `u_i, w_i` are children of `c_i` with
   respect to `r`;
3. every piece's edges lie in `T.edgeSet`;
4. every edge of `T` belongs to a unique piece;
5. every vertex of `T` is an endvertex of a unique piece. -/
def IsOddTreeP3Partition {V : Type*} (T : SimpleGraph V) (r v : V)
    (p3 : Fin ((Nat.card V - 2) / 2) → V × V × V) : Prop :=
  T.Adj r v ∧
  (∀ i, (p3 i).1 ≠ (p3 i).2.2 ∧
    IsTreeChild T r (p3 i).2.1 (p3 i).1 ∧ IsTreeChild T r (p3 i).2.1 (p3 i).2.2) ∧
  (∀ p, p3PartitionPieceEdges r v p3 p ⊆ T.edgeSet) ∧
  (∀ e ∈ T.edgeSet, ∃! p, e ∈ p3PartitionPieceEdges r v p3 p) ∧
  (∀ x : V, ∃! p, x ∈ p3PartitionPieceEnds r v p3 p)

/-- Definitional unfolding of `IsOddTreeP3Partition`. -/
theorem isOddTreeP3Partition_def {V : Type*} (T : SimpleGraph V) (r v : V)
    (p3 : Fin ((Nat.card V - 2) / 2) → V × V × V) :
    IsOddTreeP3Partition T r v p3 =
      (T.Adj r v ∧
        (∀ i, (p3 i).1 ≠ (p3 i).2.2 ∧
          IsTreeChild T r (p3 i).2.1 (p3 i).1 ∧ IsTreeChild T r (p3 i).2.1 (p3 i).2.2) ∧
        (∀ p, p3PartitionPieceEdges r v p3 p ⊆ T.edgeSet) ∧
        (∀ e ∈ T.edgeSet, ∃! p, e ∈ p3PartitionPieceEdges r v p3 p) ∧
        (∀ x : V, ∃! p, x ∈ p3PartitionPieceEnds r v p3 p)) := rfl

@[simp, grind =]
theorem isOddTreeP3Partition_iff {V : Type*} {T : SimpleGraph V} {r v : V}
    {p3 : Fin ((Nat.card V - 2) / 2) → V × V × V} :
    IsOddTreeP3Partition T r v p3 ↔
      T.Adj r v ∧
        (∀ i, (p3 i).1 ≠ (p3 i).2.2 ∧
          IsTreeChild T r (p3 i).2.1 (p3 i).1 ∧ IsTreeChild T r (p3 i).2.1 (p3 i).2.2) ∧
        (∀ p, p3PartitionPieceEdges r v p3 p ⊆ T.edgeSet) ∧
        (∀ e ∈ T.edgeSet, ∃! p, e ∈ p3PartitionPieceEdges r v p3 p) ∧
        (∀ x : V, ∃! p, x ∈ p3PartitionPieceEnds r v p3 p) := Iff.rfl

/-- The root $K_2$ piece `{r, v}` is an edge of `T`. -/
theorem IsOddTreeP3Partition.adj_root {V : Type*} {T : SimpleGraph V} {r v : V}
    {p3 : Fin ((Nat.card V - 2) / 2) → V × V × V} (hP : IsOddTreeP3Partition T r v p3) :
    T.Adj r v := hP.1

/-- The two endvertices of the `i`-th $P_3$ piece are distinct. -/
theorem IsOddTreeP3Partition.ends_ne {V : Type*} {T : SimpleGraph V} {r v : V}
    {p3 : Fin ((Nat.card V - 2) / 2) → V × V × V} (hP : IsOddTreeP3Partition T r v p3)
    (i : Fin ((Nat.card V - 2) / 2)) :
    (p3 i).1 ≠ (p3 i).2.2 := (hP.2.1 i).1

/-- The first endvertex of the `i`-th $P_3$ piece is a child of its center with respect to `r`. -/
theorem IsOddTreeP3Partition.isTreeChild_left {V : Type*} {T : SimpleGraph V} {r v : V}
    {p3 : Fin ((Nat.card V - 2) / 2) → V × V × V} (hP : IsOddTreeP3Partition T r v p3)
    (i : Fin ((Nat.card V - 2) / 2)) :
    IsTreeChild T r (p3 i).2.1 (p3 i).1 := (hP.2.1 i).2.1

/-- The second endvertex of the `i`-th $P_3$ piece is a child of its center with respect to `r`. -/
theorem IsOddTreeP3Partition.isTreeChild_right {V : Type*} {T : SimpleGraph V} {r v : V}
    {p3 : Fin ((Nat.card V - 2) / 2) → V × V × V} (hP : IsOddTreeP3Partition T r v p3)
    (i : Fin ((Nat.card V - 2) / 2)) :
    IsTreeChild T r (p3 i).2.1 (p3 i).2.2 := (hP.2.1 i).2.2

/-- Every piece's edges belong to `T.edgeSet`. -/
theorem IsOddTreeP3Partition.pieceEdges_subset {V : Type*} {T : SimpleGraph V} {r v : V}
    {p3 : Fin ((Nat.card V - 2) / 2) → V × V × V} (hP : IsOddTreeP3Partition T r v p3)
    (p : Option (Fin ((Nat.card V - 2) / 2))) :
    p3PartitionPieceEdges r v p3 p ⊆ T.edgeSet := hP.2.2.1 p

/-- Every edge of `T` belongs to a unique piece of the partition. -/
theorem IsOddTreeP3Partition.existsUnique_piece_of_mem_edgeSet {V : Type*}
    {T : SimpleGraph V} {r v : V} {p3 : Fin ((Nat.card V - 2) / 2) → V × V × V}
    (hP : IsOddTreeP3Partition T r v p3) {e : Sym2 V} (he : e ∈ T.edgeSet) :
    ∃! p, e ∈ p3PartitionPieceEdges r v p3 p := hP.2.2.2.1 e he

/-- Every vertex of `T` is an endvertex of a unique piece of the partition. -/
theorem IsOddTreeP3Partition.existsUnique_piece_of_end {V : Type*}
    {T : SimpleGraph V} {r v : V} {p3 : Fin ((Nat.card V - 2) / 2) → V × V × V}
    (hP : IsOddTreeP3Partition T r v p3) (x : V) :
    ∃! p, x ∈ p3PartitionPieceEnds r v p3 p := hP.2.2.2.2 x

/-- In an acyclic graph `T`, the two endvertices of each $P_3$ piece in an `IsOddTreeP3Partition`
are non-adjacent, so each $P_3$ piece is an induced $P_3$ of `T`. -/
theorem IsOddTreeP3Partition.not_adj_ends {V : Type*} {T : SimpleGraph V} {r v : V}
    {p3 : Fin ((Nat.card V - 2) / 2) → V × V × V} (hP : IsOddTreeP3Partition T r v p3)
    (hacyc : T.IsAcyclic) (i : Fin ((Nat.card V - 2) / 2)) :
    ¬ T.Adj (p3 i).1 (p3 i).2.2 := by
  classical
  intro hadj
  have hc1 := (hP.isTreeChild_left i).1
  have hc2 := (hP.isTreeChild_right i).1
  have hne : (p3 i).1 ≠ (p3 i).2.2 := hP.ends_ne i
  have hcu : (p3 i).2.1 ≠ (p3 i).1 := hc1.ne
  have hcw : (p3 i).2.1 ≠ (p3 i).2.2 := hc2.ne
  have hcl : T.IsClique ({(p3 i).2.1, (p3 i).1, (p3 i).2.2} : Finset V) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact False.elim (hab rfl)
    · exact hc1
    · exact hc2
    · exact hc1.symm
    · exact False.elim (hab rfl)
    · exact hadj
    · exact hc2.symm
    · exact hadj.symm
    · exact False.elim (hab rfl)
  have hcard3 : ({(p3 i).2.1, (p3 i).1, (p3 i).2.2} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne]
    · simp [hcu, hcw]
  exact hacyc.cliqueFree_three _ ⟨hcl, hcard3⟩

private lemma walk_induce_length {V : Type*} {G : SimpleGraph V} {s : Set V}
    {u v : V} (p : G.Walk u v) (hps : ∀ z ∈ p.support, z ∈ s) :
    (p.induce s hps).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [ih]

private lemma dist_induce_of_leaves {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {s : Set V} (hs : ∀ z ∉ s, (T.neighborSet z).Subsingleton)
    (x y : s) : (T.induce s).dist x y = T.dist x.1 y.1 := by
  have hne : Nonempty s := ⟨x⟩
  have hpre : (T.induce s).Preconnected := hT.connected.preconnected.induce_of_degree_eq_one hs
  have hconn : (T.induce s).Connected := ⟨hpre⟩
  apply le_antisymm
  · obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist x.1 y.1
    have hps : ∀ z ∈ p.support, z ∈ s := by
      intro z hz
      by_contra hzs
      have hzx : z ≠ x.1 := fun h ↦ hzs (h ▸ x.2)
      have hzy : z ≠ y.1 := fun h ↦ hzs (h ▸ y.2)
      exact hp.isTrail.notMem_support_of_subsingleton_neighborSet hzx hzy (hs z hzs) hz
    let p' : (T.induce s).Walk x y := (p.induce s hps).copy (Subtype.ext rfl) (Subtype.ext rfl)
    calc (T.induce s).dist x y ≤ p'.length := SimpleGraph.dist_le p'
      _ = p.length := by simp [p']
      _ = T.dist x.1 y.1 := hplen
  · obtain ⟨q, _, hqlen⟩ := hconn.exists_path_of_dist x y
    let q' : T.Walk x.1 y.1 := q.map (SimpleGraph.Embedding.induce s).toHom
    calc T.dist x.1 y.1 ≤ q'.length := SimpleGraph.dist_le q'
      _ = q.length := SimpleGraph.Walk.length_map _ _
      _ = (T.induce s).dist x y := hqlen

private lemma unique_parent_of_tree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r x y₁ y₂ : V} (h1 : T.Adj y₁ x) (h2 : T.Adj y₂ x)
    (hd1 : T.dist r x = T.dist r y₁ + 1) (hd2 : T.dist r x = T.dist r y₂ + 1) :
    y₁ = y₂ := by
  classical
  obtain ⟨p₁, hp₁, hp₁len⟩ := hT.connected.exists_path_of_dist r y₁
  obtain ⟨p₂, hp₂, hp₂len⟩ := hT.connected.exists_path_of_dist r y₂
  have hx₁ : x ∉ p₁.support := fun hmem ↦ by
    have := SimpleGraph.dist_le (p₁.takeUntil x hmem)
    have := p₁.length_takeUntil_le_length hmem
    lia
  have hx₂ : x ∉ p₂.support := fun hmem ↦ by
    have := SimpleGraph.dist_le (p₂.takeUntil x hmem)
    have := p₂.length_takeUntil_le_length hmem
    lia
  have heq : p₁.concat h1 = p₂.concat h2 :=
    (hT.existsUnique_path r x).unique (hp₁.concat hx₁ h1) (hp₂.concat hx₂ h2)
  simpa using congrArg SimpleGraph.Walk.penultimate heq

private lemma exists_leaf_sibling_pair {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : IsOddTree T) (hcard : 4 ≤ Nat.card V) (r : V) :
    ∃ c u w : V, u ≠ w ∧ u ≠ r ∧ w ≠ r ∧
      IsTreeChild T r c u ∧ IsTreeChild T r c w ∧
      (T.neighborSet u).Subsingleton ∧ (T.neighborSet w).Subsingleton := by
  cases nonempty_fintype V
  classical
  have hcardF : 4 ≤ Fintype.card V := by simpa [Nat.card_eq_fintype_card] using hcard
  have hne_univ : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr hT.isTree.connected.nonempty
  obtain ⟨u₀, -, hu₀_max⟩ := Finset.exists_max_image Finset.univ (fun x ↦ T.dist r x) hne_univ
  have hd_pos : 0 < T.dist r u₀ := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by lia)
    obtain ⟨x, hx⟩ := exists_ne r
    exact lt_of_lt_of_le (hT.isTree.connected.pos_dist_of_ne hx.symm)
      (hu₀_max x (Finset.mem_univ x))
  have hru₀ : r ≠ u₀ := fun h ↦ by subst h; simp at hd_pos
  obtain ⟨p, _, hplen⟩ := hT.isTree.connected.exists_path_of_dist r u₀
  let c : V := p.penultimate
  have hadj_cu₀ : T.Adj c u₀ := p.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne hru₀)
  have hdist_cu₀ : T.dist r u₀ = T.dist r c + 1 := by
    rcases hT.isTree.dist_eq_dist_add_one_of_adj r hadj_cu₀ with h1 | h2
    · have := hu₀_max c (Finset.mem_univ c); lia
    · exact h2
  have hchild_leaf : ∀ z : V, IsTreeChild T r c z → z ≠ r ∧ (T.neighborSet z).Subsingleton := by
    intro z ⟨hadj_cz, hdist_z⟩
    refine ⟨fun hzr ↦ by subst hzr; simp at hdist_z, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    have hyc : ∀ y : V, T.Adj z y → y = c := fun y hadj_zy ↦ by
      rcases hT.isTree.dist_eq_dist_add_one_of_adj r hadj_zy with h1 | h2
      · exact unique_parent_of_tree hT.isTree hadj_zy.symm hadj_cz h1 hdist_z
      · have := hu₀_max y (Finset.mem_univ y); lia
    rw [hyc y₁ hy₁, hyc y₂ hy₂]
  let S_parent : Set V := {y ∈ T.neighborSet c | T.dist r y ≠ T.dist r c + 1}
  let S_child : Set V := {y ∈ T.neighborSet c | T.dist r y = T.dist r c + 1}
  have hparent_sub : S_parent.Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦
    unique_parent_of_tree hT.isTree hy₁.1.symm hy₂.1.symm
      ((hT.isTree.dist_eq_dist_add_one_of_adj r hy₁.1).resolve_right hy₁.2)
      ((hT.isTree.dist_eq_dist_add_one_of_adj r hy₂.1).resolve_right hy₂.2)
  have hunion : S_parent ∪ S_child = T.neighborSet c := by
    ext y; simp only [S_parent, S_child, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hdisj : Disjoint S_parent S_child :=
    Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ hy₁.2 hy₂.2
  have hncard_sum : S_parent.ncard + S_child.ncard = (T.neighborSet c).ncard := by
    rw [← Set.ncard_union_eq hdisj, hunion]
  have htwo_le_child : 2 ≤ S_child.ncard := by
    by_cases hcr : c = r
    · have hd1 : T.dist r u₀ = 1 := by simpa [hcr] using hdist_cu₀
      have hall_adj : ({r}ᶜ : Set V) ⊆ S_child := fun x hx ↦ by
        have hxr : x ≠ r := by simpa using hx
        have hpos : 0 < T.dist r x := hT.isTree.connected.pos_dist_of_ne hxr.symm
        have hle1 : T.dist r x ≤ 1 := by
          have := hu₀_max x (Finset.mem_univ x); lia
        have hdx1 : T.dist r x = 1 := by lia
        exact ⟨hcr.symm ▸ SimpleGraph.dist_eq_one_iff_adj.mp hdx1, by simp [hcr, hdx1]⟩
      have hcard_compl : ({r}ᶜ : Set V).ncard = Nat.card V - 1 := by simp
      have hle_ncard := Set.ncard_le_ncard hall_adj
      lia
    · obtain ⟨qc, _, hqclen⟩ := hT.isTree.connected.exists_path_of_dist r c
      have hqc_pos : 0 < qc.length :=
        hqclen ▸ hT.isTree.connected.pos_dist_of_ne (Ne.symm hcr)
      have hparent_ne : S_parent.Nonempty := by
        let y₁ := qc.getVert (qc.length - 1)
        have hadj₁ : T.Adj y₁ c := by
          have := qc.adj_getVert_succ (i := qc.length - 1) (by lia)
          rwa [show qc.length - 1 + 1 = qc.length by lia, qc.getVert_length] at this
        have hdist_y₁ : T.dist r y₁ ≤ qc.length - 1 :=
          (SimpleGraph.dist_le (qc.take (qc.length - 1))).trans_eq
            ((qc.take_length (qc.length - 1)).trans (inf_of_le_left (Nat.sub_le _ _)))
        exact ⟨y₁, hadj₁.symm, by lia⟩
      have hparent_le : S_parent.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr hparent_sub
      have hparent_pos : 0 < S_parent.ncard := (Set.ncard_pos).mpr hparent_ne
      have hchild_pos : 0 < S_child.ncard := (Set.ncard_pos).mpr ⟨u₀, hadj_cu₀, hdist_cu₀⟩
      rcases hT.odd_ncard_neighborSet c with ⟨k, hk⟩
      lia
  obtain ⟨u, w, hu, hw, huw⟩ := (Set.one_lt_ncard_iff).mp (by lia : 1 < S_child.ncard)
  exact ⟨c, u, w, huw, (hchild_leaf u ⟨hu.1, hu.2⟩).1, (hchild_leaf w ⟨hw.1, hw.2⟩).1,
    ⟨hu.1, hu.2⟩, ⟨hw.1, hw.2⟩,
    (hchild_leaf u ⟨hu.1, hu.2⟩).2, (hchild_leaf w ⟨hw.1, hw.2⟩).2⟩

private lemma not_mem_compl_pair_iff {V : Type*} {u w z : V} :
    z ∉ ({u, w}ᶜ : Set V) ↔ z = u ∨ z = w := by
  simp only [Set.mem_compl_iff, not_not, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma isOddTree_induce_compl_leaf_siblings {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : IsOddTree T) {c u w : V} (huw : u ≠ w)
    (hcu : T.Adj c u) (hcw : T.Adj c w)
    (huleaf : (T.neighborSet u).Subsingleton) (hwleaf : (T.neighborSet w).Subsingleton) :
    IsOddTree (T.induce ({u, w}ᶜ : Set V)) := by
  let S : Set V := {u, w}ᶜ
  have hcS : c ∈ S := by simp [S, hcu.ne, hcw.ne]
  have hneS : Nonempty S := ⟨⟨c, hcS⟩⟩
  have hs_sub : ∀ z ∉ S, (T.neighborSet z).Subsingleton := fun z hz ↦ by
    rcases not_mem_compl_pair_iff.mp hz with rfl | rfl
    · exact huleaf
    · exact hwleaf
  have hconn : (T.induce S).Connected :=
    ⟨hT.isTree.connected.preconnected.induce_of_degree_eq_one hs_sub⟩
  refine ⟨⟨hconn, hT.isTree.isAcyclic.induce S⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  by_cases hxc : x = c
  · subst hxc
    have himg : Subtype.val '' ((T.induce S).neighborSet ⟨x, hx⟩) = T.neighborSet x \ {u, w} := by
      ext y
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj,
        Subtype.exists, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨z, hz, hadj, hzy⟩ ↦ ⟨hzy ▸ hadj, by simpa [S, hzy] using hz⟩,
        fun ⟨hadj, hy⟩ ↦ ⟨y, hy, hadj, rfl⟩⟩
    have hsub : ({u, w} : Set V) ⊆ T.neighborSet x := fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hzw
      · exact hcu
      · exact Set.mem_singleton_iff.mp hzw ▸ hcw
    have hcard_eq : ((T.induce S).neighborSet ⟨x, hx⟩).ncard + 2 = (T.neighborSet x).ncard := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, ← Set.ncard_pair huw]
      exact Set.ncard_sdiff_add_ncard_of_subset hsub
    rcases hT.odd_ncard_neighborSet x with ⟨k, hk⟩
    have hEq : ((T.induce S).neighborSet ⟨x, hx⟩).ncard = 2 * (k - 1) + 1 := by lia
    exact ⟨k - 1, hEq⟩
  · have himg : Subtype.val '' ((T.induce S).neighborSet ⟨x, hx⟩) = T.neighborSet x := by
      ext y
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj, Subtype.exists]
      refine ⟨fun ⟨z, _, hadj, hzy⟩ ↦ hzy ▸ hadj, fun hadj ↦ ⟨y, ?_, hadj, rfl⟩⟩
      simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun hyu ↦ hxc (huleaf (hyu ▸ hadj).symm hcu.symm),
        fun hyw ↦ hxc (hwleaf (hyw ▸ hadj).symm hcw.symm)⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    exact hT.odd_ncard_neighborSet x

private lemma isOddTreeP3Partition_extend_leaf_siblings {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : IsOddTree T) {m : ℕ} (hm : Nat.card V = 2 * (m + 2))
    {r c u w : V} (huw : u ≠ w) (hur : u ≠ r) (hwr : w ≠ r)
    (hcu : IsTreeChild T r c u) (hcw : IsTreeChild T r c w)
    (huleaf : (T.neighborSet u).Subsingleton) (hwleaf : (T.neighborSet w).Subsingleton)
    {v' : ({u, w}ᶜ : Set V)}
    {p3' : Fin ((Nat.card ({u, w}ᶜ : Set V) - 2) / 2) →
      ({u, w}ᶜ : Set V) × ({u, w}ᶜ : Set V) × ({u, w}ᶜ : Set V)}
    (hP' : IsOddTreeP3Partition (T.induce ({u, w}ᶜ : Set V))
      ⟨r, by simp [hur.symm, hwr.symm]⟩ v' p3') :
    ∃ (v : V) (p3 : Fin ((Nat.card V - 2) / 2) → V × V × V), IsOddTreeP3Partition T r v p3 := by
  let S : Set V := {u, w}ᶜ
  have hrS : r ∈ S := by simp [S, hur.symm, hwr.symm]
  let r' : S := ⟨r, hrS⟩
  have hcardS : Nat.card S = 2 * (m + 1) := by
    have h1 : S.ncard = Nat.card V - 2 := by rw [Set.ncard_compl, Set.ncard_pair huw]
    have h2 : Nat.card S = S.ncard := rfl
    lia
  have hk_S : (Nat.card S - 2) / 2 = m := by lia
  have hk_V : (Nat.card V - 2) / 2 = m + 1 := by lia
  let castS : Fin m ≃ Fin ((Nat.card S - 2) / 2) := finCongr hk_S.symm
  let castV : Fin ((Nat.card V - 2) / 2) ≃ Fin (m + 1) := finCongr hk_V
  let p3_m : Fin (m + 1) → V × V × V :=
    Fin.snoc (fun j : Fin m ↦
      let t := p3' (castS j)
      (t.1.1, t.2.1.1, t.2.2.1)) (u, c, w)
  let p3 : Fin ((Nat.card V - 2) / 2) → V × V × V := fun i ↦ p3_m (castV i)
  have hs_sub : ∀ z ∉ S, (T.neighborSet z).Subsingleton := fun z hz ↦ by
    rcases not_mem_compl_pair_iff.mp hz with rfl | rfl
    · exact huleaf
    · exact hwleaf
  have hdist_eq : ∀ x : S, (T.induce S).dist r' x = T.dist r x.1 :=
    fun x ↦ dist_induce_of_leaves hT.isTree hs_sub r' x
  have hp3_castSucc : ∀ j : Fin m,
      p3 (castV.symm j.castSucc) =
        ((p3' (castS j)).1.1, (p3' (castS j)).2.1.1, (p3' (castS j)).2.2.1) :=
    fun j ↦ by simp [p3, p3_m, Fin.snoc_castSucc]
  have hp3_last : p3 (castV.symm (Fin.last m)) = (u, c, w) := by
    simp [p3, p3_m, Fin.snoc_last]
  have hedge_outside : ∀ {a b : V}, T.Adj a b →
      (a ∈ S ∧ b ∈ S) ∨ s(a, b) = s(c, u) ∨ s(a, b) = s(c, w) := by
    intro a b hab
    by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · exact Or.inl ⟨haS, hbS⟩
      · rcases not_mem_compl_pair_iff.mp hbS with rfl | rfl
        · exact huleaf hab.symm hcu.1.symm ▸ Or.inr (Or.inl rfl)
        · exact hwleaf hab.symm hcw.1.symm ▸ Or.inr (Or.inr rfl)
    · rcases not_mem_compl_pair_iff.mp haS with rfl | rfl
      · exact huleaf hab hcu.1.symm ▸ Or.inr (Or.inl Sym2.eq_swap)
      · exact hwleaf hab hcw.1.symm ▸ Or.inr (Or.inr Sym2.eq_swap)
  let liftOpt : Option (Fin ((Nat.card S - 2) / 2)) → Option (Fin ((Nat.card V - 2) / 2))
    | none => none
    | some k => some (castV.symm (castS.symm k).castSucc)
  have hcast_opt : ∀ j : Fin m, liftOpt (some (castS j)) = some (castV.symm j.castSucc) :=
    fun j ↦ congrArg (fun t : Fin m ↦ some (castV.symm t.castSucc)) (castS.symm_apply_apply j)
  refine ⟨v'.1, p3, hP'.adj_root, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨i₀, rfl⟩ := castV.symm.surjective i
    refine Fin.lastCases (by rw [hp3_last]; exact ⟨huw, hcu, hcw⟩) (fun j ↦ ?_) i₀
    rw [hp3_castSucc j]
    have hcl' := hP'.isTreeChild_left (castS j)
    have hcr' := hP'.isTreeChild_right (castS j)
    refine ⟨fun h ↦ hP'.ends_ne (castS j) (Subtype.ext h), ⟨hcl'.1, ?_⟩, ⟨hcr'.1, ?_⟩⟩
    · have := hcl'.2; rwa [hdist_eq, hdist_eq] at this
    · have := hcr'.2; rwa [hdist_eq, hdist_eq] at this
  · rintro (_ | i)
    · simp [SimpleGraph.mem_edgeSet, show T.Adj r v'.1 from hP'.adj_root]
    · obtain ⟨i₀, rfl⟩ := castV.symm.surjective i
      refine Fin.lastCases ?_ ?_ i₀
      · simp only [p3PartitionPieceEdges_some, hp3_last]
        rintro e (rfl | rfl) <;> [exact hcu.1; exact hcw.1]
      · intro j
        simp only [p3PartitionPieceEdges_some, hp3_castSucc j]
        rintro e (rfl | rfl)
        · exact (hP'.isTreeChild_left (castS j)).1
        · exact (hP'.isTreeChild_right (castS j)).1
  · intro e he
    have hold_in_S : ∀ j_opt : Option (Fin m),
        ∀ e₀ ∈ p3PartitionPieceEdges r v'.1 p3 (j_opt.map fun j ↦ castV.symm j.castSucc),
        ∀ z ∈ e₀, z ∈ S := by
      rintro (_ | j) e₀ he₀ z hz
      · simp only [Option.map_none, p3PartitionPieceEdges_none, Set.mem_singleton_iff] at he₀
        rcases Sym2.mem_iff.mp (he₀ ▸ hz) with rfl | rfl <;> [exact hrS; exact v'.2]
      · simp only [Option.map_some, p3PartitionPieceEdges_some, hp3_castSucc j,
          Set.mem_insert_iff, Set.mem_singleton_iff] at he₀
        rcases he₀ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact (p3' (castS j)).2.1.2
        · exact (p3' (castS j)).1.2
        · exact (p3' (castS j)).2.1.2
        · exact (p3' (castS j)).2.2.2
    refine Sym2.ind (fun a b (he : s(a, b) ∈ T.edgeSet) ↦ ?_) e he
    rcases hedge_outside he with ⟨haS, hbS⟩ | hcu_eq | hcw_eq
    · let e' : Sym2 S := s(⟨a, haS⟩, ⟨b, hbS⟩)
      obtain ⟨p', hp'mem, hp'uniq⟩ :=
        hP'.existsUnique_piece_of_mem_edgeSet (show e' ∈ (T.induce S).edgeSet from he)
      have hsym2_sub : ∀ x y : S, s(a, b) = s(x.1, y.1) ↔ e' = s(x, y) :=
        fun x y ↦ by simp only [e', Sym2.eq_iff, Subtype.ext_iff]
      have hmem_iff : ∀ q, s(a, b) ∈ p3PartitionPieceEdges r v'.1 p3 (liftOpt q) ↔
          e' ∈ p3PartitionPieceEdges r' v' p3' q := by
        rintro (_ | k)
        · change s(a, b) ∈ ({s(r'.1, v'.1)} : Set (Sym2 V)) ↔ e' ∈ ({s(r', v')} : Set (Sym2 S))
          simpa using hsym2_sub r' v'
        · obtain ⟨j, rfl⟩ := castS.surjective k
          rw [hcast_opt j, p3PartitionPieceEdges_some, hp3_castSucc j, p3PartitionPieceEdges_some,
            Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            hsym2_sub, hsym2_sub]
      refine ⟨liftOpt p', (hmem_iff p').mpr hp'mem, fun p hp ↦ ?_⟩
      rcases p with _ | i
      · exact hp'uniq none ((hmem_iff none).mp hp) ▸ rfl
      · obtain ⟨i₀, rfl⟩ := castV.symm.surjective i
        refine Fin.lastCases (fun hp_last ↦ ?_) (fun j hp_j ↦ ?_) i₀ hp
        · exfalso
          rw [p3PartitionPieceEdges_some, hp3_last] at hp_last
          rcases hp_last with heq | heq
          · rcases Sym2.mem_iff.mp (heq.symm ▸ Sym2.mem_mk_right c u) with rfl | rfl <;>
              simp [S] at haS hbS
          · rcases Sym2.mem_iff.mp (heq.symm ▸ Sym2.mem_mk_right c w) with rfl | rfl <;>
              simp [S] at haS hbS
        · have hsome := hp'uniq (some (castS j))
            ((hmem_iff (some (castS j))).mp ((hcast_opt j).symm ▸ hp_j))
          exact hsome ▸ (hcast_opt j).symm
    · rw [hcu_eq]
      refine ⟨some (castV.symm (Fin.last m)), by simp [hp3_last], fun p hp ↦ ?_⟩
      rcases p with _ | i
      · exact False.elim ((by simp [S] : u ∉ S)
          (hold_in_S none s(c, u) hp u (Sym2.mem_mk_right c u)))
      · obtain ⟨i₀, rfl⟩ := castV.symm.surjective i
        refine Fin.lastCases (fun _ ↦ rfl) (fun j hj ↦ ?_) i₀ hp
        exact False.elim ((by simp [S] : u ∉ S)
          (hold_in_S (some j) s(c, u) hj u (Sym2.mem_mk_right c u)))
    · rw [hcw_eq]
      refine ⟨some (castV.symm (Fin.last m)), by simp [hp3_last], fun p hp ↦ ?_⟩
      rcases p with _ | i
      · exact False.elim ((by simp [S] : w ∉ S)
          (hold_in_S none s(c, w) hp w (Sym2.mem_mk_right c w)))
      · obtain ⟨i₀, rfl⟩ := castV.symm.surjective i
        refine Fin.lastCases (fun _ ↦ rfl) (fun j hj ↦ ?_) i₀ hp
        exact False.elim ((by simp [S] : w ∉ S)
          (hold_in_S (some j) s(c, w) hj w (Sym2.mem_mk_right c w)))
  · intro x
    have hold_ends_in_S : ∀ j_opt : Option (Fin m),
        ∀ z ∈ p3PartitionPieceEnds r v'.1 p3 (j_opt.map fun j ↦ castV.symm j.castSucc),
        z ∈ S := by
      rintro (_ | j) z hz
      · simp only [Option.map_none, p3PartitionPieceEnds_none, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> [exact hrS; exact v'.2]
      · simp only [Option.map_some, p3PartitionPieceEnds_some, hp3_castSucc j,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> [exact (p3' (castS j)).1.2; exact (p3' (castS j)).2.2.2]
    by_cases hxS : x ∈ S
    · obtain ⟨p', hp'mem, hp'uniq⟩ := hP'.existsUnique_piece_of_end ⟨x, hxS⟩
      have hmem_iff : ∀ q, x ∈ p3PartitionPieceEnds r v'.1 p3 (liftOpt q) ↔
          (⟨x, hxS⟩ : S) ∈ p3PartitionPieceEnds r' v' p3' q := by
        rintro (_ | k)
        · change x ∈ ({r'.1, v'.1} : Set V) ↔ (⟨x, hxS⟩ : S) ∈ ({r', v'} : Set S)
          simp [Subtype.ext_iff]
        · obtain ⟨j, rfl⟩ := castS.surjective k
          rw [hcast_opt j, p3PartitionPieceEnds_some, hp3_castSucc j, p3PartitionPieceEnds_some]
          simp [Subtype.ext_iff]
      refine ⟨liftOpt p', (hmem_iff p').mpr hp'mem, fun p hp ↦ ?_⟩
      rcases p with _ | i
      · exact hp'uniq none ((hmem_iff none).mp hp) ▸ rfl
      · obtain ⟨i₀, rfl⟩ := castV.symm.surjective i
        refine Fin.lastCases (fun hp_last ↦ ?_) (fun j hp_j ↦ ?_) i₀ hp
        · rw [p3PartitionPieceEnds_some, hp3_last] at hp_last
          rcases hp_last with rfl | rfl <;> simp [S] at hxS
        · have hsome := hp'uniq (some (castS j))
            ((hmem_iff (some (castS j))).mp ((hcast_opt j).symm ▸ hp_j))
          exact hsome ▸ (hcast_opt j).symm
    · have hxuw : x = u ∨ x = w := not_mem_compl_pair_iff.mp hxS
      refine ⟨some (castV.symm (Fin.last m)), by simp [hp3_last, hxuw], fun p hp ↦ ?_⟩
      rcases p with _ | i
      · exact False.elim (hxS (hold_ends_in_S none x hp))
      · obtain ⟨i₀, rfl⟩ := castV.symm.surjective i
        refine Fin.lastCases (fun _ ↦ rfl) (fun j hj ↦ ?_) i₀ hp
        exact False.elim (hxS (hold_ends_in_S (some j) x hj))

private lemma exists_isOddTreeP3Partition_aux :
    ∀ (m : ℕ) {V : Type*} [Finite V] {T : SimpleGraph V},
      IsOddTree T → Nat.card V = 2 * (m + 1) → ∀ r : V,
        ∃ (v : V) (p3 : Fin ((Nat.card V - 2) / 2) → V × V × V), IsOddTreeP3Partition T r v p3
  | 0, V, _, T, hT, hm, r => by
    cases nonempty_fintype V
    classical
    have hcardF : Fintype.card V = 2 := by simpa [Nat.card_eq_fintype_card] using hm
    have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by lia)
    obtain ⟨v, hrv⟩ := hT.isTree.connected.preconnected.exists_adj_of_nontrivial r
    have hk0 : (Nat.card V - 2) / 2 = 0 := by lia
    let p3 : Fin ((Nat.card V - 2) / 2) → V × V × V := fun i ↦ Fin.elim0 (hk0 ▸ i)
    have huniv : ∀ x : V, x = r ∨ x = v := fun x ↦ by
      have hpair : ({r, v} : Finset V) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_univ, hcardF, Finset.card_pair hrv.ne]
      simpa using (hpair.symm ▸ Finset.mem_univ x : x ∈ ({r, v} : Finset V))
    refine ⟨v, p3, hrv, fun i ↦ Fin.elim0 (hk0 ▸ i), ?_, ?_, ?_⟩
    · rintro (_ | i)
      · simp [SimpleGraph.mem_edgeSet, hrv]
      · exact Fin.elim0 (hk0 ▸ i)
    · intro e he
      refine ⟨none, ?_, ?_⟩
      · rcases e with ⟨a, b⟩
        have hne : a ≠ b := (he : T.Adj a b).ne
        rcases huniv a with rfl | rfl <;> rcases huniv b with rfl | rfl
        · exact False.elim (hne rfl)
        · simp
        · simp [Sym2.eq_swap]
        · exact False.elim (hne rfl)
      · rintro (_ | i) _ <;> [rfl; exact Fin.elim0 (hk0 ▸ i)]
    · intro x
      exact ⟨none, by simpa using huniv x, fun p _ ↦ by
        rcases p with _ | i <;> [rfl; exact Fin.elim0 (hk0 ▸ i)]⟩
  | m + 1, V, _, T, hT, hm, r => by
    obtain ⟨c, u, w, huw, hur, hwr, hcu, hcw, huleaf, hwleaf⟩ :=
      exists_leaf_sibling_pair hT (by lia) r
    have hT' : IsOddTree (T.induce ({u, w}ᶜ : Set V)) :=
      isOddTree_induce_compl_leaf_siblings hT huw hcu.1 hcw.1 huleaf hwleaf
    have hcardS : Nat.card ({u, w}ᶜ : Set V) = 2 * (m + 1) := by
      have h1 : ({u, w}ᶜ : Set V).ncard = Nat.card V - 2 := by
        rw [Set.ncard_compl, Set.ncard_pair huw]
      have h2 : Nat.card ({u, w}ᶜ : Set V) = ({u, w}ᶜ : Set V).ncard := rfl
      lia
    obtain ⟨v', p3', hP'⟩ :=
      exists_isOddTreeP3Partition_aux m hT' hcardS ⟨r, by simp [hur.symm, hwr.symm]⟩
    exact isOddTreeP3Partition_extend_leaf_siblings hT hm huw hur hwr hcu hcw huleaf hwleaf hP'

/-- Every rooted finite odd tree on `n` vertices admits a partition of its edges into
`(n - 2) / 2` child-pair $P_3$ pieces and one root-incident $K_2$ piece such that every vertex is
an endvertex of a unique piece (`Nat.card` form). -/
theorem exists_isOddTreeP3Partition {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : IsOddTree T) (r : V) :
    ∃ (v : V) (p3 : Fin ((Nat.card V - 2) / 2) → V × V × V), IsOddTreeP3Partition T r v p3 := by
  have h2 : 2 ≤ Nat.card V := hT.two_le_natCard
  rcases hT.even_natCard with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by lia
  exact exists_isOddTreeP3Partition_aux (k - 1) hT (by lia) r

/-- Every rooted finite odd tree on `n` vertices admits a partition of its edges into
`(n - 2) / 2` child-pair $P_3$ pieces and one root-incident $K_2$ piece such that every vertex is
an endvertex of a unique piece (`Fintype.card` form). -/
theorem exists_isOddTreeP3Partition_fintype {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : IsOddTree T) (r : V) :
    ∃ (v : V) (p3 : Fin ((Fintype.card V - 2) / 2) → V × V × V),
      IsOddTreeP3Partition T r v (p3 ∘ finCongr (by rw [Nat.card_eq_fintype_card])) := by
  obtain ⟨v, p3, hP⟩ := exists_isOddTreeP3Partition hT r
  let e : Fin ((Fintype.card V - 2) / 2) ≃ Fin ((Nat.card V - 2) / 2) :=
    finCongr (by rw [Nat.card_eq_fintype_card])
  refine ⟨v, p3 ∘ e, ?_⟩
  convert hP using 1
  ext i <;> simp [e]

end OddTreeP3Partition

/-! ### Concrete 6-vertex odd-tree partition benchmark -/

section Fig4Benchmark

/-- The 6-vertex rooted odd tree `T` on `Fin 6` (`r = 0, v = 1, x = 2, y = 3, u = 4, w = 5`)
with edges `{r, v}, {r, x}, {r, y}, {v, u}, {v, w}` illustrated in the source paper. -/
def fig4Tree : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(1, 5)}

/-- The two $P_3$ pieces `(u, v, w) = (4, 1, 5)` and `(x, r, y) = (2, 0, 3)` in the edge
partition of `fig4Tree`. -/
def fig4P3Pieces : Fin ((Nat.card (Fin 6) - 2) / 2) → Fin 6 × Fin 6 × Fin 6 :=
  fun i ↦ if i.val = 0 then (4, 1, 5) else (2, 0, 3)

private lemma fig4Tree_adj_iff (a b : Fin 6) :
    fig4Tree.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
      (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨
      (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨
      (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) := by
  simp only [fig4Tree, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sym2.eq_iff]
  fin_cases a <;> fin_cases b <;> decide

private instance : DecidableRel fig4Tree.Adj :=
  fun a b ↦ decidable_of_iff _ (fig4Tree_adj_iff a b).symm

private lemma fig4Tree_reachable_zero (x : Fin 6) : fig4Tree.Reachable 0 x := by
  have h01 : fig4Tree.Adj 0 1 := by decide
  have h02 : fig4Tree.Adj 0 2 := by decide
  have h03 : fig4Tree.Adj 0 3 := by decide
  have h14 : fig4Tree.Adj 1 4 := by decide
  have h15 : fig4Tree.Adj 1 5 := by decide
  fin_cases x
  · exact .rfl
  · exact h01.reachable
  · exact h02.reachable
  · exact h03.reachable
  · exact h01.reachable.trans h14.reachable
  · exact h01.reachable.trans h15.reachable

/-- The 6-vertex benchmark graph `fig4Tree` is an odd tree. -/
theorem fig4Tree_isOddTree : IsOddTree fig4Tree := by
  have hconn : fig4Tree.Connected :=
    (fig4Tree.connected_iff_exists_forall_reachable).mpr ⟨0, fig4Tree_reachable_zero⟩
  have hcard_edges : fig4Tree.edgeFinset.card = 5 := by decide
  have htree : fig4Tree.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have h1 : Nat.card fig4Tree.edgeSet = fig4Tree.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    have h2 : Nat.card (Fin 6) = 6 := by simp
    lia
  rw [isOddTree_iff_degree]
  refine ⟨htree, ?_⟩
  intro v
  fin_cases v <;> decide

private lemma fig4Tree_dist_zero_four : fig4Tree.dist 0 4 = 2 := by
  rw [← ENat.natCast_inj, (fig4Tree_reachable_zero 4).coe_dist_eq_edist]
  refine SimpleGraph.edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, ?_⟩⟩
  rw [SimpleGraph.mem_commonNeighbors]
  exact ⟨by decide, by decide⟩

private lemma fig4Tree_dist_zero_five : fig4Tree.dist 0 5 = 2 := by
  rw [← ENat.natCast_inj, (fig4Tree_reachable_zero 5).coe_dist_eq_edist]
  refine SimpleGraph.edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, ?_⟩⟩
  rw [SimpleGraph.mem_commonNeighbors]
  exact ⟨by decide, by decide⟩

/-- The root $K_2$ `{0, 1}` together with the two $P_3$ pieces `(4, 1, 5)` and `(2, 0, 3)` form a
valid rooted $P_3$-and-$K_2$ partition of `fig4Tree` rooted at `0`. -/
theorem fig4Tree_isOddTreeP3Partition :
    IsOddTreeP3Partition fig4Tree 0 1 fig4P3Pieces := by
  have hd00 : fig4Tree.dist 0 0 = 0 := SimpleGraph.dist_self
  have hd01 : fig4Tree.dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd02 : fig4Tree.dist 0 2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd03 : fig4Tree.dist 0 3 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd04 : fig4Tree.dist 0 4 = 2 := fig4Tree_dist_zero_four
  have hd05 : fig4Tree.dist 0 5 = 2 := fig4Tree_dist_zero_five
  have hk : (Nat.card (Fin 6) - 2) / 2 = 2 := by simp
  let eFin : Fin 2 ≃ Fin ((Nat.card (Fin 6) - 2) / 2) := finCongr hk.symm
  let eOpt : Option (Fin 2) ≃ Option (Fin ((Nat.card (Fin 6) - 2) / 2)) := Equiv.optionCongr eFin
  have hi_cases : ∀ i : Fin ((Nat.card (Fin 6) - 2) / 2),
      i = eFin 0 ∨ i = eFin 1 := by
    intro i
    obtain ⟨j, rfl⟩ := eFin.surjective i
    fin_cases j <;> simp
  have hp_cases : ∀ p : Option (Fin ((Nat.card (Fin 6) - 2) / 2)),
      p = none ∨ p = some (eFin 0) ∨ p = some (eFin 1) := by
    rintro (_ | i)
    · exact Or.inl rfl
    · rcases hi_cases i with rfl | rfl <;> simp
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases hi_cases i with rfl | rfl
    · simp only [fig4P3Pieces, eFin, finCongr_apply, Fin.val_cast, Fin.val_zero, ite_true,
        IsTreeChild, hd01, hd04, hd05]
      decide
    · simp only [fig4P3Pieces, eFin, finCongr_apply, Fin.val_cast, Fin.val_one, one_ne_zero,
        ite_false, IsTreeChild, hd00, hd02, hd03]
      decide
  · intro p e he
    rcases hp_cases p with rfl | rfl | rfl
    · simp only [p3PartitionPieceEdges_none, Set.mem_singleton_iff] at he
      subst he; change fig4Tree.Adj 0 1; decide
    · simp only [p3PartitionPieceEdges_some, fig4P3Pieces, eFin, finCongr_apply, Fin.val_cast,
        Fin.val_zero, ite_true, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> [change fig4Tree.Adj 1 4; change fig4Tree.Adj 1 5] <;> decide
    · simp only [p3PartitionPieceEdges_some, fig4P3Pieces, eFin, finCongr_apply, Fin.val_cast,
        Fin.val_one, one_ne_zero, ite_false, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> [change fig4Tree.Adj 0 2; change fig4Tree.Adj 0 3] <;> decide
  · intro e he
    refine Sym2.ind (fun a b (he : s(a, b) ∈ fig4Tree.edgeSet) ↦ ?_) e he
    have hab : fig4Tree.Adj a b := he
    have hdisj : ∀ (p q : Option (Fin ((Nat.card (Fin 6) - 2) / 2))) (e₀ : Sym2 (Fin 6)),
        e₀ ∈ p3PartitionPieceEdges 0 1 fig4P3Pieces p →
        e₀ ∈ p3PartitionPieceEdges 0 1 fig4P3Pieces q → p = q := by
      intro p q e₀ hp hq
      rcases hp_cases p with rfl | rfl | rfl <;> rcases hp_cases q with rfl | rfl | rfl
      · rfl
      · exfalso
        simp only [p3PartitionPieceEdges_none, p3PartitionPieceEdges_some, fig4P3Pieces,
          eFin, finCongr_apply, Fin.val_cast, Fin.val_zero, ite_true,
          Set.mem_singleton_iff] at hp hq
        subst hp; revert hq; decide
      · exfalso
        simp only [p3PartitionPieceEdges_none, p3PartitionPieceEdges_some, fig4P3Pieces,
          eFin, finCongr_apply, Fin.val_cast, Fin.val_one, one_ne_zero, ite_false,
          Set.mem_singleton_iff] at hp hq
        subst hp; revert hq; decide
      · exfalso
        simp only [p3PartitionPieceEdges_none, p3PartitionPieceEdges_some, fig4P3Pieces,
          eFin, finCongr_apply, Fin.val_cast, Fin.val_zero, ite_true,
          Set.mem_singleton_iff] at hp hq
        subst hq; revert hp; decide
      · rfl
      · exfalso
        simp only [p3PartitionPieceEdges_some, fig4P3Pieces, eFin, finCongr_apply, Fin.val_cast,
          Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> revert hq <;> decide
      · exfalso
        simp only [p3PartitionPieceEdges_none, p3PartitionPieceEdges_some, fig4P3Pieces,
          eFin, finCongr_apply, Fin.val_cast, Fin.val_one, one_ne_zero, ite_false,
          Set.mem_singleton_iff] at hp hq
        subst hq; revert hp; decide
      · exfalso
        simp only [p3PartitionPieceEdges_some, fig4P3Pieces, eFin, finCongr_apply, Fin.val_cast,
          Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> revert hq <;> decide
      · rfl
    have h5 : s(a, b) = s(0, 1) ∨ s(a, b) = s(0, 2) ∨ s(a, b) = s(0, 3) ∨
        s(a, b) = s(1, 4) ∨ s(a, b) = s(1, 5) := by
      revert hab; fin_cases a <;> fin_cases b <;> decide
    rcases h5 with heq | heq | heq | heq | heq <;> rw [heq]
    · exact ⟨none, by simp, fun q hq ↦ hdisj q none _ hq (by simp)⟩
    · exact ⟨some (eFin 1), by simp [fig4P3Pieces, eFin], fun q hq ↦
        hdisj q (some (eFin 1)) _ hq (by simp [fig4P3Pieces, eFin])⟩
    · exact ⟨some (eFin 1), by simp [fig4P3Pieces, eFin], fun q hq ↦
        hdisj q (some (eFin 1)) _ hq (by simp [fig4P3Pieces, eFin])⟩
    · exact ⟨some (eFin 0), by simp [fig4P3Pieces, eFin], fun q hq ↦
        hdisj q (some (eFin 0)) _ hq (by simp [fig4P3Pieces, eFin])⟩
    · exact ⟨some (eFin 0), by simp [fig4P3Pieces, eFin], fun q hq ↦
        hdisj q (some (eFin 0)) _ hq (by simp [fig4P3Pieces, eFin])⟩
  · intro x
    have hdisj_end : ∀ (p q : Option (Fin ((Nat.card (Fin 6) - 2) / 2))) (z : Fin 6),
        z ∈ p3PartitionPieceEnds 0 1 fig4P3Pieces p →
        z ∈ p3PartitionPieceEnds 0 1 fig4P3Pieces q → p = q := by
      intro p q z hp hq
      rcases hp_cases p with rfl | rfl | rfl <;> rcases hp_cases q with rfl | rfl | rfl
      · rfl
      · exfalso
        simp only [p3PartitionPieceEnds_none, p3PartitionPieceEnds_some, fig4P3Pieces,
          eFin, finCongr_apply, Fin.val_cast, Fin.val_zero, ite_true, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> revert hq <;> decide
      · exfalso
        simp only [p3PartitionPieceEnds_none, p3PartitionPieceEnds_some, fig4P3Pieces,
          eFin, finCongr_apply, Fin.val_cast, Fin.val_one, one_ne_zero, ite_false,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> revert hq <;> decide
      · exfalso
        simp only [p3PartitionPieceEnds_none, p3PartitionPieceEnds_some, fig4P3Pieces,
          eFin, finCongr_apply, Fin.val_cast, Fin.val_zero, ite_true, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> revert hq <;> decide
      · rfl
      · exfalso
        simp only [p3PartitionPieceEnds_some, fig4P3Pieces, eFin, finCongr_apply, Fin.val_cast,
          Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> revert hq <;> decide
      · exfalso
        simp only [p3PartitionPieceEnds_none, p3PartitionPieceEnds_some, fig4P3Pieces,
          eFin, finCongr_apply, Fin.val_cast, Fin.val_one, one_ne_zero, ite_false,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> revert hq <;> decide
      · exfalso
        simp only [p3PartitionPieceEnds_some, fig4P3Pieces, eFin, finCongr_apply, Fin.val_cast,
          Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> revert hq <;> decide
      · rfl
    fin_cases x
    · exact ⟨none, by simp, fun q hq ↦ hdisj_end q none 0 hq (by simp)⟩
    · exact ⟨none, by simp, fun q hq ↦ hdisj_end q none 1 hq (by simp)⟩
    · exact ⟨some (eFin 1), by simp [fig4P3Pieces, eFin], fun q hq ↦
        hdisj_end q (some (eFin 1)) 2 hq (by simp [fig4P3Pieces, eFin])⟩
    · exact ⟨some (eFin 1), by simp [fig4P3Pieces, eFin], fun q hq ↦
        hdisj_end q (some (eFin 1)) 3 hq (by simp [fig4P3Pieces, eFin])⟩
    · exact ⟨some (eFin 0), by simp [fig4P3Pieces, eFin], fun q hq ↦
        hdisj_end q (some (eFin 0)) 4 hq (by simp [fig4P3Pieces, eFin])⟩
    · exact ⟨some (eFin 0), by simp [fig4P3Pieces, eFin], fun q hq ↦
        hdisj_end q (some (eFin 0)) 5 hq (by simp [fig4P3Pieces, eFin])⟩

end Fig4Benchmark

end Papers.arxiv_2510_00149
