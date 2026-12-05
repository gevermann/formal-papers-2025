module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveed Ahmed Azam, Seemab Hayat,
   "Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops and
   Multiple Edges", arXiv:2510.22302 (v1), https://arxiv.org/abs/2510.22302. Original paper
   copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeCentroid.Jordan
public import Papers.arxiv_2510_22302.Defs

/-!
# Preliminaries on Tree-like Multigraphs, Cycle Rank, Jordan Centroids, and `IsoClass`

This module formalizes Section 2 (`\label{preliminaries}`, lines 81–91) of Naveed Ahmed Azam and
Seemab Hayat, *"Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops
and Multiple Edges"* (`arXiv:2510.22302v1`), inside `namespace Papers.arxiv_2510_22302`:

1. **Unrooted tree-like multigraph invariants & cycle rank**: vertex-count positivity, edge-set
   summation, simplicity equivalence, total-edge identity `(v(G) - 1) + cycleRank G`, spanning-tree
   sub-multigraph uniqueness (`H.graph = G.graph`), and exact cycle-rank attainment
   (`removedEdgeCount_eq_cycleRank_of_isSimple`,
   `exists_simple_spanningTreeSubmultigraph_removedEdgeCount_eq`).
2. **Jordan's Unicentroid and Bicentroid Theorem (1869)**: lifted to `TreeMultigraph` from
   `PaperLib.Combinatorics.TreeCentroid.Jordan`, together with isomorphism invariance under
   `TreeMultigraph.Iso`.
3. **Rooted hierarchy, first-level isomorphism gluing, and `IsoClass` invariants**: ancestor/child
   API, `RootedTreeMultigraph.Iso.restrictDescendant`, invariant preservation, first-level gluing
   `RootedTreeMultigraph.Iso.mkFirstLevel`, and lifted `RootedTreeMultigraph.IsoClass` invariants.
-/

public section

namespace Papers.arxiv_2510_22302

open SimpleGraph

/-! ### 1. Unrooted Tree-like Multigraph Invariants, Cycle Rank, and Jordan Centroids -/

namespace TreeMultigraph

section Invariants

variable {V W : Type*}

/-- Every finite tree-like multigraph has at least one vertex ($v(G) \ge 1$). -/
theorem vertexCount_pos (G : TreeMultigraph V) [Fintype V] : 1 ≤ G.vertexCount :=
  Fintype.card_pos_iff.mpr G.nonempty

/-- The sum of `G.edgeMult` over all unordered pairs equals the sum over `G.graph.edgeFinset`,
since `G.edgeMult` vanishes off `G.graph.edgeSet`. -/
theorem totalMultEdges_eq_sum_edgeFinset (G : TreeMultigraph V) [Fintype V]
    [DecidableRel G.graph.Adj] :
    G.totalMultEdges = ∑ e ∈ G.graph.edgeFinset, G.edgeMult e := by
  classical
  rw [G.totalMultEdges_def]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  rw [mem_edgeFinset] at he
  exact G.edgeMult_eq_zero_of_notMem_edgeSet he

/-- On a finite vertex type, `G` is simple iff `G.totalSelfLoops = 0` and
`G.totalMultEdges = 0`. -/
theorem isSimple_iff_totalSelfLoops_eq_zero_and_totalMultEdges_eq_zero
    (G : TreeMultigraph V) [Fintype V] :
    G.IsSimple ↔ G.totalSelfLoops = 0 ∧ G.totalMultEdges = 0 := by
  rw [isSimple_def, totalSelfLoops_def, G.totalMultEdges_def,
    Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]
  simp

/-- A finite tree-like multigraph has cycle rank `0` if and only if it is simple. -/
theorem cycleRank_eq_zero_iff_isSimple (G : TreeMultigraph V) [Fintype V] :
    G.cycleRank = 0 ↔ G.IsSimple := by
  rw [cycleRank_def, Nat.add_eq_zero_iff,
    isSimple_iff_totalSelfLoops_eq_zero_and_totalMultEdges_eq_zero]

/-- In any finite tree-like multigraph `G`, total edges equal
`(G.vertexCount - 1) + G.cycleRank`. -/
theorem totalEdges_eq_vertexCount_sub_one_add_cycleRank (G : TreeMultigraph V) [Fintype V]
    [DecidableRel G.graph.Adj] :
    G.totalEdges = (G.vertexCount - 1) + G.cycleRank := by
  have htree : G.graph.edgeFinset.card + 1 = Fintype.card V := G.isTree.card_edgeFinset
  rw [totalEdges_def, vertexCount_def, cycleRank_def]
  omega

/-- Any spanning tree sub-multigraph `H` of `G` has the exact same underlying simple tree skeleton
`H.graph = G.graph`. -/
theorem IsSpanningTreeSubmultigraph.graph_eq {G H : TreeMultigraph V} [Finite V]
    (hsub : G.IsSpanningTreeSubmultigraph H) : H.graph = G.graph := by
  classical
  let := Fintype.ofFinite V
  have hle := ((G.isSpanningTreeSubmultigraph_def H).mp hsub).1
  have hsub_fin : H.graph.edgeFinset ⊆ G.graph.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    induction e using Sym2.ind
    exact hle he
  have hcardH : H.graph.edgeFinset.card + 1 = Fintype.card V := H.isTree.card_edgeFinset
  have hcardG : G.graph.edgeFinset.card + 1 = Fintype.card V := G.isTree.card_edgeFinset
  have heq_fin : H.graph.edgeFinset = G.graph.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub_fin (by omega)
  ext u v
  have hmem := Finset.ext_iff.mp heq_fin s(u, v)
  simpa only [mem_edgeFinset, mem_edgeSet] using hmem

/-- The edge count removed when passing from `G` to a spanning tree sub-multigraph `H` equals
`(G.totalSelfLoops - H.totalSelfLoops) + (G.totalMultEdges - H.totalMultEdges)`. -/
theorem removedEdgeCount_eq_of_isSpanningTreeSubmultigraph {G H : TreeMultigraph V} [Fintype V]
    (hsub : G.IsSpanningTreeSubmultigraph H) :
    G.removedEdgeCount H =
      (G.totalSelfLoops - H.totalSelfLoops) + (G.totalMultEdges - H.totalMultEdges) := by
  classical
  obtain ⟨_, hself_le, hedge_le⟩ := (G.isSpanningTreeSubmultigraph_def H).mp hsub
  have hself : H.totalSelfLoops ≤ G.totalSelfLoops :=
    Finset.sum_le_sum fun v _ ↦ hself_le v
  have hedge : H.totalMultEdges ≤ G.totalMultEdges :=
    Finset.sum_le_sum fun e _ ↦ hedge_le e
  rw [removedEdgeCount_def, totalEdges_def, totalEdges_def]
  have hfin : H.graph.edgeFinset.card = G.graph.edgeFinset.card := by
    have hH := H.isTree.card_edgeFinset
    have hG := G.isTree.card_edgeFinset
    omega
  rw [hfin]
  omega

/-- Every simple spanning tree sub-multigraph `H` of `G` removes exactly `G.cycleRank` edges
(Section 2, line 86). -/
theorem removedEdgeCount_eq_cycleRank_of_isSimple {G H : TreeMultigraph V} [Fintype V]
    (hsub : G.IsSpanningTreeSubmultigraph H) (hsimp : H.IsSimple) :
    G.removedEdgeCount H = G.cycleRank := by
  obtain ⟨hs, hm⟩ := (isSimple_iff_totalSelfLoops_eq_zero_and_totalMultEdges_eq_zero H).mp hsimp
  rw [removedEdgeCount_eq_of_isSpanningTreeSubmultigraph hsub, hs, hm, Nat.sub_zero, Nat.sub_zero,
    cycleRank_def]

/-- Witness of a simple spanning tree sub-multigraph of `G` removing `G.cycleRank` edges. -/
theorem exists_simple_spanningTreeSubmultigraph_removedEdgeCount_eq (G : TreeMultigraph V)
    [Fintype V] :
    ∃ H : TreeMultigraph V,
      G.IsSpanningTreeSubmultigraph H ∧ H.IsSimple ∧ G.removedEdgeCount H = G.cycleRank := by
  have hsub : G.IsSpanningTreeSubmultigraph G.toSimpleSpanningTree :=
    (G.isSpanningTreeSubmultigraph_def _).mpr
      ⟨le_rfl, fun _ ↦ Nat.zero_le _, fun _ ↦ Nat.zero_le _⟩
  exact ⟨G.toSimpleSpanningTree, hsub, G.isSimple_toSimpleSpanningTree,
    removedEdgeCount_eq_cycleRank_of_isSimple hsub G.isSimple_toSimpleSpanningTree⟩

/-- `G.cycleRank` is the minimum number of edges removed across all simple spanning tree
sub-multigraphs `H` of `G` (Section 2, line 86). -/
theorem isLeast_removedEdgeCount_cycleRank (G : TreeMultigraph V) [Fintype V] :
    IsLeast {k : ℕ | ∃ H : TreeMultigraph V,
      G.IsSpanningTreeSubmultigraph H ∧ H.IsSimple ∧ G.removedEdgeCount H = k} G.cycleRank := by
  refine ⟨?_, ?_⟩
  · obtain ⟨H, hsub, hsimp, hrem⟩ := exists_simple_spanningTreeSubmultigraph_removedEdgeCount_eq G
    exact ⟨H, hsub, hsimp, hrem⟩
  · rintro k ⟨H, hsub, hsimp, rfl⟩
    exact (removedEdgeCount_eq_cycleRank_of_isSimple hsub hsimp).ge

end Invariants

namespace Iso

variable {V W : Type*} {G : TreeMultigraph V} {H : TreeMultigraph W}

/-- Isomorphic finite unrooted tree-like multigraphs have equal vertex counts. -/
theorem vertexCount_eq [Fintype V] [Fintype W] (e : G.Iso H) : G.vertexCount = H.vertexCount :=
  Fintype.card_congr e.toGraphIso.toEquiv

/-- Isomorphic finite unrooted tree-like multigraphs have equal self-loop counts. -/
theorem totalSelfLoops_eq [Fintype V] [Fintype W] (e : G.Iso H) :
    G.totalSelfLoops = H.totalSelfLoops := by
  rw [totalSelfLoops_def, totalSelfLoops_def, ← Equiv.sum_comp e.toGraphIso.toEquiv H.selfLoops]
  exact Fintype.sum_congr _ _ fun v ↦ (e.map_selfLoops v).symm

/-- Isomorphic finite unrooted tree-like multigraphs have equal additional edge counts. -/
theorem totalMultEdges_eq [Fintype V] [Fintype W] (e : G.Iso H) :
    G.totalMultEdges = H.totalMultEdges := by
  rw [G.totalMultEdges_def, H.totalMultEdges_def]
  let φ : Sym2 V ≃ Sym2 W :=
    { toFun := Sym2.map e
      invFun := Sym2.map e.symm
      left_inv := fun z ↦ by induction z using Sym2.ind; simp
      right_inv := fun z ↦ by induction z using Sym2.ind; simp }
  rw [← Equiv.sum_comp φ H.edgeMult]
  refine Fintype.sum_congr _ _ fun z ↦ ?_
  induction z using Sym2.ind
  exact (e.map_edgeMult _ _).symm

/-- Isomorphic finite unrooted tree-like multigraphs have equal cycle ranks. -/
theorem cycleRank_eq [Fintype V] [Fintype W] (e : G.Iso H) : G.cycleRank = H.cycleRank := by
  rw [cycleRank_def, cycleRank_def, e.totalSelfLoops_eq, e.totalMultEdges_eq]

end Iso

section JordanCentroids

variable {V W : Type*}

/-- A vertex `v` is a *unicentroid* of `G` if it is a unicentroid of the underlying tree skeleton
`G.graph` (`PaperLib.SimpleGraph.IsTree.IsUnicentroid`). -/
def IsUnicentroid (G : TreeMultigraph V) [Fintype V] (v : V) : Prop :=
  PaperLib.SimpleGraph.IsTree.IsUnicentroid G.isTree v

theorem isUnicentroid_def (G : TreeMultigraph V) [Fintype V] (v : V) :
    G.IsUnicentroid v ↔ PaperLib.SimpleGraph.IsTree.IsUnicentroid G.isTree v := Iff.rfl

/-- An unordered pair `e` is a *bicentroid* of `G` if it is a bicentroid of the underlying tree
skeleton `G.graph` (`PaperLib.SimpleGraph.IsTree.IsBicentroid`). -/
def IsBicentroid (G : TreeMultigraph V) [Fintype V] (e : Sym2 V) : Prop :=
  PaperLib.SimpleGraph.IsTree.IsBicentroid G.isTree e

theorem isBicentroid_def (G : TreeMultigraph V) [Fintype V] (e : Sym2 V) :
    G.IsBicentroid e ↔ PaperLib.SimpleGraph.IsTree.IsBicentroid G.isTree e := Iff.rfl

/-- If `G` has a bicentroid, its vertex count is even. -/
theorem even_card_of_isBicentroid (G : TreeMultigraph V) [Fintype V] {e : Sym2 V}
    (he : G.IsBicentroid e) : 2 * (Fintype.card V / 2) = Fintype.card V :=
  PaperLib.SimpleGraph.IsTree.even_card_of_isBicentroid G.isTree he

/-- Uniqueness of the unicentroid of `G` (Jordan 1869). -/
theorem unicentroid_unique (G : TreeMultigraph V) [Fintype V] {v₁ v₂ : V}
    (h₁ : G.IsUnicentroid v₁) (h₂ : G.IsUnicentroid v₂) : v₁ = v₂ :=
  PaperLib.SimpleGraph.IsTree.unicentroid_unique G.isTree h₁ h₂

/-- Uniqueness of the bicentroid of `G` (Jordan 1869). -/
theorem bicentroid_unique (G : TreeMultigraph V) [Fintype V] {e₁ e₂ : Sym2 V}
    (h₁ : G.IsBicentroid e₁) (h₂ : G.IsBicentroid e₂) : e₁ = e₂ :=
  PaperLib.SimpleGraph.IsTree.bicentroid_unique G.isTree h₁ h₂

/-- A finite tree-like multigraph cannot have both a bicentroid and a unicentroid. -/
theorem not_isUnicentroid_of_isBicentroid (G : TreeMultigraph V) [Fintype V] {e : Sym2 V}
    {v : V} (he : G.IsBicentroid e) : ¬G.IsUnicentroid v :=
  fun hv ↦ PaperLib.SimpleGraph.IsTree.not_isUnicentroid_of_isBicentroid G.isTree he hv

/-- **Jordan's Unicentroid and Bicentroid Theorem (1869)** for `TreeMultigraph`: every finite
tree-like multigraph has either a unique unicentroid or a unique bicentroid. -/
theorem exists_isUnicentroid_or_exists_isBicentroid (G : TreeMultigraph V) [Fintype V] :
    (∃! v : V, G.IsUnicentroid v) ∨ (∃! e : Sym2 V, G.IsBicentroid e) :=
  PaperLib.SimpleGraph.IsTree.exists_isUnicentroid_or_exists_isBicentroid G.isTree

/-- Unrooted tree-like multigraph isomorphisms preserve unicentroids. -/
theorem Iso.isUnicentroid_iff [Fintype V] [Fintype W] {G : TreeMultigraph V}
    {H : TreeMultigraph W} (e : G.Iso H) (v : V) :
    H.IsUnicentroid (e v) ↔ G.IsUnicentroid v :=
  PaperLib.SimpleGraph.Iso.isUnicentroid_iff e.toGraphIso G.isTree H.isTree v

/-- Unrooted tree-like multigraph isomorphisms preserve bicentroids. -/
theorem Iso.isBicentroid_iff [Fintype V] [Fintype W] {G : TreeMultigraph V}
    {H : TreeMultigraph W} (φ : G.Iso H) (e : Sym2 V) :
    H.IsBicentroid (e.map φ) ↔ G.IsBicentroid e :=
  PaperLib.SimpleGraph.Iso.isBicentroid_iff φ.toGraphIso G.isTree H.isTree e

end JordanCentroids

end TreeMultigraph

/-! ### 2. Rooted Invariants, Hierarchy API, and First-Level Isomorphism Gluing -/

namespace RootedTreeMultigraph

section RootedBasic

variable {V : Type*}

/-- Every rooted tree-like multigraph has a nonempty vertex type, witnessed by its root. -/
theorem nonempty (P : RootedTreeMultigraph V) : Nonempty V := ⟨P.root⟩

/-- Every finite rooted tree-like multigraph has at least one vertex ($v(P) \ge 1$). -/
theorem vertexCount_pos (P : RootedTreeMultigraph V) [Fintype V] : 1 ≤ P.vertexCount :=
  P.toTreeMultigraph.vertexCount_pos

theorem vertexCount_def (P : RootedTreeMultigraph V) [Fintype V] :
    P.vertexCount = Fintype.card V := rfl

theorem totalSelfLoops_def (P : RootedTreeMultigraph V) [Fintype V] :
    P.totalSelfLoops = ∑ v : V, P.selfLoops v := rfl

theorem totalMultEdges_def (P : RootedTreeMultigraph V) [Fintype V] :
    P.totalMultEdges = ∑ e : Sym2 V, P.edgeMult e := rfl

theorem cycleRank_def (P : RootedTreeMultigraph V) [Fintype V] :
    P.cycleRank = P.totalSelfLoops + P.totalMultEdges := rfl

theorem totalEdges_def (P : RootedTreeMultigraph V) [Fintype V] [DecidableRel P.graph.Adj] :
    P.totalEdges = P.graph.edgeFinset.card + P.totalSelfLoops + P.totalMultEdges := rfl

theorem totalMultEdges_eq_sum_edgeFinset (P : RootedTreeMultigraph V) [Fintype V]
    [DecidableRel P.graph.Adj] :
    P.totalMultEdges = ∑ e ∈ P.graph.edgeFinset, P.edgeMult e :=
  P.toTreeMultigraph.totalMultEdges_eq_sum_edgeFinset

theorem isSimple_iff_totalSelfLoops_eq_zero_and_totalMultEdges_eq_zero
    (P : RootedTreeMultigraph V) [Fintype V] :
    P.IsSimple ↔ P.totalSelfLoops = 0 ∧ P.totalMultEdges = 0 :=
  P.toTreeMultigraph.isSimple_iff_totalSelfLoops_eq_zero_and_totalMultEdges_eq_zero

theorem cycleRank_eq_zero_iff_isSimple (P : RootedTreeMultigraph V) [Fintype V] :
    P.cycleRank = 0 ↔ P.IsSimple :=
  P.toTreeMultigraph.cycleRank_eq_zero_iff_isSimple

theorem totalEdges_eq_vertexCount_sub_one_add_cycleRank (P : RootedTreeMultigraph V) [Fintype V]
    [DecidableRel P.graph.Adj] :
    P.totalEdges = (P.vertexCount - 1) + P.cycleRank :=
  P.toTreeMultigraph.totalEdges_eq_vertexCount_sub_one_add_cycleRank

@[simp]
theorem parent_root (P : RootedTreeMultigraph V) : P.parent P.root = P.root :=
  P.isTree.treeParent_root P.root

/-- For any non-root vertex `v ≠ P.root`, `P.parent v = u` iff `v` is a child of `u`. -/
theorem parent_eq_iff_isChild (P : RootedTreeMultigraph V) {v u : V} (hv : v ≠ P.root) :
    P.parent v = u ↔ P.IsChild u v := by
  rw [parent_def, isChild_def]
  exact P.isTree.treeParent_eq_iff hv

/-- The children of `P.root` are precisely the neighbors of `P.root` in `P.graph`. -/
@[simp, grind =]
theorem isChild_root_iff_adj (P : RootedTreeMultigraph V) (v : V) :
    P.IsChild P.root v ↔ P.graph.Adj P.root v := by
  rw [isChild_def, IsTree.isChild_def, and_iff_left (P.isTree.isAncestor_root P.root v)]

/-- The sibling relation is symmetric. -/
theorem AreSiblings.symm {P : RootedTreeMultigraph V} {v w : V} (h : P.AreSiblings v w) :
    P.AreSiblings w v := by
  rw [areSiblings_def] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

@[simp]
theorem rootEdgeMult_root (P : RootedTreeMultigraph V) : P.rootEdgeMult P.root = 0 :=
  P.edgeMult_diag P.root

theorem rootEdgeMult_eq_zero_of_not_adj (P : RootedTreeMultigraph V) {v : V}
    (h : ¬P.graph.Adj P.root v) : P.rootEdgeMult v = 0 :=
  P.edgeMult_eq_zero_of_not_adj h

@[simp]
theorem residualVerts_empty (P : RootedTreeMultigraph V) : P.residualVerts ∅ = Set.univ := by
  ext x
  simp

end RootedBasic

namespace Iso

variable {V W : Type*} {P : RootedTreeMultigraph V} {Q : RootedTreeMultigraph W}

/-- Restriction of a rooted isomorphism `e : P.Iso Q` to `P.descendantSubgraph u`. -/
@[expose] def restrictDescendant (e : P.Iso Q) (u : V) :
    (P.descendantSubgraph u).Iso (Q.descendantSubgraph (e u)) where
  toTreeRootedIso := e.toTreeRootedIso.restrictSector u
  map_selfLoops' x := e.map_selfLoops x.1
  map_edgeMult' x y := e.map_edgeMult x.1 y.1

@[simp, grind =]
theorem restrictDescendant_apply (e : P.Iso Q) (u : V) (x : P.isTree.sector P.root u) :
    e.restrictDescendant u x = ⟨e x.1, e.toTreeRootedIso.map_isAncestor_iff.mpr x.2⟩ := rfl

theorem vertexCount_eq [Fintype V] [Fintype W] (e : P.Iso Q) : P.vertexCount = Q.vertexCount :=
  e.toTreeMultigraphIso.vertexCount_eq

theorem totalSelfLoops_eq [Fintype V] [Fintype W] (e : P.Iso Q) :
    P.totalSelfLoops = Q.totalSelfLoops :=
  e.toTreeMultigraphIso.totalSelfLoops_eq

theorem totalMultEdges_eq [Fintype V] [Fintype W] (e : P.Iso Q) :
    P.totalMultEdges = Q.totalMultEdges :=
  e.toTreeMultigraphIso.totalMultEdges_eq

theorem cycleRank_eq [Fintype V] [Fintype W] (e : P.Iso Q) : P.cycleRank = Q.cycleRank :=
  e.toTreeMultigraphIso.cycleRank_eq

/-- First-level gluing constructor for rooted tree-like multigraph isomorphisms from an
equivalence of root children, descendant-subgraph isomorphisms, root-edge equality, and root
self-loop equality. -/
@[expose] noncomputable def mkFirstLevel
    (hroot : Q.selfLoops Q.root = P.selfLoops P.root)
    (e₁ : P.isTree.children P.root P.root ≃ Q.isTree.children Q.root Q.root)
    (eSec : ∀ u : P.isTree.children P.root P.root,
      (P.descendantSubgraph u.1).Iso (Q.descendantSubgraph (e₁ u).1))
    (hedge : ∀ u : P.isTree.children P.root P.root,
      Q.rootEdgeMult (e₁ u).1 = P.rootEdgeMult u.1) : P.Iso Q where
  toTreeRootedIso := TreeRootedIso.mkFirstLevel e₁ fun u ↦ (eSec u).toTreeRootedIso
  map_selfLoops' v := by
    let f := TreeRootedIso.mkFirstLevel e₁ fun u ↦ (eSec u).toTreeRootedIso
    change Q.selfLoops (f v) = P.selfLoops v
    by_cases hv : v = P.root
    · subst hv; rw [f.map_root, hroot]
    · let p := (P.isTree.sigmaChildrenSectorEquiv P.root P.root).symm
        ⟨v, P.isTree.isAncestor_root P.root v, hv⟩
      have hp : p.2.1 = v := P.isTree.sigmaChildrenSectorEquiv_symm_snd_val P.root P.root _
      have hfv : f v = (eSec p.1 p.2).1 := by
        rw [← hp]
        exact TreeRootedIso.mkFirstLevel_apply_sector e₁
          (fun u ↦ (eSec u).toTreeRootedIso) p.1 p.2
      rw [hfv, ← Q.descendantSubgraph_selfLoops (e₁ p.1).1 (eSec p.1 p.2),
        (eSec p.1).map_selfLoops p.2, P.descendantSubgraph_selfLoops, hp]
  map_edgeMult' x y := by
    let f := TreeRootedIso.mkFirstLevel e₁ fun u ↦ (eSec u).toTreeRootedIso
    change Q.edgeMult s(f x, f y) = P.edgeMult s(x, y)
    have hchild_map : ∀ {a b : V}, P.isTree.IsChild P.root a b →
        Q.edgeMult s(f a, f b) = P.edgeMult s(a, b) := by
      intro a b hab
      by_cases ha : a = P.root
      · subst ha
        let u : P.isTree.children P.root P.root := ⟨b, hab⟩
        have hfb : f b = (e₁ u).1 :=
          TreeRootedIso.mkFirstLevel_apply_child e₁ (fun c ↦ (eSec c).toTreeRootedIso) u
        rw [f.map_root, hfb, ← Q.rootEdgeMult_def, hedge u, P.rootEdgeMult_def]
      · let p := (P.isTree.sigmaChildrenSectorEquiv P.root P.root).symm
          ⟨a, P.isTree.isAncestor_root P.root a, ha⟩
        have hpa : p.2.1 = a := P.isTree.sigmaChildrenSectorEquiv_symm_snd_val P.root P.root _
        have ha_sec : a ∈ P.isTree.sector P.root p.1.1 := hpa ▸ p.2.2
        have hb_sec : b ∈ P.isTree.sector P.root p.1.1 :=
          P.isTree.isAncestor_trans ha_sec hab.isAncestor
        let a' : P.isTree.sector P.root p.1.1 := ⟨a, ha_sec⟩
        let b' : P.isTree.sector P.root p.1.1 := ⟨b, hb_sec⟩
        have hfa : f a = (eSec p.1 a').1 :=
          TreeRootedIso.mkFirstLevel_apply_sector e₁ (fun u ↦ (eSec u).toTreeRootedIso) p.1 a'
        have hfb : f b = (eSec p.1 b').1 :=
          TreeRootedIso.mkFirstLevel_apply_sector e₁ (fun u ↦ (eSec u).toTreeRootedIso) p.1 b'
        rw [hfa, hfb, ← Q.descendantSubgraph_edgeMult_mk (e₁ p.1).1 (eSec p.1 a') (eSec p.1 b'),
          (eSec p.1).map_edgeMult a' b', P.descendantSubgraph_edgeMult_mk]
    by_cases hxy : P.graph.Adj x y
    · rcases (P.isTree.adj_iff_isChild_or_isChild (o := P.root)).mp hxy with h | h
      · exact hchild_map h
      · rw [Q.edgeMult_comm, P.edgeMult_comm]; exact hchild_map h
    · have hxy' : ¬Q.graph.Adj (f x) (f y) := by rwa [f.map_adj_iff]
      rw [Q.edgeMult_eq_zero_of_not_adj hxy', P.edgeMult_eq_zero_of_not_adj hxy]

@[simp]
theorem toTreeRootedIso_mkFirstLevel
    (hroot : Q.selfLoops Q.root = P.selfLoops P.root)
    (e₁ : P.isTree.children P.root P.root ≃ Q.isTree.children Q.root Q.root)
    (eSec : ∀ u : P.isTree.children P.root P.root,
      (P.descendantSubgraph u.1).Iso (Q.descendantSubgraph (e₁ u).1))
    (hedge : ∀ u : P.isTree.children P.root P.root,
      Q.rootEdgeMult (e₁ u).1 = P.rootEdgeMult u.1) :
    (mkFirstLevel hroot e₁ eSec hedge).toTreeRootedIso =
      TreeRootedIso.mkFirstLevel e₁ fun u ↦ (eSec u).toTreeRootedIso := rfl

@[simp, grind =]
theorem mkFirstLevel_apply_sector
    (hroot : Q.selfLoops Q.root = P.selfLoops P.root)
    (e₁ : P.isTree.children P.root P.root ≃ Q.isTree.children Q.root Q.root)
    (eSec : ∀ u : P.isTree.children P.root P.root,
      (P.descendantSubgraph u.1).Iso (Q.descendantSubgraph (e₁ u).1))
    (hedge : ∀ u : P.isTree.children P.root P.root,
      Q.rootEdgeMult (e₁ u).1 = P.rootEdgeMult u.1)
    (u : P.isTree.children P.root P.root) (x : P.isTree.sector P.root u.1) :
    mkFirstLevel hroot e₁ eSec hedge x.1 = (eSec u x).1 :=
  TreeRootedIso.mkFirstLevel_apply_sector e₁ (fun c ↦ (eSec c).toTreeRootedIso) u x

@[simp]
theorem mkFirstLevel_apply_child
    (hroot : Q.selfLoops Q.root = P.selfLoops P.root)
    (e₁ : P.isTree.children P.root P.root ≃ Q.isTree.children Q.root Q.root)
    (eSec : ∀ u : P.isTree.children P.root P.root,
      (P.descendantSubgraph u.1).Iso (Q.descendantSubgraph (e₁ u).1))
    (hedge : ∀ u : P.isTree.children P.root P.root,
      Q.rootEdgeMult (e₁ u).1 = P.rootEdgeMult u.1)
    (u : P.isTree.children P.root P.root) :
    mkFirstLevel hroot e₁ eSec hedge u.1 = (e₁ u).1 :=
  TreeRootedIso.mkFirstLevel_apply_child e₁ (fun c ↦ (eSec c).toTreeRootedIso) u

end Iso

/-! ### 3. Lifted Invariants on `RootedTreeMultigraph.IsoClass` -/

namespace IsoClass

/-- Every `c : IsoClass` is represented by some `P : RootedTreeMultigraph (Fin n)`. -/
theorem exists_rep (c : IsoClass) :
    ∃ (n : ℕ) (P : RootedTreeMultigraph (Fin n)), P.toIsoClass = c :=
  Quotient.inductionOn c fun a ↦
    ⟨a.1, a.2, (RootedTreeMultigraph.quotient_mk_rawFinite_eq_toIsoClass a).symm⟩

/-- Number of vertices $v(P)$ lifted to `IsoClass`. -/
def vertexCount (c : IsoClass) : ℕ :=
  Quotient.liftOn c (fun a ↦ a.2.vertexCount) fun _ _ ⟨e⟩ ↦ e.vertexCount_eq

@[simp, grind =]
theorem vertexCount_toIsoClass {V : Type*} [Fintype V] (P : RootedTreeMultigraph V) :
    P.toIsoClass.vertexCount = P.vertexCount :=
  (P.isoEquivMap (Fintype.equivFin V)).symm.vertexCount_eq

theorem vertexCount_pos (c : IsoClass) : 1 ≤ c.vertexCount := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; rw [vertexCount_toIsoClass]; exact P.vertexCount_pos

/-- Total self-loops $s(P)$ lifted to `IsoClass`. -/
def totalSelfLoops (c : IsoClass) : ℕ :=
  Quotient.liftOn c (fun a ↦ a.2.totalSelfLoops) fun _ _ ⟨e⟩ ↦ e.totalSelfLoops_eq

@[simp, grind =]
theorem totalSelfLoops_toIsoClass {V : Type*} [Fintype V] (P : RootedTreeMultigraph V) :
    P.toIsoClass.totalSelfLoops = P.totalSelfLoops :=
  (P.isoEquivMap (Fintype.equivFin V)).symm.totalSelfLoops_eq

/-- Total multiple edges $e(P)$ lifted to `IsoClass`. -/
def totalMultEdges (c : IsoClass) : ℕ :=
  Quotient.liftOn c (fun a ↦ a.2.totalMultEdges) fun _ _ ⟨e⟩ ↦ e.totalMultEdges_eq

@[simp, grind =]
theorem totalMultEdges_toIsoClass {V : Type*} [Fintype V] (P : RootedTreeMultigraph V) :
    P.toIsoClass.totalMultEdges = P.totalMultEdges :=
  (P.isoEquivMap (Fintype.equivFin V)).symm.totalMultEdges_eq

/-- Cycle rank $s(P) + e(P)$ lifted to `IsoClass`. -/
def cycleRank (c : IsoClass) : ℕ :=
  Quotient.liftOn c (fun a ↦ a.2.cycleRank) fun _ _ ⟨e⟩ ↦ e.cycleRank_eq

@[simp, grind =]
theorem cycleRank_toIsoClass {V : Type*} [Fintype V] (P : RootedTreeMultigraph V) :
    P.toIsoClass.cycleRank = P.cycleRank :=
  (P.isoEquivMap (Fintype.equivFin V)).symm.cycleRank_eq

theorem cycleRank_eq (c : IsoClass) : c.cycleRank = c.totalSelfLoops + c.totalMultEdges := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; simp [RootedTreeMultigraph.cycleRank_def]

/-- Root self-loop count $s(r_P)$ lifted to `IsoClass`. -/
def rootSelfLoops (c : IsoClass) : ℕ :=
  Quotient.liftOn c (fun a ↦ a.2.selfLoops a.2.root) fun _ _ ⟨e⟩ ↦ by
    rw [← e.map_selfLoops, e.map_root]

@[simp, grind =]
theorem rootSelfLoops_toIsoClass {V : Type*} [Fintype V] (P : RootedTreeMultigraph V) :
    P.toIsoClass.rootSelfLoops = P.selfLoops P.root := by
  change (P.equivMap (Fintype.equivFin V)).selfLoops
    (P.equivMap (Fintype.equivFin V)).root = P.selfLoops P.root
  simp

/-- Any isomorphism class `c` with `c.vertexCount = n` is represented on `Fin n`. -/
theorem exists_rep_of_vertexCount_eq {c : IsoClass} {n : ℕ} (hc : c.vertexCount = n) :
    ∃ P : RootedTreeMultigraph (Fin n), P.toIsoClass = c := by
  obtain ⟨k, P, rfl⟩ := c.exists_rep
  have hk : k = n := by
    rw [vertexCount_toIsoClass, P.vertexCount_def, Fintype.card_fin] at hc; exact hc
  subst hk; exact ⟨P, rfl⟩

end IsoClass

end RootedTreeMultigraph

end Papers.arxiv_2510_22302
