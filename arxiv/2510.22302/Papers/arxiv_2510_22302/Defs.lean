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

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Core Carriers and Types for Enumerating Tree-like Multigraphs

This module defines the core carriers and data types used throughout the formalization of
Naveed Ahmed Azam and Seemab Hayat, *"Enumeration of Tree-like Multigraphs with a Given Number of
Vertices, Self-loops and Multiple Edges"* (`arXiv:2510.22302v1`), all placed inside
`namespace Papers.arxiv_2510_22302`:

- `TreeMultigraph`: unrooted tree-like multigraph on vertex type `V`, carrying an underlying simple
  tree skeleton `graph : SimpleGraph V` (`isTree : graph.IsTree`), vertex self-loop counts
  `selfLoops : V → ℕ`, and additional edge multiplicities `edgeMult : Sym2 V → ℕ` supported on
  adjacent vertex pairs of `graph`.
- `TreeMultigraph.Iso`: unrooted tree-like multigraph isomorphism preserving adjacency, self-loops,
  and additional edge multiplicities.
- `RootedTreeMultigraph`: rooted tree-like multigraph extending `TreeMultigraph V` with a
  distinguished root `root : V` ($r_P$).
- `RootedTreeMultigraph.Iso`: rooted tree-like multigraph isomorphism preserving the root,
  adjacency, self-loops, and additional edge multiplicities.
- `RawFinite`, `IsoClass`, `toIsoClass`: finite rooted tree-like multigraphs modulo `Iso`.
- `ChildSignature`: 5-tuple canonical child signature $(v(P_v), s(P_v), e(P_v), e(uv), s(v))$
  with lexicographic `LinearOrder` encoding Section 3.1 criteria (a)–(d).
- `OrderedTree`: recursive canonical ordered-tree representation of rooted tree-like multigraph
  isomorphism classes.
-/

public section

namespace Papers.arxiv_2510_22302

open SimpleGraph

/-! ### 1. Unrooted Tree-like Multigraph Carrier and Isomorphisms -/

/-- An unrooted tree-like multigraph on vertex type `V`, modeled by its underlying simple tree
skeleton `graph` (`isTree : graph.IsTree`), vertex self-loop count `selfLoops : V → ℕ` ($s(v)$),
and additional edge multiplicity `edgeMult : Sym2 V → ℕ` ($e(uv)$) supported on the edges of
`graph`. -/
structure TreeMultigraph (V : Type*) where
  /-- The underlying simple tree skeleton of the multigraph. -/
  graph : SimpleGraph V
  /-- Proof that the underlying simple graph is a tree. -/
  isTree : graph.IsTree
  /-- The number $s(v)$ of self-loops on each vertex $v$. -/
  selfLoops : V → ℕ
  /-- The number $e(uv)$ of additional edges beyond the first connecting $u$ and $v$. -/
  edgeMult : Sym2 V → ℕ
  /-- Additional multiple edges are supported only on adjacent vertices of `graph`. -/
  edgeMult_eq_zero_of_not_adj : ∀ ⦃u v : V⦄, ¬graph.Adj u v → edgeMult s(u, v) = 0

namespace TreeMultigraph

section Core

variable {V : Type*}

/-- Every tree-like multigraph has a nonempty vertex type, inherited from `isTree.connected`. -/
theorem nonempty (G : TreeMultigraph V) : Nonempty V := G.isTree.connected.nonempty

/-- Two tree-like multigraphs on `V` are equal iff their underlying simple graphs, self-loop
functions, and edge-multiplicity functions agree. -/
@[ext]
theorem ext {G H : TreeMultigraph V} (hgraph : G.graph = H.graph)
    (hself : G.selfLoops = H.selfLoops) (hedge : G.edgeMult = H.edgeMult) : G = H := by
  cases G
  cases H
  cases hgraph
  cases hself
  cases hedge
  rfl

/-- Diagonal pairs `s(v, v)` carry zero additional edge multiplicity (self-loops are recorded in
`G.selfLoops v`). -/
@[simp, grind =]
theorem edgeMult_diag (G : TreeMultigraph V) (v : V) : G.edgeMult s(v, v) = 0 :=
  G.edgeMult_eq_zero_of_not_adj (G.graph.loopless.irrefl v)

/-- Symmetry of additional edge multiplicity in its two endpoints. -/
theorem edgeMult_comm (G : TreeMultigraph V) (u v : V) :
    G.edgeMult s(u, v) = G.edgeMult s(v, u) := by
  rw [Sym2.eq_swap]

/-- Any unordered pair outside the edge set of `G.graph` has additional edge multiplicity `0`. -/
theorem edgeMult_eq_zero_of_notMem_edgeSet (G : TreeMultigraph V) {e : Sym2 V}
    (he : e ∉ G.graph.edgeSet) : G.edgeMult e = 0 := by
  induction e using Sym2.ind
  exact G.edgeMult_eq_zero_of_not_adj he

/-- A tree-like multigraph `G` is simple if it contains neither self-loops nor multiple edges. -/
def IsSimple (G : TreeMultigraph V) : Prop :=
  (∀ v : V, G.selfLoops v = 0) ∧ (∀ e : Sym2 V, G.edgeMult e = 0)

theorem isSimple_def (G : TreeMultigraph V) :
    G.IsSimple ↔ (∀ v : V, G.selfLoops v = 0) ∧ (∀ e : Sym2 V, G.edgeMult e = 0) :=
  Iff.rfl

/-- The underlying simple spanning tree of `G`, obtained by removing all self-loops and additional
multiple edges. -/
@[expose] def toSimpleSpanningTree (G : TreeMultigraph V) : TreeMultigraph V where
  graph := G.graph
  isTree := G.isTree
  selfLoops _ := 0
  edgeMult _ := 0
  edgeMult_eq_zero_of_not_adj _ _ _ := rfl

@[simp] theorem toSimpleSpanningTree_graph (G : TreeMultigraph V) :
    G.toSimpleSpanningTree.graph = G.graph := rfl
@[simp] theorem toSimpleSpanningTree_selfLoops (G : TreeMultigraph V) (v : V) :
    G.toSimpleSpanningTree.selfLoops v = 0 := rfl
@[simp] theorem toSimpleSpanningTree_edgeMult (G : TreeMultigraph V) (e : Sym2 V) :
    G.toSimpleSpanningTree.edgeMult e = 0 := rfl

theorem isSimple_toSimpleSpanningTree (G : TreeMultigraph V) :
    G.toSimpleSpanningTree.IsSimple :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `H` is a spanning tree sub-multigraph of `G` (same vertex set `V`, underlying tree skeleton
`H.graph ≤ G.graph`, and pointwise bounded self-loop and additional-edge multiplicities). -/
def IsSpanningTreeSubmultigraph (G H : TreeMultigraph V) : Prop :=
  H.graph ≤ G.graph ∧ (∀ v : V, H.selfLoops v ≤ G.selfLoops v) ∧
    (∀ e : Sym2 V, H.edgeMult e ≤ G.edgeMult e)

theorem isSpanningTreeSubmultigraph_def (G H : TreeMultigraph V) :
    G.IsSpanningTreeSubmultigraph H ↔
      H.graph ≤ G.graph ∧ (∀ v : V, H.selfLoops v ≤ G.selfLoops v) ∧
        (∀ e : Sym2 V, H.edgeMult e ≤ G.edgeMult e) :=
  Iff.rfl

/-- The number of vertices $v(G) = |V(G)|$ of a finite tree-like multigraph `G`. -/
@[expose] def vertexCount (G : TreeMultigraph V) [Fintype V] : ℕ :=
  have := G.nonempty
  Fintype.card V

theorem vertexCount_def (G : TreeMultigraph V) [Fintype V] :
    G.vertexCount = Fintype.card V := rfl

/-- The total number of self-loops $s(G) = \sum_{v \in V(G)} s(v)$ in `G`. -/
@[expose] def totalSelfLoops (G : TreeMultigraph V) [Fintype V] : ℕ :=
  ∑ v : V, G.selfLoops v

theorem totalSelfLoops_def (G : TreeMultigraph V) [Fintype V] :
    G.totalSelfLoops = ∑ v : V, G.selfLoops v := rfl

/-- The total number of additional multiple edges $e(G) = \sum_{uv \in E(G)} e(uv)$ in `G`. -/
@[expose] def totalMultEdges (G : TreeMultigraph V) [Fintype V] : ℕ :=
  ∑ e : Sym2 V, G.edgeMult e

theorem totalMultEdges_def (G : TreeMultigraph V) [Fintype V] :
    G.totalMultEdges = ∑ e : Sym2 V, G.edgeMult e := rfl

/-- The looped vertex degree $\deg_G(v) = |N_G(v)| + 2s(v)$ from Section 2 (line 84). -/
@[expose] def loopedDegree (G : TreeMultigraph V) [Fintype V] [DecidableRel G.graph.Adj]
    (v : V) : ℕ :=
  G.graph.degree v + 2 * G.selfLoops v

theorem loopedDegree_def (G : TreeMultigraph V) [Fintype V] [DecidableRel G.graph.Adj]
    (v : V) :
    G.loopedDegree v = G.graph.degree v + 2 * G.selfLoops v := rfl

/-- The full multigraph degree of `v` in `G`, counting underlying tree neighbors, parallel
edges incident to `v`, and `2 * G.selfLoops v`. -/
@[expose] def multigraphDegree (G : TreeMultigraph V) [Fintype V] [DecidableRel G.graph.Adj]
    (v : V) : ℕ :=
  G.graph.degree v + (∑ u ∈ G.graph.neighborFinset v, G.edgeMult s(v, u)) + 2 * G.selfLoops v

theorem multigraphDegree_def (G : TreeMultigraph V) [Fintype V] [DecidableRel G.graph.Adj]
    (v : V) :
    G.multigraphDegree v =
      G.graph.degree v + (∑ u ∈ G.graph.neighborFinset v, G.edgeMult s(v, u)) +
        2 * G.selfLoops v :=
  rfl

/-- The cycle rank of a finite tree-like multigraph `G`: the total number `s(G) + e(G)` of
self-loops and additional multiple edges. -/
@[expose] def cycleRank (G : TreeMultigraph V) [Fintype V] : ℕ :=
  G.totalSelfLoops + G.totalMultEdges

theorem cycleRank_def (G : TreeMultigraph V) [Fintype V] :
    G.cycleRank = G.totalSelfLoops + G.totalMultEdges := rfl

/-- The total number of edges of `G` (simple tree edges, self-loops, and additional multiple
edges). -/
@[expose] def totalEdges (G : TreeMultigraph V) [Fintype V] [DecidableRel G.graph.Adj] : ℕ :=
  G.graph.edgeFinset.card + G.totalSelfLoops + G.totalMultEdges

theorem totalEdges_def (G : TreeMultigraph V) [Fintype V] [DecidableRel G.graph.Adj] :
    G.totalEdges = G.graph.edgeFinset.card + G.totalSelfLoops + G.totalMultEdges := rfl

/-- The number of edges removed when passing from `G` to a spanning tree sub-multigraph `H`. -/
@[expose] noncomputable def removedEdgeCount (G H : TreeMultigraph V) [Fintype V] : ℕ := by
  classical
  exact G.totalEdges - H.totalEdges

theorem removedEdgeCount_def (G H : TreeMultigraph V) [Fintype V]
    [DecidableRel G.graph.Adj] [DecidableRel H.graph.Adj] :
    G.removedEdgeCount H = G.totalEdges - H.totalEdges := by
  unfold removedEdgeCount
  congr!

end Core

/-- An isomorphism between two unrooted tree-like multigraphs `G` and `H`: a simple-graph
isomorphism preserving self-loop counts $s(v)$ and additional edge multiplicities $e(uv)$. -/
structure Iso {V W : Type*} (G : TreeMultigraph V) (H : TreeMultigraph W)
    extends toGraphIso : G.graph ≃g H.graph where
  /-- Preservation of vertex self-loop counts $s(\phi(v)) = s(v)$. -/
  map_selfLoops' : ∀ v : V, H.selfLoops (toGraphIso v) = G.selfLoops v
  /-- Preservation of additional edge multiplicities $e(\phi(u)\phi(v)) = e(uv)$. -/
  map_edgeMult' : ∀ u v : V, H.edgeMult s(toGraphIso u, toGraphIso v) = G.edgeMult s(u, v)

namespace Iso

variable {V W U : Type*} {G : TreeMultigraph V} {H : TreeMultigraph W} {K : TreeMultigraph U}

theorem toGraphIso_injective :
    Function.Injective (toGraphIso : G.Iso H → G.graph ≃g H.graph)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by congr

instance : FunLike (G.Iso H) V W :=
  ⟨fun e ↦ e.toGraphIso, DFunLike.coe_injective.comp toGraphIso_injective⟩

instance : EquivLike (G.Iso H) V W :=
  ⟨fun e ↦ e.toGraphIso, fun e ↦ e.toGraphIso.symm,
    fun e ↦ e.toGraphIso.left_inv, fun e ↦ e.toGraphIso.right_inv,
    fun _ _ hf _ ↦ DFunLike.ext' hf⟩

@[simp] theorem coe_toGraphIso (e : G.Iso H) : ⇑e.toGraphIso = ⇑e := rfl
@[ext] theorem ext {e₁ e₂ : G.Iso H} (h : ∀ v : V, e₁ v = e₂ v) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp] theorem map_adj_iff (e : G.Iso H) {u v : V} :
    H.graph.Adj (e u) (e v) ↔ G.graph.Adj u v := e.toGraphIso.map_rel_iff
@[simp] theorem map_selfLoops (e : G.Iso H) (v : V) :
    H.selfLoops (e v) = G.selfLoops v := e.map_selfLoops' v
@[simp] theorem map_edgeMult (e : G.Iso H) (u v : V) :
    H.edgeMult s(e u, e v) = G.edgeMult s(u, v) := e.map_edgeMult' u v

/-- Identity isomorphism of an unrooted tree-like multigraph `G`. -/
@[expose] def refl (G : TreeMultigraph V) : G.Iso G where
  toGraphIso := SimpleGraph.Iso.refl
  map_selfLoops' _ := rfl
  map_edgeMult' _ _ := rfl

@[simp, grind =] theorem refl_apply (G : TreeMultigraph V) (v : V) : refl G v = v := rfl

/-- Inverse of an unrooted tree-like multigraph isomorphism. -/
@[expose] def symm (e : G.Iso H) : H.Iso G where
  toGraphIso := e.toGraphIso.symm
  map_selfLoops' w := by
    have h := e.map_selfLoops (e.toGraphIso.symm w)
    rw [show e (e.toGraphIso.symm w) = w from e.toGraphIso.apply_symm_apply w] at h
    exact h.symm
  map_edgeMult' w₁ w₂ := by
    have h := e.map_edgeMult (e.toGraphIso.symm w₁) (e.toGraphIso.symm w₂)
    rw [show e (e.toGraphIso.symm w₁) = w₁ from e.toGraphIso.apply_symm_apply w₁,
      show e (e.toGraphIso.symm w₂) = w₂ from e.toGraphIso.apply_symm_apply w₂] at h
    exact h.symm

@[simp, grind =] theorem symm_apply_apply (e : G.Iso H) (v : V) : e.symm (e v) = v :=
  e.toGraphIso.symm_apply_apply v
@[simp, grind =] theorem apply_symm_apply (e : G.Iso H) (w : W) : e (e.symm w) = w :=
  e.toGraphIso.apply_symm_apply w

/-- Composition of unrooted tree-like multigraph isomorphisms. -/
@[expose] def trans (e₁ : G.Iso H) (e₂ : H.Iso K) : G.Iso K where
  toGraphIso := e₁.toGraphIso.trans e₂.toGraphIso
  map_selfLoops' v := (e₂.map_selfLoops (e₁ v)).trans (e₁.map_selfLoops v)
  map_edgeMult' u v := (e₂.map_edgeMult (e₁ u) (e₁ v)).trans (e₁.map_edgeMult u v)

@[simp, grind =] theorem trans_apply (e₁ : G.Iso H) (e₂ : H.Iso K) (v : V) :
    e₁.trans e₂ v = e₂ (e₁ v) := rfl

end Iso

end TreeMultigraph

/-! ### 2. Rooted Tree-like Multigraph Carrier and Rooted Isomorphisms -/

/-- A rooted tree-like multigraph on vertex type `V`, extending an unrooted `TreeMultigraph V`
with a distinguished root vertex `root : V` ($r_P$). -/
structure RootedTreeMultigraph (V : Type*) extends TreeMultigraph V where
  /-- The distinguished root vertex $r_P$. -/
  root : V

/-- Equip an unrooted tree-like multigraph `G` with a distinguished root `r : V`. -/
@[expose] def TreeMultigraph.toRooted {V : Type*} (G : TreeMultigraph V) (r : V) :
    RootedTreeMultigraph V where
  toTreeMultigraph := G
  root := r

@[simp] theorem TreeMultigraph.toRooted_toTreeMultigraph {V : Type*} (G : TreeMultigraph V)
    (r : V) : (G.toRooted r).toTreeMultigraph = G := rfl
@[simp] theorem TreeMultigraph.toRooted_root {V : Type*} (G : TreeMultigraph V) (r : V) :
    (G.toRooted r).root = r := rfl

namespace RootedTreeMultigraph

section Carrier

variable {V : Type*}

/-- Two rooted tree-like multigraphs on `V` are equal iff their underlying simple graphs, roots,
self-loop functions, and edge-multiplicity functions agree. -/
@[ext]
theorem ext {P Q : RootedTreeMultigraph V} (hgraph : P.graph = Q.graph)
    (hroot : P.root = Q.root) (hself : P.selfLoops = Q.selfLoops)
    (hedge : P.edgeMult = Q.edgeMult) : P = Q := by
  rcases P with ⟨G, r₁⟩
  rcases Q with ⟨H, r₂⟩
  obtain rfl : r₁ = r₂ := hroot
  obtain rfl : G = H := TreeMultigraph.ext hgraph hself hedge
  rfl

/-- Vertex `u` is an ancestor of `v` in `P` if `u` lies on the unique path between `P.root` and
`v`. -/
def IsAncestor (P : RootedTreeMultigraph V) (u v : V) : Prop :=
  P.isTree.IsAncestor P.root u v

theorem isAncestor_def (P : RootedTreeMultigraph V) (u v : V) :
    P.IsAncestor u v ↔ P.isTree.IsAncestor P.root u v := Iff.rfl

/-- Vertex `v` is a descendant of `u` in `P` if `u` is an ancestor of `v`. -/
def IsDescendant (P : RootedTreeMultigraph V) (v u : V) : Prop :=
  P.isTree.IsDescendant P.root v u

theorem isDescendant_def (P : RootedTreeMultigraph V) (v u : V) :
    P.IsDescendant v u ↔ P.isTree.IsDescendant P.root v u := Iff.rfl

@[simp, grind =]
theorem isDescendant_iff_isAncestor (P : RootedTreeMultigraph V) (v u : V) :
    P.IsDescendant v u ↔ P.IsAncestor u v := Iff.rfl

/-- The parent $p(v)$ of a vertex `v` in `P` (sending `P.root` to itself). -/
@[expose] noncomputable def parent (P : RootedTreeMultigraph V) (v : V) : V :=
  P.isTree.treeParent P.root v

theorem parent_def (P : RootedTreeMultigraph V) (v : V) :
    P.parent v = P.isTree.treeParent P.root v := rfl

/-- Vertex `v` is a child of `u` in `P` if `u ~ v` and `u` is an ancestor of `v`. -/
def IsChild (P : RootedTreeMultigraph V) (u v : V) : Prop :=
  P.isTree.IsChild P.root u v

theorem isChild_def (P : RootedTreeMultigraph V) (u v : V) :
    P.IsChild u v ↔ P.isTree.IsChild P.root u v := Iff.rfl

/-- Two non-root vertices `v` and `w` of `P` are siblings if they have the same parent. -/
def AreSiblings (P : RootedTreeMultigraph V) (v w : V) : Prop :=
  v ≠ P.root ∧ w ≠ P.root ∧ P.parent v = P.parent w

theorem areSiblings_def (P : RootedTreeMultigraph V) (v w : V) :
    P.AreSiblings v w ↔ v ≠ P.root ∧ w ≠ P.root ∧ P.parent v = P.parent w := Iff.rfl

/-- The additional edge multiplicity $e(r_P v)$ between the root $r_P$ and a vertex $v$. -/
@[expose] def rootEdgeMult (P : RootedTreeMultigraph V) (v : V) : ℕ :=
  P.edgeMult s(P.root, v)

theorem rootEdgeMult_def (P : RootedTreeMultigraph V) (v : V) :
    P.rootEdgeMult v = P.edgeMult s(P.root, v) := rfl

/-- The descendant subgraph $P_v$ of `P` rooted at `v` on `P.isTree.sector P.root v`. -/
@[expose] def descendantSubgraph (P : RootedTreeMultigraph V) (v : V) :
    RootedTreeMultigraph (P.isTree.sector P.root v) where
  graph := P.isTree.sectorGraph P.root v
  isTree := P.isTree.isTree_sectorGraph P.root v
  root := P.isTree.sectorRoot P.root v
  selfLoops x := P.selfLoops x.1
  edgeMult e := P.edgeMult (e.map Subtype.val)
  edgeMult_eq_zero_of_not_adj _ _ h := P.edgeMult_eq_zero_of_not_adj h

@[simp] theorem descendantSubgraph_graph (P : RootedTreeMultigraph V) (v : V) :
    (P.descendantSubgraph v).graph = P.isTree.sectorGraph P.root v := rfl
@[simp] theorem descendantSubgraph_root (P : RootedTreeMultigraph V) (v : V) :
    (P.descendantSubgraph v).root = P.isTree.sectorRoot P.root v := rfl
@[simp] theorem coe_descendantSubgraph_root (P : RootedTreeMultigraph V) (v : V) :
    ((P.descendantSubgraph v).root : V) = v := rfl
@[simp, grind =] theorem descendantSubgraph_selfLoops (P : RootedTreeMultigraph V) (v : V)
    (x : P.isTree.sector P.root v) :
    (P.descendantSubgraph v).selfLoops x = P.selfLoops x.1 := rfl
@[simp, grind =] theorem descendantSubgraph_edgeMult_mk (P : RootedTreeMultigraph V) (v : V)
    (x y : P.isTree.sector P.root v) :
    (P.descendantSubgraph v).edgeMult s(x, y) = P.edgeMult s(x.1, y.1) := rfl

/-- The vertex set $V(P) \setminus \bigcup_{v \in S} V(P_v)$ of the residual multigraph of `P`
after removing the descendant subgraphs $P_v$ for a subset `S` of root neighbors. -/
@[expose] def residualVerts (P : RootedTreeMultigraph V) (S : Set V) : Set V :=
  (⋃ v ∈ S, P.isTree.sector P.root v)ᶜ

theorem residualVerts_def (P : RootedTreeMultigraph V) (S : Set V) :
    P.residualVerts S = (⋃ v ∈ S, P.isTree.sector P.root v)ᶜ := rfl

@[simp, grind =] theorem mem_residualVerts_iff (P : RootedTreeMultigraph V) {S : Set V} {x : V} :
    x ∈ P.residualVerts S ↔ ∀ v ∈ S, x ∉ P.isTree.sector P.root v := by
  simp [residualVerts]

/-- The root $r_P$ always belongs to `P.residualVerts S` for any `S ⊆ P.graph.neighborSet P.root`.
-/
theorem root_mem_residualVerts (P : RootedTreeMultigraph V) {S : Set V}
    (hS : S ⊆ P.graph.neighborSet P.root) : P.root ∈ P.residualVerts S := by
  rw [mem_residualVerts_iff]
  intro v hv
  exact P.isTree.notMem_sector_of_isChild ⟨hS hv, P.isTree.isAncestor_root P.root v⟩

/-- If `x ∈ P.residualVerts S`, then every ancestor `w` of `x` in `P` also lies in
`P.residualVerts S`. -/
theorem mem_residualVerts_of_isAncestor (P : RootedTreeMultigraph V) {S : Set V} {w x : V}
    (hx : x ∈ P.residualVerts S) (hwx : P.isTree.IsAncestor P.root w x) :
    w ∈ P.residualVerts S := by
  rw [mem_residualVerts_iff] at hx ⊢
  intro v hv hvw
  exact hx v hv (P.isTree.isAncestor_trans hvw hwx)

/-- For any subset `S ⊆ P.graph.neighborSet P.root`, the subgraph of `P.graph` induced on
`P.residualVerts S` is a tree. -/
theorem isTree_induce_residualVerts (P : RootedTreeMultigraph V) {S : Set V}
    (hS : S ⊆ P.graph.neighborSet P.root) :
    (P.graph.induce (P.residualVerts S)).IsTree := by
  refine ⟨?_, P.isTree.isAcyclic.comap (Embedding.induce _).toHom Subtype.val_injective⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨P.root, P.root_mem_residualVerts hS⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  exact ⟨(P.isTree.uniquePath P.root x).induce (P.residualVerts S) fun w hw ↦
    P.mem_residualVerts_of_isAncestor hx hw⟩

/-- The induced residual rooted tree-like multigraph $F$ of `P` obtained by removing the descendant
subgraphs $P_v$ for all $v \in S$ (`S ⊆ P.graph.neighborSet P.root`), rooted at $r_P$. -/
@[expose] def residualSubgraph (P : RootedTreeMultigraph V) (S : Set V)
    (hS : S ⊆ P.graph.neighborSet P.root) :
    RootedTreeMultigraph (P.residualVerts S) where
  graph := P.graph.induce (P.residualVerts S)
  isTree := P.isTree_induce_residualVerts hS
  root := ⟨P.root, P.root_mem_residualVerts hS⟩
  selfLoops x := P.selfLoops x.1
  edgeMult e := P.edgeMult (e.map Subtype.val)
  edgeMult_eq_zero_of_not_adj _ _ h := P.edgeMult_eq_zero_of_not_adj h

@[simp] theorem residualSubgraph_graph (P : RootedTreeMultigraph V) (S : Set V)
    (hS : S ⊆ P.graph.neighborSet P.root) :
    (P.residualSubgraph S hS).graph = P.graph.induce (P.residualVerts S) := rfl
@[simp] theorem residualSubgraph_root (P : RootedTreeMultigraph V) (S : Set V)
    (hS : S ⊆ P.graph.neighborSet P.root) :
    (P.residualSubgraph S hS).root = ⟨P.root, P.root_mem_residualVerts hS⟩ := rfl
@[simp] theorem coe_residualSubgraph_root (P : RootedTreeMultigraph V) (S : Set V)
    (hS : S ⊆ P.graph.neighborSet P.root) :
    ((P.residualSubgraph S hS).root : V) = P.root := rfl
@[simp, grind =] theorem residualSubgraph_selfLoops (P : RootedTreeMultigraph V) (S : Set V)
    (hS : S ⊆ P.graph.neighborSet P.root) (x : P.residualVerts S) :
    (P.residualSubgraph S hS).selfLoops x = P.selfLoops x.1 := rfl
@[simp, grind =] theorem residualSubgraph_edgeMult_mk (P : RootedTreeMultigraph V) (S : Set V)
    (hS : S ⊆ P.graph.neighborSet P.root) (x y : P.residualVerts S) :
    (P.residualSubgraph S hS).edgeMult s(x, y) = P.edgeMult s(x.1, y.1) := rfl

end Carrier

/-- An isomorphism between two rooted tree-like multigraphs `P` and `Q`: a rooted tree isomorphism
between their underlying rooted simple trees preserving self-loop counts $s(v)$ and additional
edge multiplicities $e(uv)$. -/
structure Iso {V W : Type*} (P : RootedTreeMultigraph V) (Q : RootedTreeMultigraph W)
    extends toTreeRootedIso : TreeRootedIso P.isTree P.root Q.isTree Q.root where
  /-- Preservation of vertex self-loop counts $s(\phi(v)) = s(v)$. -/
  map_selfLoops' : ∀ v : V, Q.selfLoops (toTreeRootedIso v) = P.selfLoops v
  /-- Preservation of additional edge multiplicities $e(\phi(u)\phi(v)) = e(uv)$. -/
  map_edgeMult' : ∀ u v : V,
    Q.edgeMult s(toTreeRootedIso u, toTreeRootedIso v) = P.edgeMult s(u, v)

namespace Iso

variable {V W U : Type*} {P : RootedTreeMultigraph V} {Q : RootedTreeMultigraph W}
  {R : RootedTreeMultigraph U}

theorem toTreeRootedIso_injective :
    Function.Injective
      (toTreeRootedIso : P.Iso Q → TreeRootedIso P.isTree P.root Q.isTree Q.root)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by congr

instance : FunLike (P.Iso Q) V W :=
  ⟨fun e ↦ e.toTreeRootedIso, DFunLike.coe_injective.comp toTreeRootedIso_injective⟩

instance : EquivLike (P.Iso Q) V W :=
  ⟨fun e ↦ e.toTreeRootedIso, fun e ↦ e.toTreeRootedIso.symm,
    fun e ↦ e.toTreeRootedIso.left_inv, fun e ↦ e.toTreeRootedIso.right_inv,
    fun _ _ hf _ ↦ DFunLike.ext' hf⟩

@[simp] theorem coe_toTreeRootedIso (e : P.Iso Q) : ⇑e.toTreeRootedIso = ⇑e := rfl
@[ext] theorem ext {e₁ e₂ : P.Iso Q} (h : ∀ v : V, e₁ v = e₂ v) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp] theorem map_root (e : P.Iso Q) : e P.root = Q.root := e.toTreeRootedIso.map_root
@[simp] theorem map_adj_iff (e : P.Iso Q) {u v : V} :
    Q.graph.Adj (e u) (e v) ↔ P.graph.Adj u v := e.toTreeRootedIso.map_adj_iff
@[simp] theorem map_isAncestor_iff (e : P.Iso Q) {u v : V} :
    Q.IsAncestor (e u) (e v) ↔ P.IsAncestor u v := e.toTreeRootedIso.map_isAncestor_iff
@[simp] theorem map_isChild_iff (e : P.Iso Q) {u v : V} :
    Q.IsChild (e u) (e v) ↔ P.IsChild u v := e.toTreeRootedIso.map_isChild_iff
@[simp] theorem map_selfLoops (e : P.Iso Q) (v : V) :
    Q.selfLoops (e v) = P.selfLoops v := e.map_selfLoops' v
@[simp] theorem map_edgeMult (e : P.Iso Q) (u v : V) :
    Q.edgeMult s(e u, e v) = P.edgeMult s(u, v) := e.map_edgeMult' u v

@[simp] theorem map_edgeMult_sym2 (e : P.Iso Q) (z : Sym2 V) :
    Q.edgeMult (z.map e) = P.edgeMult z := by
  induction z using Sym2.ind
  exact e.map_edgeMult _ _

@[simp] theorem map_rootEdgeMult (e : P.Iso Q) (v : V) :
    Q.rootEdgeMult (e v) = P.rootEdgeMult v := by
  rw [rootEdgeMult_def, rootEdgeMult_def, ← e.map_root, e.map_edgeMult]

/-- Forget the root to obtain an unrooted `TreeMultigraph.Iso`. -/
@[expose] def toTreeMultigraphIso (e : P.Iso Q) :
    P.toTreeMultigraph.Iso Q.toTreeMultigraph where
  toGraphIso :=
    { toEquiv := e.toTreeRootedIso.toEquiv
      map_rel_iff' := e.map_adj_iff }
  map_selfLoops' := e.map_selfLoops'
  map_edgeMult' := e.map_edgeMult'

@[simp] theorem coe_toTreeMultigraphIso (e : P.Iso Q) : ⇑e.toTreeMultigraphIso = ⇑e := rfl

/-- The identity isomorphism of a rooted tree-like multigraph `P`. -/
@[expose] def refl (P : RootedTreeMultigraph V) : P.Iso P where
  toTreeRootedIso := TreeRootedIso.refl P.isTree P.root
  map_selfLoops' _ := rfl
  map_edgeMult' _ _ := rfl

@[simp, grind =] theorem refl_apply (P : RootedTreeMultigraph V) (v : V) : Iso.refl P v = v := rfl

/-- The inverse of a rooted tree-like multigraph isomorphism. -/
@[expose] def symm (e : P.Iso Q) : Q.Iso P where
  toTreeRootedIso := e.toTreeRootedIso.symm
  map_selfLoops' w := by
    have h := e.map_selfLoops (e.toTreeRootedIso.symm w)
    rw [show e (e.toTreeRootedIso.symm w) = w from e.toTreeRootedIso.apply_symm_apply w] at h
    exact h.symm
  map_edgeMult' w₁ w₂ := by
    have h := e.map_edgeMult (e.toTreeRootedIso.symm w₁) (e.toTreeRootedIso.symm w₂)
    rw [show e (e.toTreeRootedIso.symm w₁) = w₁ from e.toTreeRootedIso.apply_symm_apply w₁,
      show e (e.toTreeRootedIso.symm w₂) = w₂ from e.toTreeRootedIso.apply_symm_apply w₂] at h
    exact h.symm

@[simp, grind =] theorem symm_apply_apply (e : P.Iso Q) (v : V) : e.symm (e v) = v :=
  e.toTreeRootedIso.symm_apply_apply v
@[simp, grind =] theorem apply_symm_apply (e : P.Iso Q) (w : W) : e (e.symm w) = w :=
  e.toTreeRootedIso.apply_symm_apply w

/-- Composition of rooted tree-like multigraph isomorphisms. -/
@[expose] def trans (e₁ : P.Iso Q) (e₂ : Q.Iso R) : P.Iso R where
  toTreeRootedIso := e₁.toTreeRootedIso.trans e₂.toTreeRootedIso
  map_selfLoops' v := (e₂.map_selfLoops (e₁ v)).trans (e₁.map_selfLoops v)
  map_edgeMult' u v := (e₂.map_edgeMult (e₁ u) (e₁ v)).trans (e₁.map_edgeMult u v)

@[simp, grind =] theorem trans_apply (e₁ : P.Iso Q) (e₂ : Q.Iso R) (v : V) :
    e₁.trans e₂ v = e₂ (e₁ v) := rfl

end Iso

/-! ### 3. Transport, Universal Quotient `IsoClass`, `ChildSignature`, and `OrderedTree` -/

/-- Transport a rooted tree-like multigraph `P` on `V` along a vertex equivalence `e : V ≃ W`. -/
@[expose] def equivMap {V W : Type*} (P : RootedTreeMultigraph V) (e : V ≃ W) :
    RootedTreeMultigraph W where
  graph := P.graph.comap e.symm
  isTree :=
    SimpleGraph.Iso.isTree_iff (⟨e.symm, Iff.rfl⟩ : P.graph.comap e.symm ≃g P.graph) |>.mpr
      P.isTree
  root := e P.root
  selfLoops w := P.selfLoops (e.symm w)
  edgeMult z := P.edgeMult (z.map e.symm)
  edgeMult_eq_zero_of_not_adj _ _ h := P.edgeMult_eq_zero_of_not_adj h

@[simp] theorem equivMap_graph {V W : Type*} (P : RootedTreeMultigraph V) (e : V ≃ W) :
    (P.equivMap e).graph = P.graph.comap e.symm := rfl
@[simp] theorem equivMap_root {V W : Type*} (P : RootedTreeMultigraph V) (e : V ≃ W) :
    (P.equivMap e).root = e P.root := rfl
@[simp, grind =] theorem equivMap_selfLoops {V W : Type*} (P : RootedTreeMultigraph V)
    (e : V ≃ W) (w : W) :
    (P.equivMap e).selfLoops w = P.selfLoops (e.symm w) := rfl
@[simp, grind =] theorem equivMap_edgeMult {V W : Type*} (P : RootedTreeMultigraph V)
    (e : V ≃ W) (z : Sym2 W) :
    (P.equivMap e).edgeMult z = P.edgeMult (z.map e.symm) := rfl

/-- The canonical isomorphism `P.Iso (P.equivMap e)` induced by a vertex equivalence `e : V ≃ W`. -/
@[expose] def isoEquivMap {V W : Type*} (P : RootedTreeMultigraph V) (e : V ≃ W) :
    P.Iso (P.equivMap e) where
  toTreeRootedIso :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        change P.graph.Adj (e.symm (e u)) (e.symm (e v)) ↔ P.graph.Adj u v
        simp
      map_root' := rfl }
  map_selfLoops' v := by change P.selfLoops (e.symm (e v)) = P.selfLoops v; simp
  map_edgeMult' u v := by
    change P.edgeMult s(e.symm (e u), e.symm (e v)) = P.edgeMult s(u, v)
    simp

@[simp, grind =] theorem isoEquivMap_apply {V W : Type*} (P : RootedTreeMultigraph V)
    (e : V ≃ W) (v : V) : P.isoEquivMap e v = e v := rfl
@[simp, grind =] theorem isoEquivMap_symm_apply {V W : Type*} (P : RootedTreeMultigraph V)
    (e : V ≃ W) (w : W) : (P.isoEquivMap e).symm w = e.symm w := rfl

/-- The sigma carrier of all concrete rooted tree-like multigraphs on standard finite vertex sets
`Fin n`. -/
abbrev RawFinite : Type := Σ n : ℕ, RootedTreeMultigraph (Fin n)

/-- Isomorphism equivalence relation on `RawFinite`. -/
instance instSetoidRawFinite : Setoid RawFinite where
  r a b := Nonempty (a.2.Iso b.2)
  iseqv :=
    { refl := fun a ↦ ⟨Iso.refl a.2⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

theorem instSetoidRawFinite_rel_iff (a b : RawFinite) : a ≈ b ↔ Nonempty (a.2.Iso b.2) :=
  Iff.rfl

/-- The type of isomorphism classes of finite rooted tree-like multigraphs. -/
abbrev IsoClass : Type := Quotient instSetoidRawFinite

/-- The isomorphism class `[P] : IsoClass` of a finite rooted tree-like multigraph `P`. -/
@[expose] noncomputable def toIsoClass {V : Type*} [Fintype V] (P : RootedTreeMultigraph V) :
    IsoClass :=
  Quotient.mk instSetoidRawFinite ⟨Fintype.card V, P.equivMap (Fintype.equivFin V)⟩

theorem toIsoClass_def {V : Type*} [Fintype V] (P : RootedTreeMultigraph V) :
    P.toIsoClass =
      Quotient.mk instSetoidRawFinite ⟨Fintype.card V, P.equivMap (Fintype.equivFin V)⟩ := rfl

/-- Two finite rooted tree-like multigraphs define the same `IsoClass` iff they are isomorphic. -/
@[simp] theorem toIsoClass_eq_iff {V W : Type*} [Fintype V] [Fintype W]
    (P : RootedTreeMultigraph V) (Q : RootedTreeMultigraph W) :
    P.toIsoClass = Q.toIsoClass ↔ Nonempty (P.Iso Q) := by
  rw [toIsoClass_def, toIsoClass_def, Quotient.eq]
  have eP : P.Iso (P.equivMap (Fintype.equivFin V)) := P.isoEquivMap (Fintype.equivFin V)
  have eQ : Q.Iso (Q.equivMap (Fintype.equivFin W)) := Q.isoEquivMap (Fintype.equivFin W)
  exact ⟨fun ⟨e⟩ ↦ ⟨(eP.trans e).trans eQ.symm⟩, fun ⟨e⟩ ↦ ⟨(eP.symm.trans e).trans eQ⟩⟩

@[simp] theorem quotient_mk_rawFinite_eq_toIsoClass (a : RawFinite) :
    Quotient.mk instSetoidRawFinite a = a.2.toIsoClass := by
  rw [toIsoClass_def, Quotient.eq]
  exact ⟨a.2.isoEquivMap (Fintype.equivFin (Fin a.1))⟩

end RootedTreeMultigraph

/-- The 5-component child invariant signature $(v(P_v), s(P_v), e(P_v), e(uv), s(v))$ governing
the canonical left-to-right ordering of children `v` of `u` in Section 3.1, criteria (a)–(d). -/
structure ChildSignature where
  /-- Criterion (a): number of vertices $v(P_v)$ in the descendant subgraph $P_v$. -/
  vertices : ℕ
  /-- Criterion (b): number of self-loops $s(P_v)$ in the descendant subgraph $P_v$. -/
  selfLoops : ℕ
  /-- Criterion (c): number of multiple edges $e(P_v)$ in the descendant subgraph $P_v$. -/
  multEdges : ℕ
  /-- Criterion (d), first tie-breaker: multiplicity $e(uv)$ of edge connecting $u$ to $v$. -/
  parentEdgeMult : ℕ
  /-- Criterion (d), second tie-breaker: number of self-loops $s(v)$ on child vertex $v$. -/
  childSelfLoops : ℕ
  deriving DecidableEq

namespace ChildSignature

@[ext]
theorem ext {s₁ s₂ : ChildSignature} (hv : s₁.vertices = s₂.vertices)
    (hs : s₁.selfLoops = s₂.selfLoops) (hm : s₁.multEdges = s₂.multEdges)
    (hp : s₁.parentEdgeMult = s₂.parentEdgeMult)
    (hc : s₁.childSelfLoops = s₂.childSelfLoops) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hv; cases hs; cases hm; cases hp; cases hc; rfl

/-- Order-defining equivalence between `ChildSignature` and the 5-fold lexicographic product. -/
@[expose] def toLex : ChildSignature ≃ (ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) where
  toFun s :=
    _root_.toLex (s.vertices,
      _root_.toLex (s.selfLoops,
        _root_.toLex (s.multEdges,
          _root_.toLex (s.parentEdgeMult, s.childSelfLoops))))
  invFun x :=
    let x₁ := _root_.ofLex x
    let x₂ := _root_.ofLex x₁.2
    let x₃ := _root_.ofLex x₂.2
    let x₄ := _root_.ofLex x₃.2
    ⟨x₁.1, x₂.1, x₃.1, x₄.1, x₄.2⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl

@[simp] theorem toLex_apply (s : ChildSignature) :
    toLex s =
      _root_.toLex (s.vertices,
        _root_.toLex (s.selfLoops,
          _root_.toLex (s.multEdges,
            _root_.toLex (s.parentEdgeMult, s.childSelfLoops)))) := rfl

/-- Explicit `LinearOrder` on `ChildSignature` induced by the 5-level lexicographic cascade
(a)–(d) of Section 3.1. -/
instance : LinearOrder ChildSignature :=
  LinearOrder.lift' toLex toLex.injective

/-- Strict inequality on `ChildSignature` unfolds to the lexicographic cascade (a)–(d). -/
theorem lt_iff (s₁ s₂ : ChildSignature) :
    s₁ < s₂ ↔
      s₁.vertices < s₂.vertices ∨
        (s₁.vertices = s₂.vertices ∧
          (s₁.selfLoops < s₂.selfLoops ∨
            (s₁.selfLoops = s₂.selfLoops ∧
              (s₁.multEdges < s₂.multEdges ∨
                (s₁.multEdges = s₂.multEdges ∧
                  (s₁.parentEdgeMult < s₂.parentEdgeMult ∨
                    (s₁.parentEdgeMult = s₂.parentEdgeMult ∧
                      s₁.childSelfLoops < s₂.childSelfLoops))))))) := by
  change toLex s₁ < toLex s₂ ↔ _
  rw [toLex_apply, toLex_apply, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex,
    Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]

/-- Weak inequality on `ChildSignature` unfolds to strict lexicographic cascade or equality. -/
theorem le_iff (s₁ s₂ : ChildSignature) : s₁ ≤ s₂ ↔ s₁ < s₂ ∨ s₁ = s₂ := le_iff_lt_or_eq

end ChildSignature

/-- Inductive ordered-tree representation encoding the recursive canonical representation of a
rooted tree-like multigraph: root self-loop count $s(r)$ together with the ordered list of pairs
$(e(rv), T_v)$ for children $v$ of the root. -/
inductive OrderedTree : Type where
  | node (rootSelfLoops : ℕ) (children : List (ℕ × OrderedTree)) : OrderedTree

namespace OrderedTree

mutual
  /-- Structural decidable equality for `OrderedTree`. -/
  @[expose] def decEqAux : (t₁ t₂ : OrderedTree) → Decidable (t₁ = t₂)
    | .node s₁ c₁, .node s₂ c₂ =>
        match decEq s₁ s₂, decEqList c₁ c₂ with
        | isTrue hs, isTrue hc => isTrue (by subst hs; subst hc; rfl)
        | isFalse hs, _ => isFalse (by intro h; cases h; exact hs rfl)
        | _, isFalse hc => isFalse (by intro h; cases h; exact hc rfl)

  /-- Structural decidable equality for ordered child lists of `OrderedTree`. -/
  @[expose] def decEqList : (l₁ l₂ : List (ℕ × OrderedTree)) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | (k₁, t₁) :: r₁, (k₂, t₂) :: r₂ =>
        match decEq k₁ k₂, decEqAux t₁ t₂, decEqList r₁ r₂ with
        | isTrue hk, isTrue ht, isTrue hr =>
            isTrue (by subst hk; subst ht; subst hr; rfl)
        | isFalse hk, _, _ => isFalse (by intro h; cases h; exact hk rfl)
        | _, isFalse ht, _ => isFalse (by intro h; cases h; exact ht rfl)
        | _, _, isFalse hr => isFalse (by intro h; cases h; exact hr rfl)
end

instance : DecidableEq OrderedTree := decEqAux

end OrderedTree

end Papers.arxiv_2510_22302
