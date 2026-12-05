module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.PartitiveTransduction
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
import Mathlib.Tactic

/-!
# MSO-Transduction for Modular Decompositions of Directed and Undirected Graphs

This module formalizes Item 1 of Corollary `cor:graphDecompositions` (`main.tex:224-228`):
a counting-free `MSO`-transduction `modularDecompTransduction` (`τ₁`) mapping any finite nonempty
directed (or undirected) graph `G` to its canonical modular decomposition `(T, F)`, together with
exact graph reconstruction from `(T, F)` and equivalence with `PaperLib`'s `SimpleGraph.IsModule`.

## Main definitions

- `Digraph`, `Digraph.Iso`, `Digraph.induce`, `Digraph.disjointUnion`, `Digraph.seriesJoin`,
  `Digraph.orderComp`, `Digraph.ofSimpleGraph`: finite loopless directed graphs and cograph
  operations.
- `DigraphRelSym`, `digraphVocab`, `Digraph.toExtStructure`, `simpleGraphExtStructure`:
  extended relational graph vocabulary `{E}`.
- `Digraph.IsModule`, `Digraph.moduleSystem`, `Digraph.quotEdge`, `Digraph.quotDigraph`:
  directed graph modules, their weakly-partitive set system, and modular quotient digraphs.
- `ModDecompRelSym`, `modDecompVocab`, `Digraph.modularDecompStruct`, `modularDecompTransduction`:
  modular decomposition `(T, F)` and its counting-free `MSO`-transduction `τ₁`.

## Main results

- `isModule_iff_ofSimpleGraph`: exact equivalence with `PaperLib`'s `SimpleGraph.IsModule`.
- `Digraph.mem_quotSystem_iff_isModule`: quotient weakly-partitive system equals the module system
  of `G.quotDigraph N`.
- `Digraph.edge_iff_of_modularDecomp`: exact reconstruction of `G.edge` from `(T, F)`.
- `cor_graphDecompositions_modular`, `cor_graphDecompositions_modular_simple`: Item 1 of
  Corollary `cor:graphDecompositions` (`main.tex:228`).
-/

public section

namespace Papers.arxiv_2512_02617

universe u v

open WeaklyPartitiveSystem (partitiveTreeLeaderVocab)

/-! ### Directed Graphs, Operations, and Graph Vocabulary -/

/-- A loopless directed graph on vertex type `V`. -/
@[ext]
structure Digraph (V : Type u) where
  /-- The directed adjacency relation `u → v`. -/
  edge : V → V → Prop
  /-- Directed graphs have no self-loops. -/
  loopless : ∀ x : V, ¬ edge x x

namespace Digraph

/-- Isomorphism between loopless directed graphs. -/
structure Iso {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W) where
  /-- Underlying bijection of vertex sets. -/
  toEquiv : V ≃ W
  /-- Adjacency preservation and reflection. -/
  map_edge_iff : ∀ x y : V, H.edge (toEquiv x) (toEquiv y) ↔ G.edge x y

/-- Identity isomorphism on a directed graph. -/
def Iso.refl {V : Type u} (G : Digraph V) : G.Iso G where
  toEquiv := Equiv.refl V
  map_edge_iff _ _ := Iff.rfl

/-- Inverse of a directed graph isomorphism. -/
def Iso.symm {V : Type u} {W : Type v} {G : Digraph V} {H : Digraph W} (e : G.Iso H) :
    H.Iso G where
  toEquiv := e.toEquiv.symm
  map_edge_iff x y := by
    have h := e.map_edge_iff (e.toEquiv.symm x) (e.toEquiv.symm y)
    simpa only [Equiv.apply_symm_apply] using h.symm

/-- Composition of directed graph isomorphisms. -/
def Iso.trans {V W Z : Type*} {G : Digraph V} {H : Digraph W} {K : Digraph Z}
    (e₁ : G.Iso H) (e₂ : H.Iso K) : G.Iso K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_edge_iff x y := (e₂.map_edge_iff _ _).trans (e₁.map_edge_iff x y)

/-- Induced sub-digraph on a subset `S : Set V`. -/
def induce {V : Type u} (G : Digraph V) (S : Set V) : Digraph S where
  edge x y := G.edge x.1 y.1
  loopless x := G.loopless x.1

@[simp] theorem induce_edge {V : Type u} (G : Digraph V) (S : Set V) (x y : S) :
    (G.induce S).edge x y ↔ G.edge x.1 y.1 := Iff.rfl

/-- Disjoint union (parallel composition) of two directed graphs: no edges between `V` and `W`. -/
def disjointUnion {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W) : Digraph (V ⊕ W) where
  edge
    | .inl x, .inl y => G.edge x y
    | .inr x, .inr y => H.edge x y
    | _, _ => False
  loopless
    | .inl x => G.loopless x
    | .inr x => H.loopless x

@[simp] theorem disjointUnion_edge_inl_inl {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (x y : V) : (G.disjointUnion H).edge (.inl x) (.inl y) ↔ G.edge x y := Iff.rfl

@[simp] theorem disjointUnion_edge_inr_inr {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (x y : W) : (G.disjointUnion H).edge (.inr x) (.inr y) ↔ H.edge x y := Iff.rfl

@[simp] theorem disjointUnion_edge_inl_inr {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (x : V) (y : W) : ¬ (G.disjointUnion H).edge (.inl x) (.inr y) := False.elim

@[simp] theorem disjointUnion_edge_inr_inl {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (x : W) (y : V) : ¬ (G.disjointUnion H).edge (.inr x) (.inl y) := False.elim

/-- Complete bidirectional join (series composition) of two directed graphs: all edges in both
directions between `V` and `W`. -/
def seriesJoin {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W) : Digraph (V ⊕ W) where
  edge
    | .inl x, .inl y => G.edge x y
    | .inr x, .inr y => H.edge x y
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  loopless
    | .inl x => G.loopless x
    | .inr x => H.loopless x

@[simp] theorem seriesJoin_edge_inl_inl {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (x y : V) : (G.seriesJoin H).edge (.inl x) (.inl y) ↔ G.edge x y := Iff.rfl

@[simp] theorem seriesJoin_edge_inr_inr {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (x y : W) : (G.seriesJoin H).edge (.inr x) (.inr y) ↔ H.edge x y := Iff.rfl

@[simp] theorem seriesJoin_edge_inl_inr {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (x : V) (y : W) : (G.seriesJoin H).edge (.inl x) (.inr y) := trivial

@[simp] theorem seriesJoin_edge_inr_inl {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (x : W) (y : V) : (G.seriesJoin H).edge (.inr x) (.inl y) := trivial

/-- Directed order composition `G ▷ H`: all arcs from `V` to `W` and no arcs from `W` to `V`. -/
def orderComp {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W) : Digraph (V ⊕ W) where
  edge
    | .inl x, .inl y => G.edge x y
    | .inr x, .inr y => H.edge x y
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
  loopless
    | .inl x => G.loopless x
    | .inr x => H.loopless x

@[simp] theorem orderComp_edge_inl_inl {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (x y : V) : (G.orderComp H).edge (.inl x) (.inl y) ↔ G.edge x y := Iff.rfl

@[simp] theorem orderComp_edge_inr_inr {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (x y : W) : (G.orderComp H).edge (.inr x) (.inr y) ↔ H.edge x y := Iff.rfl

@[simp] theorem orderComp_edge_inl_inr {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (x : V) (y : W) : (G.orderComp H).edge (.inl x) (.inr y) := trivial

@[simp] theorem orderComp_edge_inr_inl {V : Type u} {W : Type v} (G : Digraph V) (H : Digraph W)
    (x : W) (y : V) : ¬ (G.orderComp H).edge (.inr x) (.inl y) := False.elim

/-- View an undirected `SimpleGraph V` as a symmetric loopless `Digraph V`. -/
@[expose] def ofSimpleGraph {V : Type u} (G : SimpleGraph V) : Digraph V where
  edge := G.Adj
  loopless := G.loopless.irrefl

@[simp] theorem ofSimpleGraph_edge {V : Type u} (G : SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).edge u v ↔ G.Adj u v := Iff.rfl

end Digraph

/-- Relation symbol `{E}` for directed and undirected graphs. -/
inductive DigraphRelSym : ℕ → Type
  /-- Binary adjacency relation `E(x, y)`. -/
  | edge : DigraphRelSym 2

/-- Extended relational vocabulary `{E}` for graphs. -/
@[expose] def digraphVocab : ExtVocab where
  Rel := DigraphRelSym
  SetPred := fun _ ↦ PEmpty

/-- Model a finite directed graph `G` as a `{E}`-structure. -/
@[expose] def Digraph.toExtStructure {V : Type u} [Fintype V] (G : Digraph V) :
    ExtStructure.{u} digraphVocab where
  Univ := V
  fintypeUniv := inferInstance
  relMap
    | .edge, xs => G.edge (xs 0) (xs 1)
  setPredMap P := nomatch P

/-- Model a finite undirected `SimpleGraph` as a `{E}`-structure via `Digraph.ofSimpleGraph`. -/
@[expose] def simpleGraphExtStructure {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ExtStructure.{u} digraphVocab :=
  (Digraph.ofSimpleGraph G).toExtStructure

/-! ### Modules of Directed Graphs and Their Weakly-Partitive Set System -/

namespace Digraph

/-- A subset `M : Set V` is a module (homogeneous set) of a directed graph `G` if every external
vertex `x ∉ M` has identical out- and in-adjacency to all vertices of `M`. -/
def IsModule {V : Type u} (G : Digraph V) (M : Set V) : Prop :=
  ∀ ⦃x : V⦄, x ∉ M → ∀ ⦃u v : V⦄, u ∈ M → v ∈ M →
    (G.edge x u ↔ G.edge x v) ∧ (G.edge u x ↔ G.edge v x)

theorem isModule_iff {V : Type u} (G : Digraph V) (M : Set V) :
    G.IsModule M ↔ ∀ ⦃x : V⦄, x ∉ M → ∀ ⦃u v : V⦄, u ∈ M → v ∈ M →
      (G.edge x u ↔ G.edge x v) ∧ (G.edge u x ↔ G.edge v x) := Iff.rfl

theorem isModule_univ {V : Type u} (G : Digraph V) : G.IsModule Set.univ :=
  fun _ hx ↦ (hx (Set.mem_univ _)).elim

theorem isModule_singleton {V : Type u} (G : Digraph V) (a : V) : G.IsModule {a} := by
  intro x _ u v hu hv
  rw [Set.mem_singleton_iff.1 hu, Set.mem_singleton_iff.1 hv]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem IsModule.inter {V : Type u} {G : Digraph V} {M₁ M₂ : Set V}
    (h₁ : G.IsModule M₁) (h₂ : G.IsModule M₂) : G.IsModule (M₁ ∩ M₂) := by
  intro x hx u v hu hv
  by_cases hx₁ : x ∈ M₁
  · have hx₂ : x ∉ M₂ := fun h ↦ hx ⟨hx₁, h⟩
    exact h₂ hx₂ hu.2 hv.2
  · exact h₁ hx₁ hu.1 hv.1

theorem IsModule.union_of_nonempty_inter {V : Type u} {G : Digraph V} {M₁ M₂ : Set V}
    (h₁ : G.IsModule M₁) (h₂ : G.IsModule M₂) (hne : (M₁ ∩ M₂).Nonempty) :
    G.IsModule (M₁ ∪ M₂) := by
  rcases hne with ⟨w, hw₁, hw₂⟩
  intro x hx u v hu hv
  have hx₁ : x ∉ M₁ := fun h ↦ hx (Or.inl h)
  have hx₂ : x ∉ M₂ := fun h ↦ hx (Or.inr h)
  have huw : (G.edge x u ↔ G.edge x w) ∧ (G.edge u x ↔ G.edge w x) :=
    hu.elim (fun h ↦ h₁ hx₁ h hw₁) (fun h ↦ h₂ hx₂ h hw₂)
  have hvw : (G.edge x v ↔ G.edge x w) ∧ (G.edge v x ↔ G.edge w x) :=
    hv.elim (fun h ↦ h₁ hx₁ h hw₁) (fun h ↦ h₂ hx₂ h hw₂)
  exact ⟨huw.1.trans hvw.1.symm, huw.2.trans hvw.2.symm⟩

theorem IsModule.sdiff_of_nonempty_diff {V : Type u} {G : Digraph V} {M₁ M₂ : Set V}
    (h₁ : G.IsModule M₁) (h₂ : G.IsModule M₂) (hdiff : (M₂ \ M₁).Nonempty) :
    G.IsModule (M₁ \ M₂) := by
  rcases hdiff with ⟨c, hc₂, hc₁⟩
  intro x hx u v hu hv
  by_cases hx₁ : x ∈ M₁
  · have hx₂ : x ∈ M₂ := by
      by_contra h
      exact hx ⟨hx₁, h⟩
    have hxu := h₂ hu.2 hx₂ hc₂
    have hxv := h₂ hv.2 hx₂ hc₂
    have hcu := h₁ hc₁ hu.1 hv.1
    exact ⟨hxu.2.trans (hcu.1.trans hxv.2.symm), hxu.1.trans (hcu.2.trans hxv.1.symm)⟩
  · exact h₁ hx₁ hu.1 hv.1

/-- Between two disjoint modules, directed adjacency is completely uniform. -/
theorem IsModule.edge_uniform {V : Type u} {G : Digraph V} {M₁ M₂ : Set V}
    (h₁ : G.IsModule M₁) (h₂ : G.IsModule M₂) (hdisj : Disjoint M₁ M₂)
    {u₁ u₂ v₁ v₂ : V} (hu₁ : u₁ ∈ M₁) (hu₂ : u₂ ∈ M₁) (hv₁ : v₁ ∈ M₂) (hv₂ : v₂ ∈ M₂) :
    G.edge u₁ v₁ ↔ G.edge u₂ v₂ := by
  have hu₁' : u₁ ∉ M₂ := Set.disjoint_left.1 hdisj hu₁
  have hv₂' : v₂ ∉ M₁ := Set.disjoint_right.1 hdisj hv₂
  exact (h₂ hu₁' hv₁ hv₂).1.trans (h₁ hv₂' hu₁ hu₂).2

theorem Iso.isModule_image_iff {V W : Type*} {G : Digraph V} {H : Digraph W} (e : G.Iso H)
    (M : Set V) : H.IsModule (e.toEquiv '' M) ↔ G.IsModule M := by
  constructor
  · intro hM x hx u v hu hv
    have hx' : e.toEquiv x ∉ e.toEquiv '' M := by
      rintro ⟨y, hy, hyx⟩; exact hx ((e.toEquiv.injective hyx) ▸ hy)
    have h := hM hx' ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨(e.map_edge_iff x u).symm.trans (h.1.trans (e.map_edge_iff x v)),
      (e.map_edge_iff u x).symm.trans (h.2.trans (e.map_edge_iff v x))⟩
  · intro hM x hx u v hu hv
    rcases hu with ⟨u', hu', rfl⟩
    rcases hv with ⟨v', hv', rfl⟩
    obtain ⟨x', rfl⟩ := e.toEquiv.surjective x
    have hx' : x' ∉ M := fun h ↦ hx ⟨x', h, rfl⟩
    have h := hM hx' hu' hv'
    exact ⟨(e.map_edge_iff x' u').trans (h.1.trans (e.map_edge_iff x' v').symm),
      (e.map_edge_iff u' x').trans (h.2.trans (e.map_edge_iff v' x').symm)⟩

end Digraph

/-- `Digraph.IsModule` on `Digraph.ofSimpleGraph G` agrees identically with `PaperLib`'s
`SimpleGraph.IsModule`. -/
theorem isModule_iff_ofSimpleGraph {V : Type u} (G : SimpleGraph V) (M : Set V) :
    G.IsModule M ↔ (Digraph.ofSimpleGraph G).IsModule M := by
  rw [SimpleGraph.isModule_iff]
  constructor
  · intro hM x hx u v hu hv
    exact ⟨hM hx hu hv, by simpa only [Digraph.ofSimpleGraph, G.adj_comm] using hM hx hu hv⟩
  · intro hM x hx u v hu hv
    exact (hM hx hu hv).1

namespace Digraph

section ModuleSystem

variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)

/-- The weakly-partitive set system of all nonempty modules of a finite nonempty directed graph
(`main.tex:214-215, 228`). -/
noncomputable def moduleSystem : WeaklyPartitiveSystem V where
  family := by
    classical
    exact Finset.univ.filter fun F : Finset V ↦ F.Nonempty ∧ G.IsModule (F : Set V)
  univ_mem := by
    classical
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.univ_nonempty, by
      simpa only [Finset.coe_univ] using G.isModule_univ⟩
  nonempty_of_mem F hF := by
    classical
    exact (Finset.mem_filter.1 hF).2.1
  singleton_mem v := by
    classical
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_nonempty v, by
      simpa only [Finset.coe_singleton] using G.isModule_singleton v⟩
  inter_mem A B hA hB hov := by
    classical
    have hAm := (Finset.mem_filter.1 hA).2.2
    have hBm := (Finset.mem_filter.1 hB).2.2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (overlaps_iff.1 hov).1, by
      simpa only [Finset.coe_inter] using hAm.inter hBm⟩
  union_mem A B hA hB hov := by
    classical
    have hAm := (Finset.mem_filter.1 hA).2.2
    have hBm := (Finset.mem_filter.1 hB).2.2
    have hov' := overlaps_iff.1 hov
    have hne : ((A : Set V) ∩ (B : Set V)).Nonempty := by
      rcases hov'.1 with ⟨x, hx⟩
      exact ⟨x, Finset.mem_inter.1 hx⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (hov'.1.mono Finset.inter_subset_left).mono Finset.subset_union_left, by
      simpa only [Finset.coe_union] using hAm.union_of_nonempty_inter hBm hne⟩
  sdiff_mem A B hA hB hov := by
    classical
    have hAm := (Finset.mem_filter.1 hA).2.2
    have hBm := (Finset.mem_filter.1 hB).2.2
    have hov' := overlaps_iff.1 hov
    have hdiff : ((B : Set V) \ (A : Set V)).Nonempty := by
      rcases hov'.2.2 with ⟨x, hx⟩
      exact ⟨x, Finset.mem_sdiff.1 hx⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hov'.2.1, by
      simpa only [Finset.coe_sdiff] using hAm.sdiff_of_nonempty_diff hBm hdiff⟩

theorem mem_moduleSystem_iff (F : Finset V) :
    F ∈ G.moduleSystem.family ↔ F.Nonempty ∧ G.IsModule (F : Set V) := by
  classical
  simp [moduleSystem]

theorem isModule_node (N : G.moduleSystem.strongLaminar.Node) : G.IsModule (N.1 : Set V) :=
  ((G.mem_moduleSystem_iff N.1).1
    (G.moduleSystem.isStrong_iff.1 (G.moduleSystem.mem_strongLaminar_iff.1 N.2)).1).2

/-- The quotient edge relation `F` on nodes of the modular decomposition tree `T`: two distinct
sibling children `c₁, c₂` of the same parent node are connected by an arc `c₁ → c₂` iff every
vertex in `c₁` has an arc to every vertex in `c₂`. -/
def quotEdge (c₁ c₂ : G.moduleSystem.strongLaminar.Node) : Prop :=
  c₁ ≠ c₂ ∧
  (∃ p : G.moduleSystem.strongLaminar.Node,
    G.moduleSystem.strongLaminar.laminarTree.IsChild c₁ p ∧
    G.moduleSystem.strongLaminar.laminarTree.IsChild c₂ p) ∧
  (∀ u ∈ c₁.1, ∀ v ∈ c₂.1, G.edge u v)

theorem quotEdge_iff (c₁ c₂ : G.moduleSystem.strongLaminar.Node) :
    G.quotEdge c₁ c₂ ↔
      c₁ ≠ c₂ ∧
      (∃ p : G.moduleSystem.strongLaminar.Node,
        G.moduleSystem.strongLaminar.laminarTree.IsChild c₁ p ∧
        G.moduleSystem.strongLaminar.laminarTree.IsChild c₂ p) ∧
      (∀ u ∈ c₁.1, ∀ v ∈ c₂.1, G.edge u v) := Iff.rfl

theorem quotEdge_ne {c₁ c₂ : G.moduleSystem.strongLaminar.Node} (h : G.quotEdge c₁ c₂) :
    c₁ ≠ c₂ := h.1

theorem quotEdge_edge {c₁ c₂ : G.moduleSystem.strongLaminar.Node} (h : G.quotEdge c₁ c₂)
    {u v : V} (hu : u ∈ c₁.1) (hv : v ∈ c₂.1) : G.edge u v := h.2.2 u hu v hv

/-- Uniformity equivalence: between distinct siblings `c₁, c₂`, `quotEdge c₁ c₂` holds iff there
exists at least one arc from `c₁` to `c₂`. -/
theorem quotEdge_iff_exists (c₁ c₂ : G.moduleSystem.strongLaminar.Node) :
    G.quotEdge c₁ c₂ ↔
      c₁ ≠ c₂ ∧
      (∃ p : G.moduleSystem.strongLaminar.Node,
        G.moduleSystem.strongLaminar.laminarTree.IsChild c₁ p ∧
        G.moduleSystem.strongLaminar.laminarTree.IsChild c₂ p) ∧
      (∃ u ∈ c₁.1, ∃ v ∈ c₂.1, G.edge u v) := by
  refine and_congr_right fun hne ↦ and_congr_right fun ⟨p, hc₁, hc₂⟩ ↦ ?_
  have hdisj : Disjoint (c₁.1 : Set V) (c₂.1 : Set V) :=
    Finset.disjoint_coe.2 (G.moduleSystem.strongLaminar.disjoint_of_isChild_ne hc₁ hc₂ hne)
  constructor
  · intro hall
    obtain ⟨u, hu⟩ := G.moduleSystem.strongLaminar.nonempty_of_mem c₁.1 c₁.2
    obtain ⟨v, hv⟩ := G.moduleSystem.strongLaminar.nonempty_of_mem c₂.1 c₂.2
    exact ⟨u, hu, v, hv, hall u hu v hv⟩
  · rintro ⟨u₀, hu₀, v₀, hv₀, h0⟩ u hu v hv
    exact ((G.isModule_node c₁).edge_uniform (G.isModule_node c₂) hdisj hu₀ hu hv₀ hv).1 h0

/-- The quotient digraph on the children of an inner strong node `N`. -/
def quotDigraph (N : G.moduleSystem.strongLaminar.Node) :
    Digraph (G.moduleSystem.ChildType N) where
  edge c₁ c₂ := G.quotEdge c₁.1 c₂.1
  loopless _ h := h.1 rfl

@[simp] theorem quotDigraph_edge (N : G.moduleSystem.strongLaminar.Node)
    (c₁ c₂ : G.moduleSystem.ChildType N) :
    (G.quotDigraph N).edge c₁ c₂ ↔ G.quotEdge c₁.1 c₂.1 := Iff.rfl

theorem quotDigraph_edge_iff {N : G.moduleSystem.strongLaminar.Node}
    {c₁ c₂ : G.moduleSystem.ChildType N} :
    (G.quotDigraph N).edge c₁ c₂ ↔ c₁ ≠ c₂ ∧ ∀ u ∈ c₁.1.1, ∀ v ∈ c₂.1.1, G.edge u v := by
  simp only [quotDigraph, quotEdge]
  constructor
  · rintro ⟨hne, _, hall⟩
    exact ⟨fun h ↦ hne (congrArg Subtype.val h), hall⟩
  · rintro ⟨hne, hall⟩
    exact ⟨fun h ↦ hne (Subtype.ext h),
      ⟨N, G.moduleSystem.childType_isChild c₁, G.moduleSystem.childType_isChild c₂⟩, hall⟩

/-- Exact characterization of the quotient weakly-partitive system `quotSystem N hN`: it equals the
module system of the quotient digraph `G.quotDigraph N`. -/
theorem mem_quotSystem_iff_isModule {N : G.moduleSystem.strongLaminar.Node}
    (hN : G.moduleSystem.strongLaminar.laminarTree.IsInner N)
    (I : Finset (G.moduleSystem.ChildType N)) :
    I ∈ (G.moduleSystem.quotSystem N hN).family ↔
      I.Nonempty ∧ (G.quotDigraph N).IsModule (I : Set (G.moduleSystem.ChildType N)) := by
  rw [G.moduleSystem.mem_quotSystem_iff hN I, G.mem_moduleSystem_iff]
  have hq : ∀ {d₁ d₂ : G.moduleSystem.ChildType N} {w₁ w₂ : V},
      d₁ ≠ d₂ → w₁ ∈ d₁.1.1 → w₂ ∈ d₂.1.1 →
        ((G.quotDigraph N).edge d₁ d₂ ↔ G.edge w₁ w₂) := fun {d₁ d₂ w₁ w₂} hne hw₁ hw₂ ↦ by
    rw [G.quotDigraph_edge_iff]
    refine ⟨fun h ↦ h.2 _ hw₁ _ hw₂, fun hw ↦ ⟨hne, fun p hp q hq' ↦ ?_⟩⟩
    exact ((G.isModule_node d₁.1).edge_uniform (G.isModule_node d₂.1)
      (Finset.disjoint_coe.2 (G.moduleSystem.children_disjoint hne)) hw₁ hp hw₂ hq').1 hw
  constructor
  · rintro ⟨hIne, _, hmod⟩
    refine ⟨hIne, fun c hc a b ha hb ↦ ?_⟩
    have hca : c ≠ a := fun h ↦ hc (h ▸ ha)
    have hcb : c ≠ b := fun h ↦ hc (h ▸ hb)
    obtain ⟨x, hx⟩ := G.moduleSystem.strongLaminar.nonempty_of_mem c.1.1 c.1.2
    obtain ⟨u, hu⟩ := G.moduleSystem.strongLaminar.nonempty_of_mem a.1.1 a.1.2
    obtain ⟨v, hv⟩ := G.moduleSystem.strongLaminar.nonempty_of_mem b.1.1 b.1.2
    have hxnot : x ∉ (G.moduleSystem.childUnion N I : Set V) := by
      intro hxU
      rcases (G.moduleSystem.mem_childUnion_iff I x).1 (Finset.mem_coe.1 hxU) with ⟨d, hd, hxd⟩
      exact Finset.disjoint_left.1
        (G.moduleSystem.children_disjoint (fun (h : c = d) ↦ hc (h ▸ Finset.mem_coe.2 hd))) hx hxd
    have huU : u ∈ (G.moduleSystem.childUnion N I : Set V) :=
      Finset.mem_coe.2 ((G.moduleSystem.mem_childUnion_iff I u).2 ⟨a, ha, hu⟩)
    have hvU : v ∈ (G.moduleSystem.childUnion N I : Set V) :=
      Finset.mem_coe.2 ((G.moduleSystem.mem_childUnion_iff I v).2 ⟨b, hb, hv⟩)
    rw [hq hca hx hu, hq hcb hx hv, hq hca.symm hu hx, hq hcb.symm hv hx]
    exact hmod hxnot huU hvU
  · rintro ⟨hIne, hqmod⟩
    refine ⟨hIne, ?_, ?_⟩
    · rcases hIne with ⟨c, hcI⟩
      obtain ⟨u, hu⟩ := G.moduleSystem.strongLaminar.nonempty_of_mem c.1.1 c.1.2
      exact ⟨u, (G.moduleSystem.mem_childUnion_iff I u).2 ⟨c, hcI, hu⟩⟩
    · intro x hx u v hu hv
      rcases (G.moduleSystem.mem_childUnion_iff I u).1 (Finset.mem_coe.1 hu) with ⟨a, haI, hua⟩
      rcases (G.moduleSystem.mem_childUnion_iff I v).1 (Finset.mem_coe.1 hv) with ⟨b, hbI, hvb⟩
      by_cases hxN : x ∈ N.1
      · obtain ⟨c, hcN, hxc⟩ := G.moduleSystem.strongLaminar.exists_child_mem hN hxN
        let c' : G.moduleSystem.ChildType N :=
          ⟨c, G.moduleSystem.strongLaminar.laminarTree.mem_children.2 hcN⟩
        have hc'not : c' ∉ (I : Set (G.moduleSystem.ChildType N)) := fun h ↦
          hx (Finset.mem_coe.2 ((G.moduleSystem.mem_childUnion_iff I x).2 ⟨c', h, hxc⟩))
        have hca : c' ≠ a := fun h ↦ hc'not (h ▸ haI)
        have hcb : c' ≠ b := fun h ↦ hc'not (h ▸ hbI)
        rw [← hq hca hxc hua, ← hq hcb hxc hvb, ← hq hca.symm hua hxc, ← hq hcb.symm hvb hxc]
        exact hqmod hc'not haI hbI
      · exact (G.isModule_node N) hxN (G.moduleSystem.childUnion_subset I hu)
          (G.moduleSystem.childUnion_subset I hv)

end ModuleSystem

end Digraph

/-! ### Modular Decomposition Structure `(T, F)` and Exact Reconstruction -/

/-- Relation symbols for a modular decomposition `(T, F)` (`main.tex:228`). -/
inductive ModDecompRelSym : ℕ → Type
  /-- Tree descendant relation `desc(x, y)` of the modular decomposition tree `T`. -/
  | desc : ModDecompRelSym 2
  /-- Directed quotient edge relation `quotEdge(c₁, c₂)` of `F` on sibling children in `T`. -/
  | quotEdge : ModDecompRelSym 2

/-- Extended relational vocabulary `{desc, quotEdge}` for modular decompositions `(T, F)`. -/
@[expose] def modDecompVocab : ExtVocab where
  Rel := ModDecompRelSym
  SetPred := fun _ ↦ PEmpty

namespace Digraph

variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)

/-- The canonical modular decomposition `(T, F)` of a finite nonempty directed graph `G` as a
`{desc, quotEdge}`-structure (`main.tex:228`). -/
@[expose] noncomputable def modularDecompStruct : ExtStructure.{u} modDecompVocab where
  Univ := G.moduleSystem.strongLaminar.Node
  fintypeUniv := inferInstance
  relMap
    | .desc, xs => G.moduleSystem.strongLaminar.laminarTree.desc (xs 0) (xs 1)
    | .quotEdge, xs => G.quotEdge (xs 0) (xs 1)
  setPredMap P := nomatch P

/-- Any two distinct vertices `u ≠ v` split into two distinct children of their least common
ancestor in the modular decomposition tree `T`. -/
theorem exists_lca_children {u v : V} (huv : u ≠ v) :
    ∃ (p c₁ c₂ : G.moduleSystem.strongLaminar.Node),
      G.moduleSystem.strongLaminar.laminarTree.IsChild c₁ p ∧
      G.moduleSystem.strongLaminar.laminarTree.IsChild c₂ p ∧
      c₁ ≠ c₂ ∧ u ∈ c₁.1 ∧ v ∈ c₂.1 := by
  classical
  let L := G.moduleSystem.strongLaminar
  let C : Finset L.Node := Finset.univ.filter fun N : L.Node ↦ u ∈ N.1 ∧ v ∈ N.1
  have hCne : C.Nonempty := ⟨L.laminarTree.root, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Finset.mem_univ u, Finset.mem_univ v⟩⟩
  obtain ⟨p, hpC, hpMin⟩ := Finset.exists_min_image C (fun N : L.Node ↦ N.1.card) hCne
  have hpuv := (Finset.mem_filter.1 hpC).2
  have hpInner : L.laminarTree.IsInner p :=
    L.laminarTree.isInner_iff_exists_properDesc.2
      ⟨L.leafEmb u, L.laminarTree.properDesc_iff.2 ⟨(L.desc_leafEmb_iff u p).2 hpuv.1, fun h ↦ by
        have hp_eq : p.1 = {u} := (congrArg Subtype.val h).symm
        have hvu : v = u := Finset.mem_singleton.1 (hp_eq ▸ hpuv.2)
        exact huv hvu.symm⟩⟩
  obtain ⟨c₁, hc₁p, huc₁⟩ := L.exists_child_mem hpInner hpuv.1
  obtain ⟨c₂, hc₂p, hvc₂⟩ := L.exists_child_mem hpInner hpuv.2
  have hne : c₁ ≠ c₂ := by
    intro heq
    have hvc₁ : v ∈ c₁.1 := heq ▸ hvc₂
    have hc₁C : c₁ ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, huc₁, hvc₁⟩
    have hle : p.1.card ≤ c₁.1.card := hpMin c₁ hc₁C
    have hlt : c₁.1.card < p.1.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.2 ⟨hc₁p.desc, fun h ↦ hc₁p.ne (Subtype.ext h)⟩)
    omega
  exact ⟨p, c₁, c₂, hc₁p, hc₂p, hne, huc₁, hvc₂⟩

/-- Exact reconstruction of `G.edge` from the modular decomposition `(T, F)`: for distinct
vertices `u ≠ v`, `G.edge u v` holds iff their leaves lie below two siblings linked by `quotEdge`.
-/
theorem edge_iff_of_modularDecomp {u v : V} (huv : u ≠ v) :
    G.edge u v ↔
      ∃ c₁ c₂ : G.moduleSystem.strongLaminar.Node,
        G.moduleSystem.strongLaminar.laminarTree.desc
          (G.moduleSystem.strongLaminar.leafEmb u) c₁ ∧
        G.moduleSystem.strongLaminar.laminarTree.desc
          (G.moduleSystem.strongLaminar.leafEmb v) c₂ ∧
        G.quotEdge c₁ c₂ := by
  constructor
  · intro huv_edge
    obtain ⟨p, c₁, c₂, hc₁p, hc₂p, hne, huc₁, hvc₂⟩ := G.exists_lca_children huv
    refine ⟨c₁, c₂, ?_, ?_, (G.quotEdge_iff_exists c₁ c₂).2 ⟨hne, ⟨p, hc₁p, hc₂p⟩,
      ⟨u, huc₁, v, hvc₂, huv_edge⟩⟩⟩
    · exact (G.moduleSystem.strongLaminar.desc_leafEmb_iff u c₁).2 huc₁
    · exact (G.moduleSystem.strongLaminar.desc_leafEmb_iff v c₂).2 hvc₂
  · rintro ⟨c₁, c₂, hd₁, hd₂, _, _, hall⟩
    exact hall u ((G.moduleSystem.strongLaminar.desc_leafEmb_iff u c₁).1 hd₁)
      v ((G.moduleSystem.strongLaminar.desc_leafEmb_iff v c₂).1 hd₂)

end Digraph

/-! ### MSO-Transduction for Modular Decompositions (`cor:graphDecompositions`, Item 1) -/

private def mod_subtypeTopEquiv {L₁ L₂ : ExtVocab} (A : ExtStructure.{u} L₁)
    (I : MSOInterpretation L₁ L₂) (hdom : I.domain = .top) :
    A.Univ ≃ (I.apply A).Univ where
  toFun x := ⟨x, by rw [hdom]; exact (MSOFormula.realize_top A ![x] Fin.elim0).2 trivial⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private theorem mod_realize_congr_vec {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L m n) {v₁ v₂ : Fin m → A.Univ} {V₁ V₂ : Fin n → Set A.Univ}
    (hv : v₁ = v₂) (hV : V₁ = V₂) : φ.Realize A v₁ V₁ ↔ φ.Realize A v₂ V₂ := by
  subst hv; subst hV; rfl

/-- `MSOFormula digraphVocab 0 1` defining nonempty modules `X` of a directed graph. -/
private def moduleSetFormula : MSOFormula digraphVocab 0 1 :=
  .and
    (.ex (.mem 0 0))
    (.all (.imp (.not (.mem 0 0))
      (.all (.imp (.mem 1 0)
        (.all (.imp (.mem 2 0)
          (.and
            (.iff (.rel .edge ![0, 1]) (.rel .edge ![0, 2]))
            (.iff (.rel .edge ![1, 0]) (.rel .edge ![2, 0])))))))))

private theorem realize_moduleSetFormula {V : Type u} [Fintype V] (G : Digraph V) (X : Set V) :
    moduleSetFormula.Realize G.toExtStructure Fin.elim0 ![X] ↔ X.Nonempty ∧ G.IsModule X := by
  have hgen : ∀ (A : ExtStructure.{u} digraphVocab) (Y : Set A.Univ),
      moduleSetFormula.Realize A Fin.elim0 ![Y] ↔
        Y.Nonempty ∧ ∀ ⦃x : A.Univ⦄, x ∉ Y → ∀ ⦃u v : A.Univ⦄, u ∈ Y → v ∈ Y →
          (A.relMap .edge ![x, u] ↔ A.relMap .edge ![x, v]) ∧
          (A.relMap .edge ![u, x] ↔ A.relMap .edge ![v, x]) := fun A Y ↦ by
    simp only [moduleSetFormula, MSOFormula.realize_and, MSOFormula.realize_ex,
      MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_not,
      MSOFormula.realize_iff, MSOFormula.realize_mem]
    have h0 : ∀ x : A.Univ, Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 = x := fun _ ↦ rfl
    have hrel : ∀ (v : Fin 3 → A.Univ) (i j : Fin 3),
        (MSOFormula.rel DigraphRelSym.edge ![i, j] : MSOFormula digraphVocab 3 1).Realize A v
          ![Y] ↔ A.relMap .edge ![v i, v j] := fun v i j ↦ by
      have heq : v ∘ ![i, j] = ![v i, v j] := by funext k; fin_cases k <;> rfl
      change A.relMap .edge (v ∘ ![i, j]) ↔ _; rw [heq]
    have hv0 : ∀ x u v : A.Univ,
        Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ)
          (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x) u) v 0 = x := fun _ _ _ ↦ rfl
    have hv1 : ∀ x u v : A.Univ,
        Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ)
          (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x) u) v 1 = u := fun _ _ _ ↦ rfl
    have hv2 : ∀ x u v : A.Univ,
        Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ)
          (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x) u) v 2 = v := fun _ _ _ ↦ rfl
    have h1 : ∀ x u : A.Univ,
        Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x) u 1 = u :=
      fun _ _ ↦ rfl
    refine and_congr (by simp only [h0, Matrix.cons_val_zero]; rfl) ?_
    constructor
    · intro h x hx u v hu hv
      have hx' := h x hx u hu v hv
      simpa only [hrel, hv0, hv1, hv2, h0, h1] using hx'
    · intro h x hx u hu v hv
      have hx' := h hx hu hv
      simpa only [hrel, hv0, hv1, hv2, h0, h1] using hx'
  exact hgen G.toExtStructure X

/-- Interpretation adding the module set predicate `SET` to a `{E}`-structure. -/
private def addModuleSetInterp : MSOInterpretation digraphVocab (setVocab.sum digraphVocab) where
  domain := .top
  relFormula
    | .inl R => nomatch R
    | .inr .edge => .rel .edge _root_.id
  setPredFormula
    | .inl .set => moduleSetFormula
    | .inr P => nomatch P

/-- Helper formula `isChild(i, j)` in `(setVocab ⊕ digraphVocab) ⊕ partitiveTreeLeaderVocab`. -/
private def mdIsChild (i j : Fin 3) :
    MSOFormula ((setVocab.sum digraphVocab).sum partitiveTreeLeaderVocab) 3 0 :=
  .and (.and (.rel (.inr .desc) ![i, j]) (.not (.eq i j)))
    (.all (.imp (.and (.rel (.inr .desc) ![i.castSucc, 3])
      (.rel (.inr .desc) ![3, j.castSucc]))
      (.or (.eq 3 i.castSucc) (.eq 3 j.castSucc))))

/-- Formula defining `quotEdge(x₀, x₁)` in `(setVocab ⊕ digraphVocab) ⊕ partitiveTreeLeaderVocab`.
-/
private def mdQuotEdgeFormula :
    MSOFormula ((setVocab.sum digraphVocab).sum partitiveTreeLeaderVocab) 2 0 :=
  .and (.not (.eq 0 1))
    (.and
      (.ex (.and (mdIsChild 0 2) (mdIsChild 1 2)))
      (.ex (.ex
        (.and (.rel (.inr .desc) ![2, 0])
          (.and (.rel (.inr .desc) ![3, 1])
            (.rel (.inl (.inr .edge)) ![2, 3]))))))

private theorem realize_mdQuotEdgeFormula
    (D : ExtStructure.{u} ((setVocab.sum digraphVocab).sum partitiveTreeLeaderVocab))
    (x₀ x₁ : D.Univ) :
    mdQuotEdgeFormula.Realize D ![x₀, x₁] Fin.elim0 ↔
      x₀ ≠ x₁ ∧
      (∃ p : D.Univ,
        (D.relMap (.inr .desc) ![x₀, p] ∧ x₀ ≠ p ∧
          ∀ z : D.Univ, D.relMap (.inr .desc) ![x₀, z] ∧ D.relMap (.inr .desc) ![z, p] →
            z = x₀ ∨ z = p) ∧
        (D.relMap (.inr .desc) ![x₁, p] ∧ x₁ ≠ p ∧
          ∀ z : D.Univ, D.relMap (.inr .desc) ![x₁, z] ∧ D.relMap (.inr .desc) ![z, p] →
            z = x₁ ∨ z = p)) ∧
      (∃ u v : D.Univ,
        D.relMap (.inr .desc) ![u, x₀] ∧ D.relMap (.inr .desc) ![v, x₁] ∧
        D.relMap (.inl (.inr .edge)) ![u, v]) := by
  simp only [mdQuotEdgeFormula, MSOFormula.realize_and, MSOFormula.realize_not,
    MSOFormula.realize_eq, MSOFormula.realize_ex]
  have hpair : ∀ {m : ℕ} (v : Fin m → D.Univ) (i j : Fin m), v ∘ ![i, j] = ![v i, v j] :=
    fun v i j ↦ by funext k; fin_cases k <;> rfl
  have hrel : ∀ {m : ℕ} (R : ((setVocab.sum digraphVocab).sum partitiveTreeLeaderVocab).Rel 2)
      (i j : Fin m) (v : Fin m → D.Univ),
      (MSOFormula.rel R ![i, j]).Realize D v Fin.elim0 ↔ D.relMap R ![v i, v j] := fun R i j v ↦
    (MSOFormula.realize_rel D R ![i, j] v Fin.elim0).trans (by rw [hpair])
  refine and_congr Iff.rfl (and_congr (exists_congr fun p ↦ ?_)
    (exists_congr fun u ↦ exists_congr fun v ↦ ?_))
  · let v : Fin 3 → D.Univ := Fin.snoc ![x₀, x₁] p
    have hc : ∀ (i j : Fin 3), (mdIsChild i j).Realize D v Fin.elim0 ↔
        (D.relMap (.inr .desc) ![v i, v j] ∧ v i ≠ v j ∧
          ∀ z : D.Univ, D.relMap (.inr .desc) ![v i, z] ∧
            D.relMap (.inr .desc) ![z, v j] → z = v i ∨ z = v j) := fun i j ↦ by
      simp only [mdIsChild, MSOFormula.realize_and, MSOFormula.realize_not, MSOFormula.realize_eq,
        MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_or, and_assoc]
      refine and_congr (hrel ..) (and_congr Iff.rfl (forall_congr' fun a ↦ ?_))
      have h3 : Fin.snoc (α := fun _ ↦ D.Univ) v a 3 = a := rfl
      refine imp_congr (and_congr ((hrel ..).trans ?_) ((hrel ..).trans ?_)) ?_
      · simp only [Fin.snoc_castSucc, h3]
      · simp only [Fin.snoc_castSucc, h3]
      · simp only [Fin.snoc_castSucc, h3]
    exact and_congr (hc 0 2) (hc 1 2)
  · exact and_congr (hrel ..) (and_congr (hrel ..) (hrel ..))

private def projectToModDecompInterp :
    MSOInterpretation ((setVocab.sum digraphVocab).sum partitiveTreeLeaderVocab) modDecompVocab
    where
  domain := .top
  relFormula
    | .desc => .rel (.inr .desc) _root_.id
    | .quotEdge => mdQuotEdgeFormula
  setPredFormula P := nomatch P

/-- Non-deterministic counting-free `MSO`-transduction `τ₁` from `{E}` to `{desc, quotEdge}`
mapping any finite nonempty directed (or undirected) graph `G` to its canonical modular
decomposition `(T, F)` (`\label{cor:graphDecompositions}`, Item 1, `main.tex:228`). -/
def modularDecompTransduction : MSOTransduction digraphVocab modDecompVocab :=
  (MSOTransduction.single (.interpretation addModuleSetInterp)).comp
    ((partitiveOverlayWithLeaderTransduction digraphVocab).comp
      (.single (.interpretation projectToModDecompInterp)))

/-- **Corollary** (`\label{cor:graphDecompositions}`, Item 1, `main.tex:228`):
`modularDecompTransduction` maps every finite nonempty directed graph `G` to a nonempty set of
outputs, every one of which is isomorphic to the canonical modular decomposition `(T, F)` of `G`
(completely recovering `G` via `Digraph.edge_iff_of_modularDecomp`). -/
theorem cor_graphDecompositions_modular {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) :
    (∃ C, modularDecompTransduction.Relates G.toExtStructure C) ∧
    (∀ C, modularDecompTransduction.Relates G.toExtStructure C →
      Nonempty (ExtIso G.modularDecompStruct C)) := by
  classical
  let A₁ := addModuleSetInterp.apply G.toExtStructure
  let e₁ : V ≃ A₁.Univ := mod_subtypeTopEquiv G.toExtStructure addModuleSetInterp rfl
  let _ : DecidableEq A₁.Univ := e₁.symm.decidableEq
  let S := G.moduleSystem
  let S₁ := S.mapEquiv e₁
  have hS₁ : ∀ X : Set A₁.Univ, A₁.setPredMap (.inl .set) ![X] ↔
      ∃ F ∈ S₁.family, (F : Set A₁.Univ) = X := by
    intro X
    change moduleSetFormula.Realize G.toExtStructure Fin.elim0
      (fun i ↦ Subtype.val '' (![X] i)) ↔ _
    have hV : (fun i : Fin 1 ↦ Subtype.val '' (![X] i)) = ![Subtype.val '' X] := by
      funext i; fin_cases i; rfl
    refine (mod_realize_congr_vec G.toExtStructure moduleSetFormula rfl hV).trans
      ((realize_moduleSetFormula G (Subtype.val '' X)).trans ?_)
    constructor
    · rintro ⟨hne, hmod⟩
      let Gfin : Finset V := Finset.univ.filter fun u ↦ u ∈ Subtype.val '' X
      have hGcoe : (Gfin : Set V) = Subtype.val '' X := by
        ext u; simp only [Gfin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      have hGne : Gfin.Nonempty := by
        rcases hne with ⟨u, hu⟩; exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩⟩
      have hGmem : Gfin ∈ S.family := (G.mem_moduleSystem_iff Gfin).2 ⟨hGne, hGcoe.symm ▸ hmod⟩
      refine ⟨Gfin.map e₁.toEmbedding, (S.map_mem_mapEquiv_iff e₁ Gfin).2 hGmem, ?_⟩
      ext x; simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨u, hu, hux⟩
        rcases (hGcoe ▸ Finset.mem_coe.2 hu : u ∈ Subtype.val '' X) with ⟨y, hy, hyu⟩
        exact (Subtype.ext (hyu.trans (congrArg Subtype.val hux))) ▸ hy
      · intro hx; exact ⟨x.1, Finset.mem_coe.1 (hGcoe.symm ▸ ⟨x, hx, rfl⟩), rfl⟩
    · rintro ⟨F, hF, rfl⟩
      rcases (S.mem_mapEquiv_iff e₁ F).1 hF with ⟨Gfin, hGfin, rfl⟩
      have hGm := (G.mem_moduleSystem_iff Gfin).1 hGfin
      have hval : Subtype.val '' ((Gfin.map e₁.toEmbedding : Finset A₁.Univ) : Set A₁.Univ) =
          (Gfin : Set V) := by
        ext u; simp only [Finset.coe_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hvu⟩ ↦ hvu ▸ hv, fun hu ↦ ⟨e₁ u, ⟨u, hu, rfl⟩, rfl⟩⟩
      exact hval.symm ▸ ⟨Finset.coe_nonempty.2 hGm.1, hGm.2⟩
  have hspec := partitiveOverlayWithLeader_spec A₁ S₁ hS₁
  constructor
  · rcases hspec.1 with ⟨B₁, hB₁⟩
    refine ⟨projectToModDecompInterp.apply B₁, ?_⟩
    rw [modularDecompTransduction, MSOTransduction.relates_comp]
    refine ⟨A₁, (MSOTransduction.relates_single _ _ _).2
      ((AtomicTransduction.relates_interpretation _ _ _).2 rfl), ?_⟩
    rw [MSOTransduction.relates_comp]
    exact ⟨B₁, hB₁, (MSOTransduction.relates_single _ _ _).2
      ((AtomicTransduction.relates_interpretation _ _ _).2 rfl)⟩
  · intro C hrel
    rw [modularDecompTransduction, MSOTransduction.relates_comp] at hrel
    rcases hrel with ⟨A', hA', hrest⟩
    simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hA'
    subst hA'
    rw [MSOTransduction.relates_comp] at hrest
    rcases hrest with ⟨B₁, hB₁, hC⟩
    simp only [MSOTransduction.relates_single, AtomicTransduction.relates_interpretation] at hC
    subst hC
    rcases hspec.2 B₁ hB₁ with ⟨lt₁, lead₁, _, _, _, ⟨eIso⟩⟩
    let nodeEquiv : S.strongLaminar.Node ≃ S₁.strongLaminar.Node := S.mapEquivNode e₁
    let eTop := mod_subtypeTopEquiv B₁ projectToModDecompInterp rfl
    let D₁ := A₁.overlay (S₁.partitiveTreeWithLeaderStruct lt₁ lead₁) S₁.strongLaminar.leafEmb
    have hleaf_comm : ∀ u : V, nodeEquiv (S.strongLaminar.leafEmb u) =
        S₁.strongLaminar.leafEmb (e₁ u) := fun u ↦ S.mapEquiv_leafEmb e₁ u
    refine ⟨{
      toEquiv := (nodeEquiv.trans eIso.toEquiv).trans eTop
      map_rel := fun R xs ↦ by
        cases R with
        | desc =>
          exact (eIso.map_rel (.inr .desc) (fun i ↦ nodeEquiv (xs i))).trans
            (S.mapEquiv_desc_iff e₁ (xs 0) (xs 1))
        | quotEdge =>
          change mdQuotEdgeFormula.Realize B₁
            (fun i ↦ eIso.toEquiv (nodeEquiv (xs i))) Fin.elim0 ↔
              G.quotEdge (xs 0) (xs 1)
          have hvec : (fun i : Fin 2 ↦ nodeEquiv (xs i)) = ![nodeEquiv (xs 0), nodeEquiv (xs 1)] :=
            by funext i; fin_cases i <;> rfl
          have hreal : mdQuotEdgeFormula.Realize B₁
              (fun i ↦ eIso.toEquiv (nodeEquiv (xs i))) Fin.elim0 ↔
              mdQuotEdgeFormula.Realize D₁ ![nodeEquiv (xs 0), nodeEquiv (xs 1)] Fin.elim0 := by
            have h0 := MSOFormula.realize_iff_of_iso eIso mdQuotEdgeFormula
              (fun i ↦ nodeEquiv (xs i)) Fin.elim0
            have hE : (fun i : Fin 0 ↦ eIso.toEquiv '' Fin.elim0 i) = Fin.elim0 := by
              funext i; exact i.elim0
            rw [hE] at h0
            exact h0.trans (mod_realize_congr_vec D₁ mdQuotEdgeFormula hvec rfl)
          refine hreal.trans ((realize_mdQuotEdgeFormula D₁ (nodeEquiv (xs 0))
            (nodeEquiv (xs 1))).trans ?_)
          rw [G.quotEdge_iff_exists (xs 0) (xs 1)]
          have hne_iff : nodeEquiv (xs 0) ≠ nodeEquiv (xs 1) ↔ xs 0 ≠ xs 1 :=
            nodeEquiv.injective.ne_iff
          refine and_congr hne_iff (and_congr ?_ ?_)
          · constructor
            · rintro ⟨p₁, ⟨h0p, h0ne, h0m⟩, ⟨h1p, h1ne, h1m⟩⟩
              obtain ⟨p, rfl⟩ := nodeEquiv.surjective p₁
              have hc : ∀ {x : S.strongLaminar.Node},
                  S₁.strongLaminar.laminarTree.desc (nodeEquiv x) (nodeEquiv p) →
                  nodeEquiv x ≠ nodeEquiv p →
                  (∀ z : S₁.strongLaminar.Node,
                    S₁.strongLaminar.laminarTree.desc (nodeEquiv x) z ∧
                    S₁.strongLaminar.laminarTree.desc z (nodeEquiv p) →
                      z = nodeEquiv x ∨ z = nodeEquiv p) →
                  S.strongLaminar.laminarTree.IsChild x p := fun {x} hd hne' hm ↦
                (S.mapEquiv_isChild_iff e₁ x p).1
                  ((S₁.strongLaminar.laminarTree.isChild_iff).2
                    ⟨hne', hd, fun z hxz hzp ↦ hm z ⟨hxz, hzp⟩⟩)
              exact ⟨p, hc h0p h0ne h0m, hc h1p h1ne h1m⟩
            · rintro ⟨p, hc0, hc1⟩
              have hc0' := (S.mapEquiv_isChild_iff e₁ (xs 0) p).2 hc0
              have hc1' := (S.mapEquiv_isChild_iff e₁ (xs 1) p).2 hc1
              exact ⟨nodeEquiv p,
                ⟨hc0'.desc, hc0'.ne, fun z ⟨hz1, hz2⟩ ↦ hc0'.between hz1 hz2⟩,
                ⟨hc1'.desc, hc1'.ne, fun z ⟨hz1, hz2⟩ ↦ hc1'.between hz1 hz2⟩⟩
          · have hmem_of_desc : ∀ (y : A₁.Univ) (N : S.strongLaminar.Node),
                S₁.strongLaminar.laminarTree.desc (S₁.strongLaminar.leafEmb y) (nodeEquiv N) →
                  e₁.symm y ∈ N.1 := fun y N hsub ↦ by
              have hsub' : S₁.strongLaminar.laminarTree.desc
                  (nodeEquiv (S.strongLaminar.leafEmb (e₁.symm y))) (nodeEquiv N) := by
                rw [hleaf_comm (e₁.symm y), e₁.apply_symm_apply]; exact hsub
              exact (S.strongLaminar.desc_leafEmb_iff _ _).1 ((S.mapEquiv_desc_iff e₁ _ _).1 hsub')
            constructor
            · rintro ⟨u₁, v₁, hu1, hv1, ys, hys, hedge⟩
              have hu1_eq : u₁ = S₁.strongLaminar.leafEmb (ys 0) := (congr_fun hys 0).symm
              have hv1_eq : v₁ = S₁.strongLaminar.leafEmb (ys 1) := (congr_fun hys 1).symm
              have hu1' : S₁.strongLaminar.laminarTree.desc
                  (S₁.strongLaminar.leafEmb (ys 0)) (nodeEquiv (xs 0)) := hu1_eq ▸ hu1
              have hv1' : S₁.strongLaminar.laminarTree.desc
                  (S₁.strongLaminar.leafEmb (ys 1)) (nodeEquiv (xs 1)) := hv1_eq ▸ hv1
              exact ⟨e₁.symm (ys 0), hmem_of_desc (ys 0) (xs 0) hu1',
                e₁.symm (ys 1), hmem_of_desc (ys 1) (xs 1) hv1', hedge⟩
            · rintro ⟨u, hu, v, hv, huv⟩
              refine ⟨S₁.strongLaminar.leafEmb (e₁ u), S₁.strongLaminar.leafEmb (e₁ v), ?_, ?_,
                ![e₁ u, e₁ v], ?_, huv⟩
              · change S₁.strongLaminar.laminarTree.desc _ (nodeEquiv (xs 0))
                rw [← hleaf_comm u]
                exact (S.mapEquiv_desc_iff e₁ _ _).2 ((S.strongLaminar.desc_leafEmb_iff u _).2 hu)
              · change S₁.strongLaminar.laminarTree.desc _ (nodeEquiv (xs 1))
                rw [← hleaf_comm v]
                exact (S.mapEquiv_desc_iff e₁ _ _).2 ((S.strongLaminar.desc_leafEmb_iff v _).2 hv)
              · funext i; fin_cases i <;> rfl
      map_setPred := fun P _ ↦ nomatch P }⟩

/-- Undirected specialization of Item 1 of Corollary `cor:graphDecompositions` (`main.tex:228`). -/
theorem cor_graphDecompositions_modular_simple {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    (∃ C, modularDecompTransduction.Relates (simpleGraphExtStructure G) C) ∧
    (∀ C, modularDecompTransduction.Relates (simpleGraphExtStructure G) C →
      Nonempty (ExtIso (Digraph.ofSimpleGraph G).modularDecompStruct C)) :=
  cor_graphDecompositions_modular (Digraph.ofSimpleGraph G)

end Papers.arxiv_2512_02617
