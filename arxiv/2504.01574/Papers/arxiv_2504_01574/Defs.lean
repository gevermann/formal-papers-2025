module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, Benoît Groz, "Cutwidth
   Bounds via Vertex Partitions", arXiv:2504.01574, https://arxiv.org/abs/2504.01574. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Relation
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Count
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.RelClasses
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Cutwidth Bounds via Vertex Partitions

This module defines loopless undirected and directed multigraphs, cuts, linear orderings,
cutwidth, multiedge-subdivisions, vertex partitionings (`Finpartition`), quotient multigraphs,
strongly connected components (SCCs), and condensation multigraphs, following Section 2
(`sec:prelim`, `main.tex:202-440`) of Antoine Amarilli and Benoît Groz,
*Cutwidth Bounds via Vertex Partitions* (`arXiv:2504.01574`).

## Main definitions

* `UndirectedMultigraph`, `UndirectedMultigraph.IsSimple`, `UndirectedMultigraph.induce`,
  `UndirectedMultigraph.map`, `UndirectedMultigraph.quotient`, `UndirectedMultigraph.subdivide`
* `edgeCrosses`, `UndirectedMultigraph.cutSize`, `IsCutRespecting`, `reverseOrder`,
  `UndirectedMultigraph.orderCutwidth`, `UndirectedMultigraph.cutwidth`
* `DirectedMultigraph`, `DirectedMultigraph.IsSimple`, `DirectedMultigraph.IsOriented`,
  `DirectedMultigraph.ofDigraph`, `DirectedMultigraph.underlying`, `DirectedMultigraph.cutwidth`,
  `DirectedMultigraph.Reachable`, `DirectedMultigraph.sccSetoid`,
  `DirectedMultigraph.sccPartition`, `DirectedMultigraph.condensation`,
  `DirectedMultigraph.maxSccCutwidth`

## Main results

* `UndirectedMultigraph.orderCutwidth_reverseOrder`: reversing an ordering preserves its cutwidth.
* `UndirectedMultigraph.cutwidth_mono`, `UndirectedMultigraph.cutwidth_induce_le`: cutwidth is
  monotone under taking subgraphs and induced subgraphs.
* `UndirectedMultigraph.cutwidth_map_eq`: injective vertex relabelings (and adding isolated
  vertices) preserve cutwidth.
* `DirectedMultigraph.underlying_quotient`, `DirectedMultigraph.condensation_isAcyclic`:
  the underlying undirected multigraph of a quotient is the quotient of the underlying multigraph,
  and the SCC condensation multigraph is directed acyclic.
-/

public section

namespace Papers.arxiv_2504_01574

/-! ### Undirected multigraphs -/

/-- A loopless undirected multigraph on vertex type `V`, represented by a multiset of unordered
pairs of distinct vertices (Section 2, `main.tex:229-233`). -/
@[ext]
structure UndirectedMultigraph (V : Type*) where
  /-- The multiset of undirected edges. -/
  edges : Multiset (Sym2 V)
  /-- Self-loops are disallowed. -/
  loopless : ∀ e ∈ edges, ¬ e.IsDiag

namespace UndirectedMultigraph

variable {V W : Type*}

/-- The edgeless undirected multigraph on vertex type `V`. -/
def empty (V : Type*) : UndirectedMultigraph V where
  edges := 0
  loopless _ h := nomatch h

/-- The edge multiset of `empty V` is `0`. -/
@[simp]
theorem empty_edges (V : Type*) : (empty V).edges = 0 := by
  rfl

/-- An undirected multigraph is simple when every edge has multiplicity at most `1`
(`main.tex:208-210`). -/
def IsSimple (G : UndirectedMultigraph V) : Prop :=
  G.edges.Nodup

/-- Characterization of `IsSimple` via `Multiset.Nodup`. -/
theorem isSimple_iff_nodup (G : UndirectedMultigraph V) :
    G.IsSimple ↔ G.edges.Nodup :=
  Iff.rfl

/-- The multiplicity of the unordered pair `{u, v}` in `G`. -/
noncomputable def edgeMultiplicity (G : UndirectedMultigraph V) (u v : V) : ℕ := by
  classical exact G.edges.count s(u, v)

/-- `Multiset.replicate m s(u, v) ≤ G.edges` iff `m ≤ G.edgeMultiplicity u v`. -/
theorem replicate_le_edges_iff_le_edgeMultiplicity (G : UndirectedMultigraph V) (u v : V)
    (m : ℕ) : Multiset.replicate m s(u, v) ≤ G.edges ↔ m ≤ G.edgeMultiplicity u v := by
  classical
  exact Multiset.le_count_iff_replicate_le.symm

/-- Multiplicity is symmetric in its endpoints. -/
theorem edgeMultiplicity_comm (G : UndirectedMultigraph V) (u v : V) :
    G.edgeMultiplicity u v = G.edgeMultiplicity v u := by
  classical
  simp [edgeMultiplicity, Sym2.eq_swap]

/-- An undirected multigraph is simple iff every pair of vertices has multiplicity at most `1`. -/
theorem isSimple_iff_edgeMultiplicity_le_one (G : UndirectedMultigraph V) :
    G.IsSimple ↔ ∀ u v : V, G.edgeMultiplicity u v ≤ 1 := by
  classical
  simp only [IsSimple, edgeMultiplicity, Multiset.nodup_iff_count_le_one, Sym2.forall]

/-- Convert a finite Mathlib `SimpleGraph V` into a loopless simple `UndirectedMultigraph V`. -/
noncomputable def ofSimpleGraph [Fintype V] (G : SimpleGraph V) : UndirectedMultigraph V where
  edges := by classical exact G.edgeFinset.val
  loopless e he := by
    classical
    have hmem : e ∈ G.edgeSet := by simpa [SimpleGraph.mem_edgeFinset] using he
    exact G.not_isDiag_of_mem_edgeSet hmem

/-- `ofSimpleGraph G` is always simple. -/
theorem ofSimpleGraph_isSimple [Fintype V] (G : SimpleGraph V) :
    (ofSimpleGraph G).IsSimple := by
  classical
  exact G.edgeFinset.nodup

/-- Disjoint multiset union of two undirected multigraphs on the same vertex type. -/
def add (G₁ G₂ : UndirectedMultigraph V) : UndirectedMultigraph V where
  edges := G₁.edges + G₂.edges
  loopless e he := by
    rcases Multiset.mem_add.mp he with h | h
    · exact G₁.loopless e h
    · exact G₂.loopless e h

/-- The edge multiset of `G₁.add G₂`. -/
@[simp]
theorem add_edges (G₁ G₂ : UndirectedMultigraph V) :
    (G₁.add G₂).edges = G₁.edges + G₂.edges := by
  rfl

/-- The subgraph induced by a subset `C ⊆ V` keeps all edges with both endpoints in `C`
(`main.tex:384-388`). -/
noncomputable def induce (G : UndirectedMultigraph V) (C : Set V) : UndirectedMultigraph V where
  edges := by classical exact G.edges.filter fun e ↦ ∀ v ∈ e, v ∈ C
  loopless e he := by
    classical
    exact G.loopless e (Multiset.mem_of_mem_filter he)

/-- Membership in the edge multiset of an induced subgraph. -/
theorem mem_induce_edges_iff (G : UndirectedMultigraph V) (C : Set V) {e : Sym2 V} :
    e ∈ (G.induce C).edges ↔ e ∈ G.edges ∧ ∀ v ∈ e, v ∈ C := by
  classical
  simp [induce]

/-- Explicit edge multiset of `G.induce C` for any decidable predicate instance. -/
theorem induce_edges (G : UndirectedMultigraph V) (C : Set V)
    [DecidablePred fun e : Sym2 V ↦ ∀ v ∈ e, v ∈ C] :
    (G.induce C).edges = G.edges.filter fun e ↦ ∀ v ∈ e, v ∈ C := by
  classical
  simp only [induce]
  congr 1

/-- Every induced subgraph is a subgraph of `G`. -/
theorem induce_edges_le (G : UndirectedMultigraph V) (C : Set V) :
    (G.induce C).edges ≤ G.edges := by
  classical
  exact Multiset.filter_le _ _

/-- Push forward an undirected multigraph along an injective vertex map `f : V ↪ W`. -/
def map (G : UndirectedMultigraph V) (f : V ↪ W) : UndirectedMultigraph W where
  edges := G.edges.map (Sym2.map f)
  loopless e he := by
    rcases Multiset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    rw [Sym2.isDiag_map f.injective]
    exact G.loopless e₀ he₀

/-- The edge multiset of `G.map f`. -/
@[simp]
theorem map_edges (G : UndirectedMultigraph V) (f : V ↪ W) :
    (G.map f).edges = G.edges.map (Sym2.map f) := by
  rfl

/-- The sub-multiset of edges of `G` with one endpoint in `X` and the other in `Y`
(`main.tex:550`). -/
noncomputable def edgesBetween (G : UndirectedMultigraph V) (X Y : Set V) : Multiset (Sym2 V) := by
  classical exact G.edges.filter fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)

/-- Membership in `edgesBetween G X Y`. -/
theorem mem_edgesBetween_iff (G : UndirectedMultigraph V) (X Y : Set V) {e : Sym2 V} :
    e ∈ G.edgesBetween X Y ↔ e ∈ G.edges ∧ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v) := by
  classical
  simp [edgesBetween]

/-- `edgesBetween` is symmetric in `X` and `Y`. -/
theorem edgesBetween_comm (G : UndirectedMultigraph V) (X Y : Set V) :
    G.edgesBetween X Y = G.edgesBetween Y X := by
  classical
  simp only [edgesBetween]
  congr 1
  funext e
  apply propext
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
  · rintro ⟨v, hv, u, hu, rfl⟩
    exact ⟨u, hu, v, hv, Sym2.eq_swap⟩

/-- `edgesBetween` is monotone in both endpoint sets. -/
theorem edgesBetween_le_of_subset (G : UndirectedMultigraph V) {X₁ X₂ Y₁ Y₂ : Set V}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    G.edgesBetween X₁ Y₁ ≤ G.edgesBetween X₂ Y₂ := by
  classical
  refine Multiset.le_iff_count.mpr fun e ↦ ?_
  by_cases h1 : ∃ u ∈ X₁, ∃ v ∈ Y₁, e = s(u, v)
  · have h2 : ∃ u ∈ X₂, ∃ v ∈ Y₂, e = s(u, v) := by
      rcases h1 with ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, hX hu, v, hY hv, rfl⟩
    simp [edgesBetween, h1, h2]
  · simp [edgesBetween, h1]

/-- `edgesBetween` with an empty side is empty. -/
@[simp]
theorem edgesBetween_empty_left (G : UndirectedMultigraph V) (Y : Set V) :
    G.edgesBetween ∅ Y = 0 := by
  classical
  simp [edgesBetween]

/-- `edgesBetween` with an empty right side is empty. -/
@[simp]
theorem edgesBetween_empty_right (G : UndirectedMultigraph V) (X : Set V) :
    G.edgesBetween X ∅ = 0 := by
  classical
  simp [edgesBetween]

/-- When `Y₁` and `Y₂` are disjoint and `X` is disjoint from `Y₂`, `edgesBetween G X (Y₁ ∪ Y₂)`
splits additively into `edgesBetween G X Y₁ + edgesBetween G X Y₂`. -/
theorem edgesBetween_union_right (G : UndirectedMultigraph V) {X Y₁ Y₂ : Set V}
    (hX₂ : Disjoint X Y₂) (hY : Disjoint Y₁ Y₂) :
    G.edgesBetween X (Y₁ ∪ Y₂) = G.edgesBetween X Y₁ + G.edgesBetween X Y₂ := by
  classical
  refine Multiset.ext.mpr fun e ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    simp only [edgesBetween, Multiset.count_add, Multiset.count_filter]
    have hdisj : ¬ ((∃ u ∈ X, ∃ v ∈ Y₁, s(a, b) = s(u, v)) ∧
        (∃ u ∈ X, ∃ v ∈ Y₂, s(a, b) = s(u, v))) := by
      rintro ⟨⟨u₁, hu₁, v₁, hv₁, h₁⟩, ⟨u₂, hu₂, v₂, hv₂, h₂⟩⟩
      have heq := h₁.symm.trans h₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Set.disjoint_left.mp hY hv₁ hv₂
      · exact Set.disjoint_left.mp hX₂ hu₁ hv₂
    have hor : (∃ u ∈ X, ∃ v ∈ Y₁ ∪ Y₂, s(a, b) = s(u, v)) ↔
        (∃ u ∈ X, ∃ v ∈ Y₁, s(a, b) = s(u, v)) ∨ (∃ u ∈ X, ∃ v ∈ Y₂, s(a, b) = s(u, v)) := by
      constructor
      · rintro ⟨u, hu, v, hv | hv, h⟩
        · exact Or.inl ⟨u, hu, v, hv, h⟩
        · exact Or.inr ⟨u, hu, v, hv, h⟩
      · rintro (⟨u, hu, v, hv, h⟩ | ⟨u, hu, v, hv, h⟩)
        · exact ⟨u, hu, v, Or.inl hv, h⟩
        · exact ⟨u, hu, v, Or.inr hv, h⟩
    by_cases h1 : ∃ u ∈ X, ∃ v ∈ Y₁, s(a, b) = s(u, v)
    · have h2 : ¬ ∃ u ∈ X, ∃ v ∈ Y₂, s(a, b) = s(u, v) := fun h2 ↦ hdisj ⟨h1, h2⟩
      have h12 : ∃ u ∈ X, ∃ v ∈ Y₁ ∪ Y₂, s(a, b) = s(u, v) := hor.mpr (Or.inl h1)
      simp only [h12, h1, h2, ↓reduceIte, add_zero]
    · by_cases h2 : ∃ u ∈ X, ∃ v ∈ Y₂, s(a, b) = s(u, v)
      · have h12 : ∃ u ∈ X, ∃ v ∈ Y₁ ∪ Y₂, s(a, b) = s(u, v) := hor.mpr (Or.inr h2)
        simp only [h12, h1, h2, ↓reduceIte, zero_add]
      · have h12 : ¬ ∃ u ∈ X, ∃ v ∈ Y₁ ∪ Y₂, s(a, b) = s(u, v) := fun h ↦ by
          rcases hor.mp h with h' | h'
          · exact h1 h'
          · exact h2 h'
        simp only [h12, h1, h2, ↓reduceIte, add_zero]

/-- Additive splitting of `edgesBetween` on the left when endpoint sets are disjoint. -/
theorem edgesBetween_union_left (G : UndirectedMultigraph V) {X₁ X₂ Y : Set V}
    (h₂Y : Disjoint X₂ Y) (hX : Disjoint X₁ X₂) :
    G.edgesBetween (X₁ ∪ X₂) Y = G.edgesBetween X₁ Y + G.edgesBetween X₂ Y := by
  rw [edgesBetween_comm, edgesBetween_union_right G h₂Y.symm hX,
    edgesBetween_comm, edgesBetween_comm G Y X₂]

/-- The class map `φ_P : V → P.parts` sending each vertex to its block in a finite vertex
partition `P` (`main.tex:397-398`). -/
def partOf [Fintype V] [DecidableEq V] (P : Finpartition (Finset.univ : Finset V)) (v : V) :
    P.parts :=
  ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩

/-- The underlying `Finset V` of `partOf P v` is `P.part v`. -/
@[simp]
theorem partOf_val [Fintype V] [DecidableEq V] (P : Finpartition (Finset.univ : Finset V)) (v : V) :
    (partOf P v).1 = P.part v := by
  rfl

/-- `v` always belongs to its own partition class `partOf P v`. -/
theorem mem_partOf_self [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (v : V) :
    v ∈ (partOf P v).1 :=
  P.mem_part_self.mpr (Finset.mem_univ v)

/-- `partOf P v = C` iff `v ∈ C.1`. -/
theorem partOf_eq_iff [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {v : V} {C : P.parts} :
    partOf P v = C ↔ v ∈ C.1 := by
  rw [Subtype.ext_iff]
  exact P.part_eq_iff_mem C.2

/-- The quotient multigraph `G / P` obtained by merging each class of `P` into a single vertex
and retaining external edges with their multiplicities (`main.tex:398-402`). -/
noncomputable def quotient [Fintype V] [DecidableEq V] (G : UndirectedMultigraph V)
    (P : Finpartition (Finset.univ : Finset V)) : UndirectedMultigraph P.parts where
  edges := by
    classical
    exact (G.edges.filter fun e ↦ ¬ (e.map (partOf P)).IsDiag).map (Sym2.map (partOf P))
  loopless e he := by
    classical
    rcases Multiset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    exact (Multiset.mem_filter.mp he₀).2

/-- Explicit edge multiset of `G.quotient P`. -/
theorem quotient_edges [Fintype V] [DecidableEq V] (G : UndirectedMultigraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    (G.quotient P).edges =
      (G.edges.filter fun e ↦ ¬ (e.map (partOf P)).IsDiag).map (Sym2.map (partOf P)) := by
  classical
  simp only [quotient]

/-- A multiedge-subdivision of `G` replacing `m` occurrences of `{u, v}` by `m` length-2 paths
through a fresh vertex `none : Option V` (`main.tex:279-294`). -/
noncomputable def subdivide (G : UndirectedMultigraph V) (u v : V) (m : ℕ)
    (_hm : m ≤ G.edgeMultiplicity u v) : UndirectedMultigraph (Option V) where
  edges := by
    classical
    exact (G.edges - Multiset.replicate m s(u, v)).map (Sym2.map some) +
      Multiset.replicate m s(some u, none) + Multiset.replicate m s(some v, none)
  loopless e he := by
    classical
    rcases Multiset.mem_add.mp he with h1 | h2
    · rcases Multiset.mem_add.mp h1 with h1a | h1b
      · rcases Multiset.mem_map.mp h1a with ⟨e₀, he₀, rfl⟩
        rw [Sym2.isDiag_map (Option.some_injective V)]
        exact G.loopless e₀ (Multiset.mem_of_le (Multiset.sub_le_self _ _) he₀)
      · rw [Multiset.eq_of_mem_replicate h1b, Sym2.mk_isDiag_iff]
        exact Option.some_ne_none u
    · rw [Multiset.eq_of_mem_replicate h2, Sym2.mk_isDiag_iff]
      exact Option.some_ne_none v

/-- Additive edge-multiset identity characterizing `G.subdivide u v m hm`. -/
theorem subdivide_edges_add (G : UndirectedMultigraph V) (u v : V) (m : ℕ)
    (hm : m ≤ G.edgeMultiplicity u v) :
    (G.subdivide u v m hm).edges + Multiset.replicate m s(some u, some v) =
      G.edges.map (Sym2.map some) + Multiset.replicate m s(some u, none) +
        Multiset.replicate m s(some v, none) := by
  classical
  have hle : Multiset.replicate m s(u, v) ≤ G.edges :=
    (G.replicate_le_edges_iff_le_edgeMultiplicity u v m).mpr hm
  have hrep : (Multiset.replicate m s(u, v)).map (Sym2.map some) =
      Multiset.replicate m s(some u, some v) := by
    simp [Multiset.map_replicate]
  simp only [subdivide]
  calc
    (G.edges - Multiset.replicate m s(u, v)).map (Sym2.map some) +
        Multiset.replicate m s(some u, none) + Multiset.replicate m s(some v, none) +
        Multiset.replicate m s(some u, some v)
      = ((G.edges - Multiset.replicate m s(u, v)).map (Sym2.map some) +
          (Multiset.replicate m s(u, v)).map (Sym2.map some)) +
          Multiset.replicate m s(some u, none) + Multiset.replicate m s(some v, none) := by
        rw [hrep]
        ac_rfl
    _ = (G.edges - Multiset.replicate m s(u, v) + Multiset.replicate m s(u, v)).map
          (Sym2.map some) +
          Multiset.replicate m s(some u, none) + Multiset.replicate m s(some v, none) := by
        rw [← Multiset.map_add]
    _ = G.edges.map (Sym2.map some) + Multiset.replicate m s(some u, none) +
          Multiset.replicate m s(some v, none) := by
        rw [Multiset.sub_add_cancel hle]

/-! ### Cuts, orderings, and cutwidth -/

/-- An undirected edge `e` crosses the cut `(S, Sᶜ)` iff it meets both `S` and `Sᶜ`
(`main.tex:252-254`). -/
def edgeCrosses (S : Set V) (e : Sym2 V) : Prop :=
  (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∉ S)

/-- Characterization of `edgeCrosses` on a pair `s(u, v)`. -/
theorem edgeCrosses_mk_iff (S : Set V) (u v : V) :
    edgeCrosses S s(u, v) ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
  simp only [edgeCrosses, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
  tauto

/-- Reversing the two sides of a cut preserves the set of crossing edges. -/
theorem edgeCrosses_compl_iff (S : Set V) (e : Sym2 V) :
    edgeCrosses Sᶜ e ↔ edgeCrosses S e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeCrosses_mk_iff, Set.mem_compl_iff, not_not]
    tauto

/-- `edgeCrosses` under `Sym2.map`. -/
theorem edgeCrosses_map_iff (f : V → W) (S : Set W) (e : Sym2 V) :
    edgeCrosses S (e.map f) ↔ edgeCrosses (f ⁻¹' S) e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp [edgeCrosses_mk_iff]

/-- The cutwidth of a cut `(S, Sᶜ)` is the number of edges crossing it counted with multiplicity
(`main.tex:255-259`). -/
noncomputable def cutSize (G : UndirectedMultigraph V) (S : Set V) : ℕ := by
  classical exact (G.edges.filter (edgeCrosses S)).card

/-- Evaluation of `cutSize` for any decidable instance on `edgeCrosses S`. -/
theorem cutSize_eq_card_filter (G : UndirectedMultigraph V) (S : Set V)
    [DecidablePred (edgeCrosses S)] :
    G.cutSize S = (G.edges.filter (edgeCrosses S)).card := by
  classical
  simp only [cutSize]
  congr 2

/-- Cut size of an induced subgraph equals the number of edges between `C ∩ S` and `C \ S`. -/
theorem cutSize_induce_eq_card_edgesBetween (G : UndirectedMultigraph V) (C S : Set V) :
    (G.induce C).cutSize S = (G.edgesBetween (C ∩ S) (C \ S)).card := by
  classical
  simp only [cutSize, induce, edgesBetween, Multiset.filter_filter]
  congr 2
  funext e
  induction e using Sym2.ind with
  | _ a b =>
    apply propext
    rw [edgeCrosses_mk_iff]
    simp only [Sym2.forall_mem_pair, Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · rintro ⟨⟨ha, hb⟩ | ⟨hb, ha⟩, haC, hbC⟩
      · exact ⟨a, ⟨haC, ha⟩, b, ⟨hbC, hb⟩, rfl⟩
      · exact ⟨b, ⟨hbC, hb⟩, a, ⟨haC, ha⟩, Sym2.eq_swap⟩
    · rintro ⟨u, ⟨huC, huS⟩, v, ⟨hvC, hvS⟩, h⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl ⟨huS, hvS⟩, huC, hvC⟩
      · exact ⟨Or.inr ⟨huS, hvS⟩, hvC, huC⟩

/-- If `u ∈ S` and `v ∉ S`, every parallel copy of `{u, v}` contributes to `G.cutSize S`. -/
theorem edgeMultiplicity_le_cutSize_of_mem_of_notMem (G : UndirectedMultigraph V) {S : Set V}
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) : G.edgeMultiplicity u v ≤ G.cutSize S := by
  classical
  have hle : Multiset.replicate (G.edgeMultiplicity u v) s(u, v) ≤ G.edges :=
    (G.replicate_le_edges_iff_le_edgeMultiplicity u v _).mpr le_rfl
  have hcross : edgeCrosses S s(u, v) := (edgeCrosses_mk_iff S u v).mpr (Or.inl ⟨hu, hv⟩)
  have hfilt_eq :
      Multiset.filter (edgeCrosses S) (Multiset.replicate (G.edgeMultiplicity u v) s(u, v)) =
        Multiset.replicate (G.edgeMultiplicity u v) s(u, v) :=
    Multiset.filter_eq_self.mpr fun a ha ↦ (Multiset.eq_of_mem_replicate ha) ▸ hcross
  have hfilt : Multiset.replicate (G.edgeMultiplicity u v) s(u, v) ≤
      G.edges.filter (edgeCrosses S) := by
    rw [← hfilt_eq]
    exact Multiset.filter_le_filter (edgeCrosses S) hle
  simpa [cutSize] using Multiset.card_le_card hfilt

/-- Crossing edges of `(S, Sᶜ)` are precisely `edgesBetween G S Sᶜ`. -/
theorem cutSize_eq_card_edgesBetween (G : UndirectedMultigraph V) (S : Set V) :
    G.cutSize S = (G.edgesBetween S Sᶜ).card := by
  classical
  simp only [cutSize, edgesBetween]
  congr 2
  funext e
  induction e using Sym2.ind with
  | _ a b =>
    apply propext
    rw [edgeCrosses_mk_iff]
    constructor
    · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · exact ⟨a, ha, b, hb, rfl⟩
      · exact ⟨b, hb, a, ha, Sym2.eq_swap⟩
    · rintro ⟨u, hu, v, hv, h⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩

/-- The empty cut has cutwidth `0`. -/
@[simp]
theorem cutSize_empty_set (G : UndirectedMultigraph V) : G.cutSize ∅ = 0 := by
  classical
  simp [cutSize, edgeCrosses]

/-- The full cut has cutwidth `0`. -/
@[simp]
theorem cutSize_univ_set (G : UndirectedMultigraph V) : G.cutSize Set.univ = 0 := by
  classical
  simp [cutSize, edgeCrosses]

/-- Complementing the cut preserves its cutwidth. -/
@[simp]
theorem cutSize_compl (G : UndirectedMultigraph V) (S : Set V) :
    G.cutSize Sᶜ = G.cutSize S := by
  classical
  simp only [cutSize]
  congr 2
  funext e
  exact propext (edgeCrosses_compl_iff S e)

/-- The cutwidth of any cut is bounded above by the total number of edges. -/
theorem cutSize_le_card_edges (G : UndirectedMultigraph V) (S : Set V) :
    G.cutSize S ≤ G.edges.card := by
  classical
  exact Multiset.card_le_card (Multiset.filter_le _ _)

/-- `cutSize` is monotone in the edge multiset. -/
theorem cutSize_mono {G₁ G₂ : UndirectedMultigraph V} (h : G₁.edges ≤ G₂.edges) (S : Set V) :
    G₁.cutSize S ≤ G₂.cutSize S := by
  classical
  exact Multiset.card_le_card (Multiset.filter_le_filter _ h)

/-- `cutSize` is additive under edge-multiset addition. -/
theorem cutSize_add (G₁ G₂ : UndirectedMultigraph V) (S : Set V) :
    (G₁.add G₂).cutSize S = G₁.cutSize S + G₂.cutSize S := by
  classical
  simp [cutSize, add, Multiset.filter_add]

/-- Pushing forward along an injective map pulls back cut sizes. -/
theorem cutSize_map (G : UndirectedMultigraph V) (f : V ↪ W) (S : Set W) :
    (G.map f).cutSize S = G.cutSize (f ⁻¹' S) := by
  classical
  simp only [cutSize, map, Multiset.filter_map, Multiset.card_map]
  congr 2
  funext e
  exact propext (edgeCrosses_map_iff f S e)

/-- The edgeless multigraph has cut size `0` for every cut. -/
@[simp]
theorem cutSize_empty_graph (S : Set V) : (empty V).cutSize S = 0 := by
  classical
  simp [cutSize, empty]

/-- Cut size in an induced subgraph is at most the cut size in `G`. -/
theorem cutSize_induce_le (G : UndirectedMultigraph V) (C S : Set V) :
    (G.induce C).cutSize S ≤ G.cutSize S :=
  cutSize_mono (G.induce_edges_le C) S

/-- The cutwidth of a cut `Q` in the quotient multigraph `G / P` equals the cutwidth of the
pulled-back cut `(partOf P) ⁻¹' Q` in `G`. -/
theorem cutSize_quotient [Fintype V] [DecidableEq V] (G : UndirectedMultigraph V)
    (P : Finpartition (Finset.univ : Finset V)) (Q : Set P.parts) :
    (G.quotient P).cutSize Q = G.cutSize (partOf P ⁻¹' Q) := by
  classical
  simp only [cutSize, quotient, Multiset.filter_map, Multiset.card_map, Multiset.filter_filter]
  congr 2
  funext e
  induction e using Sym2.ind with
  | _ u v =>
    apply propext
    simp only [Function.comp_apply, edgeCrosses_map_iff, edgeCrosses_mk_iff, Set.mem_preimage]
    have hdiag : (Sym2.map (partOf P) s(u, v)).IsDiag ↔ partOf P u = partOf P v :=
      Sym2.mk_isDiag_iff
    rw [hdiag]
    constructor
    · rintro ⟨h, _⟩
      exact h
    · intro h
      refine ⟨h, fun heq ↦ ?_⟩
      rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact hv (heq ▸ hu)
      · exact hu (heq.symm ▸ hv)

/-- A cut `(S, Sᶜ)` respects a strict total order `r` on `V` when every vertex in `S` precedes
every vertex outside `S` (`main.tex:260-266`). -/
def IsCutRespecting (r : LinearOrder V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∉ S, r.lt u v

/-- Characterization of `IsCutRespecting`. -/
theorem isCutRespecting_iff (r : LinearOrder V) (S : Set V) :
    IsCutRespecting r S ↔ ∀ u ∈ S, ∀ v ∉ S, r.lt u v :=
  Iff.rfl

/-- Projection from `IsCutRespecting`. -/
theorem IsCutRespecting.lt {r : LinearOrder V} {S : Set V} (h : IsCutRespecting r S)
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) : r.lt u v :=
  h u hu v hv

/-- The reverse of a linear order `r` on `V` (`main.tex:272-274`). -/
@[instance_reducible]
def reverseOrder (r : LinearOrder V) : LinearOrder V :=
  @LinearOrder.lift' V Vᵒᵈ (@OrderDual.instLinearOrder V r) OrderDual.toDual
    OrderDual.toDual.injective

/-- Strict comparison in `reverseOrder r` reverses `r.lt`. -/
@[simp]
theorem reverseOrder_lt (r : LinearOrder V) (u v : V) :
    (reverseOrder r).lt u v ↔ r.lt v u :=
  Iff.rfl

/-- `reverseOrder` is an involution on the strict relation. -/
theorem reverseOrder_reverseOrder_lt (r : LinearOrder V) (u v : V) :
    (reverseOrder (reverseOrder r)).lt u v ↔ r.lt u v :=
  Iff.rfl

/-- The empty cut respects every ordering. -/
theorem isCutRespecting_empty (r : LinearOrder V) : IsCutRespecting r ∅ :=
  fun _ hu ↦ False.elim hu

/-- The full cut respects every ordering. -/
theorem isCutRespecting_univ (r : LinearOrder V) : IsCutRespecting r Set.univ :=
  fun _ _ _ hv ↦ False.elim (hv trivial)

/-- A cut respects `reverseOrder r` iff its complement respects `r`. -/
theorem isCutRespecting_reverseOrder_iff (r : LinearOrder V) (S : Set V) :
    IsCutRespecting (reverseOrder r) S ↔ IsCutRespecting r Sᶜ := by
  constructor
  · intro h u hu v hv
    have hv' : v ∈ S := by
      by_contra hns
      exact hv hns
    exact h v hv' u hu
  · intro h u hu v hv
    exact h v hv u (fun hnc ↦ hnc hu)

/-- Cuts respecting a linear order are totally ordered by inclusion. -/
theorem isCutRespecting_total {r : LinearOrder V} {S₁ S₂ : Set V}
    (h₁ : IsCutRespecting r S₁) (h₂ : IsCutRespecting r S₂) :
    S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
  by_cases hsub : S₁ ⊆ S₂
  · exact Or.inl hsub
  · right
    rw [Set.not_subset] at hsub
    rcases hsub with ⟨x, hx₁, hx₂⟩
    intro y hy₂
    by_contra hy₁
    have hxy : r.lt x y := h₁ x hx₁ y hy₁
    have hyx : r.lt y x := h₂ y hy₂ x hx₂
    exact @lt_irrefl V r.toPreorder x (@lt_trans V r.toPreorder x y x hxy hyx)

/-- Any strict initial segment `{v | r.lt v x}` respects `r`. -/
theorem isCutRespecting_Iio (r : LinearOrder V) (x : V) :
    IsCutRespecting r {v | r.lt v x} := by
  intro u hu v hv
  simp only [Set.mem_ofPred_eq] at hu hv
  rcases @lt_trichotomy V r x v with hxv | rfl | hvx
  · exact @lt_trans V r.toPreorder u x v hu hxv
  · exact hu
  · exact False.elim (hv hvx)

/-- Any non-strict initial segment `{v | r.le v x}` respects `r`. -/
theorem isCutRespecting_Iic (r : LinearOrder V) (x : V) :
    IsCutRespecting r {v | r.le v x} := by
  intro u hu v hv
  simp only [Set.mem_ofPred_eq] at hu hv
  have hxv : r.lt x v := by
    rcases @lt_trichotomy V r x v with h | rfl | h
    · exact h
    · exact False.elim (hv (r.le_refl x))
    · exact False.elim (hv (@le_of_lt V r.toPreorder v x h))
  exact @lt_of_le_of_lt V r.toPreorder u x v hu hxv

/-- The cutwidth of a linear ordering `r` on `G` is the maximum cutwidth of a cut respecting `r`
(`main.tex:270-271`). -/
noncomputable def orderCutwidth (G : UndirectedMultigraph V) (r : LinearOrder V) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, IsCutRespecting r S ∧ G.cutSize S = k}

private theorem orderCutwidth_set_nonempty (G : UndirectedMultigraph V) (r : LinearOrder V) :
    {k : ℕ | ∃ S : Set V, IsCutRespecting r S ∧ G.cutSize S = k}.Nonempty :=
  ⟨0, ∅, isCutRespecting_empty r, G.cutSize_empty_set⟩

private theorem orderCutwidth_set_bddAbove (G : UndirectedMultigraph V) (r : LinearOrder V) :
    BddAbove {k : ℕ | ∃ S : Set V, IsCutRespecting r S ∧ G.cutSize S = k} :=
  ⟨G.edges.card, by rintro k ⟨S, _, rfl⟩; exact G.cutSize_le_card_edges S⟩

/-- Every cut respecting `r` has cutwidth at most `G.orderCutwidth r`. -/
theorem cutSize_le_orderCutwidth (G : UndirectedMultigraph V) {r : LinearOrder V} {S : Set V}
    (hS : IsCutRespecting r S) : G.cutSize S ≤ G.orderCutwidth r :=
  le_csSup (orderCutwidth_set_bddAbove G r) ⟨S, hS, rfl⟩

/-- `G.orderCutwidth r ≤ k` iff every cut respecting `r` has cutwidth at most `k`. -/
theorem orderCutwidth_le_iff (G : UndirectedMultigraph V) (r : LinearOrder V) {k : ℕ} :
    G.orderCutwidth r ≤ k ↔ ∀ S : Set V, IsCutRespecting r S → G.cutSize S ≤ k := by
  constructor
  · intro h S hS
    exact le_trans (G.cutSize_le_orderCutwidth hS) h
  · intro h
    refine csSup_le (orderCutwidth_set_nonempty G r) ?_
    rintro m ⟨S, hS, rfl⟩
    exact h S hS

/-- There exists a cut respecting `r` attaining `G.orderCutwidth r`. -/
theorem exists_cut_eq_orderCutwidth (G : UndirectedMultigraph V) (r : LinearOrder V) :
    ∃ S : Set V, IsCutRespecting r S ∧ G.cutSize S = G.orderCutwidth r :=
  Nat.sSup_mem (orderCutwidth_set_nonempty G r) (orderCutwidth_set_bddAbove G r)

/-- Reversing an ordering leaves its cutwidth unchanged (`main.tex:271-274`). -/
theorem orderCutwidth_reverseOrder (G : UndirectedMultigraph V) (r : LinearOrder V) :
    G.orderCutwidth (reverseOrder r) = G.orderCutwidth r := by
  apply le_antisymm
  · rw [orderCutwidth_le_iff]
    intro S hS
    rw [← G.cutSize_compl S]
    exact G.cutSize_le_orderCutwidth ((isCutRespecting_reverseOrder_iff r S).mp hS)
  · rw [orderCutwidth_le_iff]
    intro S hS
    rw [← G.cutSize_compl S]
    have hSc : IsCutRespecting (reverseOrder r) Sᶜ := by
      rw [isCutRespecting_reverseOrder_iff, compl_compl]
      exact hS
    exact G.cutSize_le_orderCutwidth hSc

/-- `orderCutwidth` is monotone in the edge multiset. -/
theorem orderCutwidth_mono {G₁ G₂ : UndirectedMultigraph V} (h : G₁.edges ≤ G₂.edges)
    (r : LinearOrder V) : G₁.orderCutwidth r ≤ G₂.orderCutwidth r := by
  rw [orderCutwidth_le_iff]
  intro S hS
  exact le_trans (cutSize_mono h S) (G₂.cutSize_le_orderCutwidth hS)

/-- `orderCutwidth` is bounded by the total number of edges. -/
theorem orderCutwidth_le_card_edges (G : UndirectedMultigraph V) (r : LinearOrder V) :
    G.orderCutwidth r ≤ G.edges.card := by
  rw [orderCutwidth_le_iff]
  intro S _
  exact G.cutSize_le_card_edges S

/-- Every type admits a linear order (via the well-ordering theorem). -/
private theorem nonempty_linearOrder (V : Type*) : Nonempty (LinearOrder V) := by
  classical
  exact ⟨@linearOrderOfSTO V WellOrderingRel _ (Classical.decRel _)⟩

/-- The cutwidth of an undirected multigraph `G` is the minimum cutwidth over all strict total
orders on `V` (`main.tex:275-276`). -/
noncomputable def cutwidth (G : UndirectedMultigraph V) : ℕ :=
  sInf {k : ℕ | ∃ r : LinearOrder V, G.orderCutwidth r = k}

private theorem cutwidth_set_nonempty (G : UndirectedMultigraph V) :
    {k : ℕ | ∃ r : LinearOrder V, G.orderCutwidth r = k}.Nonempty := by
  rcases nonempty_linearOrder V with ⟨r⟩
  exact ⟨G.orderCutwidth r, r, rfl⟩

/-- The cutwidth of `G` is at most the cutwidth of any linear order `r`. -/
theorem cutwidth_le_orderCutwidth (G : UndirectedMultigraph V) (r : LinearOrder V) :
    G.cutwidth ≤ G.orderCutwidth r :=
  Nat.sInf_le ⟨r, rfl⟩

/-- There exists an optimal linear ordering attaining `G.cutwidth`. -/
theorem exists_order_eq_cutwidth (G : UndirectedMultigraph V) :
    ∃ r : LinearOrder V, G.orderCutwidth r = G.cutwidth :=
  Nat.sInf_mem (cutwidth_set_nonempty G)

/-- `G.cutwidth ≤ k` iff there exists an ordering with cutwidth at most `k`. -/
theorem cutwidth_le_iff (G : UndirectedMultigraph V) {k : ℕ} :
    G.cutwidth ≤ k ↔ ∃ r : LinearOrder V, G.orderCutwidth r ≤ k := by
  constructor
  · intro hk
    rcases G.exists_order_eq_cutwidth with ⟨r, hr⟩
    exact ⟨r, hr.symm ▸ hk⟩
  · rintro ⟨r, hr⟩
    exact le_trans (G.cutwidth_le_orderCutwidth r) hr

/-- `k ≤ G.cutwidth` iff every ordering has cutwidth at least `k`. -/
theorem le_cutwidth_iff (G : UndirectedMultigraph V) {k : ℕ} :
    k ≤ G.cutwidth ↔ ∀ r : LinearOrder V, k ≤ G.orderCutwidth r := by
  constructor
  · intro hk r
    exact le_trans hk (G.cutwidth_le_orderCutwidth r)
  · intro h
    rcases G.exists_order_eq_cutwidth with ⟨r, hr⟩
    exact hr ▸ h r

/-- Cutwidth is monotone under taking subgraphs (`main.tex:1074-1075`). -/
theorem cutwidth_mono {G₁ G₂ : UndirectedMultigraph V} (h : G₁.edges ≤ G₂.edges) :
    G₁.cutwidth ≤ G₂.cutwidth := by
  rcases G₂.exists_order_eq_cutwidth with ⟨r, hr⟩
  rw [← hr]
  exact le_trans (G₁.cutwidth_le_orderCutwidth r) (orderCutwidth_mono h r)

/-- Cutwidth of an induced subgraph is at most the cutwidth of `G`. -/
theorem cutwidth_induce_le (G : UndirectedMultigraph V) (C : Set V) :
    (G.induce C).cutwidth ≤ G.cutwidth :=
  cutwidth_mono (G.induce_edges_le C)

/-- The edgeless multigraph has cutwidth `0`. -/
@[simp]
theorem cutwidth_empty (V : Type*) : (empty V).cutwidth = 0 := by
  apply Nat.eq_zero_of_le_zero
  rcases nonempty_linearOrder V with ⟨r⟩
  refine le_trans ((empty V).cutwidth_le_orderCutwidth r) ?_
  rw [orderCutwidth_le_iff]
  intro S _
  simp

/-- Any loopless multigraph on a subsingleton vertex type has cutwidth `0`. -/
theorem cutwidth_eq_zero_of_subsingleton [Subsingleton V] (G : UndirectedMultigraph V) :
    G.cutwidth = 0 := by
  have hempty : G = empty V := by
    ext e
    simp only [empty, Multiset.count_zero]
    by_contra hne
    have hmem : e ∈ G.edges := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
    exact G.loopless e hmem (Sym2.isDiag_of_subsingleton e)
  rw [hempty, cutwidth_empty]

/-- Extend a linear order `rV` on `V` along an injection `f : V ↪ W` by placing `Set.range f`
before its complement. -/
@[instance_reducible]
private noncomputable def extendOrderAlong (rV : LinearOrder V) (f : V ↪ W) : LinearOrder W := by
  classical
  let rW := (nonempty_linearOrder W).some
  let lt : W → W → Prop := fun x y ↦
    (∃ u, f u = x) ∧ (¬ ∃ v, f v = y) ∨
    (∃ u v, f u = x ∧ f v = y ∧ rV.lt u v) ∨
    ((¬ ∃ u, f u = x) ∧ (¬ ∃ v, f v = y) ∧ rW.lt x y)
  have hirr : Std.Irrefl lt := ⟨by
    intro x hx
    rcases hx with ⟨⟨u, hu⟩, hnu⟩ | ⟨u, v, hu, hv, hlt⟩ | ⟨_, _, hlt⟩
    · exact hnu ⟨u, hu⟩
    · have : u = v := f.injective (hu.trans hv.symm)
      subst this
      exact @lt_irrefl V rV.toPreorder u hlt
    · exact @lt_irrefl W rW.toPreorder x hlt⟩
  have htrans : IsTrans W lt := ⟨by
    intro x y z hxy hyz
    rcases hxy with ⟨hx, hny⟩ | ⟨u, v, hux, hvy, huv⟩ | ⟨hnx, hny, hxy⟩
    · rcases hyz with ⟨hy, _⟩ | ⟨w, _, hwy, _, _⟩ | ⟨_, hnz, _⟩
      · exact False.elim (hny hy)
      · exact False.elim (hny ⟨w, hwy⟩)
      · exact Or.inl ⟨hx, hnz⟩
    · rcases hyz with ⟨_, hnz⟩ | ⟨v', w, hv'y, hwz, hvw⟩ | ⟨hny, _, _⟩
      · exact Or.inl ⟨⟨u, hux⟩, hnz⟩
      · have : v = v' := f.injective (hvy.trans hv'y.symm)
        subst this
        exact Or.inr (Or.inl ⟨u, w, hux, hwz, @lt_trans V rV.toPreorder u v w huv hvw⟩)
      · exact False.elim (hny ⟨v, hvy⟩)
    · rcases hyz with ⟨hy, _⟩ | ⟨w, _, hwy, _, _⟩ | ⟨_, hnz, hyz⟩
      · exact False.elim (hny hy)
      · exact False.elim (hny ⟨w, hwy⟩)
      · exact Or.inr (Or.inr ⟨hnx, hnz, @lt_trans W rW.toPreorder x y z hxy hyz⟩)⟩
  have htrich : Std.Trichotomous lt := ⟨by
    intro x y hxy hyx
    by_cases hx : ∃ u, f u = x <;> by_cases hy : ∃ v, f v = y
    · rcases hx with ⟨u, rfl⟩
      rcases hy with ⟨v, rfl⟩
      rcases @lt_trichotomy V rV u v with h | rfl | h
      · exact False.elim (hxy (Or.inr (Or.inl ⟨u, v, rfl, rfl, h⟩)))
      · rfl
      · exact False.elim (hyx (Or.inr (Or.inl ⟨v, u, rfl, rfl, h⟩)))
    · exact False.elim (hxy (Or.inl ⟨hx, hy⟩))
    · exact False.elim (hyx (Or.inl ⟨hy, hx⟩))
    · rcases @lt_trichotomy W rW x y with h | rfl | h
      · exact False.elim (hxy (Or.inr (Or.inr ⟨hx, hy, h⟩)))
      · rfl
      · exact False.elim (hyx (Or.inr (Or.inr ⟨hy, hx, h⟩)))⟩
  have hso : IsStrictOrder W lt := ⟨⟩
  have hsto : IsStrictTotalOrder W lt := ⟨⟩
  exact @linearOrderOfSTO W lt hsto (Classical.decRel _)

/-- Pushing forward an undirected multigraph along any injective vertex map `f : V ↪ W`
preserves cutwidth (in particular, cutwidth is invariant under isomorphism and adding isolated
vertices). -/
theorem cutwidth_map_eq (G : UndirectedMultigraph V) (f : V ↪ W) :
    (G.map f).cutwidth = G.cutwidth := by
  apply le_antisymm
  · rcases G.exists_order_eq_cutwidth with ⟨rV, hrV⟩
    rw [← hrV]
    refine le_trans ((G.map f).cutwidth_le_orderCutwidth (extendOrderAlong rV f)) ?_
    rw [orderCutwidth_le_iff]
    intro S hS
    rw [cutSize_map]
    refine G.cutSize_le_orderCutwidth ?_
    intro u hu v hv
    have hlt : (extendOrderAlong rV f).lt (f u) (f v) := hS (f u) hu (f v) hv
    change (∃ a, f a = f u) ∧ (¬ ∃ b, f b = f v) ∨
      (∃ a b, f a = f u ∧ f b = f v ∧ rV.lt a b) ∨
      ((¬ ∃ a, f a = f u) ∧ (¬ ∃ b, f b = f v) ∧ _) at hlt
    rcases hlt with ⟨_, hnfv⟩ | ⟨a, b, ha, hb, hab⟩ | ⟨hnfu, _, _⟩
    · exact False.elim (hnfv ⟨v, rfl⟩)
    · have hau : a = u := f.injective ha
      have hbv : b = v := f.injective hb
      subst hau; subst hbv
      exact hab
    · exact False.elim (hnfu ⟨u, rfl⟩)
  · rcases (G.map f).exists_order_eq_cutwidth with ⟨rW, hrW⟩
    rw [← hrW]
    let rV : LinearOrder V := @LinearOrder.lift' V W rW f f.injective
    refine le_trans (G.cutwidth_le_orderCutwidth rV) ?_
    rw [orderCutwidth_le_iff]
    intro S hS
    let SW : Set W := {w : W | ∃ a ∈ S, rW.le w (f a)}
    have hpre : f ⁻¹' SW = S := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, SW]
      constructor
      · rintro ⟨a, ha, hua⟩
        by_contra hu
        have hau : rV.lt a u := hS a ha u hu
        have hau' : rW.lt (f a) (f u) := hau
        exact @lt_irrefl W rW.toPreorder (f a)
          (@lt_of_lt_of_le W rW.toPreorder (f a) (f u) (f a) hau' hua)
      · intro hu
        exact ⟨u, hu, rW.le_refl (f u)⟩
    have hSW : IsCutRespecting rW SW := by
      rintro x ⟨a, ha, hxa⟩ y hy
      have hay : rW.lt (f a) y := by
        rcases @lt_trichotomy W rW (f a) y with h | rfl | h
        · exact h
        · exact False.elim (hy ⟨a, ha, rW.le_refl (f a)⟩)
        · exact False.elim (hy ⟨a, ha, @le_of_lt W rW.toPreorder y (f a) h⟩)
      exact @lt_of_le_of_lt W rW.toPreorder x (f a) y hxa hay
    rw [← hpre, ← cutSize_map]
    exact (G.map f).cutSize_le_orderCutwidth hSW

/-- For an ordering induced by an equivalence `e : V ≃ Fin n`, `orderCutwidth` is the maximum
over the `n + 1` initial-segment cuts `{v | (e v).val < t}` (`t ≤ n`). -/
theorem orderCutwidth_lift_fin_le_iff {n : ℕ} (G : UndirectedMultigraph V) (e : V ≃ Fin n)
    {k : ℕ} :
    G.orderCutwidth (LinearOrder.lift' e e.injective) ≤ k ↔
      ∀ t ≤ n, G.cutSize {v : V | (e v).val < t} ≤ k := by
  rw [orderCutwidth_le_iff]
  constructor
  · intro h t _
    apply h
    intro u hu v hv
    simp only [Set.mem_ofPred_eq, not_lt] at hu hv
    exact Fin.lt_def.mpr (lt_of_lt_of_le hu hv)
  · intro h S hS
    by_cases hne : ∃ v : V, v ∉ S
    · classical
      let s : Finset (Fin n) := Finset.univ.filter fun i ↦ e.symm i ∉ S
      have hsne : s.Nonempty := by
        rcases hne with ⟨v, hv⟩
        refine ⟨e v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa using hv
      let m := s.min' hsne
      have hm_mem : m ∈ s := Finset.min'_mem s hsne
      have hm_not : e.symm m ∉ S := (Finset.mem_filter.mp hm_mem).2
      have hSeq : S = {v : V | (e v).val < m.val} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hv
          have hlt := hS v hv (e.symm m) hm_not
          have hlt' : e v < e (e.symm m) := hlt
          simpa using hlt'
        · intro hlt
          by_contra hv
          have hmem : e v ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩
          have hle : m ≤ e v := Finset.min'_le s (e v) hmem
          exact not_le_of_gt hlt hle
      rw [hSeq]
      exact h m.val (le_of_lt m.isLt)
    · push Not at hne
      have hSeq : S = Set.univ := Set.eq_univ_iff_forall.mpr hne
      rw [hSeq, cutSize_univ_set]
      exact Nat.zero_le k

end UndirectedMultigraph

/-! ### Directed multigraphs, SCCs, and condensation multigraphs -/

/-- A loopless directed multigraph on vertex type `V`, represented by a multiset of ordered pairs
of distinct vertices (`main.tex:231-233`). -/
@[ext]
structure DirectedMultigraph (V : Type*) where
  /-- The multiset of directed edges (arcs). -/
  edges : Multiset (V × V)
  /-- Self-loops are disallowed. -/
  loopless : ∀ e ∈ edges, e.1 ≠ e.2

namespace DirectedMultigraph

variable {V : Type*}

/-- A directed multigraph is simple when every directed edge has multiplicity at most `1`
(`main.tex:208-210`). -/
def IsSimple (D : DirectedMultigraph V) : Prop :=
  D.edges.Nodup

/-- Characterization of `DirectedMultigraph.IsSimple`. -/
theorem isSimple_iff_nodup (D : DirectedMultigraph V) :
    D.IsSimple ↔ D.edges.Nodup :=
  Iff.rfl

/-- A directed multigraph is oriented when it is simple and has no antiparallel arcs. -/
def IsOriented (D : DirectedMultigraph V) : Prop :=
  D.edges.Nodup ∧ ∀ u v : V, (u, v) ∈ D.edges → (v, u) ∉ D.edges

/-- Characterization of `DirectedMultigraph.IsOriented`. -/
theorem isOriented_iff (D : DirectedMultigraph V) :
    D.IsOriented ↔ D.edges.Nodup ∧ ∀ u v : V, (u, v) ∈ D.edges → (v, u) ∉ D.edges :=
  Iff.rfl

/-- Every oriented directed multigraph is simple. -/
theorem IsOriented.isSimple {D : DirectedMultigraph V} (h : D.IsOriented) : D.IsSimple :=
  h.1

/-- Convert a finite loopless Mathlib `Digraph V` into a simple `DirectedMultigraph V`. -/
noncomputable def ofDigraph [Fintype V] (D : Digraph V) (hD : ∀ v, ¬ D.Adj v v) :
    DirectedMultigraph V where
  edges := by classical exact (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2).val
  loopless e he := by
    classical
    have hadj : D.Adj e.1 e.2 := (Finset.mem_filter.mp he).2
    intro h
    exact hD e.1 (h ▸ hadj)

/-- `ofDigraph D hD` is always simple. -/
theorem ofDigraph_isSimple [Fintype V] (D : Digraph V) (hD : ∀ v, ¬ D.Adj v v) :
    (ofDigraph D hD).IsSimple := by
  classical
  exact (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2).nodup

/-- Membership in the edge multiset of `ofDigraph`. -/
theorem mem_edges_ofDigraph_iff [Fintype V] (D : Digraph V) (hD : ∀ v, ¬ D.Adj v v)
    (u v : V) : (u, v) ∈ (ofDigraph D hD).edges ↔ D.Adj u v := by
  classical
  simp [ofDigraph]

/-- Underlying Mathlib `Digraph V` of a directed multigraph (forgetting edge multiplicities). -/
def toDigraph (D : DirectedMultigraph V) : Digraph V where
  Adj u v := (u, v) ∈ D.edges

/-- `toDigraph` of a directed multigraph is always irreflexive. -/
theorem toDigraph_irrefl (D : DirectedMultigraph V) (v : V) : ¬ D.toDigraph.Adj v v :=
  fun h ↦ D.loopless (v, v) h rfl

/-- Converting a simple `DirectedMultigraph` to `Digraph` and back recovers it. -/
theorem ofDigraph_toDigraph [Fintype V] {D : DirectedMultigraph V} (hD : D.IsSimple) :
    ofDigraph D.toDigraph D.toDigraph_irrefl = D := by
  classical
  ext p
  rcases p with ⟨u, v⟩
  have h1 : (ofDigraph D.toDigraph D.toDigraph_irrefl).edges.Nodup :=
    ofDigraph_isSimple D.toDigraph D.toDigraph_irrefl
  by_cases hmem : (u, v) ∈ D.edges
  · have hmem' : (u, v) ∈ (ofDigraph D.toDigraph D.toDigraph_irrefl).edges :=
      (mem_edges_ofDigraph_iff D.toDigraph D.toDigraph_irrefl u v).mpr hmem
    rw [Multiset.nodup_iff_count_eq_one.mp h1 _ hmem',
      Multiset.nodup_iff_count_eq_one.mp hD _ hmem]
  · have hmem' : (u, v) ∉ (ofDigraph D.toDigraph D.toDigraph_irrefl).edges := by
      rwa [mem_edges_ofDigraph_iff]
    rw [Multiset.count_eq_zero.mpr hmem', Multiset.count_eq_zero.mpr hmem]

/-- The underlying undirected multigraph obtained by forgetting edge orientations
(`main.tex:234-240`). -/
def underlying (D : DirectedMultigraph V) : UndirectedMultigraph V where
  edges := D.edges.map fun e ↦ s(e.1, e.2)
  loopless e he := by
    rcases Multiset.mem_map.mp he with ⟨p, hp, rfl⟩
    rw [Sym2.mk_isDiag_iff]
    exact D.loopless p hp

/-- The edge multiset of `D.underlying`. -/
@[simp]
theorem underlying_edges (D : DirectedMultigraph V) :
    D.underlying.edges = D.edges.map fun e ↦ s(e.1, e.2) := by
  rfl

/-- The cutwidth of a directed multigraph is the cutwidth of its underlying undirected multigraph
(`main.tex:244-246`). -/
noncomputable def cutwidth (D : DirectedMultigraph V) : ℕ :=
  D.underlying.cutwidth

/-- `D.cutwidth` equals `D.underlying.cutwidth`. -/
theorem cutwidth_eq_underlying (D : DirectedMultigraph V) :
    D.cutwidth = D.underlying.cutwidth := by
  rfl

/-- The directed subgraph induced by a subset `C ⊆ V` keeps all arcs with both endpoints in `C`. -/
noncomputable def induce (D : DirectedMultigraph V) (C : Set V) : DirectedMultigraph V where
  edges := by classical exact D.edges.filter fun e ↦ e.1 ∈ C ∧ e.2 ∈ C
  loopless e he := by
    classical
    exact D.loopless e (Multiset.mem_of_mem_filter he)

/-- Membership in the edge multiset of `D.induce C`. -/
theorem mem_induce_edges_iff (D : DirectedMultigraph V) (C : Set V) {e : V × V} :
    e ∈ (D.induce C).edges ↔ e ∈ D.edges ∧ e.1 ∈ C ∧ e.2 ∈ C := by
  classical
  simp [induce]

/-- Taking the underlying undirected multigraph commutes with inducing on a vertex subset. -/
theorem underlying_induce (D : DirectedMultigraph V) (C : Set V) :
    (D.induce C).underlying = D.underlying.induce C := by
  classical
  ext e
  simp only [underlying, induce, UndirectedMultigraph.induce]
  rw [Multiset.filter_map]
  congr 3
  funext p
  simp

/-- The quotient directed multigraph `D / P` obtained by contracting each class of `P` to a single
vertex and retaining external directed edges with their multiplicities (`main.tex:407-415`). -/
noncomputable def quotient [Fintype V] [DecidableEq V] (D : DirectedMultigraph V)
    (P : Finpartition (Finset.univ : Finset V)) : DirectedMultigraph P.parts where
  edges := by
    classical
    exact (D.edges.filter fun e ↦
        UndirectedMultigraph.partOf P e.1 ≠ UndirectedMultigraph.partOf P e.2).map
      fun e ↦ (UndirectedMultigraph.partOf P e.1, UndirectedMultigraph.partOf P e.2)
  loopless e he := by
    classical
    rcases Multiset.mem_map.mp he with ⟨p, hp, rfl⟩
    exact (Multiset.mem_filter.mp hp).2

/-- Explicit edge multiset of `D.quotient P`. -/
theorem quotient_edges [Fintype V] [DecidableEq V] (D : DirectedMultigraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    (D.quotient P).edges =
      (D.edges.filter fun e ↦
          UndirectedMultigraph.partOf P e.1 ≠ UndirectedMultigraph.partOf P e.2).map
        fun e ↦ (UndirectedMultigraph.partOf P e.1, UndirectedMultigraph.partOf P e.2) := by
  classical
  simp only [quotient]

/-- The underlying undirected multigraph of `D / P` equals `D.underlying / P`. -/
theorem underlying_quotient [Fintype V] [DecidableEq V] (D : DirectedMultigraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    (D.quotient P).underlying = D.underlying.quotient P := by
  classical
  ext e
  simp only [underlying, quotient, UndirectedMultigraph.quotient]
  rw [Multiset.map_map, Multiset.filter_map, Multiset.map_map]
  congr 3

/-- Directed reachability in `D`: there is a directed walk (possibly of length `0`) from `u` to
`v` (`main.tex:422-423`). -/
def Reachable (D : DirectedMultigraph V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b ↦ (a, b) ∈ D.edges) u v

/-- Characterization of `D.Reachable` as reflexive-transitive closure of edge membership. -/
theorem reachable_iff_reflTransGen (D : DirectedMultigraph V) (u v : V) :
    D.Reachable u v ↔ Relation.ReflTransGen (fun a b ↦ (a, b) ∈ D.edges) u v :=
  Iff.rfl

/-- Reflexivity of directed reachability. -/
theorem reachable_refl (D : DirectedMultigraph V) (u : V) : D.Reachable u u :=
  Relation.ReflTransGen.refl

/-- Single-edge reachability. -/
theorem reachable_of_mem_edges {D : DirectedMultigraph V} {u v : V} (h : (u, v) ∈ D.edges) :
    D.Reachable u v :=
  Relation.ReflTransGen.single h

/-- Transitivity of directed reachability. -/
theorem Reachable.trans {D : DirectedMultigraph V} {u v w : V}
    (h1 : D.Reachable u v) (h2 : D.Reachable v w) : D.Reachable u w :=
  Relation.ReflTransGen.trans h1 h2

/-- The equivalence relation putting two vertices in the same strongly connected component (SCC)
iff each is reachable from the other (`main.tex:420-423`). -/
def sccSetoid (D : DirectedMultigraph V) : Setoid V where
  r u v := D.Reachable u v ∧ D.Reachable v u
  iseqv :=
    { refl := fun u ↦ ⟨D.reachable_refl u, D.reachable_refl u⟩
      symm := fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
      trans := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨h1.trans h3, h4.trans h2⟩ }

/-- The vertex partitioning of `V` into strongly connected components of `D`
(`main.tex:423-426`). -/
noncomputable def sccPartition [Fintype V] [DecidableEq V] (D : DirectedMultigraph V) :
    Finpartition (Finset.univ : Finset V) := by
  classical
  exact Finpartition.ofSetoid D.sccSetoid

/-- Membership in `D.sccPartition.part u` is mutual reachability with `u`. -/
theorem mem_sccPartition_part_iff [Fintype V] [DecidableEq V] (D : DirectedMultigraph V)
    (u v : V) : v ∈ D.sccPartition.part u ↔ D.Reachable u v ∧ D.Reachable v u := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- Every block of `D.sccPartition` is `D.sccPartition.part u` for some vertex `u`. -/
theorem mem_sccPartition_parts_iff [Fintype V] [DecidableEq V] (D : DirectedMultigraph V)
    {C : Finset V} : C ∈ D.sccPartition.parts ↔ ∃ u : V, C = D.sccPartition.part u := by
  constructor
  · intro hC
    rcases D.sccPartition.nonempty_of_mem_parts hC with ⟨u, hu⟩
    exact ⟨u, (D.sccPartition.part_eq_of_mem hC hu).symm⟩
  · rintro ⟨u, rfl⟩
    exact D.sccPartition.part_mem.mpr (Finset.mem_univ u)

/-- The condensation multigraph of `D` is the quotient multigraph `D / D.sccPartition`
(`main.tex:427-439`). -/
noncomputable def condensation [Fintype V] [DecidableEq V] (D : DirectedMultigraph V) :
    DirectedMultigraph D.sccPartition.parts :=
  D.quotient D.sccPartition

/-- `D.condensation` equals `D.quotient D.sccPartition`. -/
theorem condensation_eq_quotient [Fintype V] [DecidableEq V] (D : DirectedMultigraph V) :
    D.condensation = D.quotient D.sccPartition := by
  rfl

/-- A directed multigraph is acyclic (a DAG) when no directed edge `(u, v)` admits a return path
from `v` to `u`. -/
def IsAcyclic (D : DirectedMultigraph V) : Prop :=
  ∀ u v : V, (u, v) ∈ D.edges → ¬ D.Reachable v u

/-- Lifting reachability in `D.condensation` back to reachability between representatives in `D`. -/
private theorem reachable_of_condensation_reachable [Fintype V] [DecidableEq V]
    (D : DirectedMultigraph V) {c₁ c₂ : D.sccPartition.parts}
    (h : D.condensation.Reachable c₁ c₂) :
    ∀ u ∈ c₁.1, ∀ v ∈ c₂.1, D.Reachable u v := by
  induction h with
  | refl =>
    intro u hu v hv
    have hpu : UndirectedMultigraph.partOf D.sccPartition u = c₁ :=
      (UndirectedMultigraph.partOf_eq_iff D.sccPartition).mpr hu
    have hv' : v ∈ D.sccPartition.part u := by
      change v ∈ (UndirectedMultigraph.partOf D.sccPartition u).1
      rw [hpu]
      exact hv
    exact ((D.mem_sccPartition_part_iff u v).mp hv').1
  | @tail b c _ hbc ih =>
    intro u hu w hw
    classical
    rcases Multiset.mem_map.mp hbc with ⟨⟨x, y⟩, hxy_filt, heq⟩
    have hxy : (x, y) ∈ D.edges := (Multiset.mem_filter.mp hxy_filt).1
    have hbx : UndirectedMultigraph.partOf D.sccPartition x = b := congrArg Prod.fst heq
    have hcy : UndirectedMultigraph.partOf D.sccPartition y = c := congrArg Prod.snd heq
    have hx : x ∈ b.1 := (UndirectedMultigraph.partOf_eq_iff D.sccPartition).mp hbx
    have hy : y ∈ c.1 := (UndirectedMultigraph.partOf_eq_iff D.sccPartition).mp hcy
    have hux : D.Reachable u x := ih u hu x hx
    have hyw : D.Reachable y w := by
      have hw' : w ∈ D.sccPartition.part y := by
        change w ∈ (UndirectedMultigraph.partOf D.sccPartition y).1
        rw [hcy]
        exact hw
      exact ((D.mem_sccPartition_part_iff y w).mp hw').1
    exact (hux.trans (reachable_of_mem_edges hxy)).trans hyw

/-- The condensation multigraph of any directed multigraph is acyclic (`main.tex:428`). -/
theorem condensation_isAcyclic [Fintype V] [DecidableEq V] (D : DirectedMultigraph V) :
    D.condensation.IsAcyclic := by
  classical
  intro c₁ c₂ h12 h21
  rcases Multiset.mem_map.mp h12 with ⟨⟨u, v⟩, huv_filt, heq⟩
  rcases Multiset.mem_filter.mp huv_filt with ⟨huv, hne⟩
  have hc1 : UndirectedMultigraph.partOf D.sccPartition u = c₁ := congrArg Prod.fst heq
  have hc2 : UndirectedMultigraph.partOf D.sccPartition v = c₂ := congrArg Prod.snd heq
  have hu : u ∈ c₁.1 := (UndirectedMultigraph.partOf_eq_iff D.sccPartition).mp hc1
  have hv : v ∈ c₂.1 := (UndirectedMultigraph.partOf_eq_iff D.sccPartition).mp hc2
  have hvu : D.Reachable v u := reachable_of_condensation_reachable D h21 v hv u hu
  have hmem : v ∈ D.sccPartition.part u :=
    (D.mem_sccPartition_part_iff u v).mpr ⟨reachable_of_mem_edges huv, hvu⟩
  have hpart_eq : UndirectedMultigraph.partOf D.sccPartition v =
      UndirectedMultigraph.partOf D.sccPartition u :=
    (UndirectedMultigraph.partOf_eq_iff D.sccPartition).mpr hmem
  exact hne hpart_eq.symm

/-- The maximum cutwidth of an SCC of `D` (returning `0` if `V` is empty). -/
noncomputable def maxSccCutwidth [Fintype V] [DecidableEq V] (D : DirectedMultigraph V) : ℕ :=
  D.sccPartition.parts.sup fun C ↦ (D.induce (C : Set V)).cutwidth

/-- Every SCC has cutwidth at most `D.maxSccCutwidth`. -/
theorem cutwidth_induce_le_maxSccCutwidth [Fintype V] [DecidableEq V] (D : DirectedMultigraph V)
    {C : Finset V} (hC : C ∈ D.sccPartition.parts) :
    (D.induce (C : Set V)).cutwidth ≤ D.maxSccCutwidth :=
  Finset.le_sup (f := fun C : Finset V ↦ (D.induce (C : Set V)).cutwidth) hC

/-- `D.maxSccCutwidth ≤ y` iff every SCC has cutwidth at most `y`. -/
theorem maxSccCutwidth_le_iff [Fintype V] [DecidableEq V] (D : DirectedMultigraph V) {y : ℕ} :
    D.maxSccCutwidth ≤ y ↔ ∀ C ∈ D.sccPartition.parts, (D.induce (C : Set V)).cutwidth ≤ y :=
  Finset.sup_le_iff

/-- Characterization of `D.maxSccCutwidth = y` when `V` is nonempty. -/
theorem maxSccCutwidth_eq_iff [Fintype V] [DecidableEq V] [Nonempty V] (D : DirectedMultigraph V)
    {y : ℕ} :
    D.maxSccCutwidth = y ↔
      (∀ C ∈ D.sccPartition.parts, (D.induce (C : Set V)).cutwidth ≤ y) ∧
      (∃ C ∈ D.sccPartition.parts, (D.induce (C : Set V)).cutwidth = y) := by
  constructor
  · intro hy
    refine ⟨(D.maxSccCutwidth_le_iff).mp hy.le, ?_⟩
    have hne : D.sccPartition.parts.Nonempty :=
      D.sccPartition.parts_nonempty (Finset.univ_nonempty.ne_empty)
    rcases Finset.exists_mem_eq_sup D.sccPartition.parts hne
      (fun C : Finset V ↦ (D.induce (C : Set V)).cutwidth) with ⟨C, hC, hCeq⟩
    exact ⟨C, hC, hCeq.symm.trans hy⟩
  · rintro ⟨hle, C, hC, hCeq⟩
    exact le_antisymm ((D.maxSccCutwidth_le_iff).mpr hle)
      (hCeq ▸ D.cutwidth_induce_le_maxSccCutwidth hC)

/-- Every induced subgraph of `D` (in particular, every SCC) has cutwidth at most `D.cutwidth`
(`main.tex:1072-1075`). -/
theorem cutwidth_induce_le (D : DirectedMultigraph V) (C : Set V) :
    (D.induce C).cutwidth ≤ D.cutwidth := by
  rw [cutwidth, cutwidth, underlying_induce]
  exact D.underlying.cutwidth_induce_le C

/-- The maximum cutwidth of an SCC of `D` is at most `D.cutwidth` (`main.tex:1072-1075`). -/
theorem maxSccCutwidth_le_cutwidth [Fintype V] [DecidableEq V] (D : DirectedMultigraph V) :
    D.maxSccCutwidth ≤ D.cutwidth := by
  rw [maxSccCutwidth_le_iff]
  intro C _
  exact D.cutwidth_induce_le (C : Set V)

end DirectedMultigraph

end Papers.arxiv_2504_01574
