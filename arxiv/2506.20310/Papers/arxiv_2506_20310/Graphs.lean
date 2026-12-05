module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Chirica, Mário Pereira, "Unfolding
   Iterators: Specification and Verification of Higher-Order Iterators, in OCaml",
   arXiv:2506.20310, https://arxiv.org/abs/2506.20310. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2506_20310.Translation

import Mathlib.Data.List.Nodup

/-!
# OCamlGraph Logical Model, Graph Cursors, and Verified `union`

This module formalizes Sections 8.1–8.3 (`sec:cases`, `main.tex:1266-1464`) of Chirica & Pereira
(`arXiv:2506.20310`), covering the logical model of finite directed graphs, higher-order graph
iterators (`fold_vertex` and `fold_succ`), and the `union` case study with its exact outer and
inner loop invariants (`main.tex:1392-1463`). Additional `OCamlGraph` operations from Table 1
(`copy_vertices`, `mirror`, `intersect`, `complement`, and `check_path`) are formalized in
`GraphAlgorithms.lean`.

## Formalization note on `add_edge` and intermediate `union` invariants

As established by `not_exists_closed_addEdge` and `union_intermediate_not_domClosed`, the
unconditional `add_edge` specification in `main.tex:1328-1331` (`g'.dom = g.dom` with no
membership precondition on endpoints) is incompatible with preserving the domain-closure
invariant `main.tex:1311` when an endpoint lies outside `g.dom`, and during `union`
(`main.tex:1401-1408`) visiting a vertex `v` before one of its successors `e ∉ g2.dom`
temporarily produces an intermediate graph violating domain closure. We verify both:
1. the paper's exact `union` algorithm, `union_outer`, and `union_inner` on `RawGraph`
   (maintaining `ZeroOutsideDom` throughout and restoring the full `GraphInvariant` upon
   completion, `union_sound`); and
2. an invariant-preserving repair (`unionClosed_sound`) that maintains full `GraphInvariant` at
   every intermediate step.
-/

public section

namespace Papers.arxiv_2506_20310

open Cslib.DataStructure

universe u

/-! ### Section 8.1: Logical Model of a Graph (`main.tex:1286-1343`) -/

/-- Underlying `(dom, suc)` pair modeling a finite directed graph (`main.tex:1309-1310`). -/
@[ext]
structure RawGraph (vt : Type u) where
  /-- Finite set of vertices belonging to the graph (`model dom : vt fset`). -/
  dom : Finset vt
  /-- Finite set of successors of each vertex (`model suc : vt -> vt fset`). -/
  suc : vt → Finset vt

namespace RawGraph

variable {vt : Type u}

/-- Domain-closure invariant (`main.tex:1311`): every successor of a vertex in `dom` lies in `dom`.
-/
def DomClosed (g : RawGraph vt) : Prop :=
  ∀ v₁ v₂, v₁ ∈ g.dom → v₂ ∈ g.suc v₁ → v₂ ∈ g.dom

/-- Off-domain emptiness invariant (`main.tex:1312`): vertices outside `dom` have no successors. -/
def ZeroOutsideDom (g : RawGraph vt) : Prop :=
  ∀ v₁, v₁ ∉ g.dom → g.suc v₁ = ∅

/-- Full graph type invariant (`main.tex:1311-1312`). -/
def GraphInvariant (g : RawGraph vt) : Prop :=
  g.DomClosed ∧ g.ZeroOutsideDom

/-- Characterization of `RawGraph.DomClosed`. -/
theorem domClosed_iff (g : RawGraph vt) :
    g.DomClosed ↔ ∀ v₁ v₂, v₁ ∈ g.dom → v₂ ∈ g.suc v₁ → v₂ ∈ g.dom := by rfl

/-- Characterization of `RawGraph.ZeroOutsideDom`. -/
theorem zeroOutsideDom_iff (g : RawGraph vt) :
    g.ZeroOutsideDom ↔ ∀ v₁, v₁ ∉ g.dom → g.suc v₁ = ∅ := by rfl

/-- Characterization of `RawGraph.GraphInvariant`. -/
theorem graphInvariant_iff (g : RawGraph vt) :
    g.GraphInvariant ↔ g.DomClosed ∧ g.ZeroOutsideDom := by rfl

/-- Empty raw graph. -/
def empty : RawGraph vt where
  dom := ∅
  suc _ := ∅

/-- `add_vertex` on raw graphs (`main.tex:1320-1322`). -/
def addVertex [DecidableEq vt] (g : RawGraph vt) (v : vt) : RawGraph vt where
  dom := insert v g.dom
  suc := g.suc

/-- Literal `add_edge` on raw graphs (`main.tex:1328-1331`): leaves `dom` unchanged and updates
`suc v` with `insert v' (g.suc v)`. -/
def addEdge [DecidableEq vt] (g : RawGraph vt) (v v' : vt) : RawGraph vt where
  dom := g.dom
  suc := Function.update g.suc v (insert v' (g.suc v))

/-- Closed `add_edge` inserting both endpoints into `dom` (matching `OCamlGraph`'s concrete
implementation). -/
def addEdgeClosed [DecidableEq vt] (g : RawGraph vt) (v v' : vt) : RawGraph vt where
  dom := insert v (insert v' g.dom)
  suc := Function.update g.suc v (insert v' (g.suc v))

/-- `copy` on raw graphs (`main.tex:1336-1339`). -/
def copy (g : RawGraph vt) : RawGraph vt := g

/-- The empty raw graph has empty domain. -/
@[simp]
theorem empty_dom : (empty : RawGraph vt).dom = ∅ := by rfl

/-- The empty raw graph has no successors. -/
@[simp]
theorem empty_suc (v : vt) : (empty : RawGraph vt).suc v = ∅ := by rfl

/-- `addVertex` inserts `v` into `dom`. -/
@[simp]
theorem addVertex_dom [DecidableEq vt] (g : RawGraph vt) (v : vt) :
    (g.addVertex v).dom = insert v g.dom := by rfl

/-- `addVertex` leaves `suc` unchanged. -/
@[simp]
theorem addVertex_suc [DecidableEq vt] (g : RawGraph vt) (v u : vt) :
    (g.addVertex v).suc u = g.suc u := by rfl

/-- Literal `addEdge` leaves `dom` unchanged. -/
@[simp]
theorem addEdge_dom [DecidableEq vt] (g : RawGraph vt) (v v' : vt) :
    (g.addEdge v v').dom = g.dom := by rfl

/-- Literal `addEdge` inserts `v'` into `suc v`. -/
theorem addEdge_suc_self [DecidableEq vt] (g : RawGraph vt) (v v' : vt) :
    (g.addEdge v v').suc v = insert v' (g.suc v) := by
  simp only [addEdge, Function.update_self]

/-- Literal `addEdge` preserves `suc u` for `u ≠ v`. -/
theorem addEdge_suc_of_ne [DecidableEq vt] (g : RawGraph vt) {v v' u : vt} (h : u ≠ v) :
    (g.addEdge v v').suc u = g.suc u := by
  simp only [addEdge, Function.update_of_ne h]

/-- `addEdgeClosed` inserts both endpoints into `dom`. -/
@[simp]
theorem addEdgeClosed_dom [DecidableEq vt] (g : RawGraph vt) (v v' : vt) :
    (g.addEdgeClosed v v').dom = insert v (insert v' g.dom) := by rfl

/-- `addEdgeClosed` inserts `v'` into `suc v`. -/
theorem addEdgeClosed_suc_self [DecidableEq vt] (g : RawGraph vt) (v v' : vt) :
    (g.addEdgeClosed v v').suc v = insert v' (g.suc v) := by
  simp only [addEdgeClosed, Function.update_self]

/-- `addEdgeClosed` preserves `suc u` for `u ≠ v`. -/
theorem addEdgeClosed_suc_of_ne [DecidableEq vt] (g : RawGraph vt) {v v' u : vt} (h : u ≠ v) :
    (g.addEdgeClosed v v').suc u = g.suc u := by
  simp only [addEdgeClosed, Function.update_of_ne h]

/-- `copy` returns the same raw graph. -/
@[simp]
theorem copy_eq (g : RawGraph vt) : g.copy = g := by rfl

/-- The empty raw graph satisfies `GraphInvariant`. -/
theorem empty_graphInvariant : (empty : RawGraph vt).GraphInvariant :=
  ⟨fun _ _ h => absurd h (Finset.notMem_empty _), fun _ _ => rfl⟩

/-- `addVertex` preserves `DomClosed` when `ZeroOutsideDom` holds. -/
theorem addVertex_domClosed [DecidableEq vt] {g : RawGraph vt} (hc : g.DomClosed)
    (hz : g.ZeroOutsideDom) (v : vt) : (g.addVertex v).DomClosed := by
  intro v₁ v₂ _ hv₂
  by_cases h1 : v₁ ∈ g.dom
  · exact Finset.mem_insert_of_mem (hc v₁ v₂ h1 hv₂)
  · rw [addVertex_suc, hz v₁ h1] at hv₂
    exact absurd hv₂ (Finset.notMem_empty _)

/-- `addVertex` preserves `ZeroOutsideDom`. -/
theorem addVertex_zeroOutsideDom [DecidableEq vt] {g : RawGraph vt} (hz : g.ZeroOutsideDom)
    (v : vt) : (g.addVertex v).ZeroOutsideDom := by
  intro v₁ hv₁
  exact hz v₁ (fun h => hv₁ (Finset.mem_insert_of_mem h))

/-- `addEdge` preserves `ZeroOutsideDom` when the source vertex belongs to `dom`. -/
theorem addEdge_zeroOutsideDom [DecidableEq vt] {g : RawGraph vt} (hz : g.ZeroOutsideDom)
    {v : vt} (hv : v ∈ g.dom) (v' : vt) : (g.addEdge v v').ZeroOutsideDom := by
  intro u hu
  have hne : u ≠ v := fun h => hu (h ▸ hv)
  rw [addEdge_suc_of_ne g hne]
  exact hz u hu

/-- `addEdge` preserves `DomClosed` when the target vertex belongs to `dom`. -/
theorem addEdge_domClosed [DecidableEq vt] {g : RawGraph vt} (hc : g.DomClosed)
    {v v' : vt} (hv' : v' ∈ g.dom) : (g.addEdge v v').DomClosed := by
  intro v₁ v₂ hv₁ hv₂
  by_cases h1 : v₁ = v
  · subst h1
    rw [addEdge_suc_self] at hv₂
    rcases Finset.mem_insert.mp hv₂ with rfl | hv₂'
    · exact hv'
    · exact hc v₁ v₂ hv₁ hv₂'
  · rw [addEdge_suc_of_ne g h1] at hv₂
    exact hc v₁ v₂ hv₁ hv₂

/-- `addEdgeClosed` unconditionally preserves `GraphInvariant`. -/
theorem addEdgeClosed_graphInvariant [DecidableEq vt] {g : RawGraph vt}
    (hinv : g.GraphInvariant) (v v' : vt) : (g.addEdgeClosed v v').GraphInvariant := by
  refine ⟨?_, ?_⟩
  · intro v₁ v₂ _ hv₂
    by_cases h1 : v₁ = v
    · subst h1
      rw [addEdgeClosed_suc_self] at hv₂
      rcases Finset.mem_insert.mp hv₂ with rfl | hv₂'
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · by_cases hmem : v₁ ∈ g.dom
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hinv.1 v₁ v₂ hmem hv₂'))
        · rw [hinv.2 v₁ hmem] at hv₂'
          exact absurd hv₂' (Finset.notMem_empty _)
    · rw [addEdgeClosed_suc_of_ne g h1] at hv₂
      by_cases hmem : v₁ ∈ g.dom
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hinv.1 v₁ v₂ hmem hv₂))
      · rw [hinv.2 v₁ hmem] at hv₂
        exact absurd hv₂ (Finset.notMem_empty _)
  · intro u hu
    have hne : u ≠ v := fun h => hu (h ▸ Finset.mem_insert_self _ _)
    rw [addEdgeClosed_suc_of_ne g hne]
    exact hinv.2 u (fun h => hu (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))

end RawGraph

/-- Finite directed graph equipped with the full Gospel type invariant (`main.tex:1300-1313`). -/
@[ext]
structure GraphModel (vt : Type u) where
  /-- Underlying `(dom, suc)` logical model. -/
  raw : RawGraph vt
  /-- Domain-closure invariant (`main.tex:1311`). -/
  dom_closed : raw.DomClosed
  /-- Off-domain emptiness invariant (`main.tex:1312`). -/
  zero_outside_dom : raw.ZeroOutsideDom

namespace GraphModel

variable {vt : Type u}

/-- Construct a `GraphModel` from a `RawGraph` satisfying `GraphInvariant`. -/
def ofRaw (g : RawGraph vt) (h : g.GraphInvariant) : GraphModel vt :=
  ⟨g, h.1, h.2⟩

/-- Empty `GraphModel`. -/
def empty : GraphModel vt :=
  ofRaw RawGraph.empty RawGraph.empty_graphInvariant

/-- `add_vertex` on `GraphModel` (`main.tex:1320-1322`). -/
def addVertex [DecidableEq vt] (g : GraphModel vt) (v : vt) : GraphModel vt :=
  ⟨g.raw.addVertex v,
    RawGraph.addVertex_domClosed g.dom_closed g.zero_outside_dom v,
    RawGraph.addVertex_zeroOutsideDom g.zero_outside_dom v⟩

/-- Invariant-preserving `add_edge` when both endpoints already belong to `g.raw.dom`. -/
def addEdgeOfMem [DecidableEq vt] (g : GraphModel vt) {v v' : vt}
    (hv : v ∈ g.raw.dom) (hv' : v' ∈ g.raw.dom) : GraphModel vt :=
  ⟨g.raw.addEdge v v',
    RawGraph.addEdge_domClosed g.dom_closed hv',
    RawGraph.addEdge_zeroOutsideDom g.zero_outside_dom hv v'⟩

/-- Invariant-preserving `add_edge` inserting both endpoints into `dom`. -/
def addEdgeClosed [DecidableEq vt] (g : GraphModel vt) (v v' : vt) : GraphModel vt :=
  ofRaw (g.raw.addEdgeClosed v v')
    (RawGraph.addEdgeClosed_graphInvariant ⟨g.dom_closed, g.zero_outside_dom⟩ v v')

/-- `copy` on `GraphModel` (`main.tex:1336-1339`). -/
def copy (g : GraphModel vt) : GraphModel vt := g

/-- Underlying `RawGraph` of `GraphModel.empty`. -/
@[simp]
theorem empty_raw : (empty : GraphModel vt).raw = RawGraph.empty := by rfl

/-- Underlying `RawGraph` of `GraphModel.addVertex`. -/
@[simp]
theorem addVertex_raw [DecidableEq vt] (g : GraphModel vt) (v : vt) :
    (g.addVertex v).raw = g.raw.addVertex v := by rfl

/-- Underlying `RawGraph` of `GraphModel.addEdgeClosed`. -/
@[simp]
theorem addEdgeClosed_raw [DecidableEq vt] (g : GraphModel vt) (v v' : vt) :
    (g.addEdgeClosed v v').raw = g.raw.addEdgeClosed v v' := by rfl

/-- Underlying `RawGraph` of `GraphModel.copy`. -/
@[simp]
theorem copy_raw (g : GraphModel vt) : g.copy.raw = g.raw := by rfl

/-- Canonical bridge to Mathlib's `Digraph vt`: `v₁` has a directed edge to `v₂` iff
`v₂ ∈ g.raw.suc v₁`. -/
def toDigraph (g : GraphModel vt) : Digraph vt where
  Adj v₁ v₂ := v₂ ∈ g.raw.suc v₁

/-- Adjacency in `g.toDigraph` is membership in `g.raw.suc`. -/
@[simp]
theorem toDigraph_adj (g : GraphModel vt) (v₁ v₂ : vt) :
    g.toDigraph.Adj v₁ v₂ ↔ v₂ ∈ g.raw.suc v₁ := by rfl

/-- Every source vertex of an edge in `g.toDigraph` lies in `g.raw.dom`. -/
theorem adj_mem_dom_left (g : GraphModel vt) {v₁ v₂ : vt} (h : g.toDigraph.Adj v₁ v₂) :
    v₁ ∈ g.raw.dom := by
  by_contra hnot
  have heq : g.raw.suc v₁ = ∅ := g.zero_outside_dom v₁ hnot
  rw [toDigraph_adj, heq] at h
  exact Finset.notMem_empty v₂ h

/-- Every target vertex of an edge in `g.toDigraph` lies in `g.raw.dom`. -/
theorem adj_mem_dom_right (g : GraphModel vt) {v₁ v₂ : vt} (h : g.toDigraph.Adj v₁ v₂) :
    v₂ ∈ g.raw.dom :=
  g.dom_closed v₁ v₂ (g.adj_mem_dom_left h) ((g.toDigraph_adj v₁ v₂).mp h)

/-- Vertices outside `g.raw.dom` have empty successor sets. -/
theorem suc_eq_empty_of_notMem (g : GraphModel vt) {v : vt} (hv : v ∉ g.raw.dom) :
    g.raw.suc v = ∅ :=
  g.zero_outside_dom v hv

/-- Successors of vertices in `g.raw.dom` belong to `g.raw.dom`. -/
theorem mem_dom_of_mem_suc (g : GraphModel vt) {v₁ v₂ : vt}
    (h1 : v₁ ∈ g.raw.dom) (h2 : v₂ ∈ g.raw.suc v₁) : v₂ ∈ g.raw.dom :=
  g.dom_closed v₁ v₂ h1 h2

end GraphModel

/-! ### Formalization Note #2: Counterexamples for `add_edge` and Intermediate `union` -/

/-- **Formalization Note Counterexample (`main.tex:1328-1331`)**:
there is no total function `f : GraphModel ℕ → ℕ → ℕ → GraphModel ℕ` satisfying the unconditional
postcondition of `add_edge` in `main.tex:1330` (`g'.dom = g.dom` and
`g'.suc = g.suc[v ← insert v' (g.suc v)]`) while preserving the `GraphModel` type invariant
(`main.tex:1311-1312`). Even when `v ∈ g.dom`, choosing `v' ∉ g.dom` violates domain closure. -/
theorem not_exists_closed_addEdge :
    ¬ ∃ f : GraphModel ℕ → ℕ → ℕ → GraphModel ℕ,
      ∀ g v v',
        (f g v v').raw.dom = g.raw.dom ∧
        (f g v v').raw.suc = Function.update g.raw.suc v (insert v' (g.raw.suc v)) := by
  rintro ⟨f, hf⟩
  let g0 : GraphModel ℕ := GraphModel.empty.addVertex 0
  obtain ⟨hdom, hsuc⟩ := hf g0 0 1
  have h0dom : (0 : ℕ) ∈ (f g0 0 1).raw.dom := by
    rw [hdom]
    exact Finset.mem_insert_self 0 ∅
  have h1suc : (1 : ℕ) ∈ (f g0 0 1).raw.suc 0 := by
    rw [hsuc, Function.update_self]
    exact Finset.mem_insert_self 1 _
  have h1dom : (1 : ℕ) ∈ (f g0 0 1).raw.dom := (f g0 0 1).dom_closed 0 1 h0dom h1suc
  rw [hdom] at h1dom
  change (1 : ℕ) ∈ insert (0 : ℕ) ∅ at h1dom
  simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at h1dom
  exact Nat.one_ne_zero h1dom

/-- **Formalization Note Counterexample (`main.tex:1401-1408`)**:
during `union g1 g2` on invariant-satisfying inputs `g1` (with edge `0 → 1`) and `g2 = empty`,
when `fold_vertex` visits vertex `0` before vertex `1`, the intermediate graph produced by
`add_edge (add_vertex (copy g2) 0) 0 1` violates `RawGraph.DomClosed`. -/
theorem union_intermediate_not_domClosed :
    let g1 : GraphModel ℕ := GraphModel.empty.addEdgeClosed 0 1
    let g2 : GraphModel ℕ := GraphModel.empty
    let mid : RawGraph ℕ := (g2.raw.addVertex 0).addEdge 0 1
    (0 : ℕ) ∈ g1.raw.dom ∧ (1 : ℕ) ∈ g1.raw.suc 0 ∧ ¬ mid.DomClosed := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.mem_insert_self 0 _
  · simp only [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_suc_self]
    exact Finset.mem_insert_self 1 _
  · intro hclosed
    have h0 : (0 : ℕ) ∈ ((GraphModel.empty.raw.addVertex 0).addEdge 0 1).dom :=
      Finset.mem_insert_self 0 ∅
    have h1 : (1 : ℕ) ∈ ((GraphModel.empty.raw.addVertex 0).addEdge 0 1).suc 0 := by
      rw [RawGraph.addEdge_suc_self]
      exact Finset.mem_insert_self 1 _
    have h1dom := hclosed 0 1 h0 h1
    change (1 : ℕ) ∈ insert (0 : ℕ) ∅ at h1dom
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at h1dom
    exact Nat.one_ne_zero h1dom

/-! ### Section 8.2: Higher-Order Iterators over Graphs (`main.tex:1344-1390`) -/

/-- **Finite-Set Cardinality Completion Lemma** (`main.tex:1387-1390`):
for a duplicate-free sequence `v` whose elements lie in a finite set `S`, equality of cardinalities
`v.length = S.card` is equivalent to set equality `v.toFinset = S`. -/
theorem nodup_subset_card_eq_iff_toFinset_eq {vt : Type u} [DecidableEq vt]
    {S : Finset vt} {v : List vt} (hnd : v.Nodup) (hsub : v.toFinset ⊆ S) :
    v.length = S.card ↔ v.toFinset = S := by
  constructor
  · intro hlen
    have hcard : S.card ≤ v.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, hlen]
    exact Finset.eq_of_subset_of_card_le hsub hcard
  · intro heq
    rw [← List.toFinset_card_of_nodup hnd, heq]

/-- Helper cursor specification over an arbitrary finite set `S : Finset vt` with `complete`
given by `v.toFinset = S` (`fold_vertex`, `main.tex:1360-1363`). -/
def finsetCursorSpec {vt : Type u} [DecidableEq vt] (S : Finset vt) : CursorSpec vt where
  permitted v := v.toFinset ⊆ S ∧ v.Nodup
  complete v := v.toFinset = S

/-- `fold_vertex` cursor specification (`main.tex:1360-1363`). -/
def vertexCursorSpec {vt : Type u} [DecidableEq vt] (g : GraphModel vt) : CursorSpec vt :=
  finsetCursorSpec g.raw.dom

/-- `fold_succ` cursor specification (`main.tex:1379-1383`), using cardinality completion
`||v|| = ||g.suc s||`. -/
def succCursorSpec {vt : Type u} [DecidableEq vt] (g : GraphModel vt) (s : vt) : CursorSpec vt where
  permitted v := v.toFinset ⊆ g.raw.suc s ∧ v.Nodup
  complete v := v.length = (g.raw.suc s).card

/-- `vertexCursorSpec g` permits `v` iff `v.toFinset ⊆ g.raw.dom ∧ v.Nodup`. -/
theorem vertexCursorSpec_permitted_iff {vt : Type u} [DecidableEq vt] (g : GraphModel vt)
    (v : List vt) :
    (vertexCursorSpec g).permitted v ↔ v.toFinset ⊆ g.raw.dom ∧ v.Nodup := by rfl

/-- `vertexCursorSpec g` completes at `v` iff `v.toFinset = g.raw.dom`. -/
theorem vertexCursorSpec_complete_iff {vt : Type u} [DecidableEq vt] (g : GraphModel vt)
    (v : List vt) :
    (vertexCursorSpec g).complete v ↔ v.toFinset = g.raw.dom := by rfl

/-- `succCursorSpec g s` permits `v` iff `v.toFinset ⊆ g.raw.suc s ∧ v.Nodup`. -/
theorem succCursorSpec_permitted_iff {vt : Type u} [DecidableEq vt] (g : GraphModel vt)
    (s : vt) (v : List vt) :
    (succCursorSpec g s).permitted v ↔ v.toFinset ⊆ g.raw.suc s ∧ v.Nodup := by rfl

/-- `succCursorSpec g s` completes at `v` iff `v.length = (g.raw.suc s).card`. -/
theorem succCursorSpec_complete_iff {vt : Type u} [DecidableEq vt] (g : GraphModel vt)
    (s : vt) (v : List vt) :
    (succCursorSpec g s).complete v ↔ v.length = (g.raw.suc s).card := by rfl

/-- For any permitted visited list `v` of `succCursorSpec g s`, cardinality completion agrees with
exact set equality `v.toFinset = g.raw.suc s` (`main.tex:1385-1390`). -/
theorem succCursorSpec_complete_iff_toFinset_eq {vt : Type u} [DecidableEq vt]
    (g : GraphModel vt) (s : vt) {v : List vt} (hp : (succCursorSpec g s).permitted v) :
    (succCursorSpec g s).complete v ↔ v.toFinset = g.raw.suc s :=
  nodup_subset_card_eq_iff_toFinset_eq hp.2 hp.1

/-- `vertexCursorSpec g` satisfies `Progress`. -/
theorem vertexCursorSpec_progress {vt : Type u} [DecidableEq vt] (g : GraphModel vt) :
    (vertexCursorSpec g).Progress := by
  rw [CursorSpec.progress_iff]
  intro v hp hnc
  rcases (vertexCursorSpec_permitted_iff g v).mp hp with ⟨hsub, hnd⟩
  have hssub : v.toFinset ⊂ g.raw.dom :=
    lt_of_le_of_ne hsub ((vertexCursorSpec_complete_iff g v).not.mp hnc)
  obtain ⟨x, hxdom, hxnot⟩ := Finset.exists_of_ssubset hssub
  refine ⟨x, (vertexCursorSpec_permitted_iff g (v ++ [x])).mpr ⟨?_, ?_⟩⟩
  · intro z hz
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with hzv | rfl
    · exact hsub hzv
    · exact hxdom
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton x, ?_⟩
    intro a ha b hb hab
    rcases List.mem_singleton.mp hb with rfl
    subst hab
    exact hxnot (List.mem_toFinset.mpr ha)

/-- Total `StateTransitionSpec` instance for `vertexCursorSpec g`. -/
instance instTotalVertexCursor {vt : Type u} [DecidableEq vt] (g : GraphModel vt) :
    (vertexCursorSpec g).toStateTransitionSpec.Total :=
  (vertexCursorSpec g).total_of_progress (vertexCursorSpec_progress g)

/-- `succCursorSpec g s` satisfies `Progress`. -/
theorem succCursorSpec_progress {vt : Type u} [DecidableEq vt] (g : GraphModel vt) (s : vt) :
    (succCursorSpec g s).Progress := by
  rw [CursorSpec.progress_iff]
  intro v hp hnc
  rcases (succCursorSpec_permitted_iff g s v).mp hp with ⟨hsub, hnd⟩
  have hneq : v.toFinset ≠ g.raw.suc s :=
    fun heq => hnc ((succCursorSpec_complete_iff_toFinset_eq g s hp).mpr heq)
  obtain ⟨x, hxsuc, hxnot⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hsub hneq)
  refine ⟨x, (succCursorSpec_permitted_iff g s (v ++ [x])).mpr ⟨?_, ?_⟩⟩
  · intro z hz
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with hzv | rfl
    · exact hsub hzv
    · exact hxsuc
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton x, ?_⟩
    intro a ha b hb hab
    rcases List.mem_singleton.mp hb with rfl
    subst hab
    exact hxnot (List.mem_toFinset.mpr ha)

/-- Total `StateTransitionSpec` instance for `succCursorSpec g s`. -/
instance instTotalSuccCursor {vt : Type u} [DecidableEq vt] (g : GraphModel vt) (s : vt) :
    (succCursorSpec g s).toStateTransitionSpec.Total :=
  (succCursorSpec g s).total_of_progress (succCursorSpec_progress g s)

/-- Convergence variant `||g.dom|| - ||v||` for `vertexCursorSpec g` (`main.tex:1408`). -/
theorem vertexCursorSpec_isVariant {vt : Type u} [DecidableEq vt] (g : GraphModel vt) :
    (vertexCursorSpec g).IsVariant (fun v => g.raw.dom.card - v.length) := by
  rw [CursorSpec.isVariant_iff]
  intro v x _ _ hp'
  rcases (vertexCursorSpec_permitted_iff g (v ++ [x])).mp hp' with ⟨hsub', hnd'⟩
  have hle' : (v ++ [x]).length ≤ g.raw.dom.card := by
    rw [← List.toFinset_card_of_nodup hnd']
    exact Finset.card_le_card hsub'
  rw [List.length_append, List.length_singleton] at hle' ⊢
  omega

/-- Convergence variant `||g.suc s|| - ||v||` for `succCursorSpec g s` (`main.tex:1406`). -/
theorem succCursorSpec_isVariant {vt : Type u} [DecidableEq vt] (g : GraphModel vt) (s : vt) :
    (succCursorSpec g s).IsVariant (fun v => (g.raw.suc s).card - v.length) := by
  rw [CursorSpec.isVariant_iff]
  intro v x _ _ hp'
  rcases (succCursorSpec_permitted_iff g s (v ++ [x])).mp hp' with ⟨hsub', hnd'⟩
  have hle' : (v ++ [x]).length ≤ (g.raw.suc s).card := by
    rw [← List.toFinset_card_of_nodup hnd']
    exact Finset.card_le_card hsub'
  rw [List.length_append, List.length_singleton] at hle' ⊢
  omega

/-- Conforming lists for `vertexCursorSpec g` are precisely duplicate-free enumerations of
`g.raw.dom`. -/
theorem vertexCursorSpec_conformingList_iff {vt : Type u} [DecidableEq vt]
    (g : GraphModel vt) (xs : List vt) :
    (vertexCursorSpec g).ConformingList xs ↔ xs.Nodup ∧ xs.toFinset = g.raw.dom := by
  rw [CursorSpec.conformingList_iff]
  constructor
  · rintro ⟨hperm, _, hcomp⟩
    have hp := (vertexCursorSpec_permitted_iff g xs).mp (by
      simpa only [List.take_length] using hperm xs.length (le_refl _))
    exact ⟨hp.2, (vertexCursorSpec_complete_iff g xs).mp hcomp⟩
  · rintro ⟨hnd, hset⟩
    refine ⟨?_, ?_, (vertexCursorSpec_complete_iff g xs).mpr hset⟩
    · intro i _
      refine (vertexCursorSpec_permitted_iff g (xs.take i)).mpr ⟨?_, hnd.take⟩
      intro z hz
      rw [← hset, List.mem_toFinset]
      exact List.mem_of_mem_take (List.mem_toFinset.mp hz)
    · intro i hi hcomp
      have heq : (xs.take i).toFinset = g.raw.dom := (vertexCursorSpec_complete_iff g _).mp hcomp
      have hcard : (xs.take i).length = xs.length := by
        rw [← List.toFinset_card_of_nodup hnd.take, heq, ← hset,
          List.toFinset_card_of_nodup hnd]
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at hcard
      omega

/-- Conforming lists for `succCursorSpec g s` are precisely duplicate-free enumerations of
`g.raw.suc s`. -/
theorem succCursorSpec_conformingList_iff {vt : Type u} [DecidableEq vt]
    (g : GraphModel vt) (s : vt) (xs : List vt) :
    (succCursorSpec g s).ConformingList xs ↔ xs.Nodup ∧ xs.toFinset = g.raw.suc s := by
  rw [CursorSpec.conformingList_iff]
  constructor
  · rintro ⟨hperm, _, hcomp⟩
    have hp := (succCursorSpec_permitted_iff g s xs).mp (by
      simpa only [List.take_length] using hperm xs.length (le_refl _))
    have heq := (nodup_subset_card_eq_iff_toFinset_eq hp.2 hp.1).mp
      ((succCursorSpec_complete_iff g s xs).mp hcomp)
    exact ⟨hp.2, heq⟩
  · rintro ⟨hnd, hset⟩
    have hlen : xs.length = (g.raw.suc s).card := by
      rw [← List.toFinset_card_of_nodup hnd, hset]
    refine ⟨?_, ?_, (succCursorSpec_complete_iff g s xs).mpr hlen⟩
    · intro i _
      refine (succCursorSpec_permitted_iff g s (xs.take i)).mpr ⟨?_, hnd.take⟩
      intro z hz
      rw [← hset, List.mem_toFinset]
      exact List.mem_of_mem_take (List.mem_toFinset.mp hz)
    · intro i hi hcomp
      have hcard : (xs.take i).length = (g.raw.suc s).card :=
        (succCursorSpec_complete_iff g s _).mp hcomp
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), ← hlen] at hcard
      omega

/-- Every `GraphModel` admits at least one conforming vertex enumeration (via `Finset.toList`). -/
theorem exists_conformingList_vertexCursor {vt : Type u} [DecidableEq vt] (g : GraphModel vt) :
    ∃ xs, (vertexCursorSpec g).ConformingList xs := by
  classical
  refine ⟨g.raw.dom.toList, (vertexCursorSpec_conformingList_iff g _).mpr
    ⟨Finset.nodup_toList _, ?_⟩⟩
  ext x
  simp only [List.mem_toFinset, Finset.mem_toList]

/-- Every `GraphModel` and vertex admits at least one conforming successor enumeration. -/
theorem exists_conformingList_succCursor {vt : Type u} [DecidableEq vt]
    (g : GraphModel vt) (s : vt) :
    ∃ xs, (succCursorSpec g s).ConformingList xs := by
  classical
  refine ⟨(g.raw.suc s).toList, (succCursorSpec_conformingList_iff g s _).mpr
    ⟨Finset.nodup_toList _, ?_⟩⟩
  ext x
  simp only [List.mem_toFinset, Finset.mem_toList]

/-! ### Section 8.3: `union` with Exact `union_outer` and `union_inner` (`main.tex:1392-1463`) -/

/-- Exact outer loop invariant `union_outer` from `main.tex:1425-1430`. -/
def unionOuter {vt : Type u} [DecidableEq vt] (g1 g2 : GraphModel vt)
    (visited : List vt) (acc : RawGraph vt) : Prop :=
  acc.dom = visited.toFinset ∪ g2.raw.dom ∧
  (∀ v ∈ visited, acc.suc v = g1.raw.suc v ∪ g2.raw.suc v) ∧
  (∀ v ∈ acc.dom \ visited.toFinset, acc.suc v = g2.raw.suc v)

/-- Exact inner loop invariant `union_inner` from `main.tex:1436-1456`. -/
def unionInner {vt : Type u} [DecidableEq vt] (g1 g2 : GraphModel vt) (src : vt)
    (visited' : List vt) (acc' : RawGraph vt) (visited : List vt) (_acc : RawGraph vt) : Prop :=
  acc'.dom = visited.toFinset ∪ g2.raw.dom ∧
  (∀ v ∈ acc'.dom \ visited.toFinset, acc'.suc v = g2.raw.suc v) ∧
  (∀ v ∈ visited, v ≠ src → acc'.suc v = g1.raw.suc v ∪ g2.raw.suc v) ∧
  acc'.suc src = visited'.toFinset ∪ g2.raw.suc src

/-- The paper's nested `union` algorithm (`main.tex:1401-1408`), parameterized over conforming
enumerations `outerXs` of `g1.dom` and `innerXs v` of `g1.suc v`. -/
def graphUnion {vt : Type u} [DecidableEq vt] (g2 : GraphModel vt)
    (outerXs : List vt) (innerXs : vt → List vt) : RawGraph vt :=
  outerXs.foldl
    (fun g v => (innerXs v).foldl (fun acc e => acc.addEdge v e) (g.addVertex v))
    g2.raw.copy

/-- **Verification of `union`** (`main.tex:1392-1463`):
using the paper's exact `unionOuter` (`main.tex:1425-1430`) and `unionInner` (`main.tex:1436-1456`)
invariants together with `ZeroOutsideDom`, for every conforming traversal of `g1`'s vertices and
successors, `graphUnion` restores the full `GraphInvariant` (`DomClosed ∧ ZeroOutsideDom`) and
satisfies `gr.dom = g1.dom ∪ g2.dom ∧ ∀ src, gr.suc src = g1.suc src ∪ g2.suc src`. -/
theorem union_sound {vt : Type u} [DecidableEq vt] (g1 g2 : GraphModel vt)
    {outerXs : List vt} (hOuter : (vertexCursorSpec g1).ConformingList outerXs)
    {innerXs : vt → List vt}
    (hInner : ∀ v ∈ outerXs, (succCursorSpec g1 v).ConformingList (innerXs v)) :
    let gr := graphUnion g2 outerXs innerXs
    gr.GraphInvariant ∧
    gr.dom = g1.raw.dom ∪ g2.raw.dom ∧
    ∀ src, gr.suc src = g1.raw.suc src ∪ g2.raw.suc src := by
  have hnest := nestedCursorFold_sound
    (vertexCursorSpec g1) (succCursorSpec g1) g2.raw.copy
    (fun g v => g.addVertex v) (fun v g e => g.addEdge v e)
    (fun acc vis => unionOuter g1 g2 vis acc ∧ acc.ZeroOutsideDom)
    (fun src acc' vis' acc vis => unionInner g1 g2 src vis' acc' vis acc ∧ acc'.ZeroOutsideDom)
    (by
      refine ⟨⟨?_, ?_, ?_⟩, g2.zero_outside_dom⟩
      · simp only [RawGraph.copy_eq, List.toFinset_nil, Finset.empty_union]
      · intro v hv; exact absurd hv List.not_mem_nil
      · intro v _; rfl)
    (by
      intro acc vis src _ _ hpvx ⟨⟨hdom, hvis, hunvis⟩, hzero⟩
      have hnd : (vis ++ [src]).Nodup := ((vertexCursorSpec_permitted_iff g1 _).mp hpvx).2
      have hsrcNotMem : src ∉ vis := by
        rw [List.nodup_append] at hnd
        intro hmem
        exact hnd.2.2 src hmem src (List.mem_singleton_self _) rfl
      have hdom' : (acc.addVertex src).dom = (vis ++ [src]).toFinset ∪ g2.raw.dom := by
        rw [RawGraph.addVertex_dom, hdom, List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq]
        ext z
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        tauto
      refine ⟨⟨hdom', ?_, ?_, ?_⟩, RawGraph.addVertex_zeroOutsideDom hzero src⟩
      · intro v hv
        rw [Finset.mem_sdiff] at hv
        have hvne : v ≠ src := by
          intro hEq
          subst hEq
          exact hv.2 (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
        have hvNotOld : v ∉ vis.toFinset := fun hm =>
          hv.2 (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hm)))
        have hvOldDom : v ∈ acc.dom := by
          rw [RawGraph.addVertex_dom, Finset.mem_insert] at hv
          exact hv.1.resolve_left hvne
        exact hunvis v (Finset.mem_sdiff.mpr ⟨hvOldDom, hvNotOld⟩)
      · intro v hv hvne
        rcases List.mem_append.mp hv with hvOld | hvSrc
        · exact hvis v hvOld
        · exact absurd (List.mem_singleton.mp hvSrc) hvne
      · simp only [RawGraph.addVertex_suc, List.toFinset_nil, Finset.empty_union]
        by_cases hsrc2 : src ∈ g2.raw.dom
        · have hsrcDom : src ∈ acc.dom := by
            rw [hdom]
            exact Finset.mem_union_right _ hsrc2
          exact hunvis src (Finset.mem_sdiff.mpr ⟨hsrcDom, fun hm =>
            hsrcNotMem (List.mem_toFinset.mp hm)⟩)
        · have hsrcNotDom : src ∉ acc.dom := by
            rw [hdom, Finset.mem_union]
            rintro (hm | hm)
            · exact hsrcNotMem (List.mem_toFinset.mp hm)
            · exact hsrc2 hm
          rw [hzero src hsrcNotDom, g2.zero_outside_dom src hsrc2])
    (by
      intro acc vis src _ _ _ _ acc' vis' e _ _ _ ⟨⟨hdom', hunvis', hother', hsrc'⟩, hzero'⟩
      have hsrcDom' : src ∈ acc'.dom := by
        rw [hdom']
        exact Finset.mem_union_left _
          (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
      refine ⟨⟨hdom', ?_, ?_, ?_⟩, RawGraph.addEdge_zeroOutsideDom hzero' hsrcDom' e⟩
      · intro v hv
        rw [RawGraph.addEdge_dom, Finset.mem_sdiff] at hv
        have hvne : v ≠ src := fun hEq =>
          hv.2 (hEq ▸ List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
        rw [RawGraph.addEdge_suc_of_ne acc' hvne]
        exact hunvis' v (Finset.mem_sdiff.mpr hv)
      · intro v hv hvne
        rw [RawGraph.addEdge_suc_of_ne acc' hvne]
        exact hother' v hv hvne
      · rw [RawGraph.addEdge_suc_self, hsrc', List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq]
        ext z
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        tauto)
    (by
      intro acc vis src acc' vis' _ _ _ _ hp' hc' ⟨⟨hdom', hunvis', hother', hsrc'⟩, hzero'⟩
      have hvis'Eq : vis'.toFinset = g1.raw.suc src :=
        (succCursorSpec_complete_iff_toFinset_eq g1 src hp').mp hc'
      refine ⟨⟨hdom', ?_, hunvis'⟩, hzero'⟩
      intro v hv
      by_cases hvs : v = src
      · subst hvs
        rw [hsrc', hvis'Eq]
      · exact hother' v hv hvs)
    hOuter hInner
  rcases hnest with ⟨⟨⟨hdom, hvis, hunvis⟩, hzero⟩, hcomp⟩
  have houterEq : outerXs.toFinset = g1.raw.dom :=
    (vertexCursorSpec_complete_iff g1 outerXs).mp hcomp
  have hdomFinal : (graphUnion g2 outerXs innerXs).dom = g1.raw.dom ∪ g2.raw.dom := by
    dsimp only [graphUnion]
    rw [← houterEq]
    exact hdom
  have hsucFinal : ∀ src,
      (graphUnion g2 outerXs innerXs).suc src = g1.raw.suc src ∪ g2.raw.suc src := by
    intro src
    dsimp only [graphUnion]
    by_cases h1 : src ∈ g1.raw.dom
    · exact hvis src (List.mem_toFinset.mp (houterEq.symm ▸ h1))
    · by_cases h2 : src ∈ g2.raw.dom
      · have hmemSdiff : src ∈ (graphUnion g2 outerXs innerXs).dom \ outerXs.toFinset := by
          rw [Finset.mem_sdiff, hdomFinal, houterEq]
          exact ⟨Finset.mem_union_right _ h2, h1⟩
        rw [hunvis src hmemSdiff, g1.zero_outside_dom src h1, Finset.empty_union]
      · have hnotDom : src ∉ (graphUnion g2 outerXs innerXs).dom := by
          rw [hdomFinal, Finset.mem_union]
          rintro (h | h)
          · exact h1 h
          · exact h2 h
        rw [hzero src hnotDom, g1.zero_outside_dom src h1, g2.zero_outside_dom src h2,
          Finset.empty_union]
  have hclosed : (graphUnion g2 outerXs innerXs).DomClosed := by
    intro v₁ v₂ _ hv₂
    rw [hsucFinal, Finset.mem_union] at hv₂
    rw [hdomFinal, Finset.mem_union]
    rcases hv₂ with h1 | h2
    · exact Or.inl (g1.adj_mem_dom_right ((g1.toDigraph_adj v₁ v₂).mpr h1))
    · exact Or.inr (g2.adj_mem_dom_right ((g2.toDigraph_adj v₁ v₂).mpr h2))
  exact ⟨⟨hclosed, hzero⟩, hdomFinal, hsucFinal⟩

/-- Invariant-preserving `union` repair using `GraphModel.addEdgeClosed`: maintains full
`GraphInvariant` at every intermediate step as well as the exact union specification. -/
def graphUnionClosed {vt : Type u} [DecidableEq vt] (g2 : GraphModel vt)
    (outerXs : List vt) (innerXs : vt → List vt) : GraphModel vt :=
  outerXs.foldl
    (fun g v => (innerXs v).foldl (fun acc e => acc.addEdgeClosed v e) (g.addVertex v))
    g2.copy

/-- **Sharp Repair Verification (`unionClosed_sound`)**:
using `GraphModel.addEdgeClosed`, every intermediate accumulator is a valid `GraphModel`
satisfying `GraphInvariant`, and the output equals the full union of `g1` and `g2`. -/
theorem unionClosed_sound {vt : Type u} [DecidableEq vt] (g1 g2 : GraphModel vt)
    {outerXs : List vt} (hOuter : (vertexCursorSpec g1).ConformingList outerXs)
    {innerXs : vt → List vt}
    (hInner : ∀ v ∈ outerXs, (succCursorSpec g1 v).ConformingList (innerXs v)) :
    let gr := graphUnionClosed g2 outerXs innerXs
    gr.raw.dom = g1.raw.dom ∪ g2.raw.dom ∧
    ∀ src, gr.raw.suc src = g1.raw.suc src ∪ g2.raw.suc src := by
  have hnest := nestedCursorFold_sound
    (vertexCursorSpec g1) (succCursorSpec g1) g2.copy
    (fun g v => g.addVertex v) (fun v g e => g.addEdgeClosed v e)
    (fun acc vis =>
      vis.toFinset ∪ g2.raw.dom ⊆ acc.raw.dom ∧
      acc.raw.dom ⊆ g1.raw.dom ∪ g2.raw.dom ∧
      (∀ v ∈ vis, acc.raw.suc v = g1.raw.suc v ∪ g2.raw.suc v) ∧
      (∀ v, v ∉ vis → acc.raw.suc v = g2.raw.suc v))
    (fun src acc' vis' _ vis =>
      vis.toFinset ∪ g2.raw.dom ⊆ acc'.raw.dom ∧
      acc'.raw.dom ⊆ g1.raw.dom ∪ g2.raw.dom ∧
      (∀ v ∈ vis, v ≠ src → acc'.raw.suc v = g1.raw.suc v ∪ g2.raw.suc v) ∧
      (∀ v, v ∉ vis → acc'.raw.suc v = g2.raw.suc v) ∧
      acc'.raw.suc src = vis'.toFinset ∪ g2.raw.suc src)
    (by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [GraphModel.copy_raw, List.toFinset_nil, Finset.empty_union, Finset.Subset.refl]
      · exact Finset.subset_union_right
      · intro v hv; exact absurd hv List.not_mem_nil
      · intro _ _; rfl)
    (by
      intro acc vis src _ _ hpvx ⟨hsubL, hsubR, hvis, hunvis⟩
      rcases (vertexCursorSpec_permitted_iff g1 _).mp hpvx with ⟨hsub1, hnd⟩
      have hsrcNot : src ∉ vis := by
        rw [List.nodup_append] at hnd
        intro hmem
        exact hnd.2.2 src hmem src (List.mem_singleton_self _) rfl
      have hsrcDom1 : src ∈ g1.raw.dom :=
        hsub1 (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro z hz
        simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_union, Finset.mem_singleton] at hz
        rw [GraphModel.addVertex_raw, RawGraph.addVertex_dom, Finset.mem_insert]
        rcases hz with (hzv | rfl) | hz2
        · exact Or.inr (hsubL (Finset.mem_union_left _ hzv))
        · exact Or.inl rfl
        · exact Or.inr (hsubL (Finset.mem_union_right _ hz2))
      · intro z hz
        rw [GraphModel.addVertex_raw, RawGraph.addVertex_dom, Finset.mem_insert] at hz
        rcases hz with rfl | hz'
        · exact Finset.mem_union_left _ hsrcDom1
        · exact hsubR hz'
      · intro v hv hvne
        rcases List.mem_append.mp hv with hvOld | hvSrc
        · exact hvis v hvOld
        · exact absurd (List.mem_singleton.mp hvSrc) hvne
      · intro v hv
        exact hunvis v (fun h => hv (List.mem_append_left _ h))
      · simp only [GraphModel.addVertex_raw, RawGraph.addVertex_suc, List.toFinset_nil,
          Finset.empty_union]
        exact hunvis src hsrcNot)
    (by
      intro acc vis src _ _ _ _ acc' vis' e _ _ hpe' ⟨hsubL, hsubR, hother, hunvis, hsrc⟩
      have heSuc : e ∈ g1.raw.suc src :=
        ((succCursorSpec_permitted_iff g1 src _).mp hpe').1
          (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
      have heDom1 : e ∈ g1.raw.dom := g1.adj_mem_dom_right ((g1.toDigraph_adj src e).mpr heSuc)
      have hsrcDom1 : src ∈ g1.raw.dom := g1.adj_mem_dom_left ((g1.toDigraph_adj src e).mpr heSuc)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_dom]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsubL hz))
      · intro z hz
        rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_dom] at hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_union_left _ hsrcDom1
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact Finset.mem_union_left _ heDom1
          · exact hsubR hz''
      · intro v hv hvne
        rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_suc_of_ne _ hvne]
        exact hother v hv hvne
      · intro v hv
        have hvne : v ≠ src := fun hEq =>
          hv (hEq ▸ List.mem_append_right _ (List.mem_singleton_self _))
        rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_suc_of_ne _ hvne]
        exact hunvis v hv
      · rw [GraphModel.addEdgeClosed_raw, RawGraph.addEdgeClosed_suc_self, hsrc,
          List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
        ext z
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        tauto)
    (by
      intro acc vis src acc' vis' _ _ _ _ hp' hc' ⟨hsubL, hsubR, hother, hunvis, hsrc⟩
      have hvis'Eq : vis'.toFinset = g1.raw.suc src :=
        (succCursorSpec_complete_iff_toFinset_eq g1 src hp').mp hc'
      refine ⟨hsubL, hsubR, ?_, hunvis⟩
      intro v hv
      by_cases hvs : v = src
      · subst hvs
        rw [hsrc, hvis'Eq]
      · exact hother v hv hvs)
    hOuter hInner
  rcases hnest with ⟨⟨hsubL, hsubR, hvis, hunvis⟩, hcomp⟩
  have houterEq : outerXs.toFinset = g1.raw.dom :=
    (vertexCursorSpec_complete_iff g1 outerXs).mp hcomp
  rw [houterEq] at hsubL
  refine ⟨Finset.Subset.antisymm hsubR hsubL, ?_⟩
  intro src
  dsimp only [graphUnionClosed]
  by_cases h1 : src ∈ g1.raw.dom
  · exact hvis src (List.mem_toFinset.mp (houterEq.symm ▸ h1))
  · have hnotMem : src ∉ outerXs := fun h => h1 (houterEq ▸ List.mem_toFinset.mpr h)
    rw [hunvis src hnotMem, g1.zero_outside_dom src h1, Finset.empty_union]

end Papers.arxiv_2506_20310

end
