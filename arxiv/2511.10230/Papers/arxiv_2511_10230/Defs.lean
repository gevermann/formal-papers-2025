module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny,
"Testing H-freeness on sparse graphs, the case of bounded expansion", arXiv:2511.10230 (v1),
https://arxiv.org/abs/2511.10230. Original paper copyright (c) 2025 Samuel Humeau, Mamadou
Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Shared Carriers for Testing $H$-Freeness on Bounded-Expansion Graphs

This module defines the shared graph-theoretic and property-testing carriers for the formalization
of Humeau, Kanté, Mock, Picavet, and Vigny, *"Testing $H$-freeness on sparse graphs, the case of
bounded expansion"* (`arXiv:2511.10230v1`), building directly on Mathlib's `SimpleGraph.Copy` and
`SimpleGraph.Free` and `PaperLib`'s `SimpleGraph.HasNoIsolatedVertices`:

1. **Copy images, edge-disjointness, and union subgraphs $G[\mathcal{H}]$** (`2-prelim.tex:15-20`):
   `copyVertexFinset`, `copyEdgeFinset`, `AreEdgeDisjoint`, `IsEdgeDisjointFamily`,
   `copyUnionEdges`, `copyUnionGraph`, `copyUnionVerts`, `copyInCopyUnionGraph`.
2. **Non-isolated vertices** (`2-prelim.tex:153, 158`, `3-graph-version.tex:94-95`):
   bridges for `SimpleGraph.HasNoIsolatedVertices`, `nonIsolatedVerts`, `nonIsolatedSubgraph`.
3. **$\varepsilon$-farness and finite-family $H$-freeness** (`2-prelim.tex:69, 85-106`):
   `IsEpsFar`, `IsEpsFarSubgraphFree`, `IsFamilySubgraphFree`, `IsEpsFarFamilySubgraphFree`.
4. **Degree-preserving subgraphs** (`3-graph-version.tex:56-62`):
   `IsDegreePreservedVertex`, `IsDegreePreservingSubgraph`, `IsDegreePreservingCopySet`.

## Main declarations

* `Papers.arxiv_2511_10230.copyVertexFinset`, `Papers.arxiv_2511_10230.copyEdgeFinset`,
  `Papers.arxiv_2511_10230.AreEdgeDisjoint`, `Papers.arxiv_2511_10230.IsEdgeDisjointFamily`
* `Papers.arxiv_2511_10230.copyUnionEdges`, `Papers.arxiv_2511_10230.copyUnionGraph`,
  `Papers.arxiv_2511_10230.copyUnionVerts`, `Papers.arxiv_2511_10230.copyInCopyUnionGraph`,
  `Papers.arxiv_2511_10230.activeCopyUnionGraph`,
  `Papers.arxiv_2511_10230.copyInActiveCopyUnionGraph`
* `Papers.arxiv_2511_10230.hasNoIsolatedVertices_iff_forall_degree_pos`,
  `Papers.arxiv_2511_10230.nonIsolatedVerts`, `Papers.arxiv_2511_10230.nonIsolatedSubgraph`,
  `Papers.arxiv_2511_10230.hasNoIsolatedVertices_nonIsolatedSubgraph`
* `Papers.arxiv_2511_10230.IsEpsFar`, `Papers.arxiv_2511_10230.IsEpsFarSubgraphFree`,
  `Papers.arxiv_2511_10230.IsFamilySubgraphFree`,
  `Papers.arxiv_2511_10230.IsEpsFarFamilySubgraphFree`
* `Papers.arxiv_2511_10230.IsDegreePreservedVertex`,
  `Papers.arxiv_2511_10230.IsDegreePreservingSubgraph`,
  `Papers.arxiv_2511_10230.IsDegreePreservingCopySet`

## Source correspondence

* Definition 2.1 (`2-prelim.tex:15-20`) ↔ `SimpleGraph.Copy`, `copyVertexFinset`, `copyEdgeFinset`,
  `AreEdgeDisjoint`, `IsEdgeDisjointFamily`, `copyUnionEdges`, `copyUnionGraph`, `copyUnionVerts`,
  `activeCopyUnionGraph`, `copyInActiveCopyUnionGraph`.
* Section 2.1 (`2-prelim.tex:22-23`) ↔ `SimpleGraph.Free`, `SimpleGraph.IsContained`.
* Section 2.3 (`2-prelim.tex:69`) ↔ `IsEpsFar`, `IsEpsFarSubgraphFree`.
* Section 2.4 (`2-prelim.tex:85-92, 153, 158`) ↔ `IsFamilySubgraphFree`,
  `IsEpsFarFamilySubgraphFree`, `SimpleGraph.HasNoIsolatedVertices`, `nonIsolatedVerts`,
  `nonIsolatedSubgraph`.
* Section 3.1 Definition (`3-graph-version.tex:56-62`) ↔ `IsDegreePreservedVertex`,
  `IsDegreePreservingSubgraph`, `IsDegreePreservingCopySet`.

## Formalization Notes

None in the shared definitions; downstream errata are documented in their respective modules.
-/

public section

namespace Papers.arxiv_2511_10230

open SimpleGraph
open scoped Finset

variable {W V : Type*}

/-! ### 1. Copy Helpers on Canonical `SimpleGraph.Copy` (`2-prelim.tex:15-20`) -/

section CopyHelpers

variable {H : SimpleGraph W} {G : SimpleGraph V}

/-- Push a copy `h : SimpleGraph.Copy H G'` forward along `G' ≤ G`. -/
def copyOfLE {G' G : SimpleGraph V} (hle : G' ≤ G) (h : SimpleGraph.Copy H G') :
    SimpleGraph.Copy H G :=
  (SimpleGraph.Copy.ofLE G' G hle).comp h

@[simp]
theorem copyOfLE_apply {G' G : SimpleGraph V} (hle : G' ≤ G) (h : SimpleGraph.Copy H G')
    (u : W) : copyOfLE hle h u = h u := by
  unfold copyOfLE; rfl

/-- Lift a copy `h : SimpleGraph.Copy H G` to `G'` once all mapped edges of `H` lie in `G'`. -/
def copyLiftOfSubset {G' G : SimpleGraph V} (h : SimpleGraph.Copy H G)
    (hsub : ∀ {u v : W}, H.Adj u v → G'.Adj (h u) (h v)) : SimpleGraph.Copy H G' where
  toHom := ⟨h, hsub⟩
  injective' := h.injective

@[simp]
theorem copyLiftOfSubset_apply {G' G : SimpleGraph V} (h : SimpleGraph.Copy H G)
    (hsub : ∀ {u v : W}, H.Adj u v → G'.Adj (h u) (h v)) (u : W) :
    copyLiftOfSubset h hsub u = h u := by
  unfold copyLiftOfSubset; rfl

/-- The finset of vertices of `G` in the image of a copy `h : SimpleGraph.Copy H G`. -/
def copyVertexFinset [Fintype W] [DecidableEq V] (h : SimpleGraph.Copy H G) : Finset V :=
  Finset.univ.image h

theorem copyVertexFinset_def [Fintype W] [DecidableEq V] (h : SimpleGraph.Copy H G) :
    copyVertexFinset h = Finset.univ.image h := by
  unfold copyVertexFinset; rfl

@[simp]
theorem mem_copyVertexFinset [Fintype W] [DecidableEq V] (h : SimpleGraph.Copy H G) {v : V} :
    v ∈ copyVertexFinset h ↔ ∃ a : W, h a = v := by
  simp [copyVertexFinset]

theorem apply_mem_copyVertexFinset [Fintype W] [DecidableEq V] (h : SimpleGraph.Copy H G)
    (a : W) : h a ∈ copyVertexFinset h :=
  (mem_copyVertexFinset h).mpr ⟨a, rfl⟩

@[simp]
theorem card_copyVertexFinset [Fintype W] [DecidableEq V] (h : SimpleGraph.Copy H G) :
    (copyVertexFinset h).card = Fintype.card W := by
  have hinj : Function.Injective (h : W → V) := fun _ _ hab ↦ h.injective hab
  rw [copyVertexFinset, Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- The induced embedding on unordered vertex pairs `Sym2 W ↪ Sym2 V` of a copy `h`. -/
def copyEdgeEmbedding (h : SimpleGraph.Copy H G) : Sym2 W ↪ Sym2 V :=
  ⟨Sym2.map h, Sym2.map.injective h.injective⟩

@[simp]
theorem copyEdgeEmbedding_mk (h : SimpleGraph.Copy H G) (a b : W) :
    copyEdgeEmbedding h s(a, b) = s(h a, h b) := by
  unfold copyEdgeEmbedding; rfl

/-- The finset of edges of `G` belonging to the image of a copy `h : SimpleGraph.Copy H G`. -/
def copyEdgeFinset [Fintype W] [DecidableRel H.Adj] (h : SimpleGraph.Copy H G) : Finset (Sym2 V) :=
  H.edgeFinset.map (copyEdgeEmbedding h)

theorem copyEdgeFinset_def [Fintype W] [DecidableRel H.Adj] (h : SimpleGraph.Copy H G) :
    copyEdgeFinset h = H.edgeFinset.map (copyEdgeEmbedding h) := by
  unfold copyEdgeFinset; rfl

@[simp]
theorem card_copyEdgeFinset [Fintype W] [DecidableRel H.Adj] (h : SimpleGraph.Copy H G) :
    (copyEdgeFinset h).card = H.edgeFinset.card :=
  Finset.card_map _

theorem mem_copyEdgeFinset [Fintype W] [DecidableRel H.Adj] (h : SimpleGraph.Copy H G)
    {e : Sym2 V} :
    e ∈ copyEdgeFinset h ↔ ∃ e' ∈ H.edgeFinset, copyEdgeEmbedding h e' = e :=
  Finset.mem_map

@[simp]
theorem mk_mem_copyEdgeFinset_iff [Fintype W] [DecidableRel H.Adj] (h : SimpleGraph.Copy H G)
    {a b : W} : s(h a, h b) ∈ copyEdgeFinset h ↔ H.Adj a b := by
  rw [copyEdgeFinset, ← copyEdgeEmbedding_mk, Finset.mem_map' (copyEdgeEmbedding h),
    SimpleGraph.mem_edgeFinset, mem_edgeSet]

/-- Every edge in the image of a copy `h : SimpleGraph.Copy H G` is an edge of `G`. -/
theorem copyEdgeFinset_subset [Fintype W] [Fintype V] [DecidableRel H.Adj] [DecidableRel G.Adj]
    (h : SimpleGraph.Copy H G) : copyEdgeFinset h ⊆ G.edgeFinset := by
  intro e he
  rw [mem_copyEdgeFinset] at he
  rcases he with ⟨e', he', rfl⟩
  induction e' using Sym2.ind with
  | _ a b =>
    rw [copyEdgeEmbedding_mk]
    rw [SimpleGraph.mem_edgeFinset, mem_edgeSet] at he' ⊢
    exact h.toHom.map_adj he'

end CopyHelpers

/-! ### 2. Edge-Disjoint Copies and the Union Subgraph $G[\mathcal{H}]$ (`2-prelim.tex:18-20`) -/

section CopyUnion

variable {H : SimpleGraph W} {G : SimpleGraph V}

/-- Two copies `h₁, h₂` of `H` in `G` are edge-disjoint if their edge finsets in `G` are
disjoint. -/
def AreEdgeDisjoint [Fintype W] [DecidableRel H.Adj] (h₁ h₂ : SimpleGraph.Copy H G) : Prop :=
  Disjoint (copyEdgeFinset h₁) (copyEdgeFinset h₂)

theorem areEdgeDisjoint_def [Fintype W] [DecidableRel H.Adj] (h₁ h₂ : SimpleGraph.Copy H G) :
    AreEdgeDisjoint h₁ h₂ = Disjoint (copyEdgeFinset h₁) (copyEdgeFinset h₂) := by
  unfold AreEdgeDisjoint; rfl

@[simp]
theorem areEdgeDisjoint_iff [Fintype W] [DecidableRel H.Adj] {h₁ h₂ : SimpleGraph.Copy H G} :
    AreEdgeDisjoint h₁ h₂ ↔ Disjoint (copyEdgeFinset h₁) (copyEdgeFinset h₂) :=
  Iff.rfl

@[symm]
theorem AreEdgeDisjoint.symm [Fintype W] [DecidableRel H.Adj] {h₁ h₂ : SimpleGraph.Copy H G}
    (h : AreEdgeDisjoint h₁ h₂) : AreEdgeDisjoint h₂ h₁ :=
  Disjoint.symm h

/-- A finite family `ℋ` of copies of `H` in `G` is pairwise edge-disjoint. -/
def IsEdgeDisjointFamily [Fintype W] [DecidableRel H.Adj]
    (ℋ : Finset (SimpleGraph.Copy H G)) : Prop :=
  (ℋ : Set (SimpleGraph.Copy H G)).Pairwise (AreEdgeDisjoint (H := H) (G := G))

theorem isEdgeDisjointFamily_def [Fintype W] [DecidableRel H.Adj]
    (ℋ : Finset (SimpleGraph.Copy H G)) :
    IsEdgeDisjointFamily ℋ =
      (ℋ : Set (SimpleGraph.Copy H G)).Pairwise (AreEdgeDisjoint (H := H) (G := G)) := by
  unfold IsEdgeDisjointFamily; rfl

theorem isEdgeDisjointFamily_iff [Fintype W] [DecidableRel H.Adj]
    {ℋ : Finset (SimpleGraph.Copy H G)} :
    IsEdgeDisjointFamily ℋ ↔
      ∀ h₁ ∈ ℋ, ∀ h₂ ∈ ℋ, h₁ ≠ h₂ →
        Disjoint (copyEdgeFinset h₁) (copyEdgeFinset h₂) :=
  Iff.rfl

@[simp]
theorem isEdgeDisjointFamily_empty [Fintype W] [DecidableRel H.Adj] :
    IsEdgeDisjointFamily (∅ : Finset (SimpleGraph.Copy H G)) := by
  simp [IsEdgeDisjointFamily]

@[simp]
theorem isEdgeDisjointFamily_singleton [Fintype W] [DecidableRel H.Adj]
    (h : SimpleGraph.Copy H G) :
    IsEdgeDisjointFamily ({h} : Finset (SimpleGraph.Copy H G)) := by
  simp [IsEdgeDisjointFamily]

theorem IsEdgeDisjointFamily.subset [Fintype W] [DecidableRel H.Adj]
    {ℋ' ℋ : Finset (SimpleGraph.Copy H G)} (hsub : ℋ' ⊆ ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) : IsEdgeDisjointFamily ℋ' :=
  hdisj.mono hsub

theorem IsEdgeDisjointFamily.insert [Fintype W] [DecidableRel H.Adj]
    [DecidableEq (SimpleGraph.Copy H G)]
    {ℋ : Finset (SimpleGraph.Copy H G)} {h : SimpleGraph.Copy H G}
    (hdisj : IsEdgeDisjointFamily ℋ) (hnew : ∀ h' ∈ ℋ, AreEdgeDisjoint h h') :
    IsEdgeDisjointFamily (insert h ℋ) := by
  rw [IsEdgeDisjointFamily, Finset.coe_insert, Set.pairwise_insert]
  exact ⟨hdisj, fun h' hh' _ ↦ ⟨hnew h' hh', (hnew h' hh').symm⟩⟩

/-- The union of the edge finsets of all copies in `ℋ`, i.e., `E(G[ℋ])`. -/
def copyUnionEdges [Fintype W] [DecidableRel H.Adj] [DecidableEq V]
    (ℋ : Finset (SimpleGraph.Copy H G)) : Finset (Sym2 V) :=
  ℋ.biUnion copyEdgeFinset

theorem copyUnionEdges_def [Fintype W] [DecidableRel H.Adj] [DecidableEq V]
    (ℋ : Finset (SimpleGraph.Copy H G)) :
    copyUnionEdges ℋ = ℋ.biUnion copyEdgeFinset := by
  unfold copyUnionEdges; rfl

@[simp]
theorem mem_copyUnionEdges [Fintype W] [DecidableRel H.Adj] [DecidableEq V]
    {ℋ : Finset (SimpleGraph.Copy H G)} {e : Sym2 V} :
    e ∈ copyUnionEdges ℋ ↔ ∃ h ∈ ℋ, e ∈ copyEdgeFinset h :=
  Finset.mem_biUnion

theorem copyUnionEdges_subset [Fintype W] [Fintype V] [DecidableRel H.Adj]
    [DecidableRel G.Adj] [DecidableEq V] (ℋ : Finset (SimpleGraph.Copy H G)) :
    copyUnionEdges ℋ ⊆ G.edgeFinset :=
  Finset.biUnion_subset.mpr (fun h _ ↦ copyEdgeFinset_subset h)

theorem copyUnionEdges_mono [Fintype W] [DecidableRel H.Adj] [DecidableEq V]
    {ℋ' ℋ : Finset (SimpleGraph.Copy H G)} (hsub : ℋ' ⊆ ℋ) :
    copyUnionEdges ℋ' ⊆ copyUnionEdges ℋ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hsub

/-- If `ℋ` is an edge-disjoint family of copies of `H`, then `|E(G[ℋ])| = |ℋ| · |E(H)|`. -/
theorem card_copyUnionEdges_of_isEdgeDisjointFamily [Fintype W] [DecidableRel H.Adj]
    [DecidableEq V] {ℋ : Finset (SimpleGraph.Copy H G)} (hdisj : IsEdgeDisjointFamily ℋ) :
    (copyUnionEdges ℋ).card = ℋ.card * H.edgeFinset.card := by
  rw [copyUnionEdges, Finset.card_biUnion hdisj]
  simp

/-- The union subgraph `G[ℋ]` defined by the union of the images of the copies in `ℋ`
(Definition 2.1 of `2-prelim.tex:18-20`). -/
def copyUnionGraph (ℋ : Finset (SimpleGraph.Copy H G)) : SimpleGraph V where
  Adj u v := ∃ h ∈ ℋ, ∃ a b : W, H.Adj a b ∧ h a = u ∧ h b = v
  symm := ⟨fun _ _ ⟨h, hh, a, b, hadj, ha, hb⟩ ↦ ⟨h, hh, b, a, hadj.symm, hb, ha⟩⟩
  loopless := ⟨fun _ ⟨h, _, _, _, hadj, ha, hb⟩ ↦
    H.ne_of_adj hadj (h.injective (ha.trans hb.symm))⟩

@[simp]
theorem copyUnionGraph_adj {ℋ : Finset (SimpleGraph.Copy H G)} {u v : V} :
    (copyUnionGraph ℋ).Adj u v ↔
      ∃ h ∈ ℋ, ∃ a b : W, H.Adj a b ∧ h a = u ∧ h b = v :=
  Iff.rfl

instance instDecidableRelCopyUnionGraphAdj [Fintype W] [DecidableEq V] [DecidableRel H.Adj]
    (ℋ : Finset (SimpleGraph.Copy H G)) : DecidableRel (copyUnionGraph ℋ).Adj :=
  fun u v ↦ decidable_of_iff
    (∃ h ∈ ℋ, ∃ a : W, ∃ b : W, H.Adj a b ∧ h a = u ∧ h b = v) (copyUnionGraph_adj.symm)

/-- The union subgraph `G[ℋ]` is a subgraph of `G`. -/
theorem copyUnionGraph_le (ℋ : Finset (SimpleGraph.Copy H G)) : copyUnionGraph ℋ ≤ G := by
  rintro u v ⟨h, _, a, b, hadj, rfl, rfl⟩
  exact h.toHom.map_adj hadj

/-- `G[ℋ]` is monotone with respect to inclusion of copy families `ℋ' ⊆ ℋ`. -/
theorem copyUnionGraph_mono {ℋ' ℋ : Finset (SimpleGraph.Copy H G)} (hsub : ℋ' ⊆ ℋ) :
    copyUnionGraph ℋ' ≤ copyUnionGraph ℋ := by
  rintro u v ⟨h, hh, a, b, hadj, rfl, rfl⟩
  exact ⟨h, hsub hh, a, b, hadj, rfl, rfl⟩

/-- The edge finset of `G[ℋ]` equals `copyUnionEdges ℋ`. -/
theorem edgeFinset_copyUnionGraph [Fintype W] [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] (ℋ : Finset (SimpleGraph.Copy H G)) :
    (copyUnionGraph ℋ).edgeFinset = copyUnionEdges ℋ := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, copyUnionGraph_adj, mem_copyUnionEdges]
    constructor
    · rintro ⟨h, hh, a, b, hadj, rfl, rfl⟩
      exact ⟨h, hh, (mk_mem_copyEdgeFinset_iff h).mpr hadj⟩
    · rintro ⟨h, hh, he⟩
      rw [mem_copyEdgeFinset] at he
      rcases he with ⟨e', he', heq⟩
      induction e' using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet] at he'
        rw [copyEdgeEmbedding_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h, hh, a, b, he', rfl, rfl⟩
        · exact ⟨h, hh, b, a, he'.symm, rfl, rfl⟩

/-- If `ℋ` is an edge-disjoint family of copies of `H`, then `G[ℋ]` has `|ℋ| · |E(H)|` edges. -/
theorem card_edgeFinset_copyUnionGraph_of_isEdgeDisjointFamily [Fintype W] [Fintype V]
    [DecidableEq V] [DecidableRel H.Adj] {ℋ : Finset (SimpleGraph.Copy H G)}
    (hdisj : IsEdgeDisjointFamily ℋ) :
    (copyUnionGraph ℋ).edgeFinset.card = ℋ.card * H.edgeFinset.card := by
  rw [edgeFinset_copyUnionGraph, card_copyUnionEdges_of_isEdgeDisjointFamily hdisj]

/-- Every copy `h ∈ ℋ` lifts to a copy of `H` in the union subgraph `G[ℋ]`. -/
def copyInCopyUnionGraph {ℋ : Finset (SimpleGraph.Copy H G)} {h : SimpleGraph.Copy H G}
    (hh : h ∈ ℋ) : SimpleGraph.Copy H (copyUnionGraph ℋ) :=
  copyLiftOfSubset h (fun {a b} hadj ↦ ⟨h, hh, a, b, hadj, rfl, rfl⟩)

@[simp]
theorem copyInCopyUnionGraph_apply {ℋ : Finset (SimpleGraph.Copy H G)} {h : SimpleGraph.Copy H G}
    (hh : h ∈ ℋ) (u : W) : copyInCopyUnionGraph hh u = h u := by
  unfold copyInCopyUnionGraph; rfl

/-- The finset of vertices of `G` covered by the copies in `ℋ`. -/
def copyUnionVerts [Fintype W] [DecidableEq V]
    (ℋ : Finset (SimpleGraph.Copy H G)) : Finset V :=
  ℋ.biUnion copyVertexFinset

theorem copyUnionVerts_def [Fintype W] [DecidableEq V]
    (ℋ : Finset (SimpleGraph.Copy H G)) :
    copyUnionVerts ℋ = ℋ.biUnion copyVertexFinset := by
  unfold copyUnionVerts; rfl

@[simp]
theorem mem_copyUnionVerts [Fintype W] [DecidableEq V]
    {ℋ : Finset (SimpleGraph.Copy H G)} {v : V} :
    v ∈ copyUnionVerts ℋ ↔ ∃ h ∈ ℋ, ∃ a : W, h a = v := by
  simp [copyUnionVerts]

theorem copyUnionVerts_mono [Fintype W] [DecidableEq V]
    {ℋ' ℋ : Finset (SimpleGraph.Copy H G)} (hsub : ℋ' ⊆ ℋ) :
    copyUnionVerts ℋ' ⊆ copyUnionVerts ℋ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hsub

theorem copyUnionGraph_adj_mem_copyUnionVerts [Fintype W] [DecidableEq V]
    {ℋ : Finset (SimpleGraph.Copy H G)} {u w : V}
    (hadj : (copyUnionGraph ℋ).Adj u w) :
    u ∈ copyUnionVerts ℋ ∧ w ∈ copyUnionVerts ℋ := by
  rcases hadj with ⟨h, hh, a, b, _, rfl, rfl⟩
  exact ⟨mem_copyUnionVerts.mpr ⟨h, hh, a, rfl⟩, mem_copyUnionVerts.mpr ⟨h, hh, b, rfl⟩⟩

/-- Any vertex outside `copyUnionVerts ℋ` has degree `0` in `G[ℋ]`. -/
theorem degree_copyUnionGraph_eq_zero_of_not_mem [Fintype W] [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] {ℋ : Finset (SimpleGraph.Copy H G)} {v : V}
    (hv : v ∉ copyUnionVerts ℋ) :
    (copyUnionGraph ℋ).degree v = 0 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_neighborFinset, copyUnionGraph_adj] at hw
  rcases hw with ⟨h, hh, a, _, _, rfl, _⟩
  exact hv (mem_copyUnionVerts.mpr ⟨h, hh, a, rfl⟩)

/-- The union subgraph `G[ℋ]` viewed on its active vertex subtype `copyUnionVerts ℋ`. -/
def activeCopyUnionGraph [Fintype W] [DecidableEq V]
    (ℋ : Finset (SimpleGraph.Copy H G)) : SimpleGraph (copyUnionVerts ℋ) :=
  (copyUnionGraph ℋ).induce (copyUnionVerts ℋ : Set V)

theorem activeCopyUnionGraph_def [Fintype W] [DecidableEq V]
    (ℋ : Finset (SimpleGraph.Copy H G)) :
    activeCopyUnionGraph ℋ = (copyUnionGraph ℋ).induce (copyUnionVerts ℋ : Set V) := by
  unfold activeCopyUnionGraph; rfl

@[simp]
theorem activeCopyUnionGraph_adj [Fintype W] [DecidableEq V]
    {ℋ : Finset (SimpleGraph.Copy H G)} {u v : copyUnionVerts ℋ} :
    (activeCopyUnionGraph ℋ).Adj u v ↔ (copyUnionGraph ℋ).Adj u.1 v.1 :=
  Iff.rfl

instance instDecidableRelActiveCopyUnionGraphAdj [Fintype W] [DecidableEq V]
    [DecidableRel H.Adj] (ℋ : Finset (SimpleGraph.Copy H G)) :
    DecidableRel (activeCopyUnionGraph ℋ).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((copyUnionGraph ℋ).Adj u.1 v.1))

/-- Every copy `h ∈ ℋ` lifts to a copy of `H` in `activeCopyUnionGraph ℋ`. -/
def copyInActiveCopyUnionGraph [Fintype W] [DecidableEq V]
    {ℋ : Finset (SimpleGraph.Copy H G)} {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) :
    SimpleGraph.Copy H (activeCopyUnionGraph ℋ) where
  toHom :=
    { toFun := fun a ↦ ⟨h a, mem_copyUnionVerts.mpr ⟨h, hh, a, rfl⟩⟩
      map_rel' := fun {a b} hadj ↦ ⟨h, hh, a, b, hadj, rfl, rfl⟩ }
  injective' := fun _ _ heq ↦ h.injective (congrArg Subtype.val heq)

@[simp]
theorem coe_copyInActiveCopyUnionGraph_apply [Fintype W] [DecidableEq V]
    {ℋ : Finset (SimpleGraph.Copy H G)} {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) (a : W) :
    (copyInActiveCopyUnionGraph hh a : V) = h a := by
  unfold copyInActiveCopyUnionGraph; rfl

end CopyUnion

/-! ### 3. Non-Isolated Vertices (`2-prelim.tex:153, 158`, `3-graph-version.tex:94-95`) -/

section NonIsolated

/-- A finite graph `H` has no isolated vertices iff every vertex has positive degree. -/
theorem hasNoIsolatedVertices_iff_forall_degree_pos [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] :
    HasNoIsolatedVertices H ↔ ∀ a : W, 0 < H.degree a := by
  simp [hasNoIsolatedVertices_iff, degree_pos_iff_exists_adj]

/-- When `H` has no isolated vertices, `copyUnionVerts ℋ` equals the set of positive-degree
vertices in `G[ℋ]`. -/
theorem mem_copyUnionVerts_iff_degree_pos [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (hno : HasNoIsolatedVertices H) {v : V} :
    v ∈ copyUnionVerts ℋ ↔ 0 < (copyUnionGraph ℋ).degree v := by
  rw [mem_copyUnionVerts, degree_pos_iff_exists_adj]
  constructor
  · rintro ⟨h, hh, a, rfl⟩
    obtain ⟨b, hadj⟩ := hasNoIsolatedVertices_iff.mp hno a
    exact ⟨h b, h, hh, a, b, hadj, rfl, rfl⟩
  · rintro ⟨w, h, hh, a, b, _, rfl, rfl⟩
    exact ⟨h, hh, a, rfl⟩

/-- If `H` has no isolated vertices and `ℋ` is an edge-disjoint family of copies of `H`, then
at most `deg^{G[ℋ]}(v)` copies in `ℋ` contain `v` (`6-conf-appendix.tex:63-65`). -/
theorem card_filter_mem_le_degree_copyUnionGraph [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (hno : HasNoIsolatedVertices H)
    (hdisj : IsEdgeDisjointFamily ℋ) (v : V) :
    (ℋ.filter (fun h ↦ v ∈ copyVertexFinset h)).card ≤ (copyUnionGraph ℋ).degree v := by
  classical
  have hex : ∀ h : SimpleGraph.Copy H G, ∃ w : V,
      h ∈ ℋ.filter (fun h ↦ v ∈ copyVertexFinset h) →
        (copyUnionGraph ℋ).Adj v w ∧ s(v, w) ∈ copyEdgeFinset h := by
    intro h
    by_cases hh : h ∈ ℋ.filter (fun h ↦ v ∈ copyVertexFinset h)
    · have hh' := hh
      rw [Finset.mem_filter, mem_copyVertexFinset] at hh'
      rcases hh' with ⟨hhℋ, a, rfl⟩
      obtain ⟨b, hadj⟩ := hasNoIsolatedVertices_iff.mp hno a
      exact ⟨h b, fun _ ↦
        ⟨⟨h, hhℋ, a, b, hadj, rfl, rfl⟩, (mk_mem_copyEdgeFinset_iff h).mpr hadj⟩⟩
    · exact ⟨v, fun hmem ↦ False.elim (hh hmem)⟩
  choose f hf using hex
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn f
    (fun h hh ↦ (mem_neighborFinset _ _ _).mpr (hf h hh).1) ?_
  intro h₁ hh₁ h₂ hh₂ hfeq
  by_contra hne
  have hh₁' : h₁ ∈ ℋ := (Finset.mem_filter.mp hh₁).1
  have hh₂' : h₂ ∈ ℋ := (Finset.mem_filter.mp hh₂).1
  have he₁ : s(v, f h₁) ∈ copyEdgeFinset h₁ := (hf h₁ hh₁).2
  have he₂ : s(v, f h₁) ∈ copyEdgeFinset h₂ := hfeq ▸ (hf h₂ hh₂).2
  exact Finset.disjoint_left.mp (hdisj hh₁' hh₂' hne) he₁ he₂

/-- The finset of non-isolated vertices of `H` (`2-prelim.tex:153, 158`). -/
def nonIsolatedVerts [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] : Finset W :=
  Finset.univ.filter (fun a ↦ 0 < H.degree a)

theorem nonIsolatedVerts_def [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    nonIsolatedVerts H = Finset.univ.filter (fun a ↦ 0 < H.degree a) := by
  unfold nonIsolatedVerts; rfl

@[simp]
theorem mem_nonIsolatedVerts [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {a : W} :
    a ∈ nonIsolatedVerts H ↔ 0 < H.degree a := by
  simp [nonIsolatedVerts]

theorem mem_nonIsolatedVerts_of_adj [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {a b : W} (hadj : H.Adj a b) : a ∈ nonIsolatedVerts H :=
  mem_nonIsolatedVerts.mpr ((H.degree_pos_iff_exists_adj a).mpr ⟨b, hadj⟩)

/-- The induced subgraph of `H` on its non-isolated vertices (`2-prelim.tex:153, 158`). -/
def nonIsolatedSubgraph [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    SimpleGraph (nonIsolatedVerts H) :=
  H.induce (nonIsolatedVerts H : Set W)

theorem nonIsolatedSubgraph_def [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    nonIsolatedSubgraph H = H.induce (nonIsolatedVerts H : Set W) := by
  unfold nonIsolatedSubgraph; rfl

@[simp]
theorem nonIsolatedSubgraph_adj [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (u v : nonIsolatedVerts H) :
    (nonIsolatedSubgraph H).Adj u v ↔ H.Adj u.1 v.1 :=
  Iff.rfl

instance instDecidableRelNonIsolatedSubgraphAdj [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : DecidableRel (nonIsolatedSubgraph H).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (H.Adj u.1 v.1))

/-- The non-isolated induced subgraph of `H` has no isolated vertices. -/
theorem hasNoIsolatedVertices_nonIsolatedSubgraph [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : HasNoIsolatedVertices (nonIsolatedSubgraph H) := by
  rintro ⟨a, ha⟩
  rw [mem_nonIsolatedVerts, degree_pos_iff_exists_adj] at ha
  rcases ha with ⟨b, hadj⟩
  exact ⟨⟨b, mem_nonIsolatedVerts_of_adj hadj.symm⟩, hadj⟩

end NonIsolated

/-! ### 4. $\varepsilon$-Farness and Family $H$-Freeness (`2-prelim.tex:69, 85-106`) -/

section Farness

/-- A finite graph `G` is `ε`-far from a graph property `P` if every graph `G'` on `V` satisfying
`P` differs from `G` on more than `ε · |V|` edges (`2-prelim.tex:69`). -/
def IsEpsFar [Fintype V] (P : SimpleGraph V → Prop) (ε : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ G' : SimpleGraph V,
    P G' → ε * (Fintype.card V : ℝ) < ((symmDiff G.edgeSet G'.edgeSet).ncard : ℝ)

theorem isEpsFar_def [Fintype V] (P : SimpleGraph V → Prop) (ε : ℝ) (G : SimpleGraph V) :
    IsEpsFar P ε G =
      ∀ G' : SimpleGraph V,
        P G' → ε * (Fintype.card V : ℝ) < ((symmDiff G.edgeSet G'.edgeSet).ncard : ℝ) := by
  unfold IsEpsFar; rfl

theorem isEpsFar_iff [Fintype V] {P : SimpleGraph V → Prop} {ε : ℝ} {G : SimpleGraph V} :
    IsEpsFar P ε G ↔
      ∀ G' : SimpleGraph V,
        P G' → ε * (Fintype.card V : ℝ) < ((symmDiff G.edgeSet G'.edgeSet).ncard : ℝ) := by
  unfold IsEpsFar; rfl

/-- Characterization of `IsEpsFar` using `Finset.symmDiff` on `edgeFinset`. -/
theorem isEpsFar_iff_symmDiff_edgeFinset [Fintype V] [DecidableEq V]
    {P : SimpleGraph V → Prop} {ε : ℝ} {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsEpsFar P ε G ↔
      ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        P G' → ε * (Fintype.card V : ℝ) < ((symmDiff G.edgeFinset G'.edgeFinset).card : ℝ) := by
  constructor
  · intro hfar G' _ hP
    have hcard : (symmDiff G.edgeFinset G'.edgeFinset).card =
        (symmDiff G.edgeSet G'.edgeSet).ncard := by
      rw [← Set.ncard_coe_finset (symmDiff G.edgeFinset G'.edgeFinset), Finset.coe_symmDiff,
        coe_edgeFinset, coe_edgeFinset]
    rw [hcard]
    exact hfar G' hP
  · intro hfar G' hP
    classical
    have hcard : (symmDiff G.edgeSet G'.edgeSet).ncard =
        (symmDiff G.edgeFinset G'.edgeFinset).card := by
      rw [← Set.ncard_coe_finset (symmDiff G.edgeFinset G'.edgeFinset), Finset.coe_symmDiff,
        coe_edgeFinset, coe_edgeFinset]
    rw [hcard]
    exact hfar G' hP

/-- A finite graph `G` is `ε`-far from being `H`-free if deleting any finset `F` of at most
`ε · |V|` edges from `G` leaves a graph containing a copy of `H` (`2-prelim.tex:69, 102-105`,
`3-graph-version.tex:45-48`). -/
def IsEpsFarSubgraphFree [Fintype V] (H : SimpleGraph W) (ε : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ F : Finset (Sym2 V),
    (F.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
      ¬ H.Free (G.deleteEdges (F : Set (Sym2 V)))

theorem isEpsFarSubgraphFree_def [Fintype V] (H : SimpleGraph W) (ε : ℝ)
    (G : SimpleGraph V) :
    IsEpsFarSubgraphFree H ε G =
      ∀ F : Finset (Sym2 V),
        (F.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
          ¬ H.Free (G.deleteEdges (F : Set (Sym2 V))) := by
  unfold IsEpsFarSubgraphFree; rfl

theorem isEpsFarSubgraphFree_iff [Fintype V] {H : SimpleGraph W} {ε : ℝ}
    {G : SimpleGraph V} :
    IsEpsFarSubgraphFree H ε G ↔
      ∀ F : Finset (Sym2 V),
        (F.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
          ¬ H.Free (G.deleteEdges (F : Set (Sym2 V))) := by
  unfold IsEpsFarSubgraphFree; rfl

/-- A graph `G` is `ℍ`-free for a family of graphs `{H i}_{i ∈ I}` if `G` is `(H i)`-free for
every `i ∈ I` (`2-prelim.tex:85-92`). -/
def IsFamilySubgraphFree {ι : Type*} (I : Finset ι) {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) : Prop :=
  ∀ i ∈ I, (H i).Free G

theorem isFamilySubgraphFree_def {ι : Type*} (I : Finset ι) {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) :
    IsFamilySubgraphFree I H G = ∀ i ∈ I, (H i).Free G := by
  unfold IsFamilySubgraphFree; rfl

theorem isFamilySubgraphFree_iff {ι : Type*} {I : Finset ι} {W : ι → Type*}
    {H : ∀ i, SimpleGraph (W i)} {G : SimpleGraph V} :
    IsFamilySubgraphFree I H G ↔ ∀ i ∈ I, (H i).Free G := by
  unfold IsFamilySubgraphFree; rfl

/-- A finite graph `G` is `ε`-far from being `ℍ`-free if deleting any finset `F` of at most
`ε · |V|` edges from `G` leaves a graph that is not `ℍ`-free (`2-prelim.tex:93-106`). -/
def IsEpsFarFamilySubgraphFree {ι : Type*} [Fintype V] (I : Finset ι) {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) (ε : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ F : Finset (Sym2 V),
    (F.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
      ¬ IsFamilySubgraphFree I H (G.deleteEdges (F : Set (Sym2 V)))

theorem isEpsFarFamilySubgraphFree_def {ι : Type*} [Fintype V] (I : Finset ι)
    {W : ι → Type*} (H : ∀ i, SimpleGraph (W i)) (ε : ℝ) (G : SimpleGraph V) :
    IsEpsFarFamilySubgraphFree I H ε G =
      ∀ F : Finset (Sym2 V),
        (F.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
          ¬ IsFamilySubgraphFree I H (G.deleteEdges (F : Set (Sym2 V))) := by
  unfold IsEpsFarFamilySubgraphFree; rfl

theorem isEpsFarFamilySubgraphFree_iff {ι : Type*} [Fintype V] {I : Finset ι}
    {W : ι → Type*} {H : ∀ i, SimpleGraph (W i)} {ε : ℝ} {G : SimpleGraph V} :
    IsEpsFarFamilySubgraphFree I H ε G ↔
      ∀ F : Finset (Sym2 V),
        (F.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
          ¬ IsFamilySubgraphFree I H (G.deleteEdges (F : Set (Sym2 V))) := by
  unfold IsEpsFarFamilySubgraphFree; rfl

end Farness

/-! ### 5. Degree-Preserving Subgraphs (`3-graph-version.tex:56-62`) -/

section DegreePreserving

/-- A vertex `v` in a subgraph `G'` of `G` is `c`-degree preserved in `G'` if
`deg^{G'}(v) ≥ c · deg^G(v)` (`3-graph-version.tex:56-60`). -/
def IsDegreePreservedVertex [Fintype V] (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (c : ℝ) (v : V) : Prop :=
  c * (G.degree v : ℝ) ≤ (G'.degree v : ℝ)

theorem isDegreePreservedVertex_def [Fintype V] (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (c : ℝ) (v : V) :
    IsDegreePreservedVertex G G' c v = (c * (G.degree v : ℝ) ≤ (G'.degree v : ℝ)) := by
  unfold IsDegreePreservedVertex; rfl

@[simp]
theorem isDegreePreservedVertex_iff [Fintype V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {c : ℝ} {v : V} :
    IsDegreePreservedVertex G G' c v ↔ c * (G.degree v : ℝ) ≤ (G'.degree v : ℝ) :=
  Iff.rfl

/-- A subgraph `G'` of `G` with active vertex set `S ⊆ V(G)` is `c`-degree preserving if `G' ≤ G`,
every vertex `v ∈ S` is `c`-degree preserved in `G'`, `|S| ≥ c · |V(G)|`, and every edge of `G'`
has both endpoints in `S` (`3-graph-version.tex:56-62`). -/
def IsDegreePreservingSubgraph [Fintype V] (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (S : Finset V) (c : ℝ) : Prop :=
  G' ≤ G ∧
    (∀ v ∈ S, IsDegreePreservedVertex G G' c v) ∧
    c * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
    ∀ ⦃u w : V⦄, G'.Adj u w → u ∈ S ∧ w ∈ S

theorem isDegreePreservingSubgraph_def [Fintype V] (G G' : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (S : Finset V) (c : ℝ) :
    IsDegreePreservingSubgraph G G' S c =
      (G' ≤ G ∧
        (∀ v ∈ S, IsDegreePreservedVertex G G' c v) ∧
        c * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
        ∀ ⦃u w : V⦄, G'.Adj u w → u ∈ S ∧ w ∈ S) := by
  unfold IsDegreePreservingSubgraph; rfl

theorem isDegreePreservingSubgraph_iff [Fintype V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {S : Finset V} {c : ℝ} :
    IsDegreePreservingSubgraph G G' S c ↔
      G' ≤ G ∧
        (∀ v ∈ S, IsDegreePreservedVertex G G' c v) ∧
        c * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
        ∀ ⦃u w : V⦄, G'.Adj u w → u ∈ S ∧ w ∈ S := by
  unfold IsDegreePreservingSubgraph; rfl

/-- Specialization of degree preservation to `G[ℋ]` (`copyUnionGraph ℋ` with active vertex set
`copyUnionVerts ℋ`). -/
def IsDegreePreservingCopySet [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℋ : Finset (SimpleGraph.Copy H G)) [DecidableRel (copyUnionGraph ℋ).Adj] (c : ℝ) : Prop :=
  IsDegreePreservingSubgraph G (copyUnionGraph ℋ) (copyUnionVerts ℋ) c

theorem isDegreePreservingCopySet_def [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℋ : Finset (SimpleGraph.Copy H G)) [DecidableRel (copyUnionGraph ℋ).Adj] (c : ℝ) :
    IsDegreePreservingCopySet G ℋ c =
      IsDegreePreservingSubgraph G (copyUnionGraph ℋ) (copyUnionVerts ℋ) c := by
  unfold IsDegreePreservingCopySet; rfl

theorem isDegreePreservingCopySet_iff [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℋ : Finset (SimpleGraph.Copy H G)} [DecidableRel (copyUnionGraph ℋ).Adj] {c : ℝ} :
    IsDegreePreservingCopySet G ℋ c ↔
      (∀ v ∈ copyUnionVerts ℋ, IsDegreePreservedVertex G (copyUnionGraph ℋ) c v) ∧
      c * (Fintype.card V : ℝ) ≤ ((copyUnionVerts ℋ).card : ℝ) := by
  constructor
  · rintro ⟨_, hdeg, hcard, _⟩
    exact ⟨hdeg, hcard⟩
  · rintro ⟨hdeg, hcard⟩
    exact ⟨copyUnionGraph_le ℋ, hdeg, hcard, fun _ _ hadj ↦
      copyUnionGraph_adj_mem_copyUnionVerts hadj⟩

end DegreePreserving

end Papers.arxiv_2511_10230
