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

public import Papers.arxiv_2511_10230.Defs
public import Papers.arxiv_2511_10230.UniformLayering

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Parallel Parts, Compatibility, Ports, and Component Reconstruction

Formalizes Section 4.2 (from Definition 4.9 through Algorithm 2 and Lemma 4.11) of Humeau, Kanté,
Mock, Picavet, and Vigny, *"Testing $H$-freeness on sparse graphs, the case of bounded
expansion"* (`arXiv:2511.10230v1`, `4-td-algorithm.tex`, lines
201–317), building directly on `UniformLayering.lean`.

## Main declarations

* `Papers.arxiv_2511_10230.AdjToPart`, `adjToPart_iff_exists_mem_verts`,
  `IsSource.exists_adjToPart_of_adj`, `IsSource.exists_adjToPart_of_hasNoIsolatedVertices`,
  `card_parallelParts_adjToPart_le_degree`: part-source adjacency and degree bound.
* `Papers.arxiv_2511_10230.AreCompatiblePartCopies`,
  `Papers.arxiv_2511_10230.IsCompatiblePartAssignment`,
  `reconstructCopyInUnionOfCompatibleParts`, `reconstructCopyOfCompatibleParts`,
  `exists_mem_apply_eq_reconstructCopyInUnionOfCompatibleParts`: compatible part assignments and
  whole-graph copy reconstruction.
* `Papers.arxiv_2511_10230.IsPort`, `Papers.arxiv_2511_10230.PartInComponent`,
  `exists_isInnerVertex_mem_supp_of_adj`, `exists_isSource_mem_supp`,
  `exists_port_mem_supp`, `exists_port_max_colorLevel`: component parts and port existence.
* `Papers.arxiv_2511_10230.UniformlyLayeredEmbedding.le_of_mem_verts_minVert`,
  `UniformlyLayeredEmbedding.le_of_adjToPart_of_adjToPart`,
  `UniformlyLayeredEmbedding.apply_eq_of_adjToPart_of_colorLevel_le`,
  `UniformlyLayeredEmbedding.apply_eq_of_part_chain`: tree-order geometry of parallel parts.
* `Papers.arxiv_2511_10230.PartDiscoveryHistory`,
  `PartDiscoveryHistory.areCompatiblePartCopies`,
  `PartDiscoveryHistory.reconstructCopyInUnionOfCardEq`,
  `PartDiscoveryHistory.reconstructComponentCopyInUnion`,
  `PartDiscoveryHistory.reconstructComponentCopyOfSubsetEdges`: discovery-history soundness and
  whole-graph / connected-component copy reconstruction.

## Source correspondence

* Definition 4.9 (`4-td-algorithm.tex:201-206`) ↔ `AdjToPart`, `AreCompatiblePartCopies`.
* Observation 4.10 (`\label{obs:compatible_parts}`, `4-td-algorithm.tex:210-216`) ↔
  `IsCompatiblePartAssignment`, `reconstructCopyInUnionOfCompatibleParts`,
  `reconstructCopyOfCompatibleParts`,
  `reconstructCopyInUnionOfCompatibleParts_apply_of_mem_verts`,
  `reconstructCopyInUnionOfCompatibleParts_apply_of_isSource`,
  `exists_mem_apply_eq_reconstructCopyInUnionOfCompatibleParts`.
* Definition 4.11 (`4-td-algorithm.tex:221-226`) ↔ `IsPort`.
* Algorithm 2 (`\label{alg:constructing_H}`, `4-td-algorithm.tex:235-253`) & termination
  (`4-td-algorithm.tex:247-264`) ↔ `PartInComponent`, `exists_port_mem_supp`,
  `exists_port_max_colorLevel`, `PartDiscoveryHistory`.
* Lemma 4.11 (`\label{lem:main_algo}`, `4-td-algorithm.tex:256-317`) ↔
  `UniformlyLayeredEmbedding.le_of_mem_verts_minVert`,
  `UniformlyLayeredEmbedding.le_of_adjToPart_of_adjToPart`,
  `UniformlyLayeredEmbedding.apply_eq_of_adjToPart_of_colorLevel_le`,
  `UniformlyLayeredEmbedding.apply_eq_of_part_chain`,
  `PartDiscoveryHistory.areCompatiblePartCopies`,
  `PartDiscoveryHistory.reconstructCopyInUnionOfCardEq`,
  `PartDiscoveryHistory.reconstructComponentCopyInUnion`,
  `PartDiscoveryHistory.reconstructComponentCopyOfSubsetEdges`.

## Formalization Notes

None. In the proof of Lemma 4.11 (`4-td-algorithm.tex:283-317`), the inductive hierarchy over
discovery steps along the tree path (`PartDiscoveryHistory.areCompatiblePartCopies` via
`apply_eq_of_part_chain`) makes rigorous the informal level-extremal argument even when
intermediate parts on the discovery-tree path are entered via higher-level steps or when multiple
colors share a level in the underlying tree order.
-/

public section

namespace Papers.arxiv_2511_10230

open SimpleGraph
open scoped Finset

variable {W V : Type*}

private theorem not_isInnerVertex_iff_isSource {H : SimpleGraph W} [LinearOrder W] {v : W} :
    ¬ IsInnerVertex H v ↔ IsSource H v := by
  rw [← not_isSource_iff_isInnerVertex, Classical.not_not]

private theorem exists_walk_adj_transition {H : SimpleGraph W} (P : W → Prop) {u v : W}
    (w : H.Walk u v) (hu : P u) (hv : ¬ P v) : ∃ x y : W, P x ∧ ¬ P y ∧ H.Adj x y := by
  induction w with
  | nil => exact False.elim (hv hu)
  | @cons a b c hadj w' ih =>
    by_cases hb : P b
    · exact ih hb hv
    · exact ⟨a, b, hu, hb, hadj⟩

/-! ### 1. Part-Source Adjacency, Compatibility, and Ports -/

section CompatibilityAndPorts

variable {H : SimpleGraph W} {G : SimpleGraph V} [LinearOrder W]

/-- A vertex `s : W` is adjacent to a parallel part `P : ParallelPart H` if `s` is adjacent in
`H` to some inner vertex belonging to `P`. -/
def AdjToPart (H : SimpleGraph W) (s : W) (P : ParallelPart H) : Prop :=
  ∃ u : InnerVertex H, parallelPartOf H u = P ∧ H.Adj s u.1

theorem adjToPart_def (H : SimpleGraph W) (s : W) (P : ParallelPart H) :
    AdjToPart H s P = ∃ u : InnerVertex H, parallelPartOf H u = P ∧ H.Adj s u.1 := by
  unfold AdjToPart; rfl

@[simp]
theorem adjToPart_iff {s : W} {P : ParallelPart H} :
    AdjToPart H s P ↔ ∃ u : InnerVertex H, parallelPartOf H u = P ∧ H.Adj s u.1 :=
  Iff.rfl

/-- Characterization of `AdjToPart` via membership in `P.verts`. -/
theorem adjToPart_iff_exists_mem_verts [Fintype W] {s : W} {P : ParallelPart H} :
    AdjToPart H s P ↔ ∃ u ∈ P.verts, H.Adj s u := by
  constructor
  · rintro ⟨u, rfl, hadj⟩
    exact ⟨u.1, ParallelPart.mem_verts.mpr ⟨u.2, rfl⟩, hadj⟩
  · rintro ⟨u, hu, hadj⟩
    rcases ParallelPart.mem_verts.mp hu with ⟨huin, rfl⟩
    exact ⟨⟨u, huin⟩, rfl, hadj⟩

noncomputable instance instDecidablePredAdjToPart [Fintype W] [DecidableRel H.Adj] (s : W) :
    DecidablePred (AdjToPart H s) :=
  fun P ↦ decidable_of_iff (∃ u ∈ P.verts, H.Adj s u) adjToPart_iff_exists_mem_verts.symm

/-- Every edge incident to a source `s` connects `s` to a parallel part containing the other
endpoint. -/
theorem IsSource.exists_adjToPart_of_adj {s u : W} (hs : IsSource H s) (hadj : H.Adj s u) :
    ∃ P : ParallelPart H, AdjToPart H s P :=
  ⟨parallelPartOf H ⟨u, hs.isInnerVertex_of_adj hadj⟩,
    ⟨u, hs.isInnerVertex_of_adj hadj⟩, rfl, hadj⟩

/-- In a graph with no isolated vertices, every source is adjacent to at least one parallel part.
-/
theorem IsSource.exists_adjToPart_of_hasNoIsolatedVertices (hno : HasNoIsolatedVertices H)
    {s : W} (hs : IsSource H s) : ∃ P : ParallelPart H, AdjToPart H s P := by
  obtain ⟨u, hadj⟩ := hasNoIsolatedVertices_iff.mp hno s
  exact hs.exists_adjToPart_of_adj hadj

/-- The number of parallel parts of `H` adjacent to a vertex `s : W` is at most `H.degree s`. -/
theorem card_parallelParts_adjToPart_le_degree [Fintype W] [DecidableRel H.Adj] {s : W} :
    Nat.card {P : ParallelPart H // AdjToPart H s P} ≤ H.degree s := by
  classical
  have _ : Finite (ParallelPart H) := Finite.of_surjective (parallelPartOf H) fun P ↦ by
    obtain ⟨u, hu⟩ := P.verts_nonempty
    exact ⟨⟨u, (ParallelPart.mem_verts.mp hu).1⟩, (ParallelPart.mem_verts.mp hu).2⟩
  let _ : Fintype (ParallelPart H) := Fintype.ofFinite (ParallelPart H)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hex : ∀ P : ParallelPart H, ∃ w : W, AdjToPart H s P → w ∈ P.verts ∧ H.Adj s w := by
    intro P
    by_cases hP : AdjToPart H s P
    · obtain ⟨w, hwP, hadj⟩ := adjToPart_iff_exists_mem_verts.mp hP
      exact ⟨w, fun _ ↦ ⟨hwP, hadj⟩⟩
    · exact ⟨s, fun hP' ↦ False.elim (hP hP')⟩
  choose f hf using hex
  rw [← H.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter] at hP
    exact (H.mem_neighborFinset s (f P)).mpr (hf P hP.2).2
  · intro P₁ hP₁ P₂ hP₂ hfeq
    rw [Finset.mem_coe, Finset.mem_filter] at hP₁ hP₂
    by_contra hne
    have hw₁ : f P₁ ∈ P₁.verts := (hf P₁ hP₁.2).1
    have hw₂ : f P₁ ∈ P₂.verts := hfeq ▸ (hf P₂ hP₂.2).1
    exact Finset.disjoint_left.mp (ParallelPart.disjoint_verts hne) hw₁ hw₂

/-- Two copies `h₁, h₂` of `H` in `G` are compatible on parallel parts `P₁, P₂` if they agree on
every source adjacent to both `P₁` and `P₂`. -/
def AreCompatiblePartCopies (H : SimpleGraph W) (P₁ P₂ : ParallelPart H)
    (h₁ h₂ : SimpleGraph.Copy H G) : Prop :=
  ∀ ⦃s : W⦄, IsSource H s → AdjToPart H s P₁ → AdjToPart H s P₂ → h₁ s = h₂ s

theorem areCompatiblePartCopies_def (H : SimpleGraph W) (P₁ P₂ : ParallelPart H)
    (h₁ h₂ : SimpleGraph.Copy H G) :
    AreCompatiblePartCopies H P₁ P₂ h₁ h₂ =
      ∀ ⦃s : W⦄, IsSource H s → AdjToPart H s P₁ → AdjToPart H s P₂ → h₁ s = h₂ s := by
  unfold AreCompatiblePartCopies; rfl

@[simp]
theorem areCompatiblePartCopies_iff {P₁ P₂ : ParallelPart H} {h₁ h₂ : SimpleGraph.Copy H G} :
    AreCompatiblePartCopies H P₁ P₂ h₁ h₂ ↔
      ∀ ⦃s : W⦄, IsSource H s → AdjToPart H s P₁ → AdjToPart H s P₂ → h₁ s = h₂ s :=
  Iff.rfl

theorem AreCompatiblePartCopies.refl (P₁ P₂ : ParallelPart H) (h : SimpleGraph.Copy H G) :
    AreCompatiblePartCopies H P₁ P₂ h h :=
  fun _ _ _ _ ↦ rfl

@[symm]
theorem AreCompatiblePartCopies.symm {P₁ P₂ : ParallelPart H} {h₁ h₂ : SimpleGraph.Copy H G}
    (h : AreCompatiblePartCopies H P₁ P₂ h₁ h₂) :
    AreCompatiblePartCopies H P₂ P₁ h₂ h₁ :=
  fun _ hs h₂' h₁' ↦ (h hs h₁' h₂').symm

/-- An assignment of copies of `H` to all parallel parts of `H` is pairwise compatible if
`AreCompatiblePartCopies` holds for all pairs `P₁, P₂`. -/
def IsCompatiblePartAssignment (H : SimpleGraph W)
    (partCopy : ParallelPart H → SimpleGraph.Copy H G) : Prop :=
  ∀ P₁ P₂ : ParallelPart H, AreCompatiblePartCopies H P₁ P₂ (partCopy P₁) (partCopy P₂)

theorem isCompatiblePartAssignment_def (H : SimpleGraph W)
    (partCopy : ParallelPart H → SimpleGraph.Copy H G) :
    IsCompatiblePartAssignment H partCopy =
      ∀ P₁ P₂ : ParallelPart H, AreCompatiblePartCopies H P₁ P₂ (partCopy P₁) (partCopy P₂) := by
  unfold IsCompatiblePartAssignment; rfl

@[simp]
theorem isCompatiblePartAssignment_iff {partCopy : ParallelPart H → SimpleGraph.Copy H G} :
    IsCompatiblePartAssignment H partCopy ↔
      ∀ P₁ P₂ : ParallelPart H, AreCompatiblePartCopies H P₁ P₂ (partCopy P₁) (partCopy P₂) :=
  Iff.rfl

private noncomputable def chosenPartOf (hno : HasNoIsolatedVertices H) (w : W) :
    ParallelPart H := by
  classical
  exact if hw : IsInnerVertex H w then parallelPartOf H ⟨w, hw⟩
    else (IsSource.exists_adjToPart_of_hasNoIsolatedVertices hno
      (not_isInnerVertex_iff_isSource.mp hw)).choose

private theorem chosenPartOf_of_isInnerVertex (hno : HasNoIsolatedVertices H) {w : W}
    (hw : IsInnerVertex H w) : chosenPartOf hno w = parallelPartOf H ⟨w, hw⟩ := by
  unfold chosenPartOf; simp only [hw, ↓reduceDIte]

private theorem chosenPartOf_adjToPart_of_isSource (hno : HasNoIsolatedVertices H) {s : W}
    (hs : IsSource H s) : AdjToPart H s (chosenPartOf hno s) := by
  unfold chosenPartOf
  have hns : ¬ IsInnerVertex H s := hs.not_isInnerVertex
  simp only [hns, ↓reduceDIte]
  exact (IsSource.exists_adjToPart_of_hasNoIsolatedVertices hno hs).choose_spec

/-- Reconstruct a copy of `H` in `copyUnionGraph ℋ` from a pairwise compatible assignment of
copies in `ℋ` to the parallel parts of `H`. -/
noncomputable def reconstructCopyInUnionOfCompatibleParts (hno : HasNoIsolatedVertices H)
    {ℋ : Finset (SimpleGraph.Copy H G)} (hcol : IsUniformlyColored ℋ)
    (partCopy : ParallelPart H → SimpleGraph.Copy H G)
    (hmem : ∀ P : ParallelPart H, partCopy P ∈ ℋ)
    (hcompat : IsCompatiblePartAssignment H partCopy) :
    SimpleGraph.Copy H (copyUnionGraph ℋ) where
  toHom :=
    { toFun := fun w ↦ partCopy (chosenPartOf hno w) w
      map_rel' := by
        intro u v hadj
        by_cases hu : IsInnerVertex H u <;> by_cases hv : IsInnerVertex H v
        · have hP : parallelPartOf H ⟨u, hu⟩ = parallelPartOf H ⟨v, hv⟩ :=
            parallelPartOf_eq_iff.mpr (Adj.reachable (innerSubgraph_adj.mpr hadj))
          rw [chosenPartOf_of_isInnerVertex hno hu, chosenPartOf_of_isInnerVertex hno hv, hP]
          exact copyUnionGraph_adj.mpr
            ⟨partCopy (parallelPartOf H ⟨v, hv⟩), hmem _, u, v, hadj, rfl, rfl⟩
        · have hsv : IsSource H v := not_isInnerVertex_iff_isSource.mp hv
          let P := parallelPartOf H ⟨u, hu⟩
          have hcv : partCopy (chosenPartOf hno v) v = partCopy P v :=
            hcompat _ P hsv (chosenPartOf_adjToPart_of_isSource hno hsv) ⟨⟨u, hu⟩, rfl, hadj.symm⟩
          rw [chosenPartOf_of_isInnerVertex hno hu, hcv]
          exact copyUnionGraph_adj.mpr ⟨partCopy P, hmem P, u, v, hadj, rfl, rfl⟩
        · have hsu : IsSource H u := not_isInnerVertex_iff_isSource.mp hu
          let P := parallelPartOf H ⟨v, hv⟩
          have hcu : partCopy (chosenPartOf hno u) u = partCopy P u :=
            hcompat _ P hsu (chosenPartOf_adjToPart_of_isSource hno hsu) ⟨⟨v, hv⟩, rfl, hadj⟩
          rw [hcu, chosenPartOf_of_isInnerVertex hno hv]
          exact copyUnionGraph_adj.mpr ⟨partCopy P, hmem P, u, v, hadj, rfl, rfl⟩
        · exact False.elim (not_adj_of_isSource
            (not_isInnerVertex_iff_isSource.mp hu) (not_isInnerVertex_iff_isSource.mp hv) hadj) }
  injective' := fun w₁ w₂ heq ↦
    isUniformlyColored_iff.mp hcol (hmem (chosenPartOf hno w₁)) (hmem (chosenPartOf hno w₂)) heq

/-- Reconstructed copy of `H` in `G` from a pairwise compatible assignment of copies in `ℋ` to
the parallel parts of `H`. -/
noncomputable def reconstructCopyOfCompatibleParts (hno : HasNoIsolatedVertices H)
    {ℋ : Finset (SimpleGraph.Copy H G)} (hcol : IsUniformlyColored ℋ)
    (partCopy : ParallelPart H → SimpleGraph.Copy H G)
    (hmem : ∀ P : ParallelPart H, partCopy P ∈ ℋ)
    (hcompat : IsCompatiblePartAssignment H partCopy) : SimpleGraph.Copy H G :=
  copyOfLE (copyUnionGraph_le ℋ)
    (reconstructCopyInUnionOfCompatibleParts hno hcol partCopy hmem hcompat)

@[simp]
theorem reconstructCopyOfCompatibleParts_apply (hno : HasNoIsolatedVertices H)
    {ℋ : Finset (SimpleGraph.Copy H G)} (hcol : IsUniformlyColored ℋ)
    (partCopy : ParallelPart H → SimpleGraph.Copy H G)
    (hmem : ∀ P : ParallelPart H, partCopy P ∈ ℋ)
    (hcompat : IsCompatiblePartAssignment H partCopy) (w : W) :
    reconstructCopyOfCompatibleParts hno hcol partCopy hmem hcompat w =
      reconstructCopyInUnionOfCompatibleParts hno hcol partCopy hmem hcompat w := by
  unfold reconstructCopyOfCompatibleParts
  exact copyOfLE_apply _ _ w

theorem reconstructCopyInUnionOfCompatibleParts_apply_of_mem_verts [Fintype W]
    (hno : HasNoIsolatedVertices H) {ℋ : Finset (SimpleGraph.Copy H G)}
    (hcol : IsUniformlyColored ℋ) (partCopy : ParallelPart H → SimpleGraph.Copy H G)
    (hmem : ∀ P : ParallelPart H, partCopy P ∈ ℋ)
    (hcompat : IsCompatiblePartAssignment H partCopy) {P : ParallelPart H} {u : W}
    (hu : u ∈ P.verts) :
    reconstructCopyInUnionOfCompatibleParts hno hcol partCopy hmem hcompat u = partCopy P u := by
  rcases ParallelPart.mem_verts.mp hu with ⟨huin, rfl⟩
  unfold reconstructCopyInUnionOfCompatibleParts
  change partCopy (chosenPartOf hno u) u = _
  rw [chosenPartOf_of_isInnerVertex hno huin]

theorem reconstructCopyInUnionOfCompatibleParts_apply_of_isSource
    (hno : HasNoIsolatedVertices H) {ℋ : Finset (SimpleGraph.Copy H G)}
    (hcol : IsUniformlyColored ℋ) (partCopy : ParallelPart H → SimpleGraph.Copy H G)
    (hmem : ∀ P : ParallelPart H, partCopy P ∈ ℋ)
    (hcompat : IsCompatiblePartAssignment H partCopy) {P : ParallelPart H} {s : W}
    (hs : IsSource H s) (hadj : AdjToPart H s P) :
    reconstructCopyInUnionOfCompatibleParts hno hcol partCopy hmem hcompat s = partCopy P s := by
  unfold reconstructCopyInUnionOfCompatibleParts
  change partCopy (chosenPartOf hno s) s = partCopy P s
  exact hcompat _ P hs (chosenPartOf_adjToPart_of_isSource hno hs) hadj

/-- Every vertex image under `reconstructCopyInUnionOfCompatibleParts` comes from some copy in
`ℋ` at the same vertex of `H`. -/
theorem exists_mem_apply_eq_reconstructCopyInUnionOfCompatibleParts
    (hno : HasNoIsolatedVertices H) {ℋ : Finset (SimpleGraph.Copy H G)}
    (hcol : IsUniformlyColored ℋ) (partCopy : ParallelPart H → SimpleGraph.Copy H G)
    (hmem : ∀ P : ParallelPart H, partCopy P ∈ ℋ)
    (hcompat : IsCompatiblePartAssignment H partCopy) :
    ∀ w : W, ∃ h ∈ ℋ,
      reconstructCopyInUnionOfCompatibleParts hno hcol partCopy hmem hcompat w = h w := by
  intro w
  unfold reconstructCopyInUnionOfCompatibleParts
  exact ⟨partCopy (chosenPartOf hno w), hmem _, rfl⟩

/-- A source `s` of `H` is a *port* of a set `discovered` of parallel parts of `H` if `s` is
adjacent to some discovered part `P ∈ discovered` and also to some undiscovered part
`P' ∉ discovered`. -/
def IsPort (H : SimpleGraph W) (discovered : Set (ParallelPart H)) (s : W) : Prop :=
  IsSource H s ∧ (∃ P ∈ discovered, AdjToPart H s P) ∧ (∃ P' ∉ discovered, AdjToPart H s P')

theorem isPort_def (H : SimpleGraph W) (discovered : Set (ParallelPart H)) (s : W) :
    IsPort H discovered s =
      (IsSource H s ∧ (∃ P ∈ discovered, AdjToPart H s P) ∧
        (∃ P' ∉ discovered, AdjToPart H s P')) := by
  unfold IsPort; rfl

@[simp]
theorem isPort_iff {discovered : Set (ParallelPart H)} {s : W} :
    IsPort H discovered s ↔
      IsSource H s ∧ (∃ P ∈ discovered, AdjToPart H s P) ∧
        (∃ P' ∉ discovered, AdjToPart H s P') :=
  Iff.rfl

end CompatibilityAndPorts

/-! ### 2. Tree-Order Geometry of Parallel Parts -/

namespace UniformlyLayeredEmbedding

variable [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
  {ℋ : Finset (SimpleGraph.Copy H G)} [LinearOrder W]

/-- For every parallel part `P`, every vertex `v ∈ P.verts`, and every copy `h ∈ ℋ`,
`h P.minVert` is a `≤_T`-ancestor of `h v` in `U.treeOrder`. -/
theorem le_of_mem_verts_minVert (U : UniformlyLayeredEmbedding ℋ)
    (hord : U.IsCompatibleOrder) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    {P : ParallelPart H} {v : W} (hv : v ∈ P.verts) :
    U.treeOrder.le (h P.minVert) (h v) := by
  obtain ⟨w, hw⟩ := P.exists_walk_subset_verts P.minVert_mem_verts hv
  let f : H →g copyUnionGraph ℋ := (copyInCopyUnionGraph hh).toHom
  have hf_apply : ∀ x : W, f x = h x := fun x ↦ copyInCopyUnionGraph_apply hh x
  have hsupp : ∀ u ∈ (w.map f).support, U.colorLevel P.minVert ≤ U.treeOrder.level u := by
    intro u hu
    rw [Walk.support_map, List.mem_map] at hu
    rcases hu with ⟨x, hx, rfl⟩
    rw [hf_apply, U.level_eq_colorLevel hh x]
    exact U.colorLevel_mono_of_isCompatibleOrder hord (P.minVert_le (hw x hx))
  have hend := U.isTreeEmbedding.have_common_ancestor_of_walk (w.map f) hsupp
    (by rw [hf_apply]; exact U.treeOrder.le_refl (h P.minVert))
    (U.level_eq_colorLevel hh P.minVert).le
    (f v) (w.map f).end_mem_support
  simpa [hf_apply] using hend

/-- Four-step tree-order propagation across a parallel part `P` between two adjacent sources
`a` and `b`. -/
theorem le_of_adjToPart_of_adjToPart (U : UniformlyLayeredEmbedding ℋ)
    (hord : U.IsCompatibleOrder) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    {P : ParallelPart H} {a b : W} (ha : IsSource H a) (hb : IsSource H b)
    (hadja : AdjToPart H a P) (hadjb : AdjToPart H b P) {z : V}
    (hza : U.treeOrder.le z (h a)) (hlevP : U.treeOrder.level z ≤ U.colorLevel P.minVert)
    (hlevb : U.treeOrder.level z ≤ U.colorLevel b) : U.treeOrder.le z (h b) := by
  obtain ⟨u, huP, hadju⟩ := adjToPart_iff_exists_mem_verts.mp hadja
  obtain ⟨v, hvP, hadjv⟩ := adjToPart_iff_exists_mem_verts.mp hadjb
  have hzu := U.treeOrder.le_trans z (h a) (h u) hza (U.le_of_isSource_of_adj hord hh ha hadju)
  have hzmin := U.treeOrder.le_of_le_of_le_of_level_le hzu
    (U.le_of_mem_verts_minVert hord hh huP)
    (hlevP.trans (U.level_eq_colorLevel hh P.minVert).symm.le)
  have hzv := U.treeOrder.le_trans z (h P.minVert) (h v) hzmin
    (U.le_of_mem_verts_minVert hord hh hvP)
  exact U.treeOrder.le_of_le_of_le_of_level_le hzv (U.le_of_isSource_of_adj hord hh hb hadjv)
    (hlevb.trans (U.level_eq_colorLevel hh b).symm.le)

theorem le_source_of_adjToPart_of_minVert_level_le (U : UniformlyLayeredEmbedding ℋ)
    (hord : U.IsCompatibleOrder) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    {P : ParallelPart H} {s : W} (hs : IsSource H s) (hadj : AdjToPart H s P)
    (hlev : U.colorLevel P.minVert ≤ U.colorLevel s) :
    U.treeOrder.le (h P.minVert) (h s) := by
  obtain ⟨v, hvP, hadjv⟩ := adjToPart_iff_exists_mem_verts.mp hadj
  exact U.treeOrder.le_of_le_of_le_of_level_le
    (U.le_of_mem_verts_minVert hord hh hvP) (U.le_of_isSource_of_adj hord hh hs hadjv)
    (by rw [U.level_eq_colorLevel hh P.minVert, U.level_eq_colorLevel hh s]; exact hlev)

theorem eq_of_adjToPart_of_minVert_level_le [DecidableRel H.Adj]
    (U : UniformlyLayeredEmbedding ℋ) (hdisj : IsEdgeDisjointFamily ℋ)
    (hord : U.IsCompatibleOrder) {P : ParallelPart H} {s : W} (hs : IsSource H s)
    (hadj : AdjToPart H s P) (hlev : U.colorLevel P.minVert ≤ U.colorLevel s)
    {h₁ h₂ : SimpleGraph.Copy H G} (hh₁ : h₁ ∈ ℋ) (hh₂ : h₂ ∈ ℋ) (heq : h₁ s = h₂ s) :
    h₁ = h₂ := by
  have hle₁ := U.le_source_of_adjToPart_of_minVert_level_le hord hh₁ hs hadj hlev
  have hle₂ := heq ▸ U.le_source_of_adjToPart_of_minVert_level_le hord hh₂ hs hadj hlev
  exact U.eq_of_isInnerVertex_of_apply_eq hdisj hord P.isInnerVertex_minVert hh₁ hh₂
    (U.apply_eq_of_le_of_le hh₁ hh₂ hle₁ hle₂)

/-- If `s₁, s₂` are sources adjacent to the same parallel part `P` with
`U.colorLevel s₁ ≤ U.colorLevel s₂`, then any two copies `h₁, h₂ ∈ ℋ` agreeing at `s₂`
also agree at `s₁`. -/
theorem apply_eq_of_adjToPart_of_colorLevel_le [DecidableRel H.Adj]
    (U : UniformlyLayeredEmbedding ℋ) (hdisj : IsEdgeDisjointFamily ℋ)
    (hord : U.IsCompatibleOrder) {P : ParallelPart H} {s₁ s₂ : W}
    (hs₁ : IsSource H s₁) (hs₂ : IsSource H s₂)
    (hadj₁ : AdjToPart H s₁ P) (hadj₂ : AdjToPart H s₂ P)
    (hlev : U.colorLevel s₁ ≤ U.colorLevel s₂)
    {h₁ h₂ : SimpleGraph.Copy H G} (hh₁ : h₁ ∈ ℋ) (hh₂ : h₂ ∈ ℋ) (heq : h₁ s₂ = h₂ s₂) :
    h₁ s₁ = h₂ s₁ := by
  by_cases hP : U.colorLevel P.minVert ≤ U.colorLevel s₂
  · rw [U.eq_of_adjToPart_of_minVert_level_le hdisj hord hs₂ hadj₂ hP hh₁ hh₂ heq]
  · have hP' : U.colorLevel s₁ ≤ U.colorLevel P.minVert :=
      hlev.trans (Nat.le_of_lt (Nat.lt_of_not_ge hP))
    have hle₁ := U.le_of_adjToPart_of_adjToPart hord hh₁ hs₁ hs₂ hadj₁ hadj₂
      (U.treeOrder.le_refl (h₁ s₁)) ((U.level_eq_colorLevel hh₁ s₁).trans_le hP')
      ((U.level_eq_colorLevel hh₁ s₁).trans_le hlev)
    have hle₂ : U.treeOrder.le (h₂ s₁) (h₁ s₂) :=
      heq ▸ U.le_of_adjToPart_of_adjToPart hord hh₂ hs₁ hs₂ hadj₁ hadj₂
        (U.treeOrder.le_refl (h₂ s₁)) ((U.level_eq_colorLevel hh₂ s₁).trans_le hP')
        ((U.level_eq_colorLevel hh₂ s₁).trans_le hlev)
    exact U.apply_eq_of_le_of_le hh₁ hh₂ hle₁ hle₂

/-- Along a sequence of `m + 1` parallel parts `C` and copies `h` joined at sources `p` whose
`colorLevel` values are all at least `U.colorLevel s'`, the endpoint copies `h 0` and
`h (Fin.last m)` agree at `s'`. -/
theorem apply_eq_of_part_chain [DecidableRel H.Adj]
    (U : UniformlyLayeredEmbedding ℋ) (hdisj : IsEdgeDisjointFamily ℋ)
    (hord : U.IsCompatibleOrder) {m : ℕ}
    (C : Fin (m + 1) → ParallelPart H) (h : Fin (m + 1) → SimpleGraph.Copy H G)
    (p : Fin (m + 2) → W) (s' : W) (hh : ∀ q : Fin (m + 1), h q ∈ ℋ)
    (hp0 : p 0 = s') (hplast : p (Fin.last (m + 1)) = s')
    (hpsrc : ∀ r : Fin (m + 2), IsSource H (p r))
    (hadjL : ∀ q : Fin (m + 1), AdjToPart H (p q.castSucc) (C q))
    (hadjR : ∀ q : Fin (m + 1), AdjToPart H (p q.succ) (C q))
    (hmatch : ∀ q : Fin m, h q.castSucc (p q.succ.castSucc) = h q.succ (p q.succ.castSucc))
    (hlev : ∀ r : Fin (m + 2), U.colorLevel s' ≤ U.colorLevel (p r)) :
    h 0 s' = h (Fin.last m) s' := by
  by_cases hhigh : ∀ q : Fin (m + 1), U.colorLevel s' ≤ U.colorLevel (C q).minVert
  · have hprop : ∀ (k : ℕ) (hk : k ≤ m),
        U.treeOrder.le (h 0 (p 0))
          (h ⟨k, Nat.lt_succ_of_le hk⟩
            (p ⟨k + 1, Nat.add_lt_add_right (Nat.lt_succ_of_le hk) 1⟩)) := by
      intro k hk
      induction k with
      | zero =>
        refine U.le_of_adjToPart_of_adjToPart hord (hh 0) (hpsrc 0) (hpsrc 1)
          (hadjL 0) (hadjR 0) (U.treeOrder.le_refl _) ?_ ?_
        · rw [U.level_eq_colorLevel (hh 0) (p 0), hp0]; exact hhigh 0
        · rw [U.level_eq_colorLevel (hh 0) (p 0), hp0]; exact hlev 1
      | succ k ih =>
        let q : Fin m := ⟨k, hk⟩
        refine U.le_of_adjToPart_of_adjToPart hord (hh q.succ)
          (hpsrc q.succ.castSucc) (hpsrc q.succ.succ) (hadjL q.succ) (hadjR q.succ)
          ((hmatch q) ▸ ih (Nat.le_of_succ_le hk)) ?_ ?_
        · rw [U.level_eq_colorLevel (hh 0) (p 0), hp0]; exact hhigh q.succ
        · rw [U.level_eq_colorLevel (hh 0) (p 0), hp0]; exact hlev q.succ.succ
    have hend := hprop m le_rfl
    have h0eq : h 0 (p 0) = h 0 s' := congrArg (h 0) hp0
    have hmeq :
        h ⟨m, Nat.lt_succ_self m⟩ (p ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
          h (Fin.last m) s' :=
      congrArg (h (Fin.last m)) hplast
    rw [h0eq, hmeq] at hend
    exact U.apply_eq_of_le_of_le (hh 0) (hh (Fin.last m)) hend (U.treeOrder.le_refl _)
  · push Not at hhigh
    let L : Finset ℕ := Finset.univ.image (fun q : Fin (m + 1) ↦ U.colorLevel (C q).minVert)
    have hLne : L.Nonempty :=
      ⟨U.colorLevel (C 0).minVert, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    obtain ⟨q₀, _, hq₀min⟩ := Finset.mem_image.mp (Finset.min'_mem L hLne)
    have hq₀_le :
        ∀ q : Fin (m + 1), U.colorLevel (C q₀).minVert ≤ U.colorLevel (C q).minVert := by
      intro q; rw [hq₀min]
      exact Finset.min'_le L _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
    rcases hhigh with ⟨q₁, hq₁⟩
    have hq₀_lt_s : U.colorLevel (C q₀).minVert < U.colorLevel s' :=
      (hq₀_le q₁).trans_lt hq₁
    have hq₀_le_p : ∀ r : Fin (m + 2), U.colorLevel (C q₀).minVert ≤ U.colorLevel (p r) :=
      fun r ↦ hq₀_lt_s.le.trans (hlev r)
    have hall_le : ∀ (h' : SimpleGraph.Copy H G), h' ∈ ℋ →
        ∀ r : Fin (m + 2), U.treeOrder.le (h' (C q₀).minVert) (h' (p r)) := by
      intro h' hh'
      have hbaseL := U.le_source_of_adjToPart_of_minVert_level_le hord hh'
        (hpsrc q₀.castSucc) (hadjL q₀) (hq₀_le_p q₀.castSucc)
      have hright : ∀ (d : ℕ) (hd : (q₀ : ℕ) + d ≤ m + 1),
          U.treeOrder.le (h' (C q₀).minVert)
            (h' (p ⟨(q₀ : ℕ) + d, Nat.lt_succ_of_le hd⟩)) := by
        intro d hd
        induction d with
        | zero => exact hbaseL
        | succ d ih =>
          have hd' : (q₀ : ℕ) + d ≤ m := Nat.le_of_succ_le_succ hd
          let qd : Fin (m + 1) := ⟨(q₀ : ℕ) + d, Nat.lt_succ_of_le hd'⟩
          refine U.le_of_adjToPart_of_adjToPart hord hh'
            (hpsrc qd.castSucc) (hpsrc qd.succ) (hadjL qd) (hadjR qd)
            (ih (Nat.le_succ_of_le hd')) ?_ ?_
          · rw [U.level_eq_colorLevel hh']; exact hq₀_le qd
          · rw [U.level_eq_colorLevel hh']; exact hq₀_le_p qd.succ
      have hleft : ∀ (d : ℕ) (hd : d ≤ (q₀ : ℕ)),
          U.treeOrder.le (h' (C q₀).minVert)
            (h' (p ⟨(q₀ : ℕ) - d,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_lt q₀.isLt)⟩)) := by
        intro d hd
        induction d with
        | zero => exact hbaseL
        | succ d ih =>
          have hlt : (q₀ : ℕ) - (d + 1) < m + 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) q₀.isLt
          let qd : Fin (m + 1) := ⟨(q₀ : ℕ) - (d + 1), hlt⟩
          have hsucc_eq : (qd.succ : Fin (m + 2)) =
              ⟨(q₀ : ℕ) - d,
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_lt q₀.isLt)⟩ := by
            ext; change ((q₀ : ℕ) - (d + 1)) + 1 = (q₀ : ℕ) - d; omega
          have hprev : U.treeOrder.le (h' (C q₀).minVert) (h' (p qd.succ)) := by
            rw [hsucc_eq]; exact ih (Nat.le_of_succ_le hd)
          refine U.le_of_adjToPart_of_adjToPart hord hh'
            (hpsrc qd.succ) (hpsrc qd.castSucc) (hadjR qd) (hadjL qd) hprev ?_ ?_
          · rw [U.level_eq_colorLevel hh']; exact hq₀_le qd
          · rw [U.level_eq_colorLevel hh']; exact hq₀_le_p qd.castSucc
      intro ⟨r, hr⟩
      by_cases hge : (q₀ : ℕ) ≤ r
      · have h1 := hright (r - (q₀ : ℕ)) (by omega)
        have heq : (⟨(q₀ : ℕ) + (r - (q₀ : ℕ)), by omega⟩ : Fin (m + 2)) = ⟨r, hr⟩ := by
          ext; dsimp; omega
        rwa [heq] at h1
      · have h1 := hleft ((q₀ : ℕ) - r) (by omega)
        have heq : (⟨(q₀ : ℕ) - ((q₀ : ℕ) - r), by omega⟩ : Fin (m + 2)) = ⟨r, hr⟩ := by
          ext; dsimp; omega
        rwa [heq] at h1
    have hstep_eq : ∀ q : Fin m, h q.castSucc = h q.succ := by
      intro q
      have hle₁ := hall_le (h q.castSucc) (hh q.castSucc) q.succ.castSucc
      have hle₂ :
          U.treeOrder.le (h q.succ (C q₀).minVert) (h q.castSucc (p q.succ.castSucc)) :=
        (hmatch q).symm ▸ hall_le (h q.succ) (hh q.succ) q.succ.castSucc
      exact U.eq_of_isInnerVertex_of_apply_eq hdisj hord (C q₀).isInnerVertex_minVert
        (hh q.castSucc) (hh q.succ)
        (U.apply_eq_of_le_of_le (hh q.castSucc) (hh q.succ) hle₁ hle₂)
    have hall_eq : ∀ (k : ℕ) (hk : k ≤ m), h 0 = h ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hstep_eq ⟨k, hk⟩)
    exact DFunLike.congr_fun (hall_eq m le_rfl) s'

end UniformlyLayeredEmbedding

/-! ### 3. Connected-Component Parallel Parts and Port Existence -/

section ComponentPartsAndPorts

variable {H : SimpleGraph W} {G : SimpleGraph V} [LinearOrder W]

/-- A parallel part `P` lies in a connected component `C` of `H` if every inner vertex in `P`
belongs to `C.supp`. -/
def PartInComponent (C : H.ConnectedComponent) (P : ParallelPart H) : Prop :=
  ∀ ⦃v : W⦄, ∀ hv : IsInnerVertex H v, parallelPartOf H ⟨v, hv⟩ = P → v ∈ C.supp

theorem partInComponent_def (C : H.ConnectedComponent) (P : ParallelPart H) :
    PartInComponent C P =
      ∀ ⦃v : W⦄, ∀ hv : IsInnerVertex H v, parallelPartOf H ⟨v, hv⟩ = P → v ∈ C.supp := by
  unfold PartInComponent; rfl

@[simp]
theorem partInComponent_iff {C : H.ConnectedComponent} {P : ParallelPart H} :
    PartInComponent C P ↔
      ∀ ⦃v : W⦄, ∀ hv : IsInnerVertex H v, parallelPartOf H ⟨v, hv⟩ = P → v ∈ C.supp :=
  Iff.rfl

noncomputable instance instDecidablePredPartInComponent (C : H.ConnectedComponent) :
    DecidablePred (PartInComponent C) :=
  Classical.decPred _

/-- If `PartInComponent C P`, then every vertex of `P.verts` lies in `C.supp`. -/
theorem PartInComponent.mem_supp_of_mem_verts [Fintype W] {C : H.ConnectedComponent}
    {P : ParallelPart H} (hP : PartInComponent C P) {v : W} (hv : v ∈ P.verts) :
    v ∈ C.supp := by
  rcases ParallelPart.mem_verts.mp hv with ⟨hvin, hPv⟩
  exact hP hvin hPv

theorem partInComponent_iff_forall_mem_verts [Fintype W] {C : H.ConnectedComponent}
    {P : ParallelPart H} : PartInComponent C P ↔ ∀ v ∈ P.verts, v ∈ C.supp := by
  constructor
  · exact fun hP _ hv ↦ hP.mem_supp_of_mem_verts hv
  · exact fun h v hv hPv ↦ h v (ParallelPart.mem_verts.mpr ⟨hv, hPv⟩)

theorem partInComponent_iff_exists_mem_verts [Fintype W] {C : H.ConnectedComponent}
    {P : ParallelPart H} : PartInComponent C P ↔ ∃ v ∈ P.verts, v ∈ C.supp := by
  constructor
  · intro hP
    obtain ⟨v, hv⟩ := P.verts_nonempty
    exact ⟨v, hv, hP.mem_supp_of_mem_verts hv⟩
  · rintro ⟨v, hvP, hvC⟩
    rw [partInComponent_iff_forall_mem_verts]
    intro u huP
    obtain ⟨w, _⟩ := P.exists_walk_subset_verts huP hvP
    rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
    exact (ConnectedComponent.sound w.reachable).trans hvC

/-- Any source adjacent to a parallel part in component `C` also belongs to `C.supp`. -/
theorem PartInComponent.mem_supp_of_adjToPart {C : H.ConnectedComponent} {P : ParallelPart H}
    {s : W} (hP : PartInComponent C P) (hadj : AdjToPart H s P) : s ∈ C.supp := by
  rcases hadj with ⟨u, hu, hadjsu⟩
  have huC : u.1 ∈ C.supp := hP u.2 hu
  rw [ConnectedComponent.mem_supp_iff] at huC ⊢
  exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadjsu).trans huC

/-- Conversely, any parallel part adjacent to a vertex `s ∈ C.supp` lies in component `C`. -/
theorem partInComponent_of_mem_supp_of_adjToPart {C : H.ConnectedComponent} {P : ParallelPart H}
    {s : W} (hs : s ∈ C.supp) (hadj : AdjToPart H s P) : PartInComponent C P := by
  rcases hadj with ⟨u, rfl, hadjsu⟩
  intro v hv hPv
  have hreach : (innerSubgraph H).Reachable ⟨v, hv⟩ u := parallelPartOf_eq_iff.mp hPv
  let f : innerSubgraph H →g H := ⟨Subtype.val, fun h ↦ innerSubgraph_adj.mp h⟩
  have hreachH : H.Reachable v s := (hreach.map f).trans (Adj.reachable hadjsu.symm)
  rw [ConnectedComponent.mem_supp_iff] at hs ⊢
  exact (ConnectedComponent.sound hreachH).trans hs

/-- Any parallel part containing a vertex of `C.supp` lies in component `C`. -/
theorem partInComponent_parallelPartOf_of_mem_supp {C : H.ConnectedComponent} {v : W}
    (hvC : v ∈ C.supp) (hv : IsInnerVertex H v) :
    PartInComponent C (parallelPartOf H ⟨v, hv⟩) := by
  intro z hz hPz
  have hreach : (innerSubgraph H).Reachable ⟨z, hz⟩ ⟨v, hv⟩ := parallelPartOf_eq_iff.mp hPz
  let f : innerSubgraph H →g H := ⟨Subtype.val, fun h ↦ innerSubgraph_adj.mp h⟩
  rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
  exact (ConnectedComponent.sound (hreach.map f)).trans hvC

/-- Any connected component containing an edge contains at least one inner vertex. -/
theorem exists_isInnerVertex_mem_supp_of_adj {C : H.ConnectedComponent} {u v : W}
    (hu : u ∈ C.supp) (hv : v ∈ C.supp) (hadj : H.Adj u v) :
    ∃ w ∈ C.supp, IsInnerVertex H w := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact ⟨v, hv, (isInnerVertex_iff H).mpr ⟨u, hlt, hadj⟩⟩
  · exact False.elim (H.loopless.irrefl u hadj)
  · exact ⟨u, hu, (isInnerVertex_iff H).mpr ⟨v, hgt, hadj.symm⟩⟩

/-- Any connected component containing an edge contains at least one parallel part. -/
theorem exists_parallelPart_inComponent_of_adj {C : H.ConnectedComponent} {u v : W}
    (hu : u ∈ C.supp) (hv : v ∈ C.supp) (hadj : H.Adj u v) :
    ∃ P : ParallelPart H, PartInComponent C P := by
  obtain ⟨w, hwC, hwin⟩ := exists_isInnerVertex_mem_supp_of_adj hu hv hadj
  exact ⟨parallelPartOf H ⟨w, hwin⟩, partInComponent_parallelPartOf_of_mem_supp hwC hwin⟩

/-- When `H` has no isolated vertices, every connected component of `H` contains at least one
inner vertex. -/
theorem exists_isInnerVertex_mem_supp_of_hasNoIsolatedVertices (hno : HasNoIsolatedVertices H)
    (C : H.ConnectedComponent) : ∃ w ∈ C.supp, IsInnerVertex H w := by
  obtain ⟨u, huC⟩ := C.nonempty_supp
  obtain ⟨v, hadj⟩ := hasNoIsolatedVertices_iff.mp hno u
  have hvC : v ∈ C.supp := by
    rw [ConnectedComponent.mem_supp_iff] at huC ⊢
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm).trans huC
  exact exists_isInnerVertex_mem_supp_of_adj huC hvC hadj

/-- When `H` has no isolated vertices, every connected component of `H` contains at least one
parallel part. -/
theorem exists_parallelPart_inComponent_of_hasNoIsolatedVertices (hno : HasNoIsolatedVertices H)
    (C : H.ConnectedComponent) : ∃ P : ParallelPart H, PartInComponent C P := by
  obtain ⟨w, hwC, hwin⟩ := exists_isInnerVertex_mem_supp_of_hasNoIsolatedVertices hno C
  exact ⟨parallelPartOf H ⟨w, hwin⟩, partInComponent_parallelPartOf_of_mem_supp hwC hwin⟩

/-- Every connected component of a finite graph contains at least one source. -/
theorem exists_isSource_mem_supp [Finite W] (C : H.ConnectedComponent) :
    ∃ s ∈ C.supp, IsSource H s := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  let S : Finset W := Finset.univ.filter (fun x ↦ x ∈ C.supp)
  obtain ⟨u, hu⟩ := C.nonempty_supp
  have hSne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  let s : W := S.min' hSne
  have hsC : s ∈ C.supp := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  refine ⟨s, hsC, (isSource_iff H).mpr fun x hxlt hadj ↦ ?_⟩
  have hxC : x ∈ C.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hsC ⊢
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hsC
  exact not_lt_of_ge (Finset.min'_le S x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxC⟩)) hxlt

/-- Any connected component containing a parallel part has no isolated vertices. -/
theorem exists_adj_mem_supp_of_partInComponent [Finite W] {C : H.ConnectedComponent}
    {P : ParallelPart H} (hP : PartInComponent C P) {x : W} (hx : x ∈ C.supp) :
    ∃ y ∈ C.supp, H.Adj x y := by
  have _ : Fintype W := Fintype.ofFinite W
  obtain ⟨v, hvP⟩ := P.verts_nonempty
  have hvC : v ∈ C.supp := hP.mem_supp_of_mem_verts hvP
  obtain ⟨u, _, hadj⟩ := (isInnerVertex_iff H).mp (ParallelPart.isInnerVertex_of_mem_verts hvP)
  have huC : u ∈ C.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hvC ⊢
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hvC
  by_cases hxv : x = v
  · subst hxv; exact ⟨u, huC, hadj.symm⟩
  · obtain ⟨w⟩ := C.reachable_of_mem_supp hx hvC
    cases w with
    | nil => exact False.elim (hxv rfl)
    | @cons _ y _ hadjxy _ =>
      have hyC : y ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hx ⊢
        exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadjxy.symm).trans hx
      exact ⟨y, hyC, hadjxy⟩

/-- If `D_set` is a nonempty finset of parallel parts in component `C` and `P_out` is another
parallel part in `C` outside `D_set`, then there exists a port `s ∈ C.supp` of `D_set`. -/
theorem exists_port_mem_supp [Finite W] {C : H.ConnectedComponent}
    {D_set : Finset (ParallelPart H)} (hne : D_set.Nonempty)
    (hsub : ∀ P ∈ D_set, PartInComponent C P)
    {P_out : ParallelPart H} (hPoutC : PartInComponent C P_out) (hPout : P_out ∉ D_set) :
    ∃ s : W, s ∈ C.supp ∧ IsPort H (D_set : Set (ParallelPart H)) s := by
  have _ : Fintype W := Fintype.ofFinite W
  obtain ⟨P₀, hP₀⟩ := hne
  obtain ⟨u, huP₀⟩ := P₀.verts_nonempty
  obtain ⟨v, hvPout⟩ := P_out.verts_nonempty
  have huC : u ∈ C.supp := (hsub P₀ hP₀).mem_supp_of_mem_verts huP₀
  have hvC : v ∈ C.supp := hPoutC.mem_supp_of_mem_verts hvPout
  obtain ⟨w⟩ := C.reachable_of_mem_supp huC hvC
  let Vin : W → Prop := fun x ↦
    (∃ P ∈ D_set, x ∈ P.verts) ∨ (IsSource H x ∧ ∃ P ∈ D_set, AdjToPart H x P)
  have hu_in : Vin u := Or.inl ⟨P₀, hP₀, huP₀⟩
  have hv_out : ¬ Vin v := by
    rintro (⟨P, hPD, hvP⟩ | ⟨hs, _⟩)
    · have hPeq : P = P_out := by
        by_contra hneP
        exact Finset.disjoint_left.mp (ParallelPart.disjoint_verts hneP) hvP hvPout
      exact hPout (hPeq ▸ hPD)
    · exact ParallelPart.not_isSource_of_mem_verts hvPout hs
  obtain ⟨x, y, hx_in, hy_out, hadj⟩ := exists_walk_adj_transition Vin w hu_in hv_out
  have hx_src : IsSource H x ∧ ∃ P ∈ D_set, AdjToPart H x P := by
    rcases hx_in with ⟨P, hPD, hxP⟩ | hx_src
    · exfalso
      rcases ParallelPart.mem_verts_or_isSource_of_adj hxP hadj with hyP | hysrc
      · exact hy_out (Or.inl ⟨P, hPD, hyP⟩)
      · exact hy_out (Or.inr ⟨hysrc, P, hPD, adjToPart_iff_exists_mem_verts.mpr
          ⟨x, hxP, hadj.symm⟩⟩)
    · exact hx_src
  have hy_in : IsInnerVertex H y := hx_src.1.isInnerVertex_of_adj hadj
  let P' : ParallelPart H := parallelPartOf H ⟨y, hy_in⟩
  have hP'_out : P' ∉ D_set := fun hP'D ↦
    hy_out (Or.inl ⟨P', hP'D, ParallelPart.mem_verts.mpr ⟨hy_in, rfl⟩⟩)
  obtain ⟨P, hPD, hadjP⟩ := hx_src.2
  refine ⟨x, (hsub P hPD).mem_supp_of_adjToPart hadjP,
    hx_src.1, ⟨P, hPD, hadjP⟩, ⟨P', hP'_out, ⟨⟨y, hy_in⟩, rfl, hadj⟩⟩⟩

/-- Port existence maximizing `U.colorLevel`: whenever `D_set` is a nonempty proper subset of
the parallel parts in `C`, there is a port `s ∈ C.supp` of `D_set` maximizing `U.colorLevel` among
all ports of `D_set`. -/
theorem exists_port_max_colorLevel [Finite W] [Fintype V]
    {ℋ : Finset (SimpleGraph.Copy H G)} {C : H.ConnectedComponent}
    (U : UniformlyLayeredEmbedding ℋ) {D_set : Finset (ParallelPart H)} (hne : D_set.Nonempty)
    (hsub : ∀ P ∈ D_set, PartInComponent C P)
    {P_out : ParallelPart H} (hPoutC : PartInComponent C P_out) (hPout : P_out ∉ D_set) :
    ∃ s : W, s ∈ C.supp ∧ IsPort H (D_set : Set (ParallelPart H)) s ∧
      ∀ ⦃s' : W⦄, IsPort H (D_set : Set (ParallelPart H)) s' →
        U.colorLevel s' ≤ U.colorLevel s := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  let ports : Finset W := Finset.univ.filter (fun s ↦ IsPort H (D_set : Set (ParallelPart H)) s)
  obtain ⟨s₀, _, hs₀⟩ := exists_port_mem_supp hne hsub hPoutC hPout
  have hne_ports : ports.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hs₀⟩⟩
  obtain ⟨s, hs_mem, hmax⟩ := Finset.exists_max_image ports U.colorLevel hne_ports
  have hs_port : IsPort H (D_set : Set (ParallelPart H)) s := (Finset.mem_filter.mp hs_mem).2
  obtain ⟨P, hPD, hadjP⟩ := hs_port.2.1
  exact ⟨s, (hsub P hPD).mem_supp_of_adjToPart hadjP, hs_port,
    fun s' hs' ↦ hmax s' (Finset.mem_filter.mpr ⟨Finset.mem_univ s', hs'⟩)⟩

end ComponentPartsAndPorts

/-! ### 4. Discovery Histories, Soundness, and Copy Reconstruction -/

section DiscoveryHistory

variable [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
  {ℋ : Finset (SimpleGraph.Copy H G)} [LinearOrder W]

private theorem exists_nat_ne_succ_of_ne (b : ℕ → Bool) {a c : ℕ} (hle : a ≤ c)
    (hne : b a ≠ b c) : ∃ r : ℕ, a ≤ r ∧ r < c ∧ b r ≠ b (r + 1) := by
  induction c with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hle
    subst ha; exact False.elim (hne rfl)
  | succ c ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact False.elim (hne rfl)
    · by_cases hlast : b c = b (c + 1)
      · obtain ⟨r, har, hrc, hrne⟩ := ih (Nat.le_of_lt_succ hlt) (by rw [hlast]; exact hne)
        exact ⟨r, har, Nat.lt_succ_of_lt hrc, hrne⟩
      · exact ⟨c, Nat.le_of_lt_succ hlt, Nat.lt_succ_self c, hlast⟩

/-- A partial execution history after `n` discovery steps: a sequence of distinct parallel parts,
selected copies in `ℋ`, parent indices, and maximal-level port vertices. -/
structure PartDiscoveryHistory (U : UniformlyLayeredEmbedding ℋ) (n : ℕ) where
  /-- The sequence of parallel parts discovered at steps `0, ..., n`. -/
  part : Fin (n + 1) → ParallelPart H
  /-- Discovered parallel parts are pairwise distinct. -/
  part_injective : Function.Injective part
  /-- The copy in `ℋ` selected for each discovered parallel part. -/
  copy : Fin (n + 1) → SimpleGraph.Copy H G
  /-- Each selected copy belongs to `ℋ`. -/
  copy_mem : ∀ i : Fin (n + 1), copy i ∈ ℋ
  /-- Index of the previously discovered parallel part from which step `t` expands. -/
  parent : Fin n → Fin (n + 1)
  /-- Each parent part was discovered at or before step `t`. -/
  parent_le : ∀ t : Fin n, (parent t : ℕ) ≤ (t : ℕ)
  /-- The port (source vertex) used to transition at step `t`. -/
  port : Fin n → W
  /-- Each transition vertex is a source of `H`. -/
  port_isSource : ∀ t : Fin n, IsSource H (port t)
  /-- The port at step `t` is adjacent to the parent parallel part. -/
  port_adj_parent : ∀ t : Fin n, AdjToPart H (port t) (part (parent t))
  /-- The port at step `t` is adjacent to the newly discovered parallel part. -/
  port_adj_succ : ∀ t : Fin n, AdjToPart H (port t) (part t.succ)
  /-- The new copy agrees with the parent copy on the port at step `t`. -/
  copy_port_eq : ∀ t : Fin n, copy t.succ (port t) = copy (parent t) (port t)
  /-- The selected port at step `t` has maximal `colorLevel` among all available ports. -/
  port_level_max : ∀ (t : Fin n) ⦃s : W⦄,
    IsPort H {P : ParallelPart H | ∃ i : Fin (n + 1), (i : ℕ) ≤ (t : ℕ) ∧ part i = P} s →
      U.colorLevel s ≤ U.colorLevel (port t)

namespace PartDiscoveryHistory

variable {U : UniformlyLayeredEmbedding ℋ} {n : ℕ}

private theorem colorLevel_le_port_of_sep (D : PartDiscoveryHistory U n) (t : Fin n)
    {u v : Fin (n + 1)} (hsep : decide ((u : ℕ) ≤ (t : ℕ)) ≠ decide ((v : ℕ) ≤ (t : ℕ)))
    {s : W} (hs : IsSource H s) (hadju : AdjToPart H s (D.part u))
    (hadjv : AdjToPart H s (D.part v)) : U.colorLevel s ≤ U.colorLevel (D.port t) := by
  apply D.port_level_max t
  by_cases hu : (u : ℕ) ≤ (t : ℕ)
  · have hv : ¬ ((v : ℕ) ≤ (t : ℕ)) := fun hv' ↦ hsep (by simp [hu, hv'])
    refine ⟨hs, ⟨D.part u, ⟨u, hu, rfl⟩, hadju⟩, ⟨D.part v, ?_, hadjv⟩⟩
    rintro ⟨i, hi, heq⟩; exact hv (D.part_injective heq ▸ hi)
  · have hv : (v : ℕ) ≤ (t : ℕ) := by by_contra hv'; exact hsep (by simp [hu, hv'])
    refine ⟨hs, ⟨D.part v, ⟨v, hv, rfl⟩, hadjv⟩, ⟨D.part u, ?_, hadju⟩⟩
    rintro ⟨i, hi, heq⟩; exact hu (D.part_injective heq ▸ hi)

private def TreeEdge (D : PartDiscoveryHistory U n) (u v : Fin (n + 1)) (t : Fin n) : Prop :=
  (u = D.parent t ∧ v = t.succ) ∨ (u = t.succ ∧ v = D.parent t)

private theorem TreeEdge.symm {D : PartDiscoveryHistory U n} {u v : Fin (n + 1)} {t : Fin n}
    (h : D.TreeEdge u v t) : D.TreeEdge v u t :=
  h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)

private theorem TreeEdge.adj_left {D : PartDiscoveryHistory U n} {u v : Fin (n + 1)} {t : Fin n}
    (h : D.TreeEdge u v t) : AdjToPart H (D.port t) (D.part u) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact D.port_adj_parent t
  · exact D.port_adj_succ t

private theorem TreeEdge.adj_right {D : PartDiscoveryHistory U n} {u v : Fin (n + 1)} {t : Fin n}
    (h : D.TreeEdge u v t) : AdjToPart H (D.port t) (D.part v) :=
  h.symm.adj_left

private theorem TreeEdge.copy_eq {D : PartDiscoveryHistory U n} {u v : Fin (n + 1)} {t : Fin n}
    (h : D.TreeEdge u v t) : D.copy u (D.port t) = D.copy v (D.port t) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (D.copy_port_eq t).symm
  · exact D.copy_port_eq t

private theorem TreeEdge.sep_self {D : PartDiscoveryHistory U n} {u v : Fin (n + 1)} {t : Fin n}
    (h : D.TreeEdge u v t) : decide ((u : ℕ) ≤ (t : ℕ)) ≠ decide ((v : ℕ) ≤ (t : ℕ)) := by
  have h1 : (D.parent t : ℕ) ≤ (t : ℕ) := D.parent_le t
  have h2 : ¬ ((t.succ : ℕ) ≤ (t : ℕ)) := Nat.not_le_of_gt (Nat.lt_succ_self (t : ℕ))
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [decide_eq_true h1, decide_eq_false h2]; decide
  · rw [decide_eq_false h2, decide_eq_true h1]; decide

private theorem TreeEdge.le_of_sep {D : PartDiscoveryHistory U n} {u v : Fin (n + 1)} {t : Fin n}
    (h : D.TreeEdge u v t) {k : ℕ} (hsep : decide ((u : ℕ) ≤ k) ≠ decide ((v : ℕ) ≤ k)) :
    k ≤ (t : ℕ) := by
  have hple : (D.parent t : ℕ) ≤ (t : ℕ) := D.parent_le t
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_contra hgt
    have hu : (D.parent t : ℕ) ≤ k := hple.trans (Nat.le_of_not_ge hgt)
    have hv : (t.succ : ℕ) ≤ k := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    rw [decide_eq_true hu, decide_eq_true hv] at hsep; exact hsep rfl
  · by_contra hgt
    have hv : (D.parent t : ℕ) ≤ k := hple.trans (Nat.le_of_not_ge hgt)
    have hu : (t.succ : ℕ) ≤ k := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    rw [decide_eq_true hu, decide_eq_true hv] at hsep; exact hsep rfl

private theorem exists_injective_chain_le (D : PartDiscoveryHistory U n) :
    ∀ (K : ℕ) (_ : K ≤ n) {i j : Fin (n + 1)} (_ : (i : ℕ) ≤ K) (_ : (j : ℕ) ≤ K),
      ∃ (m : ℕ) (v : Fin (m + 1) → Fin (n + 1)) (t : Fin m → Fin n),
        v 0 = i ∧ v (Fin.last m) = j ∧ Function.Injective t ∧
        (∀ q : Fin m, (t q : ℕ) < K) ∧
        ∀ q : Fin m, D.TreeEdge (v q.castSucc) (v q.succ) (t q) := by
  intro K
  induction K with
  | zero =>
    intro _ i j hi hj
    have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
    have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst hi0 hj0
    exact ⟨0, fun _ ↦ 0, Fin.elim0, rfl, rfl, fun q ↦ Fin.elim0 q,
      fun q ↦ Fin.elim0 q, fun q ↦ Fin.elim0 q⟩
  | succ k ih =>
    intro hk i j hi hj
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    let t₀ : Fin n := ⟨k, hk⟩
    have hprepend : ∀ {x y : Fin (n + 1)}, (x : ℕ) = k + 1 → (y : ℕ) ≤ k →
        ∃ (m : ℕ) (v : Fin (m + 1) → Fin (n + 1)) (t : Fin m → Fin n),
          v 0 = x ∧ v (Fin.last m) = y ∧ Function.Injective t ∧
          (∀ q : Fin m, (t q : ℕ) < k + 1) ∧
          ∀ q : Fin m, D.TreeEdge (v q.castSucc) (v q.succ) (t q) := by
      intro x y hx hy
      have hxt₀ : x = t₀.succ := Fin.ext hx
      obtain ⟨m, v, t, hv0, hvlast, ht_inj, ht_lt, hstep⟩ := ih hk' (D.parent_le t₀) hy
      refine ⟨m + 1, Fin.cons x v, Fin.cons t₀ t, rfl, ?_, ?_, ?_, ?_⟩
      · have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
        rw [hlast, Fin.cons_succ, hvlast]
      · intro a b
        refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;> intro h0
        · rfl
        · simp only [Fin.cons_zero, Fin.cons_succ] at h0
          exact False.elim ((ht_lt b').ne (congrArg Fin.val h0).symm)
        · simp only [Fin.cons_zero, Fin.cons_succ] at h0
          exact False.elim ((ht_lt a').ne (congrArg Fin.val h0))
        · simp only [Fin.cons_succ] at h0; exact congrArg Fin.succ (ht_inj h0)
      · refine Fin.cases (Nat.lt_succ_self k) (fun q ↦ Nat.lt_succ_of_lt (ht_lt q))
      · refine Fin.cases ?_ (fun q ↦ ?_)
        · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hv0]
          exact Or.inr ⟨hxt₀, rfl⟩
        · simp only [Fin.castSucc_succ, Fin.cons_succ]; exact hstep q
    rcases Nat.eq_or_lt_of_le hi with hik | hik <;> rcases Nat.eq_or_lt_of_le hj with hjk | hjk
    · have hij : i = j := Fin.ext (hik.trans hjk.symm); subst hij
      exact ⟨0, fun _ ↦ i, Fin.elim0, rfl, rfl, fun q ↦ Fin.elim0 q,
        fun q ↦ Fin.elim0 q, fun q ↦ Fin.elim0 q⟩
    · exact hprepend hik (Nat.le_of_lt_succ hjk)
    · obtain ⟨m, v, t, hv0, hvlast, ht_inj, ht_lt, hstep⟩ :=
        hprepend hjk (Nat.le_of_lt_succ hik)
      refine ⟨m, fun r ↦ v r.rev, fun q ↦ t q.rev, by simpa using hvlast, by simpa using hv0,
        ht_inj.comp Fin.rev_injective, fun q ↦ ht_lt q.rev, ?_⟩
      intro q; dsimp only; rw [Fin.rev_castSucc, Fin.rev_succ]; exact (hstep q.rev).symm
    · obtain ⟨m, v, t, hv0, hvlast, ht_inj, ht_lt, hstep⟩ :=
        ih hk' (Nat.le_of_lt_succ hik) (Nat.le_of_lt_succ hjk)
      exact ⟨m, v, t, hv0, hvlast, ht_inj, fun q ↦ Nat.lt_succ_of_lt (ht_lt q), hstep⟩

private theorem exists_injective_chain (D : PartDiscoveryHistory U n) (i j : Fin (n + 1)) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Fin (n + 1)) (t : Fin m → Fin n),
      v 0 = i ∧ v (Fin.last m) = j ∧ Function.Injective t ∧
      ∀ q : Fin m, D.TreeEdge (v q.castSucc) (v q.succ) (t q) := by
  obtain ⟨m, v, t, hv0, hvlast, ht_inj, _, hstep⟩ :=
    D.exists_injective_chain_le n le_rfl (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  exact ⟨m, v, t, hv0, hvlast, ht_inj, hstep⟩

/-- At every step of a `PartDiscoveryHistory`, all discovered parallel part copies
`(D.part i, D.copy i)` are pairwise compatible. -/
theorem areCompatiblePartCopies [Fintype W] [DecidableRel H.Adj]
    (hdisj : IsEdgeDisjointFamily ℋ) (hord : U.IsCompatibleOrder)
    (D : PartDiscoveryHistory U n) (i j : Fin (n + 1)) :
    AreCompatiblePartCopies H (D.part i) (D.part j) (D.copy i) (D.copy j) := by
  intro s' hs' hadji hadjj
  obtain ⟨m, v, t, hv0, hvlast, ht_inj, hstep⟩ := D.exists_injective_chain i j
  have hport_lev : ∀ q : Fin m, U.colorLevel s' ≤ U.colorLevel (D.port (t q)) := by
    intro q
    obtain ⟨d, hd⟩ : ∃ d : ℕ, n - (t q : ℕ) = d := ⟨n - (t q : ℕ), rfl⟩
    induction d using Nat.strong_induction_on generalizing q with
    | ind d ih =>
      let b : ℕ → Bool := fun r ↦
        if hr : r < m + 1 then decide ((v ⟨r, hr⟩ : ℕ) ≤ (t q : ℕ)) else false
      have hb_apply : ∀ r : Fin (m + 1), b (r : ℕ) = decide ((v r : ℕ) ≤ (t q : ℕ)) := by
        intro r; dsimp [b]; simp only [r.isLt, ↓reduceDIte]
      have hb_edge : b (q : ℕ) ≠ b ((q : ℕ) + 1) := by
        have h1 : b (q : ℕ) = decide ((v q.castSucc : ℕ) ≤ (t q : ℕ)) := hb_apply q.castSucc
        have h2 : b ((q : ℕ) + 1) = decide ((v q.succ : ℕ) ≤ (t q : ℕ)) := hb_apply q.succ
        rw [h1, h2]; exact (hstep q).sep_self
      by_cases hb0m : b 0 ≠ b m
      · have h0 : b ((0 : Fin (m + 1)) : ℕ) = decide ((v 0 : ℕ) ≤ (t q : ℕ)) := hb_apply 0
        have hm : b ((Fin.last m : Fin (m + 1)) : ℕ) =
            decide ((v (Fin.last m) : ℕ) ≤ (t q : ℕ)) :=
          hb_apply (Fin.last m)
        simp only [Fin.val_zero, hv0] at h0; simp only [Fin.val_last, hvlast] at hm
        rw [h0, hm] at hb0m; exact D.colorLevel_le_port_of_sep (t q) hb0m hs' hadji hadjj
      · rw [Classical.not_not] at hb0m
        have hsplit : b 0 ≠ b (q : ℕ) ∨ b ((q : ℕ) + 1) ≠ b m := by
          by_contra hboth; push Not at hboth
          exact hb_edge (hboth.1.symm.trans (hb0m.trans hboth.2.symm))
        have hcross : ∃ r : Fin m, r ≠ q ∧ b (r : ℕ) ≠ b ((r : ℕ) + 1) := by
          rcases hsplit with hleft | hright
          · obtain ⟨r, _, hrq, hrne⟩ := exists_nat_ne_succ_of_ne b (Nat.zero_le (q : ℕ)) hleft
            exact ⟨⟨r, hrq.trans q.isLt⟩, fun heq ↦ hrq.ne (congrArg Fin.val heq), hrne⟩
          · obtain ⟨r, hqr, hrm, hrne⟩ :=
              exists_nat_ne_succ_of_ne b (Nat.succ_le_of_lt q.isLt) hright
            exact ⟨⟨r, hrm⟩,
              fun heq ↦ (Nat.lt_of_succ_le hqr).ne (congrArg Fin.val heq).symm, hrne⟩
        obtain ⟨r, hrne, hbr⟩ := hcross
        have hsep_r :
            decide ((v r.castSucc : ℕ) ≤ (t q : ℕ)) ≠
              decide ((v r.succ : ℕ) ≤ (t q : ℕ)) := by
          have h1 : b (r : ℕ) = decide ((v r.castSucc : ℕ) ≤ (t q : ℕ)) := hb_apply r.castSucc
          have h2 : b ((r : ℕ) + 1) = decide ((v r.succ : ℕ) ≤ (t q : ℕ)) := hb_apply r.succ
          rw [← h1, ← h2]; exact hbr
        have htle : (t q : ℕ) ≤ (t r : ℕ) := (hstep r).le_of_sep hsep_r
        have htne : (t q : ℕ) ≠ (t r : ℕ) := fun heq ↦ hrne (ht_inj (Fin.ext heq.symm))
        have htlt : (t q : ℕ) < (t r : ℕ) := Nat.lt_of_le_of_ne htle htne
        have htr_lt_n : (t r : ℕ) < n := (t r).isLt
        exact (ih (n - (t r : ℕ)) (by omega) r rfl).trans
          (D.colorLevel_le_port_of_sep (t q) hsep_r (D.port_isSource (t r))
            (hstep r).adj_left (hstep r).adj_right)
  let C : Fin (m + 1) → ParallelPart H := fun q ↦ D.part (v q)
  let h : Fin (m + 1) → SimpleGraph.Copy H G := fun q ↦ D.copy (v q)
  let p : Fin (m + 2) → W := fun r ↦
    if (r : ℕ) = 0 then s'
    else if h1 : (r : ℕ) - 1 < m then D.port (t ⟨(r : ℕ) - 1, h1⟩) else s'
  have hp_last : p (Fin.last (m + 1)) = s' := by
    dsimp [p]; split_ifs with h0
    · exact False.elim (Nat.lt_irrefl m h0)
    · rfl
  have hp_succ_cast : ∀ q : Fin m, p q.succ.castSucc = D.port (t q) := by
    intro q; dsimp [p]; split_ifs with h0
    · rfl
    · exact False.elim (h0 q.isLt)
  have hchain := U.apply_eq_of_part_chain hdisj hord C h p s'
    (fun q ↦ D.copy_mem (v q)) rfl hp_last
    (by
      intro r; dsimp [p]; split_ifs with h0 h1
      · exact hs'
      · exact D.port_isSource _
      · exact hs')
    (by
      refine Fin.cases ?_ (fun q ↦ ?_)
      · change AdjToPart H (p 0) (D.part (v 0)); rw [hv0]; exact hadji
      · rw [hp_succ_cast q]; exact (hstep q).adj_right)
    (by
      refine Fin.lastCases ?_ (fun q ↦ ?_)
      · change AdjToPart H (p (Fin.last (m + 1))) (D.part (v (Fin.last m)))
        rw [hp_last, hvlast]; exact hadjj
      · change AdjToPart H (p q.succ.castSucc) (D.part (v q.castSucc))
        rw [hp_succ_cast q]; exact (hstep q).adj_left)
    (by intro q; rw [hp_succ_cast q]; exact (hstep q).copy_eq)
    (by
      intro r; dsimp [p]; split_ifs with h0 h1
      · exact le_rfl
      · exact hport_lev ⟨(r : ℕ) - 1, h1⟩
      · exact le_rfl)
  simpa [h, hv0, hvlast] using hchain

private noncomputable def equivOfCardEq
    (D : PartDiscoveryHistory U n) (hcard : Nat.card (ParallelPart H) = n + 1) :
    Fin (n + 1) ≃ ParallelPart H := by
  have _ : Finite (ParallelPart H) := Nat.finite_of_card_ne_zero (hcard ▸ Nat.succ_ne_zero n)
  let _ : Fintype (ParallelPart H) := Fintype.ofFinite (ParallelPart H)
  exact Equiv.ofBijective D.part
    ((Fintype.bijective_iff_injective_and_card D.part).mpr
      ⟨D.part_injective, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩)

private noncomputable def cardEqPartCopy
    (D : PartDiscoveryHistory U n) (hcard : Nat.card (ParallelPart H) = n + 1)
    (P : ParallelPart H) : SimpleGraph.Copy H G :=
  D.copy ((D.equivOfCardEq hcard).symm P)

private theorem cardEqPartCopy_mem
    (D : PartDiscoveryHistory U n) (hcard : Nat.card (ParallelPart H) = n + 1)
    (P : ParallelPart H) : D.cardEqPartCopy hcard P ∈ ℋ :=
  D.copy_mem _

private theorem cardEqPartCopy_compat [Fintype W] [DecidableRel H.Adj]
    (hdisj : IsEdgeDisjointFamily ℋ) (hord : U.IsCompatibleOrder)
    (D : PartDiscoveryHistory U n) (hcard : Nat.card (ParallelPart H) = n + 1) :
    IsCompatiblePartAssignment H (D.cardEqPartCopy hcard) := by
  intro P₁ P₂
  have h1 : D.part ((D.equivOfCardEq hcard).symm P₁) = P₁ :=
    (D.equivOfCardEq hcard).apply_symm_apply P₁
  have h2 : D.part ((D.equivOfCardEq hcard).symm P₂) = P₂ :=
    (D.equivOfCardEq hcard).apply_symm_apply P₂
  have hcomp := D.areCompatiblePartCopies hdisj hord
    ((D.equivOfCardEq hcard).symm P₁) ((D.equivOfCardEq hcard).symm P₂)
  rw [h1, h2] at hcomp
  exact hcomp

/-- When `H` has `n + 1` parallel parts, a completed discovery history `D` covers every parallel
part of `H` and reconstructs a copy of `H` in `copyUnionGraph ℋ`. -/
noncomputable def reconstructCopyInUnionOfCardEq [Fintype W]
    [DecidableRel H.Adj] (hno : HasNoIsolatedVertices H) (hdisj : IsEdgeDisjointFamily ℋ)
    (hord : U.IsCompatibleOrder) (D : PartDiscoveryHistory U n)
    (hcard : Nat.card (ParallelPart H) = n + 1) :
    SimpleGraph.Copy H (copyUnionGraph ℋ) :=
  reconstructCopyInUnionOfCompatibleParts hno U.uniformlyColored (D.cardEqPartCopy hcard)
    (D.cardEqPartCopy_mem hcard) (D.cardEqPartCopy_compat hdisj hord hcard)

theorem reconstructCopyInUnionOfCardEq_apply_of_mem_verts [Fintype W]
    [DecidableRel H.Adj] (hno : HasNoIsolatedVertices H) (hdisj : IsEdgeDisjointFamily ℋ)
    (hord : U.IsCompatibleOrder) (D : PartDiscoveryHistory U n)
    (hcard : Nat.card (ParallelPart H) = n + 1) {i : Fin (n + 1)} {u : W}
    (hu : u ∈ (D.part i).verts) :
    D.reconstructCopyInUnionOfCardEq hno hdisj hord hcard u = D.copy i u := by
  unfold reconstructCopyInUnionOfCardEq
  rw [reconstructCopyInUnionOfCompatibleParts_apply_of_mem_verts (hu := hu)]
  unfold cardEqPartCopy
  have h1 : D.equivOfCardEq hcard i = D.part i := by unfold equivOfCardEq; rfl
  rw [← h1, Equiv.symm_apply_apply]

theorem reconstructCopyInUnionOfCardEq_apply_of_isSource [Fintype W]
    [DecidableRel H.Adj] (hno : HasNoIsolatedVertices H) (hdisj : IsEdgeDisjointFamily ℋ)
    (hord : U.IsCompatibleOrder) (D : PartDiscoveryHistory U n)
    (hcard : Nat.card (ParallelPart H) = n + 1) {i : Fin (n + 1)} {s : W}
    (hs : IsSource H s) (hadj : AdjToPart H s (D.part i)) :
    D.reconstructCopyInUnionOfCardEq hno hdisj hord hcard s = D.copy i s := by
  unfold reconstructCopyInUnionOfCardEq
  rw [reconstructCopyInUnionOfCompatibleParts_apply_of_isSource (hs := hs) (hadj := hadj)]
  unfold cardEqPartCopy
  have h1 : D.equivOfCardEq hcard i = D.part i := by unfold equivOfCardEq; rfl
  rw [← h1, Equiv.symm_apply_apply]

theorem exists_mem_apply_eq_reconstructCopyInUnionOfCardEq [Fintype W]
    [DecidableRel H.Adj] (hno : HasNoIsolatedVertices H)
    (hdisj : IsEdgeDisjointFamily ℋ) (hord : U.IsCompatibleOrder)
    (D : PartDiscoveryHistory U n) (hcard : Nat.card (ParallelPart H) = n + 1) :
    ∀ w : W, ∃ h ∈ ℋ, D.reconstructCopyInUnionOfCardEq hno hdisj hord hcard w = h w := by
  intro w
  unfold reconstructCopyInUnionOfCardEq
  exact exists_mem_apply_eq_reconstructCopyInUnionOfCompatibleParts hno U.uniformlyColored _ _ _ w

/-- If all `n + 1` distinct parallel parts in `D` lie in connected component `C` and `C` has
exactly `n + 1` parallel parts, then every parallel part in `C` equals `D.part i` for a unique
`i : Fin (n + 1)`. -/
theorem existsUnique_part_eq_of_partInComponent
    {C : H.ConnectedComponent}
    (D : PartDiscoveryHistory U n) (hD : ∀ i : Fin (n + 1), PartInComponent C (D.part i))
    (hcard : Nat.card {P : ParallelPart H // PartInComponent C P} = n + 1)
    {P : ParallelPart H} (hPC : PartInComponent C P) :
    ∃! i : Fin (n + 1), D.part i = P := by
  classical
  have _ : Finite {P : ParallelPart H // PartInComponent C P} :=
    Nat.finite_of_card_ne_zero (hcard ▸ Nat.succ_ne_zero n)
  let _ : Fintype {P : ParallelPart H // PartInComponent C P} := Fintype.ofFinite _
  let f : Fin (n + 1) → {P : ParallelPart H // PartInComponent C P} := fun i ↦ ⟨D.part i, hD i⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ D.part_injective (congrArg Subtype.val hij)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩
  obtain ⟨i, hi⟩ := hf_bij.2 ⟨P, hPC⟩
  exact ⟨i, congrArg Subtype.val hi, fun j hj ↦
    D.part_injective (hj.trans (congrArg Subtype.val hi).symm)⟩

private theorem exists_idx_adjToPart_of_isSource_mem_supp [Finite W]
    {C : H.ConnectedComponent}
    (D : PartDiscoveryHistory U n) (hD : ∀ i : Fin (n + 1), PartInComponent C (D.part i))
    (hcard : Nat.card {P : ParallelPart H // PartInComponent C P} = n + 1)
    {s : W} (hs : IsSource H s) (hsC : s ∈ C.supp) :
    ∃ i : Fin (n + 1), AdjToPart H s (D.part i) := by
  obtain ⟨y, _, hadj⟩ := exists_adj_mem_supp_of_partInComponent (hD 0) hsC
  have hy_in : IsInnerVertex H y := hs.isInnerVertex_of_adj hadj
  let P := parallelPartOf H ⟨y, hy_in⟩
  have hadjP : AdjToPart H s P := ⟨⟨y, hy_in⟩, rfl, hadj⟩
  have hPC : PartInComponent C P := partInComponent_of_mem_supp_of_adjToPart hsC hadjP
  obtain ⟨i, hi, _⟩ := D.existsUnique_part_eq_of_partInComponent hD hcard hPC
  exact ⟨i, hi.symm ▸ hadjP⟩

private noncomputable def componentPartIdx [Finite W]
    {C : H.ConnectedComponent}
    (D : PartDiscoveryHistory U n) (hD : ∀ i : Fin (n + 1), PartInComponent C (D.part i))
    (hcard : Nat.card {P : ParallelPart H // PartInComponent C P} = n + 1)
    (x : C.supp) : Fin (n + 1) := by
  classical
  exact if hx : IsInnerVertex H x.1 then
    (D.existsUnique_part_eq_of_partInComponent hD hcard
      (partInComponent_parallelPartOf_of_mem_supp x.2 hx)).choose
  else
    (D.exists_idx_adjToPart_of_isSource_mem_supp hD hcard
      (not_isInnerVertex_iff_isSource.mp hx) x.2).choose

private theorem componentPartIdx_eq_of_mem_verts [Fintype W]
    {C : H.ConnectedComponent}
    (D : PartDiscoveryHistory U n) (hD : ∀ i : Fin (n + 1), PartInComponent C (D.part i))
    (hcard : Nat.card {P : ParallelPart H // PartInComponent C P} = n + 1)
    {i : Fin (n + 1)} {u : W} (hu : u ∈ (D.part i).verts) (huC : u ∈ C.supp) :
    D.componentPartIdx hD hcard ⟨u, huC⟩ = i := by
  rcases ParallelPart.mem_verts.mp hu with ⟨huin, hPu⟩
  unfold componentPartIdx
  simp only [huin, ↓reduceDIte]
  have hchoose := (D.existsUnique_part_eq_of_partInComponent hD hcard
    (partInComponent_parallelPartOf_of_mem_supp huC huin)).choose_spec.1
  exact D.part_injective (hchoose.trans hPu)

private theorem componentPartIdx_adjToPart_of_isSource [Finite W]
    {C : H.ConnectedComponent}
    (D : PartDiscoveryHistory U n) (hD : ∀ i : Fin (n + 1), PartInComponent C (D.part i))
    (hcard : Nat.card {P : ParallelPart H // PartInComponent C P} = n + 1)
    {s : W} (hs : IsSource H s) (hsC : s ∈ C.supp) :
    AdjToPart H s (D.part (D.componentPartIdx hD hcard ⟨s, hsC⟩)) := by
  unfold componentPartIdx
  have hns : ¬ IsInnerVertex H s := hs.not_isInnerVertex
  simp only [hns, ↓reduceDIte]
  exact (D.exists_idx_adjToPart_of_isSource_mem_supp hD hcard hs hsC).choose_spec

private theorem componentCopyFun_adj_witness [Fintype W]
    [DecidableRel H.Adj] (hdisj : IsEdgeDisjointFamily ℋ) (hord : U.IsCompatibleOrder)
    {C : H.ConnectedComponent}
    (D : PartDiscoveryHistory U n) (hD : ∀ i : Fin (n + 1), PartInComponent C (D.part i))
    (hcard : Nat.card {P : ParallelPart H // PartInComponent C P} = n + 1)
    {x y : C.supp} (hadj : H.Adj x.1 y.1) :
    ∃ i : Fin (n + 1),
      D.copy (D.componentPartIdx hD hcard x) x.1 = D.copy i x.1 ∧
      D.copy (D.componentPartIdx hD hcard y) y.1 = D.copy i y.1 := by
  by_cases hx : IsInnerVertex H x.1
  · obtain ⟨i, hi, _⟩ := D.existsUnique_part_eq_of_partInComponent hD hcard
      (partInComponent_parallelPartOf_of_mem_supp x.2 hx)
    have hxP : x.1 ∈ (D.part i).verts := ParallelPart.mem_verts.mpr ⟨hx, hi.symm⟩
    refine ⟨i, congrArg (fun j ↦ D.copy j x.1)
      (D.componentPartIdx_eq_of_mem_verts hD hcard hxP x.2), ?_⟩
    rcases ParallelPart.mem_verts_or_isSource_of_adj hxP hadj with hyP | hsy
    · exact congrArg (fun j ↦ D.copy j y.1)
        (D.componentPartIdx_eq_of_mem_verts hD hcard hyP y.2)
    · exact D.areCompatiblePartCopies hdisj hord _ i hsy
        (D.componentPartIdx_adjToPart_of_isSource hD hcard hsy y.2)
        (adjToPart_iff_exists_mem_verts.mpr ⟨x.1, hxP, hadj.symm⟩)
  · have hsx : IsSource H x.1 := not_isInnerVertex_iff_isSource.mp hx
    have hy : IsInnerVertex H y.1 := hsx.isInnerVertex_of_adj hadj
    obtain ⟨i, hi, _⟩ := D.existsUnique_part_eq_of_partInComponent hD hcard
      (partInComponent_parallelPartOf_of_mem_supp y.2 hy)
    have hyP : y.1 ∈ (D.part i).verts := ParallelPart.mem_verts.mpr ⟨hy, hi.symm⟩
    refine ⟨i, D.areCompatiblePartCopies hdisj hord _ i hsx
      (D.componentPartIdx_adjToPart_of_isSource hD hcard hsx x.2)
      (adjToPart_iff_exists_mem_verts.mpr ⟨y.1, hyP, hadj⟩),
      congrArg (fun j ↦ D.copy j y.1)
        (D.componentPartIdx_eq_of_mem_verts hD hcard hyP y.2)⟩

/-- Component-level copy reconstruction: if `D` covers all parallel parts of connected component
`C` of `H`, combining `D.copy i` on each parallel part `D.part i` and its adjacent sources yields
a copy of `H.induce C.supp` in `copyUnionGraph ℋ`. -/
noncomputable def reconstructComponentCopyInUnion [Fintype W]
    [DecidableRel H.Adj] (hdisj : IsEdgeDisjointFamily ℋ) (hord : U.IsCompatibleOrder)
    {C : H.ConnectedComponent}
    (D : PartDiscoveryHistory U n) (hD : ∀ i : Fin (n + 1), PartInComponent C (D.part i))
    (hcard : Nat.card {P : ParallelPart H // PartInComponent C P} = n + 1) :
    SimpleGraph.Copy (H.induce C.supp) (copyUnionGraph ℋ) where
  toHom :=
    { toFun := fun x ↦ D.copy (D.componentPartIdx hD hcard x) x.1
      map_rel' := by
        intro x y hadj
        obtain ⟨i, hxi, hyi⟩ := componentCopyFun_adj_witness hdisj hord D hD hcard hadj
        rw [hxi, hyi]
        exact copyUnionGraph_adj.mpr ⟨D.copy i, D.copy_mem i, x.1, y.1, hadj, rfl, rfl⟩ }
  injective' := fun x y heq ↦ Subtype.ext
    (isUniformlyColored_iff.mp U.uniformlyColored (D.copy_mem _) (D.copy_mem _) heq)

theorem reconstructComponentCopyInUnion_apply_of_mem_verts [Fintype W]
    [DecidableRel H.Adj] (hdisj : IsEdgeDisjointFamily ℋ) (hord : U.IsCompatibleOrder)
    {C : H.ConnectedComponent}
    (D : PartDiscoveryHistory U n) (hD : ∀ i : Fin (n + 1), PartInComponent C (D.part i))
    (hcard : Nat.card {P : ParallelPart H // PartInComponent C P} = n + 1)
    {i : Fin (n + 1)} {u : W} (hu : u ∈ (D.part i).verts) (huC : u ∈ C.supp) :
    D.reconstructComponentCopyInUnion hdisj hord hD hcard ⟨u, huC⟩ = D.copy i u := by
  unfold reconstructComponentCopyInUnion
  change D.copy (D.componentPartIdx hD hcard ⟨u, huC⟩) u = D.copy i u
  rw [D.componentPartIdx_eq_of_mem_verts hD hcard hu huC]

theorem reconstructComponentCopyInUnion_apply_of_isSource [Fintype W]
    [DecidableRel H.Adj] (hdisj : IsEdgeDisjointFamily ℋ) (hord : U.IsCompatibleOrder)
    {C : H.ConnectedComponent}
    (D : PartDiscoveryHistory U n) (hD : ∀ i : Fin (n + 1), PartInComponent C (D.part i))
    (hcard : Nat.card {P : ParallelPart H // PartInComponent C P} = n + 1)
    {i : Fin (n + 1)} {s : W} (hs : IsSource H s) (hsC : s ∈ C.supp)
    (hadj : AdjToPart H s (D.part i)) :
    D.reconstructComponentCopyInUnion hdisj hord hD hcard ⟨s, hsC⟩ = D.copy i s := by
  unfold reconstructComponentCopyInUnion
  change D.copy (D.componentPartIdx hD hcard ⟨s, hsC⟩) s = D.copy i s
  exact D.areCompatiblePartCopies hdisj hord _ i hs
    (D.componentPartIdx_adjToPart_of_isSource hD hcard hs hsC) hadj

/-- Every vertex image under `reconstructComponentCopyInUnion` agrees with some copy in `ℋ` at
the same color in `W` (supporting vertex-disjointness across distinct components of `H`). -/
theorem exists_mem_apply_eq_reconstructComponentCopyInUnion [Fintype W]
    [DecidableRel H.Adj] (hdisj : IsEdgeDisjointFamily ℋ)
    (hord : U.IsCompatibleOrder) {C : H.ConnectedComponent}
    (D : PartDiscoveryHistory U n) (hD : ∀ i : Fin (n + 1), PartInComponent C (D.part i))
    (hcard : Nat.card {P : ParallelPart H // PartInComponent C P} = n + 1) :
    ∀ x : C.supp, ∃ h ∈ ℋ,
      D.reconstructComponentCopyInUnion hdisj hord hD hcard x = h x.1 := by
  intro x
  unfold reconstructComponentCopyInUnion
  exact ⟨D.copy (D.componentPartIdx hD hcard x), D.copy_mem _, rfl⟩

/-- If every edge incident to an inner vertex `u ∈ (D.part i).verts` under `D.copy i` lies in a
graph `Out : SimpleGraph V`, then every edge of `H.induce C.supp` is mapped into `Out` by
`D.reconstructComponentCopyInUnion`. -/
theorem reconstructComponentCopyInUnion_adj_subset [Fintype W]
    [DecidableRel H.Adj] (hdisj : IsEdgeDisjointFamily ℋ) (hord : U.IsCompatibleOrder)
    {C : H.ConnectedComponent}
    (D : PartDiscoveryHistory U n) (hD : ∀ i : Fin (n + 1), PartInComponent C (D.part i))
    (hcard : Nat.card {P : ParallelPart H // PartInComponent C P} = n + 1)
    (Out : SimpleGraph V)
    (hout : ∀ (i : Fin (n + 1)), ∀ u ∈ (D.part i).verts, ∀ w : W, H.Adj u w →
      Out.Adj (D.copy i u) (D.copy i w))
    {x y : C.supp} (hadj : (H.induce C.supp).Adj x y) :
    Out.Adj (D.reconstructComponentCopyInUnion hdisj hord hD hcard x)
      (D.reconstructComponentCopyInUnion hdisj hord hD hcard y) := by
  have hadjH : H.Adj x.1 y.1 := hadj
  by_cases hx : IsInnerVertex H x.1
  · obtain ⟨i, hi, _⟩ := D.existsUnique_part_eq_of_partInComponent hD hcard
      (partInComponent_parallelPartOf_of_mem_supp x.2 hx)
    have hxP : x.1 ∈ (D.part i).verts := ParallelPart.mem_verts.mpr ⟨hx, hi.symm⟩
    have hxg : D.reconstructComponentCopyInUnion hdisj hord hD hcard x = D.copy i x.1 :=
      D.reconstructComponentCopyInUnion_apply_of_mem_verts hdisj hord hD hcard hxP x.2
    have hyg : D.reconstructComponentCopyInUnion hdisj hord hD hcard y = D.copy i y.1 := by
      rcases ParallelPart.mem_verts_or_isSource_of_adj hxP hadjH with hyP | hsy
      · exact D.reconstructComponentCopyInUnion_apply_of_mem_verts hdisj hord hD hcard hyP y.2
      · exact D.reconstructComponentCopyInUnion_apply_of_isSource hdisj hord hD hcard hsy y.2
          (adjToPart_iff_exists_mem_verts.mpr ⟨x.1, hxP, hadjH.symm⟩)
    rw [hxg, hyg]
    exact hout i x.1 hxP y.1 hadjH
  · have hsx : IsSource H x.1 := not_isInnerVertex_iff_isSource.mp hx
    have hy : IsInnerVertex H y.1 := hsx.isInnerVertex_of_adj hadjH
    obtain ⟨i, hi, _⟩ := D.existsUnique_part_eq_of_partInComponent hD hcard
      (partInComponent_parallelPartOf_of_mem_supp y.2 hy)
    have hyP : y.1 ∈ (D.part i).verts := ParallelPart.mem_verts.mpr ⟨hy, hi.symm⟩
    have hxg : D.reconstructComponentCopyInUnion hdisj hord hD hcard x = D.copy i x.1 :=
      D.reconstructComponentCopyInUnion_apply_of_isSource hdisj hord hD hcard hsx x.2
        (adjToPart_iff_exists_mem_verts.mpr ⟨y.1, hyP, hadjH⟩)
    have hyg : D.reconstructComponentCopyInUnion hdisj hord hD hcard y = D.copy i y.1 :=
      D.reconstructComponentCopyInUnion_apply_of_mem_verts hdisj hord hD hcard hyP y.2
    rw [hxg, hyg]
    exact (hout i y.1 hyP x.1 hadjH.symm).symm

/-- Lifting component reconstruction to an arbitrary graph `Out : SimpleGraph V` containing every
edge incident to an inner vertex in each discovered part copy, preserving colors in `ℋ`. -/
theorem reconstructComponentCopyOfSubsetEdges [Fintype W]
    [DecidableRel H.Adj] (hdisj : IsEdgeDisjointFamily ℋ) (hord : U.IsCompatibleOrder)
    {C : H.ConnectedComponent}
    (D : PartDiscoveryHistory U n) (hD : ∀ i : Fin (n + 1), PartInComponent C (D.part i))
    (hcard : Nat.card {P : ParallelPart H // PartInComponent C P} = n + 1)
    (Out : SimpleGraph V)
    (hout : ∀ (i : Fin (n + 1)), ∀ u ∈ (D.part i).verts, ∀ w : W, H.Adj u w →
      Out.Adj (D.copy i u) (D.copy i w)) :
    ∃ g : SimpleGraph.Copy (H.induce C.supp) Out,
      (∀ x : C.supp, g x = D.reconstructComponentCopyInUnion hdisj hord hD hcard x) ∧
      (∀ x : C.supp, ∃ h ∈ ℋ, g x = h x.1) := by
  refine ⟨copyLiftOfSubset (D.reconstructComponentCopyInUnion hdisj hord hD hcard)
    (fun {x y} hadj ↦ D.reconstructComponentCopyInUnion_adj_subset hdisj hord hD hcard Out hout
      hadj), fun x ↦ copyLiftOfSubset_apply _ _ x, fun x ↦ ?_⟩
  rw [copyLiftOfSubset_apply]
  exact D.exists_mem_apply_eq_reconstructComponentCopyInUnion hdisj hord hD hcard x

end PartDiscoveryHistory

end DiscoveryHistory

end Papers.arxiv_2511_10230
