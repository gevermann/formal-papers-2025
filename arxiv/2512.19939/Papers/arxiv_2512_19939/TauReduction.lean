/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Ibrahim, Allison H. Moore, "Methods
   for Analyzing RNA Pseudoknots via Chord Diagrams and Intersection Graphs", arXiv:2512.19939
   (v1), https://arxiv.org/abs/2512.19939v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19939.GenusVertexCover
public import Papers.arxiv_2512_19939.SecondaryStructures
public import Papers.arxiv_2512_19939.SegmentGraph
public import Papers.arxiv_2512_19939.TauSegments
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# $\tau$-Segment Pseudoknot Quantification, Partitioning Procedure, and `findPKs`

Formalization of $\tau$-segment pseudoknot quantification (including the $\tau = 0$ segment-graph
convention and monotone coarsening inequalities), the computable single-pass $\tau$-segment
partitioning algorithm over left-endpoint-sorted chords, the `findPKs` maximal-independent-set
filtering and lexicographical minimum-cover selection process, crossingless and augmented-edgeless
chord removal $C' = C - P$, and genus and clique-number identities on reduced chord diagrams
$D_{\mathcal{S}}$, $D_\tau$, and $D_{\mathcal{A}}$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_19939.vertexCoverNum_congr`,
  `Papers.arxiv_2512_19939.cliqueNum_congr`,
  `Papers.arxiv_2512_19939.minVertexCoverWeight_congr`,
  `Papers.arxiv_2512_19939.minCardMinWeightVertexCoverNum_congr`,
  `Papers.arxiv_2512_19939.vertexCoverNum_toNat_eq_of_witness`:
  isomorphism invariance of unweighted and weighted vertex-cover invariants and clique numbers.
- `Papers.arxiv_2512_19939.isPseudoknottedSeg_iff_not_isCrossingless`,
  `Papers.arxiv_2512_19939.IsTauPseudoknotted`,
  `Papers.arxiv_2512_19939.IsAugPseudoknotted`,
  `Papers.arxiv_2512_19939.numPseudoknotsTau`,
  `Papers.arxiv_2512_19939.numPseudoknotsAug`,
  `Papers.arxiv_2512_19939.numPseudoknotsTau_eq_numPseudoknotsAug_of_tauMax_le`,
  `Papers.arxiv_2512_19939.numPseudoknotsTau_eq_zero_iff`,
  `Papers.arxiv_2512_19939.segmentPartition_le_augSegmentPartition`,
  `Papers.arxiv_2512_19939.numPseudoknotsTau_anti_of_pos`,
  `Papers.arxiv_2512_19939.numPseudoknotsAug_le_numPseudoknotsSeg`:
  $\tau$-pseudoknottedness and pseudoknot count across $\tau = 0$, $1 \le \tau < \infty$, and
  $\tau = \infty$, persistence above $\tau_m$, and antitone pseudoknot bounds.
- `Papers.arxiv_2512_19939.sortedArcs`,
  `Papers.arxiv_2512_19939.tauPartitionLoop`,
  `Papers.arxiv_2512_19939.tauPartitionAlg`,
  `Papers.arxiv_2512_19939.tauPartitionAlg_nodup`,
  `Papers.arxiv_2512_19939.tauPartitionAlg_zero_toFinset`,
  `Papers.arxiv_2512_19939.tauPartitionAlg_pos_toFinset`:
  computable left-endpoint-sorted chord list and single-pass $\tau$-segment partitioning algorithm
  with exactness at $\tau = 0$ and $\tau > 0$.
- `Papers.arxiv_2512_19939.maximalIndepSets`,
  `Papers.arxiv_2512_19939.mem_maximalIndepSets_of_isMaxWeightIndepSet`,
  `Papers.arxiv_2512_19939.mem_maximalIndepSets_of_isMaxCardIndepSet`,
  `Papers.arxiv_2512_19939.maximalIndepSets_nonempty`,
  `Papers.arxiv_2512_19939.findPKsSegCandidates`,
  `Papers.arxiv_2512_19939.findPKsTauCandidates`,
  `Papers.arxiv_2512_19939.segCoverLexKey`,
  `Papers.arxiv_2512_19939.tauCoverLexKey`,
  `Papers.arxiv_2512_19939.findPKsSeg`,
  `Papers.arxiv_2512_19939.findPKsTau`,
  `Papers.arxiv_2512_19939.isCrossingless_deleteChords_of_isVertexCover_segmentGraph`,
  `Papers.arxiv_2512_19939.augSegmentGraph_deleteChords_eq_bot_of_isVertexCover_tauSegmentGraph`,
  `Papers.arxiv_2512_19939.flowchart_process_spec`:
  the `findPKs` maximal-independent-set selection, lexicographical tie-breaking by representative
  left endpoints, post-cover chord deletion $C' = C - P$, and Figure 8 workflow specification.
- `Papers.arxiv_2512_19939.genus_reducedChordDiagramSeg_eq`,
  `Papers.arxiv_2512_19939.genus_reducedChordDiagramSeg_eq_vertexCoverNum_of_isAcyclic`,
  `Papers.arxiv_2512_19939.genus_eq_vertexCoverNum_segmentGraph_of_isAcyclic`,
  `Papers.arxiv_2512_19939.genus_reducedChordDiagramTau_eq_numPseudoknotsTau_of_isAcyclic`,
  `Papers.arxiv_2512_19939.genus_reducedChordDiagramAug_eq_numPseudoknotsAug_of_isAcyclic`,
  `Papers.arxiv_2512_19939.cliqueNum_intersectionGraph_reducedChordDiagramSeg`,
  `Papers.arxiv_2512_19939.cliqueNum_intersectionGraph_reducedChordDiagramTau`,
  `Papers.arxiv_2512_19939.cliqueNum_intersectionGraph_reducedChordDiagramAug`:
  genus invariance on $D_{\mathcal{S}}$, equality of genus and pseudoknot count on acyclic segment
  and $\tau$-segment graphs, and clique-number identities on reduced chord diagrams.

## Source correspondence

- `Modeling_RNA_arxiv1.tex` (`arXiv:2512.19939v1`, Sections 3.1,
  3.2, and 4.3):
  - `\label{def:pseudoknot-tau}` (Section 3.1, lines 368–376): `IsTauPseudoknotted`,
    `IsAugPseudoknotted`, `numPseudoknotsTau`, `numPseudoknotsAug`,
    `numPseudoknotsTau_eq_zero_iff`, `numPseudoknotsTau_eq_numPseudoknotsAug_of_tauMax_le`,
    `numPseudoknotsTau_anti_of_pos`, `numPseudoknotsAug_le_numPseudoknotsSeg`.
  - `\label{alg:partitioner}` (Section 3.1, lines 391–421): `sortedArcs`, `tauPartitionLoop`,
    `tauPartitionAlg`, `tauPartitionAlg_nodup`, `tauPartitionAlg_zero_toFinset`,
    `tauPartitionAlg_pos_toFinset`.
  - `\label{process}` (Section 3.2, lines 433–458) and Appendix Figure 8 (`\label{fig:flow_chart}`,
    lines 525–530): `maximalIndepSets`, `findPKsSegCandidates`, `findPKsTauCandidates`,
    `segCoverLexKey`, `tauCoverLexKey`, `findPKsSeg`, `findPKsTau`,
    `isCrossingless_deleteChords_of_isVertexCover_segmentGraph`,
    `augSegmentGraph_deleteChords_eq_bot_of_isVertexCover_tauSegmentGraph`,
    `flowchart_process_spec`.
  - `\label{sec:genus}` (Section 4.3, lines 505–508): `genus_reducedChordDiagramSeg_eq`,
    `genus_eq_vertexCoverNum_segmentGraph_of_isAcyclic`,
    `genus_reducedChordDiagramTau_eq_numPseudoknotsTau_of_isAcyclic`,
    `genus_reducedChordDiagramAug_eq_numPseudoknotsAug_of_isAcyclic`,
    `cliqueNum_intersectionGraph_reducedChordDiagramSeg`,
    `cliqueNum_intersectionGraph_reducedChordDiagramAug`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_19939

open Finset SimpleGraph TauCeti

/-! ### Weighted and unweighted graph-isomorphism transport helpers -/

section IsoTransport

/-- Graph isomorphisms preserve `SimpleGraph.vertexCoverNum`. -/
theorem vertexCoverNum_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) : G₁.vertexCoverNum = G₂.vertexCoverNum := SimpleGraph.vertexCoverNum_congr f

private theorem isNClique_map_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) {k : ℕ} {s : Finset V₁} (hs : G₁.IsNClique k s) :
    G₂.IsNClique k (s.map f.toEquiv.toEmbedding) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, (Finset.card_map _).trans hs.card_eq⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact f.map_rel_iff.mpr (hs.isClique ha hb (fun h ↦ hxy (congrArg f h)))

/-- Graph isomorphisms preserve `SimpleGraph.cliqueNum`. -/
theorem cliqueNum_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) : G₁.cliqueNum = G₂.cliqueNum := by
  unfold SimpleGraph.cliqueNum; congr 1; ext k
  exact ⟨fun ⟨_, hs⟩ ↦ ⟨_, isNClique_map_iso f hs⟩,
    fun ⟨_, ht⟩ ↦ ⟨_, isNClique_map_iso f.symm ht⟩⟩

private theorem isVertexCover_map_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) {C : Finset V₁} (hC : G₁.IsVertexCover (C : Set V₁)) :
    G₂.IsVertexCover ((C.map f.toEquiv.toEmbedding : Finset V₂) : Set V₂) := fun x y hxy ↦
  (hC (by rwa [← f.map_rel_iff, f.apply_symm_apply, f.apply_symm_apply])).imp
    (fun hx ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨f.symm x, hx, f.apply_symm_apply x⟩))
    (fun hy ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨f.symm y, hy, f.apply_symm_apply y⟩))

private theorem vertexSetWeight_map_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) {w₁ : V₁ → ℕ} {w₂ : V₂ → ℕ}
    (hw : ∀ v, w₁ v = w₂ (f v)) (C : Finset V₁) :
    vertexSetWeight w₂ (C.map f.toEquiv.toEmbedding) = vertexSetWeight w₁ C := by
  rw [vertexSetWeight_def, vertexSetWeight_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ ↦ (hw v).symm

private theorem minVertexCoverWeight_le_of_isVertexCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℕ) {C : Finset V} (hC : G.IsVertexCover (C : Set V)) :
    minVertexCoverWeight G w ≤ vertexSetWeight w C :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((mem_finsetVertexCovers_iff G C).mpr hC))

private theorem minCardMinWeightVertexCoverNum_le_of_isMinWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℕ) {C : Finset V} (hC : G.IsVertexCover (C : Set V))
    (hw : vertexSetWeight w C = minVertexCoverWeight G w) :
    minCardMinWeightVertexCoverNum G w ≤ C.card := by
  classical
  let F := (finsetVertexCovers G).filter fun D : Finset V ↦
    vertexSetWeight w D = minVertexCoverWeight G w
  have hCF : C ∈ F := Finset.mem_filter.mpr ⟨(mem_finsetVertexCovers_iff G C).mpr hC, hw⟩
  obtain ⟨D₀, hD₀F, hmin⟩ := Finset.exists_min_image F Finset.card ⟨C, hCF⟩
  obtain ⟨hD₀vc, hD₀w⟩ := Finset.mem_filter.mp hD₀F
  exact (minCardMinWeightVertexCoverNum_eq_of_witness G w D₀ (minVertexCoverWeight G w) D₀.card
    ((mem_finsetVertexCovers_iff G D₀).mp hD₀vc) hD₀w rfl
    (fun _ hD ↦ minVertexCoverWeight_le_of_isVertexCover G w hD)
    (fun D hD hDw ↦ hmin D
      (Finset.mem_filter.mpr ⟨(mem_finsetVertexCovers_iff G D).mpr hD, hDw⟩))).trans_le
    (hmin C hCF)

/-- Weight-preserving graph isomorphisms preserve `minVertexCoverWeight`. -/
theorem minVertexCoverWeight_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) {w₁ : V₁ → ℕ} {w₂ : V₂ → ℕ}
    (hw : ∀ v, w₁ v = w₂ (f v)) :
    minVertexCoverWeight G₁ w₁ = minVertexCoverWeight G₂ w₂ := by
  obtain ⟨C₂, hvc₂, hw₂, _⟩ := exists_minCardMinWeightVertexCover G₂ w₂
  have hw_symm : ∀ y, w₂ y = w₁ (f.symm y) := fun y ↦ by rw [hw (f.symm y), f.apply_symm_apply]
  refine minVertexCoverWeight_eq_of_witness G₁ w₁ (C₂.map f.symm.toEquiv.toEmbedding)
    (minVertexCoverWeight G₂ w₂) (isVertexCover_map_iso f.symm hvc₂)
    ((vertexSetWeight_map_iso f.symm hw_symm C₂).trans hw₂) fun C hC ↦ ?_
  rw [← vertexSetWeight_map_iso f hw C]
  exact minVertexCoverWeight_le_of_isVertexCover G₂ w₂ (isVertexCover_map_iso f hC)

/-- Weight-preserving graph isomorphisms preserve `minCardMinWeightVertexCoverNum`. -/
theorem minCardMinWeightVertexCoverNum_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) {w₁ : V₁ → ℕ} {w₂ : V₂ → ℕ}
    (hw : ∀ v, w₁ v = w₂ (f v)) :
    minCardMinWeightVertexCoverNum G₁ w₁ = minCardMinWeightVertexCoverNum G₂ w₂ := by
  obtain ⟨C₂, hvc₂, hw₂, hcard₂⟩ := exists_minCardMinWeightVertexCover G₂ w₂
  have hw_symm : ∀ y, w₂ y = w₁ (f.symm y) := fun y ↦ by rw [hw (f.symm y), f.apply_symm_apply]
  refine minCardMinWeightVertexCoverNum_eq_of_witness G₁ w₁
    (C₂.map f.symm.toEquiv.toEmbedding) (minVertexCoverWeight G₂ w₂)
    (minCardMinWeightVertexCoverNum G₂ w₂) (isVertexCover_map_iso f.symm hvc₂)
    ((vertexSetWeight_map_iso f.symm hw_symm C₂).trans hw₂) ((Finset.card_map _).trans hcard₂)
    (fun C hC ↦ (minVertexCoverWeight_le_of_isVertexCover G₂ w₂
      (isVertexCover_map_iso f hC)).trans_eq (vertexSetWeight_map_iso f hw C))
    (fun C hC hCw ↦ (minCardMinWeightVertexCoverNum_le_of_isMinWeight G₂ w₂
      (isVertexCover_map_iso f hC) ((vertexSetWeight_map_iso f hw C).trans hCw)).trans_eq
      (Finset.card_map _))

/-- Witness characterization for `G.vertexCoverNum.toNat` on a finite simple graph `G`. -/
theorem vertexCoverNum_toNat_eq_of_witness {V : Type*} [Finite V] (G : SimpleGraph V)
    (C₀ : Finset V) (k : ℕ) (hC₀ : G.IsVertexCover (C₀ : Set V)) (hk₀ : C₀.card = k)
    (hlb : ∀ C : Finset V, G.IsVertexCover (C : Set V) → k ≤ C.card) :
    G.vertexCoverNum.toNat = k := by
  classical
  let _ := Fintype.ofFinite V
  have hle : G.vertexCoverNum ≤ (k : ℕ∞) := by
    simpa [Set.encard_coe_eq_coe_finsetCard, hk₀] using hC₀.vertexCoverNum_le
  have hge : (k : ℕ∞) ≤ G.vertexCoverNum := by
    obtain ⟨s, hs_card, hs_vc⟩ := G.vertexCoverNum_exists
    have hfin : G.IsVertexCover (s.toFinset : Set V) := by simpa [Set.coe_toFinset] using hs_vc
    calc (k : ℕ∞) ≤ (s.toFinset.card : ℕ∞) := Nat.cast_le.mpr (hlb s.toFinset hfin)
      _ = (s.toFinset : Set V).encard := (Set.encard_coe_eq_coe_finsetCard s.toFinset).symm
      _ = s.encard := by rw [Set.coe_toFinset]
      _ = G.vertexCoverNum := hs_card
  rw [le_antisymm hle hge, ENat.toNat_natCast]

end IsoTransport

/-! ### $\tau$-segment pseudoknot quantification and monotonicity -/

section TauPseudoknotQuantification

variable {n b : ℕ}

/-- A linear chord diagram `D` is pseudoknotted under the segment graph method if and only if `D`
is not crossingless. -/
theorem isPseudoknottedSeg_iff_not_isCrossingless (D : PartialMatching n b) :
    IsPseudoknottedSeg D ↔ ¬ IsCrossingless D := by
  rw [isPseudoknottedSeg_def, isCrossingless_iff_no_crossing]
  push Not
  refine ⟨fun ⟨S₁, S₂, hadj⟩ ↦ ?_, fun ⟨c₁, hc₁, c₂, hc₂, hcr⟩ ↦ ?_⟩
  · obtain ⟨_, c₁, hc₁, c₂, hc₂, hcr⟩ := (segmentGraph_adj D S₁ S₂).mp hadj
    exact ⟨c₁, (segmentPartition D).le S₁.2 hc₁, c₂, (segmentPartition D).le S₂.2 hc₂, hcr⟩
  · obtain ⟨S₁, hS₁, hc₁S⟩ := (segmentPartition D).exists_mem hc₁
    obtain ⟨S₂, hS₂, hc₂S⟩ := (segmentPartition D).exists_mem hc₂
    have hne : (⟨S₁, hS₁⟩ : (segmentPartition D).parts) ≠ ⟨S₂, hS₂⟩ := fun heq ↦ by
      have hS₁₂ : S₁ = S₂ := congrArg Subtype.val heq
      subst hS₁₂
      have hSeg := (isUnobstructedNesting_def D S₁).mp
        (((isSegment_def D S₁).mp (mem_segmentPartition_iff.mp hS₁)).1)
      exact not_areNesting_of_areCrossing hcr
        (hSeg.2.2.1 c₁ hc₁S c₂ hc₂S (fun h ↦ not_areCrossing_self c₁ (h ▸ hcr)))
    exact ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩, (segmentGraph_adj D _ _).mpr ⟨hne, c₁, hc₁S, c₂, hc₂S, hcr⟩⟩

/-- A linear chord diagram `D` is **$\tau$-pseudoknotted** if `segmentGraph D` contains an edge
when `τ = 0`, and `tauSegmentGraph D τ` contains an edge when `τ ≥ 1`. -/
def IsTauPseudoknotted (D : PartialMatching n b) (τ : ℕ) : Prop :=
  if τ = 0 then IsPseudoknottedSeg D
  else ∃ S₁ S₂ : (tauSegmentPartition D τ).parts, (tauSegmentGraph D τ).Adj S₁ S₂

/-- Decidable instance for `IsTauPseudoknotted`. -/
noncomputable instance decidableIsTauPseudoknotted (D : PartialMatching n b) (τ : ℕ) :
    Decidable (IsTauPseudoknotted D τ) := by unfold IsTauPseudoknotted; exact inferInstance

@[simp]
theorem isTauPseudoknotted_zero (D : PartialMatching n b) :
    IsTauPseudoknotted D 0 ↔ IsPseudoknottedSeg D := by simp [IsTauPseudoknotted]

/-- For `0 < τ`, `IsTauPseudoknotted D τ` holds iff `tauSegmentGraph D τ ≠ ⊥`. -/
theorem isTauPseudoknotted_of_pos_iff {D : PartialMatching n b} {τ : ℕ} (hτ : 0 < τ) :
    IsTauPseudoknotted D τ ↔ tauSegmentGraph D τ ≠ ⊥ := by
  simp only [IsTauPseudoknotted, hτ.ne', ↓reduceIte, ne_eq,
    SimpleGraph.eq_bot_iff_forall_not_adj]
  push Not; rfl

/-- A linear chord diagram `D` is **augmented-pseudoknotted** if `augSegmentGraph D` contains at
least one edge. -/
def IsAugPseudoknotted (D : PartialMatching n b) : Prop :=
  ∃ S₁ S₂ : (augSegmentPartition D).parts, (augSegmentGraph D).Adj S₁ S₂

/-- Decidable instance for `IsAugPseudoknotted`. -/
noncomputable instance decidableIsAugPseudoknotted (D : PartialMatching n b) :
    Decidable (IsAugPseudoknotted D) := Fintype.decidableExistsFintype

/-- `IsAugPseudoknotted D` holds iff `augSegmentGraph D ≠ ⊥`. -/
theorem isAugPseudoknotted_iff_ne_bot (D : PartialMatching n b) :
    IsAugPseudoknotted D ↔ augSegmentGraph D ≠ ⊥ := by
  rw [IsAugPseudoknotted, ne_eq, SimpleGraph.eq_bot_iff_forall_not_adj]; push Not; rfl

private noncomputable def tauSegmentGraphIsoAugOfTauMaxLe {D : PartialMatching n b} {τ : ℕ}
    (hτ : tauMax D ≤ τ) : tauSegmentGraph D τ ≃g augSegmentGraph D := by
  have heq : (tauSegmentPartition D τ).parts = (augSegmentPartition D).parts :=
    congrArg Finpartition.parts (tauSegmentPartition_eq_augSegmentPartition_of_tauMax_le hτ)
  refine ⟨⟨fun S ↦ ⟨S.1, heq ▸ S.2⟩, fun S ↦ ⟨S.1, heq.symm ▸ S.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {S₁ S₂} ↦ ?_⟩
  simp only [Equiv.coe_fn_mk, augSegmentGraph_adj, tauSegmentGraph_adj, ne_eq, Subtype.ext_iff]

/-- Above the persistence threshold `tauMax D`, `IsTauPseudoknotted D τ` equals
`IsAugPseudoknotted D`. -/
theorem isTauPseudoknotted_eq_isAugPseudoknotted_of_tauMax_le {D : PartialMatching n b} {τ : ℕ}
    (hτ : tauMax D ≤ τ) : IsTauPseudoknotted D τ = IsAugPseudoknotted D := by
  apply propext
  have hpos : 0 < τ := lt_of_lt_of_le Nat.zero_lt_one ((one_le_tauMax D).trans hτ)
  rw [isTauPseudoknotted_of_pos_iff hpos, isAugPseudoknotted_iff_ne_bot]
  let e := tauSegmentGraphIsoAugOfTauMaxLe hτ
  rw [ne_eq, ne_eq, SimpleGraph.eq_bot_iff_forall_not_adj, SimpleGraph.eq_bot_iff_forall_not_adj]
  exact not_congr ⟨fun h T₁ T₂ hadj ↦
      h (e.symm T₁) (e.symm T₂) (by simpa using e.symm.map_rel_iff.mpr hadj),
    fun h S₁ S₂ hadj ↦ h (e S₁) (e S₂) (e.map_rel_iff.mpr hadj)⟩

/-- Every $\tau$-pseudoknotted chord diagram is pseudoknotted under the segment graph method. -/
theorem IsTauPseudoknotted.isPseudoknottedSeg {D : PartialMatching n b} {τ : ℕ}
    (h : IsTauPseudoknotted D τ) : IsPseudoknottedSeg D := by
  by_cases hτ : τ = 0
  · subst hτ; exact (isTauPseudoknotted_zero D).mp h
  · simp only [IsTauPseudoknotted, hτ, ↓reduceIte] at h
    obtain ⟨S₁, S₂, hadj⟩ := h
    obtain ⟨_, c₁, hc₁, c₂, hc₂, hcr⟩ := (tauSegmentGraph_adj D τ S₁ S₂).mp hadj
    rw [isPseudoknottedSeg_iff_not_isCrossingless, isCrossingless_iff_no_crossing]; push Not
    exact ⟨c₁, (tauSegmentPartition D τ).le S₁.2 hc₁, c₂, (tauSegmentPartition D τ).le S₂.2 hc₂,
      hcr⟩

/-- Antitone persistence of $\tau$-pseudoknottedness: if `τ₁ ≤ τ₂` and `IsTauPseudoknotted D τ₂`,
then `IsTauPseudoknotted D τ₁`. -/
theorem IsTauPseudoknotted.of_le {D : PartialMatching n b} {τ₁ τ₂ : ℕ} (hle : τ₁ ≤ τ₂)
    (h : IsTauPseudoknotted D τ₂) : IsTauPseudoknotted D τ₁ := by
  by_cases hτ₁ : τ₁ = 0
  · subst hτ₁; exact (isTauPseudoknotted_zero D).mpr h.isPseudoknottedSeg
  · have hτ₂ : τ₂ ≠ 0 := by omega
    simp only [IsTauPseudoknotted, hτ₂, ↓reduceIte] at h
    simp only [IsTauPseudoknotted, hτ₁, ↓reduceIte]
    obtain ⟨T₁, T₂, hadj⟩ := h
    obtain ⟨hneT, c₁, hc₁, c₂, hc₂, hcr⟩ := (tauSegmentGraph_adj D τ₂ T₁ T₂).mp hadj
    obtain ⟨S₁, hS₁, hc₁S⟩ :=
      (tauSegmentPartition D τ₁).exists_mem ((tauSegmentPartition D τ₂).le T₁.2 hc₁)
    obtain ⟨S₂, hS₂, hc₂S⟩ :=
      (tauSegmentPartition D τ₁).exists_mem ((tauSegmentPartition D τ₂).le T₂.2 hc₂)
    have hneS : (⟨S₁, hS₁⟩ : (tauSegmentPartition D τ₁).parts) ≠ ⟨S₂, hS₂⟩ := fun heq ↦ by
      obtain ⟨U, hU, hS₁U⟩ := tauSegmentPartition_mono hle hS₁
      have hUT₁ : U = T₁.1 := (tauSegmentPartition D τ₂).eq_of_mem_parts hU T₁.2 (hS₁U hc₁S) hc₁
      have hUT₂ : U = T₂.1 :=
        (tauSegmentPartition D τ₂).eq_of_mem_parts hU T₂.2 (hS₁U ((Subtype.mk.inj heq) ▸ hc₂S)) hc₂
      exact hneT (Subtype.ext (hUT₁.symm.trans hUT₂))
    exact ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩, (tauSegmentGraph_adj D τ₁ _ _).mpr ⟨hneS, c₁, hc₁S, c₂, hc₂S, hcr⟩⟩

/-- The **number of pseudoknots** of `D` under the $\tau$-segment graph method: equals
`numPseudoknotsSeg D` when `τ = 0`, and `(tauSegmentGraph D τ).vertexCoverNum.toNat` when
`τ ≥ 1`. -/
noncomputable def numPseudoknotsTau (D : PartialMatching n b) (τ : ℕ) : ℕ :=
  if τ = 0 then numPseudoknotsSeg D else (tauSegmentGraph D τ).vertexCoverNum.toNat

@[simp]
theorem numPseudoknotsTau_zero (D : PartialMatching n b) :
    numPseudoknotsTau D 0 = numPseudoknotsSeg D := rfl

/-- For `0 < τ`, `numPseudoknotsTau D τ` equals `(tauSegmentGraph D τ).vertexCoverNum.toNat`. -/
theorem numPseudoknotsTau_of_pos {D : PartialMatching n b} {τ : ℕ} (hτ : 0 < τ) :
    numPseudoknotsTau D τ = (tauSegmentGraph D τ).vertexCoverNum.toNat := by
  simp [numPseudoknotsTau, hτ.ne']

/-- The **number of pseudoknots** of `D` under the augmented segment graph method ($\tau = \infty$),
defined as `(augSegmentGraph D).vertexCoverNum.toNat`. -/
noncomputable def numPseudoknotsAug (D : PartialMatching n b) : ℕ :=
  (augSegmentGraph D).vertexCoverNum.toNat

/-- Unfolding lemma for `numPseudoknotsAug`. -/
theorem numPseudoknotsAug_def (D : PartialMatching n b) :
    numPseudoknotsAug D = (augSegmentGraph D).vertexCoverNum.toNat := rfl

/-- Above the persistence threshold `tauMax D`, `numPseudoknotsTau D τ` equals
`numPseudoknotsAug D`. -/
theorem numPseudoknotsTau_eq_numPseudoknotsAug_of_tauMax_le {D : PartialMatching n b} {τ : ℕ}
    (hτ : tauMax D ≤ τ) : numPseudoknotsTau D τ = numPseudoknotsAug D := by
  rw [numPseudoknotsTau_of_pos (lt_of_lt_of_le Nat.zero_lt_one ((one_le_tauMax D).trans hτ)),
    numPseudoknotsAug_def, SimpleGraph.vertexCoverNum_congr (tauSegmentGraphIsoAugOfTauMaxLe hτ)]

/-- `numPseudoknotsTau D τ = 0` holds iff `¬ IsTauPseudoknotted D τ`. -/
theorem numPseudoknotsTau_eq_zero_iff (D : PartialMatching n b) (τ : ℕ) :
    numPseudoknotsTau D τ = 0 ↔ ¬ IsTauPseudoknotted D τ := by
  by_cases hτ : τ = 0
  · subst hτ; rw [numPseudoknotsTau_zero, isTauPseudoknotted_zero, numPseudoknotsSeg_eq_zero_iff]
  · have hpos : 0 < τ := Nat.pos_of_ne_zero hτ
    rw [numPseudoknotsTau_of_pos hpos, isTauPseudoknotted_of_pos_iff hpos, not_not,
      ENat.toNat_eq_zero, or_iff_left (tauSegmentGraph D τ).vertexCoverNum_ne_top_of_finite,
      SimpleGraph.vertexCoverNum_eq_zero]

/-- `numPseudoknotsAug D = 0` holds iff `¬ IsAugPseudoknotted D`. -/
theorem numPseudoknotsAug_eq_zero_iff (D : PartialMatching n b) :
    numPseudoknotsAug D = 0 ↔ ¬ IsAugPseudoknotted D := by
  rw [← numPseudoknotsTau_eq_numPseudoknotsAug_of_tauMax_le (le_refl (tauMax D)),
    ← isTauPseudoknotted_eq_isAugPseudoknotted_of_tauMax_le (le_refl (tauMax D)),
    numPseudoknotsTau_eq_zero_iff]

/-- Every segment of `D` is contained in an augmented segment: `segmentPartition D` refines
`augSegmentPartition D`. -/
theorem segmentPartition_le_augSegmentPartition (D : PartialMatching n b) :
    segmentPartition D ≤ augSegmentPartition D := by
  intro S hS
  have hSeg := (isUnobstructedNesting_def D S).mp
    (((isSegment_def D S).mp (mem_segmentPartition_iff.mp hS)).1)
  have hChain : IsTauUnobstructedChain D n S :=
    (isTauUnobstructedChain_def D n S).mpr
      ⟨hSeg.1, hSeg.2.1, Or.inl ((isKNesting_def S.card S).mpr ⟨rfl, hSeg.2.2.1⟩),
        fun c₁ hc₁ c₂ hc₂ hlt hcon ↦ (isTauNear_def D n c₁ c₂).mpr
          ⟨Or.inl (hSeg.2.2.1 c₁ hc₁ c₂ hc₂ (fun h ↦ lt_irrefl _ (h ▸ hlt))), chordDist_le c₁ c₂,
            hSeg.2.2.2 c₁ hc₁ c₂ hc₂ hlt hcon⟩⟩
  obtain ⟨c₀, hc₀⟩ := hSeg.1
  rw [augSegmentPartition_def]
  obtain ⟨T, hT, hc₀T⟩ := (tauSegmentPartition D n).exists_mem (hSeg.2.1 hc₀)
  refine ⟨T, hT, fun c hcS ↦ (mem_part_tauSegmentPartition_iff hT hc₀T c).mpr ⟨hSeg.2.1 hcS, ?_⟩⟩
  by_cases hcc₀ : c = c₀
  · subst hcc₀; exact Relation.EqvGen.refl _
  · rcases lt_or_gt_of_ne (fst_ne_fst_of_mem_arcs_ne (hSeg.2.1 hcS) (hSeg.2.1 hc₀) hcc₀) with h | h
    · exact eqvGen_tauStep_iff_rtc.mpr
        (Or.inr (rtc_tauStep_of_isTauUnobstructedChain hChain hcS hc₀ h))
    · exact eqvGen_tauStep_iff_rtc.mpr
        (Or.inl (rtc_tauStep_of_isTauUnobstructedChain hChain hc₀ hcS h))

private theorem exists_vertexCover_card_le_of_finpartition_le {D : PartialMatching n b}
    {P₁ P₂ : Finpartition D.arcs} (hle : P₁ ≤ P₂)
    {G₁ : SimpleGraph P₁.parts} {G₂ : SimpleGraph P₂.parts}
    (hG₁ : ∀ S₁ S₂ : P₁.parts, S₁ ≠ S₂ → (∃ c₁ ∈ S₁.1, ∃ c₂ ∈ S₂.1, AreCrossing c₁ c₂) →
      G₁.Adj S₁ S₂)
    (hG₂ : ∀ T₁ T₂ : P₂.parts, G₂.Adj T₁ T₂ → ∀ c₁ ∈ T₁.1, ∀ c₂ ∈ T₂.1, AreCrossing c₁ c₂)
    (C₁ : Finset P₁.parts) (hC₁ : G₁.IsVertexCover (C₁ : Set P₁.parts)) :
    ∃ C₂ : Finset P₂.parts, G₂.IsVertexCover (C₂ : Set P₂.parts) ∧ C₂.card ≤ C₁.card := by
  classical
  let C₂ : Finset P₂.parts := Finset.univ.filter fun T ↦ ∀ S : P₁.parts, S.1 ⊆ T.1 → S ∈ C₁
  have hvc₂ : G₂.IsVertexCover (C₂ : Set P₂.parts) := by
    intro T₁ T₂ hadj
    by_contra! hnot
    obtain ⟨hT₁, hT₂⟩ := hnot
    simp only [C₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall] at hT₁ hT₂
    obtain ⟨S₁, hS₁T₁, hS₁C⟩ := hT₁; obtain ⟨S₂, hS₂T₂, hS₂C⟩ := hT₂
    obtain ⟨c₁, hc₁⟩ := P₁.nonempty_of_mem_parts S₁.2
    obtain ⟨c₂, hc₂⟩ := P₁.nonempty_of_mem_parts S₂.2
    have hneS : S₁ ≠ S₂ := fun heq ↦ Finset.disjoint_left.mp
      (P₂.disjoint T₁.2 T₂.2 (Subtype.coe_ne_coe.mpr hadj.ne)) (hS₁T₁ hc₁) (hS₂T₂ (heq ▸ hc₁))
    exact (hC₁ (hG₁ S₁ S₂ hneS ⟨c₁, hc₁, c₂, hc₂,
      hG₂ T₁ T₂ hadj c₁ (hS₁T₁ hc₁) c₂ (hS₂T₂ hc₂)⟩)).elim hS₁C hS₂C
  have hex_sub : ∀ T : P₂.parts, ∃ S : P₁.parts, S.1 ⊆ T.1 := fun T ↦ by
    obtain ⟨c, hcT⟩ := P₂.nonempty_of_mem_parts T.2
    obtain ⟨S, hS, hcS⟩ := P₁.exists_mem (P₂.le T.2 hcT)
    obtain ⟨T', hT', hST'⟩ := hle hS
    exact ⟨⟨S, hS⟩, (P₂.eq_of_mem_parts hT' T.2 (hST' hcS) hcT) ▸ hST'⟩
  let pick : P₂.parts → P₁.parts := fun T ↦ (hex_sub T).choose
  have hpick_sub : ∀ T : P₂.parts, (pick T).1 ⊆ T.1 := fun T ↦ (hex_sub T).choose_spec
  refine ⟨C₂, hvc₂, Finset.card_le_card_of_injOn pick
    (fun T hT ↦ (Finset.mem_filter.mp hT).2 (pick T) (hpick_sub T)) fun T₁ _ T₂ _ heq ↦ ?_⟩
  by_contra hne
  obtain ⟨c, hc⟩ := P₁.nonempty_of_mem_parts (pick T₁).2
  exact Finset.disjoint_left.mp (P₂.disjoint T₁.2 T₂.2 (Subtype.coe_ne_coe.mpr hne))
    (hpick_sub T₁ hc) (hpick_sub T₂ (heq ▸ hc))

/-- **Antitonicity of `numPseudoknotsTau` for positive thresholds**: for `1 ≤ τ₁ ≤ τ₂`,
`numPseudoknotsTau D τ₂ ≤ numPseudoknotsTau D τ₁`. -/
theorem numPseudoknotsTau_anti_of_pos {D : PartialMatching n b} {τ₁ τ₂ : ℕ}
    (hτ₁ : 1 ≤ τ₁) (hle : τ₁ ≤ τ₂) :
    numPseudoknotsTau D τ₂ ≤ numPseudoknotsTau D τ₁ := by
  classical
  have hpos₁ : 0 < τ₁ := lt_of_lt_of_le Nat.zero_lt_one hτ₁
  have hpos₂ : 0 < τ₂ := lt_of_lt_of_le hpos₁ hle
  rw [numPseudoknotsTau_of_pos hpos₁, numPseudoknotsTau_of_pos hpos₂]
  obtain ⟨s₁, hs₁_card, hs₁_vc⟩ := (tauSegmentGraph D τ₁).vertexCoverNum_exists
  let C₁ : Finset (tauSegmentPartition D τ₁).parts := s₁.toFinset
  have hC₁_vc : (tauSegmentGraph D τ₁).IsVertexCover (C₁ : Set _) := by
    simpa [C₁, Set.coe_toFinset] using hs₁_vc
  have hC₁_card : C₁.card = (tauSegmentGraph D τ₁).vertexCoverNum.toNat := by
    rw [← ENat.toNat_natCast C₁.card, ← Set.encard_coe_eq_coe_finsetCard C₁,
      Set.coe_toFinset, hs₁_card]
  obtain ⟨C₂, hC₂_vc, hC₂_le⟩ := exists_vertexCover_card_le_of_finpartition_le
    (tauSegmentPartition_mono hle)
    (fun S₁ S₂ hne hex ↦ (tauSegmentGraph_adj D τ₁ S₁ S₂).mpr ⟨hne, hex⟩)
    (fun _ _ hadj ↦ tauSegmentGraph_adj_iff_forall.mp hadj) C₁ hC₁_vc
  have hle_enat : (tauSegmentGraph D τ₂).vertexCoverNum ≤ (C₂.card : ℕ∞) := by
    simpa [Set.encard_coe_eq_coe_finsetCard] using hC₂_vc.vertexCoverNum_le
  have htoNat : (tauSegmentGraph D τ₂).vertexCoverNum.toNat ≤ C₂.card := by
    simpa using ENat.toNat_le_toNat hle_enat (ENat.natCast_ne_top C₂.card)
  exact htoNat.trans (hC₂_le.trans_eq hC₁_card)

/-- For every linear chord diagram `D`, the augmented segment pseudoknot count is at most the
segment-graph pseudoknot count: `numPseudoknotsAug D ≤ numPseudoknotsSeg D`. -/
theorem numPseudoknotsAug_le_numPseudoknotsSeg (D : PartialMatching n b) :
    numPseudoknotsAug D ≤ numPseudoknotsSeg D := by
  obtain ⟨C₁, hC₁_vc, _, hC₁_card⟩ :=
    exists_minCardMinWeightVertexCover (segmentGraph D) segmentWeight
  obtain ⟨C₂, hC₂_vc, hC₂_le⟩ := exists_vertexCover_card_le_of_finpartition_le
    (segmentPartition_le_augSegmentPartition D)
    (fun S₁ S₂ hne hex ↦ (segmentGraph_adj D S₁ S₂).mpr ⟨hne, hex⟩)
    (fun _ _ hadj ↦ augSegmentGraph_adj_iff_forall.mp hadj) C₁ hC₁_vc
  rw [numPseudoknotsAug_def, numPseudoknotsSeg_def, ← hC₁_card]
  have hle_enat : (augSegmentGraph D).vertexCoverNum ≤ (C₂.card : ℕ∞) := by
    simpa [Set.encard_coe_eq_coe_finsetCard] using hC₂_vc.vertexCoverNum_le
  have htoNat : (augSegmentGraph D).vertexCoverNum.toNat ≤ C₂.card := by
    simpa using ENat.toNat_le_toNat hle_enat (ENat.natCast_ne_top C₂.card)
  exact htoNat.trans hC₂_le

end TauPseudoknotQuantification

/-! ### Computable single-pass $\tau$-segment partitioning procedure -/

section ComputablePartitioner

variable {n b : ℕ}

/-- Computable list of all chords `(x, D.val x)` of `D` sorted strictly by left endpoint `x`. -/
def sortedArcs (D : PartialMatching n b) : List (Fin n × Fin n) :=
  ((List.finRange n).filter (fun x ↦ decide (x < D.val x))).map (fun x ↦ (x, D.val x))

/-- Membership in `sortedArcs D` coincides with membership in `D.arcs`. -/
theorem mem_sortedArcs_iff {D : PartialMatching n b} {c : Fin n × Fin n} :
    c ∈ sortedArcs D ↔ c ∈ D.arcs := by
  simp only [sortedArcs, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, mem_arcs_iff_lt_val]
  exact ⟨fun ⟨_, hlt, h⟩ ↦ h ▸ ⟨hlt, rfl⟩,
    fun ⟨hlt, hval⟩ ↦ ⟨c.1, hval.symm ▸ hlt, Prod.ext rfl hval⟩⟩

/-- Converting `sortedArcs D` to a `Finset` recovers `D.arcs`. -/
theorem sortedArcs_toFinset (D : PartialMatching n b) :
    (sortedArcs D).toFinset = D.arcs := by ext c; rw [List.mem_toFinset, mem_sortedArcs_iff]

/-- The chords in `sortedArcs D` have strictly increasing left endpoints. -/
theorem sortedArcs_pairwise_lt (D : PartialMatching n b) :
    (sortedArcs D).Pairwise (fun c₁ c₂ ↦ c₁.1 < c₂.1) := by
  unfold sortedArcs; rw [List.pairwise_map]; exact (List.pairwise_lt_finRange n).filter _

/-- `sortedArcs D` has no duplicate chords. -/
theorem sortedArcs_nodup (D : PartialMatching n b) : (sortedArcs D).Nodup :=
  ((List.nodup_finRange n).filter _).map fun _ _ h ↦ (Prod.ext_iff.mp h).1

/-- Tail-scan loop for the computable $\tau$-segment partitioner, accumulating the active segment
`cur` with rightmost visited chord `last` across the remaining left-endpoint-sorted chords. -/
def tauPartitionLoop (D : PartialMatching n b) (τ : ℕ)
    (cur : Finset (Fin n × Fin n)) (last : Fin n × Fin n) :
    List (Fin n × Fin n) → List (Finset (Fin n × Fin n))
  | [] => [cur]
  | next :: rest =>
    if 0 < τ then
      if chordDist last next ≤ τ ∧ ¬ IsChordObstructed D last next then
        tauPartitionLoop D τ (insert next cur) next rest
      else
        cur :: tauPartitionLoop D τ {next} next rest
    else
      if AreNesting last next ∧ ¬ IsChordObstructed D last next then
        tauPartitionLoop D τ (insert next cur) next rest
      else
        cur :: tauPartitionLoop D τ {next} next rest

/-- Computable single-pass $\tau$-segment partitioning procedure: scans `sortedArcs D` in
increasing left-endpoint order, producing the segment partition when `τ = 0` and the
$\tau$-segment partition when `τ > 0`. -/
def tauPartitionAlg (D : PartialMatching n b) (τ : ℕ) :
    List (Finset (Fin n × Fin n)) :=
  match sortedArcs D with
  | [] => []
  | c₁ :: cs => tauPartitionLoop D τ {c₁} c₁ cs

private def algStepRel (D : PartialMatching n b) (τ : ℕ) :
    Fin n × Fin n → Fin n × Fin n → Prop :=
  if 0 < τ then TauStep D τ else SegStep D

private theorem algStepRel_props {D : PartialMatching n b} {τ : ℕ} {x y : Fin n × Fin n}
    (h : algStepRel D τ x y) :
    x ∈ D.arcs ∧ y ∈ D.arcs ∧ x.1 < y.1 ∧ ¬ IsChordObstructed D x y := by
  unfold algStepRel at h
  split_ifs at h with hτ
  · obtain ⟨hx, hy, hlt, hnear⟩ := (tauStep_def D τ x y).mp h
    exact ⟨hx, hy, hlt, ((isTauNear_def D τ x y).mp hnear).2.2⟩
  · obtain ⟨hx, hy, hlt, _, hunobs⟩ := (segStep_def D x y).mp h; exact ⟨hx, hy, hlt, hunobs⟩

private theorem algStepRel_pos_iff_cond {D : PartialMatching n b} {τ : ℕ} (hτ : 0 < τ)
    {last next : Fin n × Fin n} (hlast : last ∈ D.arcs) (hnext : next ∈ D.arcs)
    (hlt : last.1 < next.1) :
    (chordDist last next ≤ τ ∧ ¬ IsChordObstructed D last next) ↔
      algStepRel D τ last next := by
  simp only [algStepRel, hτ, ↓reduceIte, tauStep_def, isTauNear_def]
  refine ⟨fun ⟨hd, hunobs⟩ ↦ ?_, fun ⟨_, _, _, _, hd, hunobs⟩ ↦ ⟨hd, hunobs⟩⟩
  rcases chord_relation_trichotomy hlast hnext (fun h ↦ lt_irrefl _ (h ▸ hlt)) with
      hcr | hnest | hind
  · exact ⟨hlast, hnext, hlt, Or.inr hcr, hd, hunobs⟩
  · exact ⟨hlast, hnext, hlt, Or.inl hnest, hd, hunobs⟩
  · exact absurd (areIndependent_implies_isChordObstructed hlast hnext hind) hunobs

private theorem algStepRel_zero_iff_cond {D : PartialMatching n b}
    {last next : Fin n × Fin n} (hlast : last ∈ D.arcs) (hnext : next ∈ D.arcs)
    (hlt : last.1 < next.1) :
    (AreNesting last next ∧ ¬ IsChordObstructed D last next) ↔
      algStepRel D 0 last next := by
  simp only [algStepRel, lt_irrefl, ↓reduceIte]
  exact ⟨fun ⟨hnest, hunobs⟩ ↦ segStep_of_areNesting_not_obstructed hlast hnext hlt hnest hunobs,
    fun h ↦ ⟨h.areNesting, ((segStep_def D last next).mp h).2.2.2.2⟩⟩

private theorem eqvGen_algStepRel_cut_iff {D : PartialMatching n b} {τ : ℕ}
    {last next : Fin n × Fin n} (hlast : last ∈ D.arcs) (hnext : next ∈ D.arcs)
    (hln : last.1 < next.1) (hgap : ∀ z ∈ D.arcs, last.1 < z.1 → next.1 ≤ z.1)
    (hnostep : ¬ algStepRel D τ last next) {x y : Fin n × Fin n}
    (heqv : Relation.EqvGen (algStepRel D τ) x y) :
    x.1 ≤ last.1 ↔ y.1 ≤ last.1 := by
  induction heqv with
  | rel u v huv =>
    obtain ⟨hu, hv, huv_lt, hunobs⟩ := algStepRel_props huv
    refine ⟨fun hu_le ↦ ?_, fun hv_le ↦ huv_lt.le.trans hv_le⟩
    by_contra! hv_gt
    obtain rfl : u = last := by
      by_contra hne
      have hu_lt := lt_of_le_of_ne hu_le (fst_ne_fst_of_mem_arcs_ne hu hlast hne)
      exact hunobs ((isChordObstructed_def D u v).mpr ⟨last, hlast,
        Or.inl ((mem_chordBetweenSet_iff u v last.1).mpr
          (Or.inl (Set.uIoo_of_lt huv_lt ▸ ⟨hu_lt, hv_gt⟩)))⟩)
    obtain rfl : v = next := by
      by_contra hne
      have hnext_lt :=
        lt_of_le_of_ne (hgap v hv hv_gt) (fst_ne_fst_of_mem_arcs_ne hv hnext hne).symm
      exact hunobs ((isChordObstructed_def D u v).mpr ⟨next, hnext,
        Or.inl ((mem_chordBetweenSet_iff u v next.1).mpr
          (Or.inl (Set.uIoo_of_lt huv_lt ▸ ⟨hln, hnext_lt⟩)))⟩)
    exact hnostep huv
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private noncomputable def algClass (D : PartialMatching n b) (τ : ℕ)
    (w : Fin n × Fin n) : Finset (Fin n × Fin n) := by
  classical exact D.arcs.filter fun c ↦ Relation.EqvGen (algStepRel D τ) w c

private theorem mem_algClass_iff {D : PartialMatching n b} {τ : ℕ} {w c : Fin n × Fin n} :
    c ∈ algClass D τ w ↔ c ∈ D.arcs ∧ Relation.EqvGen (algStepRel D τ) w c := by
  classical simp [algClass]

private theorem algClass_eq_of_eqvGen {D : PartialMatching n b} {τ : ℕ}
    {u v : Fin n × Fin n} (h : Relation.EqvGen (algStepRel D τ) u v) :
    algClass D τ u = algClass D τ v := by
  ext c; rw [mem_algClass_iff, mem_algClass_iff]
  exact ⟨fun ⟨hc, huc⟩ ↦ ⟨hc, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) huc⟩,
    fun ⟨hc, hvc⟩ ↦ ⟨hc, Relation.EqvGen.trans _ _ _ h hvc⟩⟩

private theorem tauPartitionLoop_spec (D : PartialMatching n b) (τ : ℕ)
    (rest : List (Fin n × Fin n)) (cur : Finset (Fin n × Fin n)) (last : Fin n × Fin n)
    (hpw : (last :: rest).Pairwise (fun a c ↦ a.1 < c.1))
    (harcs : ∀ c ∈ last :: rest, c ∈ D.arcs)
    (hsuff : ∀ z ∈ D.arcs, last.1 ≤ z.1 → z ∈ last :: rest)
    (hcur_sub : cur ⊆ D.arcs) (hcur_le : ∀ c ∈ cur, c.1 ≤ last.1)
    (hcur_iff : ∀ c ∈ D.arcs, c.1 ≤ last.1 →
      (c ∈ cur ↔ Relation.EqvGen (algStepRel D τ) last c)) :
    (tauPartitionLoop D τ cur last rest).Nodup ∧
      ∀ S, S ∈ tauPartitionLoop D τ cur last rest ↔
        ∃ w ∈ last :: rest, S = algClass D τ w := by
  induction rest generalizing cur last with
  | nil =>
    have hall_le : ∀ z ∈ D.arcs, z.1 ≤ last.1 := fun z hz ↦ by
      by_contra! hgt; exact lt_irrefl _ (List.mem_singleton.mp (hsuff z hz hgt.le) ▸ hgt)
    have hcur_eq : cur = algClass D τ last := by
      ext c; rw [mem_algClass_iff]
      exact ⟨fun hc ↦ ⟨hcur_sub hc, (hcur_iff c (hcur_sub hc) (hcur_le c hc)).mp hc⟩,
        fun ⟨hcD, heqv⟩ ↦ (hcur_iff c hcD (hall_le c hcD)).mpr heqv⟩
    simp only [tauPartitionLoop, List.nodup_singleton, List.mem_singleton, true_and]
    exact fun S ↦ ⟨fun hS ↦ ⟨last, rfl, hS.trans hcur_eq⟩,
      fun ⟨w, hw, hS⟩ ↦ hS.trans (hw ▸ hcur_eq.symm)⟩
  | cons next rest' ih =>
    have hlast_arcs : last ∈ D.arcs := harcs last List.mem_cons_self
    have hnext_arcs : next ∈ D.arcs := harcs next (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hlast_lt, hpw_next⟩ := List.pairwise_cons.mp hpw
    have hln : last.1 < next.1 := hlast_lt next List.mem_cons_self
    have harcs_next : ∀ c ∈ next :: rest', c ∈ D.arcs :=
      fun c hc ↦ harcs c (List.mem_cons_of_mem _ hc)
    have hgap : ∀ z ∈ D.arcs, last.1 < z.1 → next.1 ≤ z.1 := fun z hz hgt ↦ by
      rcases List.mem_cons.mp (hsuff z hz hgt.le) with rfl | hmem
      · exact (lt_irrefl _ hgt).elim
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hpw_next).1 z hmem').le
    have hsuff_next : ∀ z ∈ D.arcs, next.1 ≤ z.1 → z ∈ next :: rest' := fun z hz hle ↦
      (List.mem_cons.mp (hsuff z hz (hln.le.trans hle))).resolve_left
        (fun h ↦ not_lt_of_ge hle (h ▸ hln))
    by_cases hstep : algStepRel D τ last next
    · have hloop_pos : tauPartitionLoop D τ cur last (next :: rest') =
          tauPartitionLoop D τ (insert next cur) next rest' := by
        dsimp only [tauPartitionLoop]
        by_cases hτ : 0 < τ
        · rw [ite_eq_left hτ,
            ite_eq_left ((algStepRel_pos_iff_cond hτ hlast_arcs hnext_arcs hln).mpr hstep)]
        · have hτ0 : τ = 0 := by omega
          subst hτ0
          rw [ite_eq_right (lt_irrefl 0),
            ite_eq_left ((algStepRel_zero_iff_cond hlast_arcs hnext_arcs hln).mpr hstep)]
      rw [hloop_pos]
      have heqv_ln := Relation.EqvGen.rel _ _ hstep
      have hiff' : ∀ c ∈ D.arcs, c.1 ≤ next.1 →
          (c ∈ insert next cur ↔ Relation.EqvGen (algStepRel D τ) next c) := fun c hcD hcle ↦ by
        rcases eq_or_ne c next with rfl | hcne
        · simp [Relation.EqvGen.refl]
        · have hclt := lt_of_le_of_ne hcle (fst_ne_fst_of_mem_arcs_ne hcD hnext_arcs hcne)
          have hcle_last : c.1 ≤ last.1 := by
            by_contra! hgt; exact not_le_of_gt hclt (hgap c hcD hgt)
          rw [Finset.mem_insert, or_iff_right hcne, hcur_iff c hcD hcle_last]
          exact ⟨fun h ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ heqv_ln) h,
            fun h ↦ Relation.EqvGen.trans _ _ _ heqv_ln h⟩
      obtain ⟨hnodup, hmem_ih⟩ := ih (insert next cur) next hpw_next harcs_next hsuff_next
        (Finset.insert_subset_iff.mpr ⟨hnext_arcs, hcur_sub⟩)
        (fun c hc ↦ (Finset.mem_insert.mp hc).elim (fun h ↦ h ▸ le_rfl)
          (fun hc' ↦ (hcur_le c hc').trans hln.le)) hiff'
      refine ⟨hnodup, fun S ↦ ?_⟩; rw [hmem_ih]
      refine ⟨fun ⟨w, hw, hS⟩ ↦ ⟨w, List.mem_cons_of_mem _ hw, hS⟩, fun ⟨w, hw, hS⟩ ↦ ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨next, List.mem_cons_self, hS.trans (algClass_eq_of_eqvGen heqv_ln)⟩
      · exact ⟨w, hw', hS⟩
    · have hloop_neg : tauPartitionLoop D τ cur last (next :: rest') =
          cur :: tauPartitionLoop D τ {next} next rest' := by
        dsimp only [tauPartitionLoop]
        by_cases hτ : 0 < τ
        · rw [ite_eq_left hτ,
            ite_eq_right (mt (algStepRel_pos_iff_cond hτ hlast_arcs hnext_arcs hln).mp hstep)]
        · have hτ0 : τ = 0 := by omega
          subst hτ0
          rw [ite_eq_right (lt_irrefl 0),
            ite_eq_right (mt (algStepRel_zero_iff_cond hlast_arcs hnext_arcs hln).mp hstep)]
      rw [hloop_neg]
      have hcut := fun {x y} (h : Relation.EqvGen (algStepRel D τ) x y) ↦
        eqvGen_algStepRel_cut_iff hlast_arcs hnext_arcs hln hgap hstep h
      have hcur_eq : cur = algClass D τ last := by
        ext c; rw [mem_algClass_iff]
        exact ⟨fun hc ↦ ⟨hcur_sub hc, (hcur_iff c (hcur_sub hc) (hcur_le c hc)).mp hc⟩,
          fun ⟨hcD, heqv⟩ ↦ (hcur_iff c hcD ((hcut heqv).mp le_rfl)).mpr heqv⟩
      have hiff' : ∀ c ∈ D.arcs, c.1 ≤ next.1 →
          (c ∈ ({next} : Finset _) ↔ Relation.EqvGen (algStepRel D τ) next c) := fun c hcD hcle ↦ by
        rw [Finset.mem_singleton]
        refine ⟨fun h ↦ h ▸ Relation.EqvGen.refl _, fun heqv ↦ ?_⟩
        by_contra hcne
        have hclt := lt_of_le_of_ne hcle (fst_ne_fst_of_mem_arcs_ne hcD hnext_arcs hcne)
        have hcle_last : c.1 ≤ last.1 := by by_contra! hgt; exact not_le_of_gt hclt (hgap c hcD hgt)
        exact not_le_of_gt hln ((hcut heqv).mpr hcle_last)
      obtain ⟨hnodup_ih, hmem_ih⟩ := ih {next} next hpw_next harcs_next hsuff_next
        (Finset.singleton_subset_iff.mpr hnext_arcs)
        (fun c hc ↦ (Finset.mem_singleton.mp hc) ▸ le_rfl) hiff'
      have hnot_mem : cur ∉ tauPartitionLoop D τ {next} next rest' := by
        rw [hmem_ih]; rintro ⟨w, hw, hcw⟩
        have hlast_cur : last ∈ cur :=
          (hcur_iff last hlast_arcs le_rfl).mpr (Relation.EqvGen.refl _)
        rw [hcw, mem_algClass_iff] at hlast_cur
        have hw_ge : next.1 ≤ w.1 := (List.mem_cons.mp hw).elim (fun h ↦ h ▸ le_rfl)
          (fun hw' ↦ ((List.pairwise_cons.mp hpw_next).1 w hw').le)
        exact not_le_of_gt (hln.trans_le hw_ge) ((hcut hlast_cur.2).mpr le_rfl)
      refine ⟨List.nodup_cons.mpr ⟨hnot_mem, hnodup_ih⟩, fun S ↦ ?_⟩
      rw [List.mem_cons, hmem_ih]
      exact ⟨fun h ↦ h.elim (fun hS ↦ ⟨last, List.mem_cons_self, hS.trans hcur_eq⟩)
        (fun ⟨w, hw, hS⟩ ↦ ⟨w, List.mem_cons_of_mem _ hw, hS⟩),
        fun ⟨w, hw, hS⟩ ↦ (List.mem_cons.mp hw).elim (fun h ↦ Or.inl (hS.trans (h ▸ hcur_eq.symm)))
          (fun hw' ↦ Or.inr ⟨w, hw', hS⟩)⟩

private theorem tauPartitionAlg_spec (D : PartialMatching n b) (τ : ℕ) :
    (tauPartitionAlg D τ).Nodup ∧
      ∀ S, S ∈ tauPartitionAlg D τ ↔ ∃ w ∈ D.arcs, S = algClass D τ w := by
  unfold tauPartitionAlg
  generalize hs : sortedArcs D = l
  cases l with
  | nil =>
    exact ⟨List.nodup_nil, fun S ↦ ⟨fun h ↦ False.elim (List.not_mem_nil h),
      fun ⟨w, hw, _⟩ ↦ False.elim (List.not_mem_nil (hs ▸ mem_sortedArcs_iff.mpr hw))⟩⟩
  | cons c₁ cs =>
    have hpw : (c₁ :: cs).Pairwise (fun a c ↦ a.1 < c.1) := hs ▸ sortedArcs_pairwise_lt D
    have harcs : ∀ c ∈ c₁ :: cs, c ∈ D.arcs := fun c hc ↦ mem_sortedArcs_iff.mp (hs.symm ▸ hc)
    have hc₁_arcs : c₁ ∈ D.arcs := harcs c₁ List.mem_cons_self
    have hc₁_min : ∀ z ∈ D.arcs, c₁.1 ≤ z.1 := fun z hz ↦ by
      rcases List.mem_cons.mp (hs ▸ mem_sortedArcs_iff.mpr hz) with rfl | hz'
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hpw).1 z hz').le
    have hiff : ∀ c ∈ D.arcs, c.1 ≤ c₁.1 →
        (c ∈ ({c₁} : Finset _) ↔ Relation.EqvGen (algStepRel D τ) c₁ c) := fun c hcD hcle ↦ by
      have hce : c = c₁ := by
        by_contra hne
        exact fst_ne_fst_of_mem_arcs_ne hcD hc₁_arcs hne (le_antisymm hcle (hc₁_min c hcD))
      subst hce; simp [Relation.EqvGen.refl]
    obtain ⟨hnodup, hmem⟩ := tauPartitionLoop_spec D τ cs {c₁} c₁ hpw harcs
      (fun z hz _ ↦ hs ▸ mem_sortedArcs_iff.mpr hz) (Finset.singleton_subset_iff.mpr hc₁_arcs)
      (fun c hc ↦ (Finset.mem_singleton.mp hc) ▸ le_rfl) hiff
    exact ⟨hnodup, fun S ↦ (hmem S).trans (exists_congr fun w ↦ and_congr_left fun _ ↦
      ⟨fun hw ↦ harcs w hw, fun hw ↦ hs ▸ mem_sortedArcs_iff.mpr hw⟩)⟩

/-- `tauPartitionAlg D τ` outputs pairwise distinct chord sets (`Nodup`). -/
theorem tauPartitionAlg_nodup (D : PartialMatching n b) (τ : ℕ) :
    (tauPartitionAlg D τ).Nodup :=
  (tauPartitionAlg_spec D τ).1

/-- At `τ = 0`, `(tauPartitionAlg D 0).toFinset` equals `(segmentPartition D).parts`. -/
theorem tauPartitionAlg_zero_toFinset (D : PartialMatching n b) :
    (tauPartitionAlg D 0).toFinset = (segmentPartition D).parts := by
  classical
  ext S; rw [List.mem_toFinset, (tauPartitionAlg_spec D 0).2, mem_segmentPartition_parts_iff_exists]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  have heq : algClass D 0 a =
      @Finset.filter _ (fun c ↦ (segSetoid D).r a c) (Classical.decPred _) D.arcs := by
    ext c; rw [mem_algClass_iff, Finset.mem_filter, segSetoid_r_iff]; rfl
  rw [heq]

/-- For `0 < τ`, `(tauPartitionAlg D τ).toFinset` equals `(tauSegmentPartition D τ).parts`. -/
theorem tauPartitionAlg_pos_toFinset {D : PartialMatching n b} {τ : ℕ} (hτ : 0 < τ) :
    (tauPartitionAlg D τ).toFinset = (tauSegmentPartition D τ).parts := by
  classical
  ext S; rw [List.mem_toFinset, (tauPartitionAlg_spec D τ).2,
    mem_tauSegmentPartition_parts_iff_exists]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  have heq : algClass D τ a =
      @Finset.filter _ (fun c ↦ (tauSetoid D τ).r a c) (Classical.decPred _) D.arcs := by
    ext c; rw [mem_algClass_iff, Finset.mem_filter, tauSetoid_r_iff]; simp [algStepRel, hτ]
  rw [heq]

end ComputablePartitioner

/-! ### `findPKs` process, lexicographical cover selection, and chord deletion -/

section FindPKsProcess

/-- The finite family of all maximal independent sets of a finite simple graph `G`. -/
noncomputable def maximalIndepSets {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun I : Finset V ↦
    Maximal (fun S : Finset V ↦ G.IsIndepSet (S : Set V)) I

@[simp]
theorem mem_maximalIndepSets_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (I : Finset V) :
    I ∈ maximalIndepSets G ↔ Maximal (fun S : Finset V ↦ G.IsIndepSet (S : Set V)) I := by
  classical simp [maximalIndepSets]

/-- Under strictly positive vertex weights (`∀ v, 1 ≤ w v`), every maximum-weight independent set
of `G` is maximal under inclusion and belongs to `maximalIndepSets G`. -/
theorem mem_maximalIndepSets_of_isMaxWeightIndepSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {I : Finset V} (hInd : G.IsIndepSet (I : Set V))
    (hmax : ∀ J : Finset V, G.IsIndepSet (J : Set V) →
      vertexSetWeight w J ≤ vertexSetWeight w I) :
    I ∈ maximalIndepSets G := by
  classical
  rw [mem_maximalIndepSets_iff]
  refine ⟨hInd, fun J hJ hIJ ↦ ?_⟩
  by_contra hnot
  obtain ⟨x, hxJ, hxI⟩ := Finset.not_subset.mp hnot
  have hle_erase : vertexSetWeight w I ≤ vertexSetWeight w (J.erase x) := by
    rw [vertexSetWeight_def, vertexSetWeight_def]
    exact Finset.sum_le_sum_of_subset fun y hy ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hxI (h ▸ hy), hIJ hy⟩
  have hJ_sum : vertexSetWeight w J = w x + vertexSetWeight w (J.erase x) := by
    conv_lhs => rw [vertexSetWeight_def, ← Finset.insert_erase hxJ,
      Finset.sum_insert (Finset.notMem_erase x J)]
    rw [vertexSetWeight_def]
  have := hw x; have := hmax J hJ; omega

/-- Every maximum-cardinality independent set of `G` belongs to `maximalIndepSets G`. -/
theorem mem_maximalIndepSets_of_isMaxCardIndepSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {I : Finset V} (hInd : G.IsIndepSet (I : Set V))
    (hmax : ∀ J : Finset V, G.IsIndepSet (J : Set V) → J.card ≤ I.card) :
    I ∈ maximalIndepSets G :=
  mem_maximalIndepSets_of_isMaxWeightIndepSet (w := fun _ ↦ 1) (fun _ ↦ le_rfl) hInd
    fun J hJ ↦ by simpa [vertexSetWeight_def] using hmax J hJ

/-- `maximalIndepSets G` is always nonempty on a finite simple graph `G`. -/
theorem maximalIndepSets_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (maximalIndepSets G).Nonempty :=
  let ⟨I, hI⟩ := G.maximumIndepSet_exists
  ⟨I, mem_maximalIndepSets_of_isMaxCardIndepSet hI.isIndepSet hI.maximum⟩

variable {n b : ℕ}

/-- Candidate pseudoknot vertex covers $\mathcal{P}$ for `τ = 0`: duals (`Finset.univ \ I`) of
the maximum-cardinality sets among maximum-weight independent sets in
`maximalIndepSets (segmentGraph D)`. -/
noncomputable def findPKsSegCandidates (D : PartialMatching n b) :
    Finset (Finset (segmentPartition D).parts) := by
  classical
  let I₀ := maximalIndepSets (segmentGraph D)
  let h₀ := maximalIndepSets_nonempty (segmentGraph D)
  let W₀ := I₀.image (vertexSetWeight segmentWeight)
  let maxW := W₀.max' (h₀.image (vertexSetWeight segmentWeight))
  let I₁ := I₀.filter fun I ↦ vertexSetWeight segmentWeight I = maxW
  have h₁ : I₁.Nonempty := by
    obtain ⟨I, hI, hw⟩ := Finset.mem_image.mp
      (Finset.max'_mem W₀ (h₀.image (vertexSetWeight segmentWeight)))
    exact ⟨I, Finset.mem_filter.mpr ⟨hI, hw⟩⟩
  let C₁ := I₁.image Finset.card
  let maxC := C₁.max' (h₁.image Finset.card)
  exact (I₁.filter fun I ↦ I.card = maxC).image fun I ↦ Finset.univ \ I

/-- Exact characterization of `findPKsSegCandidates D`: its members are precisely the
minimum-weight vertex covers of `segmentGraph D` of minimum cardinality `numPseudoknotsSeg D`. -/
theorem mem_findPKsSegCandidates_iff (D : PartialMatching n b)
    (P : Finset (segmentPartition D).parts) :
    P ∈ findPKsSegCandidates D ↔
      (segmentGraph D).IsVertexCover (P : Set (segmentPartition D).parts) ∧
      vertexSetWeight segmentWeight P = minVertexCoverWeight (segmentGraph D) segmentWeight ∧
      P.card = numPseudoknotsSeg D := by
  classical
  let G := segmentGraph D
  let I₀ := maximalIndepSets G
  let h₀ := maximalIndepSets_nonempty G
  let W₀ := I₀.image (vertexSetWeight segmentWeight)
  let maxW := W₀.max' (h₀.image (vertexSetWeight segmentWeight))
  let I₁ := I₀.filter fun I ↦ vertexSetWeight segmentWeight I = maxW
  have h₁ : I₁.Nonempty := by
    obtain ⟨I, hI, hw⟩ := Finset.mem_image.mp
      (Finset.max'_mem W₀ (h₀.image (vertexSetWeight segmentWeight)))
    exact ⟨I, Finset.mem_filter.mpr ⟨hI, hw⟩⟩
  let C₁ := I₁.image Finset.card
  let maxC := C₁.max' (h₁.image Finset.card)
  have hmem_def : P ∈ findPKsSegCandidates D ↔
      P ∈ (I₁.filter fun I ↦ I.card = maxC).image (fun I ↦ Finset.univ \ I) := Iff.rfl
  rw [hmem_def]
  obtain ⟨C_opt, hC_opt_vc, hC_opt_w, hC_opt_c⟩ :=
    exists_minCardMinWeightVertexCover G segmentWeight
  obtain ⟨hI_opt_ind, hI_opt_max⟩ :=
    (isMinWeightVertexCover_iff_compl_isMaxWeightIndepSet G segmentWeight C_opt).mp
      ⟨hC_opt_vc, fun _ hC' ↦
        hC_opt_w.trans_le (minVertexCoverWeight_le_of_isVertexCover G segmentWeight hC')⟩
  have hI_opt_mem₀ : Finset.univ \ C_opt ∈ I₀ :=
    mem_maximalIndepSets_of_isMaxWeightIndepSet one_le_segmentWeight hI_opt_ind hI_opt_max
  have hmaxW_eq : maxW = vertexSetWeight segmentWeight (Finset.univ \ C_opt) :=
    le_antisymm ((Finset.max'_le_iff _ _).mpr fun _ hy ↦
      let ⟨J, hJ, e⟩ := Finset.mem_image.mp hy
      e ▸ hI_opt_max J ((mem_maximalIndepSets_iff G J).mp hJ).1)
      (Finset.le_max' W₀ _ (Finset.mem_image_of_mem _ hI_opt_mem₀))
  have hI_opt_mem₁ : Finset.univ \ C_opt ∈ I₁ :=
    Finset.mem_filter.mpr ⟨hI_opt_mem₀, hmaxW_eq.symm⟩
  have hsum_opt := vertexSetWeight_add_compl segmentWeight C_opt
  have hcard_opt := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C_opt)
  rw [Finset.card_univ] at hcard_opt
  have hI_opt_maxC : ∀ J ∈ I₁, J.card ≤ (Finset.univ \ C_opt).card := fun J hJ₁ ↦ by
    obtain ⟨hJ₀, hJw⟩ := Finset.mem_filter.mp hJ₁
    have hJ_vc : G.IsVertexCover ((Finset.univ \ J : Finset _) : Set _) :=
      (compl_isVertexCover_iff_isIndepSet G J).mpr ((mem_maximalIndepSets_iff G J).mp hJ₀).1
    have hsum_J := vertexSetWeight_add_compl segmentWeight (Finset.univ \ J)
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ J)] at hsum_J
    have hle_c : numPseudoknotsSeg D ≤ (Finset.univ \ J).card :=
      minCardMinWeightVertexCoverNum_le_of_isMinWeight G segmentWeight hJ_vc (by omega)
    have hcard_J := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
    rw [Finset.card_univ] at hcard_J
    rw [numPseudoknotsSeg_def] at hle_c; dsimp only [G] at hC_opt_c; omega
  have hmaxC_eq : maxC = (Finset.univ \ C_opt).card :=
    le_antisymm ((Finset.max'_le_iff _ _).mpr fun _ hy ↦
      let ⟨J, hJ₁, e⟩ := Finset.mem_image.mp hy; e ▸ hI_opt_maxC J hJ₁)
      (Finset.le_max' C₁ _ (Finset.mem_image_of_mem _ hI_opt_mem₁))
  constructor
  · rintro hp
    obtain ⟨I, hI₂, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hI₁, hIc⟩ := Finset.mem_filter.mp hI₂
    obtain ⟨hI₀, hIw⟩ := Finset.mem_filter.mp hI₁
    have hss := Finset.sdiff_sdiff_eq_self (Finset.subset_univ I)
    have hvc : G.IsVertexCover ((Finset.univ \ I : Finset _) : Set _) :=
      (compl_isVertexCover_iff_isIndepSet G I).mpr ((mem_maximalIndepSets_iff G I).mp hI₀).1
    have hsum_I := vertexSetWeight_add_compl segmentWeight (Finset.univ \ I)
    rw [hss] at hsum_I
    have hcard_I := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    rw [Finset.card_univ] at hcard_I
    have hopt_c := hC_opt_c; rw [← numPseudoknotsSeg_def] at hopt_c
    dsimp only [G] at hC_opt_w; refine ⟨hvc, by omega, by omega⟩
  · rintro ⟨hvc, hw_P, hcard_P⟩
    have hsum_P := vertexSetWeight_add_compl segmentWeight P
    have hP_mem₀ : Finset.univ \ P ∈ I₀ :=
      mem_maximalIndepSets_of_isMaxWeightIndepSet one_le_segmentWeight
        ((compl_isIndepSet_iff_isVertexCover G P).mpr hvc)
        fun J hJ ↦ (hI_opt_max J hJ).trans_eq (by dsimp only [G] at hC_opt_w; omega)
    have hP_mem₁ : Finset.univ \ P ∈ I₁ :=
      Finset.mem_filter.mpr ⟨hP_mem₀, by dsimp only [G] at hC_opt_w; omega⟩
    have hcard_P' := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P)
    rw [Finset.card_univ] at hcard_P'
    have hopt_c := hC_opt_c; rw [← numPseudoknotsSeg_def] at hopt_c
    exact Finset.mem_image.mpr ⟨Finset.univ \ P,
      Finset.mem_filter.mpr ⟨hP_mem₁, by omega⟩, Finset.sdiff_sdiff_eq_self (Finset.subset_univ P)⟩

/-- `findPKsSegCandidates D` is always nonempty. -/
theorem findPKsSegCandidates_nonempty (D : PartialMatching n b) :
    (findPKsSegCandidates D).Nonempty := by
  obtain ⟨C, hvc, hw, hc⟩ := exists_minCardMinWeightVertexCover (segmentGraph D) segmentWeight
  exact ⟨C, (mem_findPKsSegCandidates_iff D C).mpr ⟨hvc, hw, hc⟩⟩

/-- The chord-cardinality weight `S.1.card` of a $\tau$-segment `S`. -/
def tauSegmentWeight {D : PartialMatching n b} {τ : ℕ}
    (S : (tauSegmentPartition D τ).parts) : ℕ :=
  S.1.card

/-- Unfolding lemma for `tauSegmentWeight`. -/
theorem tauSegmentWeight_def {D : PartialMatching n b} {τ : ℕ}
    (S : (tauSegmentPartition D τ).parts) :
    tauSegmentWeight S = S.1.card :=
  rfl

/-- Candidate pseudoknot vertex covers $\mathcal{P}$ for `τ > 0`: duals (`Finset.univ \ I`) of
the maximum-weight sets among maximum-cardinality independent sets in
`maximalIndepSets (tauSegmentGraph D τ)`. -/
noncomputable def findPKsTauCandidates (D : PartialMatching n b) (τ : ℕ) :
    Finset (Finset (tauSegmentPartition D τ).parts) := by
  classical
  let I₀ := maximalIndepSets (tauSegmentGraph D τ)
  let h₀ := maximalIndepSets_nonempty (tauSegmentGraph D τ)
  let C₀ := I₀.image Finset.card
  let maxC := C₀.max' (h₀.image Finset.card)
  let I₁ := I₀.filter fun I ↦ I.card = maxC
  have h₁ : I₁.Nonempty := by
    obtain ⟨I, hI, hc⟩ := Finset.mem_image.mp (Finset.max'_mem C₀ (h₀.image Finset.card))
    exact ⟨I, Finset.mem_filter.mpr ⟨hI, hc⟩⟩
  let W₁ := I₁.image (vertexSetWeight tauSegmentWeight)
  let maxW := W₁.max' (h₁.image (vertexSetWeight tauSegmentWeight))
  exact (I₁.filter fun I ↦ vertexSetWeight tauSegmentWeight I = maxW).image fun I ↦ Finset.univ \ I

/-- `findPKsTauCandidates D τ` is always nonempty. -/
theorem findPKsTauCandidates_nonempty (D : PartialMatching n b) (τ : ℕ) :
    (findPKsTauCandidates D τ).Nonempty := by
  classical
  have h₀ := maximalIndepSets_nonempty (tauSegmentGraph D τ)
  obtain ⟨I₀, hI₀, hc⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h₀.image Finset.card))
  have h₁ : ((maximalIndepSets (tauSegmentGraph D τ)).filter
      fun I ↦ I.card = ((maximalIndepSets (tauSegmentGraph D τ)).image Finset.card).max'
        (h₀.image Finset.card)).Nonempty := ⟨I₀, Finset.mem_filter.mpr ⟨hI₀, hc⟩⟩
  obtain ⟨I, hI₁, hw⟩ :=
    Finset.mem_image.mp (Finset.max'_mem _ (h₁.image (vertexSetWeight tauSegmentWeight)))
  exact ⟨Finset.univ \ I, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hI₁, hw⟩)⟩

/-- Exact characterization of `findPKsTauCandidates D τ` for `0 < τ`: its members are precisely the
minimum-cardinality vertex covers of `tauSegmentGraph D τ` (of cardinality `numPseudoknotsTau D τ`)
that minimize `vertexSetWeight tauSegmentWeight`. -/
theorem mem_findPKsTauCandidates_iff_of_pos {D : PartialMatching n b} {τ : ℕ} (hτ : 0 < τ)
    (P : Finset (tauSegmentPartition D τ).parts) :
    P ∈ findPKsTauCandidates D τ ↔
      (tauSegmentGraph D τ).IsVertexCover (P : Set (tauSegmentPartition D τ).parts) ∧
      P.card = numPseudoknotsTau D τ ∧
      ∀ P' : Finset (tauSegmentPartition D τ).parts,
        (tauSegmentGraph D τ).IsVertexCover (P' : Set (tauSegmentPartition D τ).parts) →
        P'.card = numPseudoknotsTau D τ →
        vertexSetWeight tauSegmentWeight P ≤ vertexSetWeight tauSegmentWeight P' := by
  classical
  let G := tauSegmentGraph D τ
  let I₀ := maximalIndepSets G
  let h₀ := maximalIndepSets_nonempty G
  let C₀ := I₀.image Finset.card
  let maxC := C₀.max' (h₀.image Finset.card)
  let I₁ := I₀.filter fun I ↦ I.card = maxC
  have h₁ : I₁.Nonempty := by
    obtain ⟨I, hI, hc⟩ := Finset.mem_image.mp (Finset.max'_mem C₀ (h₀.image Finset.card))
    exact ⟨I, Finset.mem_filter.mpr ⟨hI, hc⟩⟩
  let W₁ := I₁.image (vertexSetWeight tauSegmentWeight)
  let maxW := W₁.max' (h₁.image (vertexSetWeight tauSegmentWeight))
  have hmem_def : P ∈ findPKsTauCandidates D τ ↔
      P ∈ (I₁.filter fun I ↦ vertexSetWeight tauSegmentWeight I = maxW).image
        (fun I ↦ Finset.univ \ I) := Iff.rfl
  rw [hmem_def]
  obtain ⟨s_vc, hs_vc_card, hs_vc⟩ := G.vertexCoverNum_exists
  let C_opt : Finset (tauSegmentPartition D τ).parts := s_vc.toFinset
  have hC_opt_vc : G.IsVertexCover (C_opt : Set _) := by simpa [C_opt, Set.coe_toFinset] using hs_vc
  have hC_opt_card : C_opt.card = G.vertexCoverNum.toNat := by
    rw [← ENat.toNat_natCast C_opt.card, ← Set.encard_coe_eq_coe_finsetCard C_opt,
      Set.coe_toFinset, hs_vc_card]
  have hvc_le : ∀ C' : Finset (tauSegmentPartition D τ).parts, G.IsVertexCover (C' : Set _) →
      G.vertexCoverNum.toNat ≤ C'.card := fun C' hC' ↦ by
    have henc : G.vertexCoverNum ≤ (C'.card : ℕ∞) := by
      simpa [Set.encard_coe_eq_coe_finsetCard] using hC'.vertexCoverNum_le
    simpa using ENat.toNat_le_toNat henc (ENat.natCast_ne_top C'.card)
  have hI_opt_max : ∀ J : Finset (tauSegmentPartition D τ).parts, G.IsIndepSet (J : Set _) →
      J.card ≤ (Finset.univ \ C_opt).card := fun J hJ ↦ by
    have hle := hvc_le (Finset.univ \ J) ((compl_isVertexCover_iff_isIndepSet G J).mpr hJ)
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C_opt)
    rw [Finset.card_univ] at h1 h2; omega
  have hI_opt_mem₀ : Finset.univ \ C_opt ∈ I₀ := mem_maximalIndepSets_of_isMaxCardIndepSet
    ((compl_isIndepSet_iff_isVertexCover G C_opt).mpr hC_opt_vc) hI_opt_max
  have hmaxC_eq : maxC = (Finset.univ \ C_opt).card :=
    le_antisymm ((Finset.max'_le_iff _ _).mpr fun _ hy ↦
      let ⟨J, hJ, e⟩ := Finset.mem_image.mp hy
      e ▸ hI_opt_max J ((mem_maximalIndepSets_iff G J).mp hJ).1)
      (Finset.le_max' C₀ _ (Finset.mem_image_of_mem _ hI_opt_mem₀))
  have hmem_I₁_iff : ∀ C : Finset (tauSegmentPartition D τ).parts,
      Finset.univ \ C ∈ I₁ ↔ G.IsVertexCover (C : Set _) ∧ C.card = numPseudoknotsTau D τ :=
    fun C ↦ by
      rw [numPseudoknotsTau_of_pos hτ]; simp only [I₁, Finset.mem_filter]
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C_opt)
      rw [Finset.card_univ] at h1 h2
      have hopt : C_opt.card = (tauSegmentGraph D τ).vertexCoverNum.toNat := hC_opt_card
      refine ⟨fun ⟨hmem₀, hc_eq⟩ ↦ ⟨(compl_isIndepSet_iff_isVertexCover G C).mp
        ((mem_maximalIndepSets_iff G _).mp hmem₀).1, by omega⟩, fun ⟨hvc, hc_eq⟩ ↦ ?_⟩
      have hcard_compl : (Finset.univ \ C).card = maxC := by omega
      exact ⟨mem_maximalIndepSets_of_isMaxCardIndepSet
        ((compl_isIndepSet_iff_isVertexCover G C).mpr hvc)
        fun J hJ ↦ (hI_opt_max J hJ).trans_eq (hmaxC_eq.symm.trans hcard_compl.symm), hcard_compl⟩
  constructor
  · rintro hp
    obtain ⟨I, hI₂, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hI₁, _⟩ := Finset.mem_filter.mp hI₂
    have hI_compl := Finset.sdiff_sdiff_eq_self (Finset.subset_univ I)
    obtain ⟨hvc, hcard⟩ := (hmem_I₁_iff (Finset.univ \ I)).mp (hI_compl.symm ▸ hI₁)
    refine ⟨hvc, hcard, fun P' hvc' hcard' ↦ ?_⟩
    have hle_w : vertexSetWeight tauSegmentWeight (Finset.univ \ P') ≤ maxW :=
      Finset.le_max' W₁ _ (Finset.mem_image_of_mem _ ((hmem_I₁_iff P').mpr ⟨hvc', hcard'⟩))
    have hsum1 := vertexSetWeight_add_compl tauSegmentWeight (Finset.univ \ I)
    have hsum2 := vertexSetWeight_add_compl tauSegmentWeight P'
    rw [hI_compl] at hsum1; omega
  · rintro ⟨hvc, hcard, hmin_w⟩
    have hP_mem₁ : Finset.univ \ P ∈ I₁ := (hmem_I₁_iff P).mpr ⟨hvc, hcard⟩
    refine Finset.mem_image.mpr ⟨Finset.univ \ P, Finset.mem_filter.mpr ⟨hP_mem₁, ?_⟩,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ P)⟩
    refine le_antisymm (Finset.le_max' W₁ _ (Finset.mem_image_of_mem _ hP_mem₁))
      ((Finset.max'_le_iff _ _).mpr fun _ hy ↦ ?_)
    obtain ⟨J, hJ₁, rfl⟩ := Finset.mem_image.mp hy
    have hJ_compl := Finset.sdiff_sdiff_eq_self (Finset.subset_univ J)
    obtain ⟨hvcJ, hcardJ⟩ := (hmem_I₁_iff (Finset.univ \ J)).mp (hJ_compl.symm ▸ hJ₁)
    have hle_P := hmin_w (Finset.univ \ J) hvcJ hcardJ
    have hsum1 := vertexSetWeight_add_compl tauSegmentWeight P
    have hsum2 := vertexSetWeight_add_compl tauSegmentWeight (Finset.univ \ J)
    rw [hJ_compl] at hsum2; omega

/-- Sorted list of representative left endpoints `(segmentRepChord S).1` of a segment set `P`. -/
noncomputable def segCoverLexKey {D : PartialMatching n b}
    (P : Finset (segmentPartition D).parts) : List (Fin n) :=
  (P.image (fun S ↦ (segmentRepChord S).1)).sort (· ≤ ·)

/-- Sorted list of representative left endpoints `(tauSegmentRepChord S).1` of a $\tau$-segment set
`P`. -/
noncomputable def tauCoverLexKey {D : PartialMatching n b} {τ : ℕ}
    (P : Finset (tauSegmentPartition D τ).parts) : List (Fin n) :=
  (P.image (fun S ↦ (tauSegmentRepChord S).1)).sort (· ≤ ·)

/-- `segCoverLexKey` is injective on `Finset (segmentPartition D).parts`. -/
theorem segCoverLexKey_injective {D : PartialMatching n b} :
    Function.Injective (@segCoverLexKey n b D) := by
  have hinj_fst :
      Function.Injective (fun S : (segmentPartition D).parts ↦ (segmentRepChord S).1) :=
    fun S₁ S₂ heq ↦ by
      by_contra hne
      exact fst_ne_fst_of_mem_arcs_ne ((segmentPartition D).le S₁.2 (segmentRepChord_mem S₁))
        ((segmentPartition D).le S₂.2 (segmentRepChord_mem S₂))
        (fun h ↦ hne (segmentRepChord_injective h)) heq
  intro P₁ P₂ heq
  have hfin : P₁.image (fun S ↦ (segmentRepChord S).1) =
      P₂.image (fun S ↦ (segmentRepChord S).1) := by
    simpa [segCoverLexKey] using congrArg List.toFinset heq
  ext S; simpa [Finset.mem_image,
    hinj_fst.eq_iff] using Finset.ext_iff.mp hfin (segmentRepChord S).1

/-- `tauCoverLexKey` is injective on `Finset (tauSegmentPartition D τ).parts`. -/
theorem tauCoverLexKey_injective {D : PartialMatching n b} {τ : ℕ} :
    Function.Injective (@tauCoverLexKey n b D τ) := by
  have hinj_fst :
      Function.Injective (fun S : (tauSegmentPartition D τ).parts ↦ (tauSegmentRepChord S).1) :=
    fun S₁ S₂ heq ↦ by
      by_contra hne
      exact fst_ne_fst_of_mem_arcs_ne
        ((tauSegmentPartition D τ).le S₁.2 (tauSegmentRepChord_mem S₁))
        ((tauSegmentPartition D τ).le S₂.2 (tauSegmentRepChord_mem S₂))
        (fun h ↦ hne (tauSegmentRepChord_injective h)) heq
  intro P₁ P₂ heq
  have hfin : P₁.image (fun S ↦ (tauSegmentRepChord S).1) =
      P₂.image (fun S ↦ (tauSegmentRepChord S).1) := by
    simpa [tauCoverLexKey] using congrArg List.toFinset heq
  ext S
  simpa [Finset.mem_image, hinj_fst.eq_iff] using Finset.ext_iff.mp hfin (tauSegmentRepChord S).1

/-- Canonical pseudoknot cover selected by `findPKs` at `τ = 0`: the unique candidate cover in
`findPKsSegCandidates D` minimizing `segCoverLexKey` lexicographically. -/
noncomputable def findPKsSeg (D : PartialMatching n b) : Finset (segmentPartition D).parts :=
  (Finset.exists_min_image (findPKsSegCandidates D) segCoverLexKey
    (findPKsSegCandidates_nonempty D)).choose

/-- `findPKsSeg D` belongs to `findPKsSegCandidates D`. -/
theorem findPKsSeg_mem_candidates (D : PartialMatching n b) :
    findPKsSeg D ∈ findPKsSegCandidates D :=
  (Finset.exists_min_image _ _ (findPKsSegCandidates_nonempty D)).choose_spec.1

/-- `findPKsSeg D` has cardinality `numPseudoknotsSeg D`. -/
theorem findPKsSeg_card (D : PartialMatching n b) :
    (findPKsSeg D).card = numPseudoknotsSeg D :=
  ((mem_findPKsSegCandidates_iff D (findPKsSeg D)).mp (findPKsSeg_mem_candidates D)).2.2

/-- `findPKsSeg D` lexicographically minimizes `segCoverLexKey` over `findPKsSegCandidates D`. -/
theorem findPKsSeg_lex_le (D : PartialMatching n b) :
    ∀ P ∈ findPKsSegCandidates D, segCoverLexKey (findPKsSeg D) ≤ segCoverLexKey P :=
  (Finset.exists_min_image _ _ (findPKsSegCandidates_nonempty D)).choose_spec.2

/-- Uniqueness of `findPKsSeg D` as the lexicographically first candidate cover. -/
theorem findPKsSeg_unique {D : PartialMatching n b} {P : Finset (segmentPartition D).parts}
    (hP : P ∈ findPKsSegCandidates D)
    (hlex : ∀ Q ∈ findPKsSegCandidates D, segCoverLexKey P ≤ segCoverLexKey Q) :
    P = findPKsSeg D :=
  segCoverLexKey_injective
    (le_antisymm (hlex _ (findPKsSeg_mem_candidates D)) (findPKsSeg_lex_le D P hP))

/-- Canonical pseudoknot cover selected by `findPKs` at parameter `τ`: the unique candidate cover
in `findPKsTauCandidates D τ` minimizing `tauCoverLexKey` lexicographically. -/
noncomputable def findPKsTau (D : PartialMatching n b) (τ : ℕ) :
    Finset (tauSegmentPartition D τ).parts :=
  (Finset.exists_min_image (findPKsTauCandidates D τ) tauCoverLexKey
    (findPKsTauCandidates_nonempty D τ)).choose

/-- `findPKsTau D τ` belongs to `findPKsTauCandidates D τ`. -/
theorem findPKsTau_mem_candidates (D : PartialMatching n b) (τ : ℕ) :
    findPKsTau D τ ∈ findPKsTauCandidates D τ :=
  (Finset.exists_min_image _ _ (findPKsTauCandidates_nonempty D τ)).choose_spec.1

/-- For `0 < τ`, `findPKsTau D τ` has cardinality `numPseudoknotsTau D τ`. -/
theorem findPKsTau_card {D : PartialMatching n b} {τ : ℕ} (hτ : 0 < τ) :
    (findPKsTau D τ).card = numPseudoknotsTau D τ :=
  ((mem_findPKsTauCandidates_iff_of_pos hτ (findPKsTau D τ)).mp
    (findPKsTau_mem_candidates D τ)).2.1

/-- `findPKsTau D τ` lexicographically minimizes `tauCoverLexKey` over
`findPKsTauCandidates D τ`. -/
theorem findPKsTau_lex_le (D : PartialMatching n b) (τ : ℕ) :
    ∀ P ∈ findPKsTauCandidates D τ, tauCoverLexKey (findPKsTau D τ) ≤ tauCoverLexKey P :=
  (Finset.exists_min_image _ _ (findPKsTauCandidates_nonempty D τ)).choose_spec.2

/-- Uniqueness of `findPKsTau D τ` as the lexicographically first candidate cover. -/
theorem findPKsTau_unique {D : PartialMatching n b} {τ : ℕ}
    {P : Finset (tauSegmentPartition D τ).parts} (hP : P ∈ findPKsTauCandidates D τ)
    (hlex : ∀ Q ∈ findPKsTauCandidates D τ, tauCoverLexKey P ≤ tauCoverLexKey Q) :
    P = findPKsTau D τ :=
  tauCoverLexKey_injective
    (le_antisymm (hlex _ (findPKsTau_mem_candidates D τ)) (findPKsTau_lex_le D τ P hP))

/-- Deleting all chords belonging to a vertex cover `P` of `segmentGraph D` produces a crossingless
chord diagram. -/
theorem isCrossingless_deleteChords_of_isVertexCover_segmentGraph {D : PartialMatching n b}
    {P : Finset (segmentPartition D).parts}
    (hP : (segmentGraph D).IsVertexCover (P : Set (segmentPartition D).parts)) :
    IsCrossingless (deleteChords D (P.biUnion Subtype.val)) := by
  rw [isCrossingless_iff_no_crossing]
  intro c₁ hc₁ c₂ hc₂ hcr
  rw [arcs_deleteChords, Finset.mem_sdiff] at hc₁ hc₂
  obtain ⟨S₁, hS₁, hc₁S⟩ := (segmentPartition D).exists_mem hc₁.1
  obtain ⟨S₂, hS₂, hc₂S⟩ := (segmentPartition D).exists_mem hc₂.1
  have hne : (⟨S₁, hS₁⟩ : (segmentPartition D).parts) ≠ ⟨S₂, hS₂⟩ := fun heq ↦ by
    obtain rfl : S₁ = S₂ := Subtype.mk.inj heq
    have hSeg := (isUnobstructedNesting_def D S₁).mp
      (((isSegment_def D S₁).mp (mem_segmentPartition_iff.mp hS₁)).1)
    exact not_areNesting_of_areCrossing hcr
      (hSeg.2.2.1 c₁ hc₁S c₂ hc₂S (fun h ↦ not_areCrossing_self c₁ (h ▸ hcr)))
  exact (hP ((segmentGraph_adj D _ _).mpr ⟨hne, c₁, hc₁S, c₂, hc₂S, hcr⟩)).elim
    (fun h1 ↦ hc₁.2 (Finset.mem_biUnion.mpr ⟨⟨S₁, hS₁⟩, h1, hc₁S⟩))
    (fun h2 ↦ hc₂.2 (Finset.mem_biUnion.mpr ⟨⟨S₂, hS₂⟩, h2, hc₂S⟩))

/-- Deleting all chords belonging to a vertex cover `P` of `tauSegmentGraph D τ` yields a chord
diagram `D'` whose augmented segment intersection graph `augSegmentGraph D'` has no edges. -/
theorem augSegmentGraph_deleteChords_eq_bot_of_isVertexCover_tauSegmentGraph
    {D : PartialMatching n b} {τ : ℕ} {P : Finset (tauSegmentPartition D τ).parts}
    (hP : (tauSegmentGraph D τ).IsVertexCover (P : Set (tauSegmentPartition D τ).parts)) :
    augSegmentGraph (deleteChords D (P.biUnion Subtype.val)) = ⊥ := by
  set R := P.biUnion Subtype.val
  set D' := deleteChords D R
  rw [SimpleGraph.eq_bot_iff_forall_not_adj]
  intro T₁ T₂ hadj
  obtain ⟨hneT, c₁, hc₁T, c₂, hc₂T, hcr⟩ := (augSegmentGraph_adj D' T₁ T₂).mp hadj
  obtain ⟨hc₁D, hc₁R⟩ :=
    Finset.mem_sdiff.mp (arcs_deleteChords D R ▸ (augSegmentPartition D').le T₁.2 hc₁T)
  obtain ⟨hc₂D, hc₂R⟩ :=
    Finset.mem_sdiff.mp (arcs_deleteChords D R ▸ (augSegmentPartition D').le T₂.2 hc₂T)
  obtain ⟨S₁, hS₁, hc₁S⟩ := (tauSegmentPartition D τ).exists_mem hc₁D
  obtain ⟨S₂, hS₂, hc₂S⟩ := (tauSegmentPartition D τ).exists_mem hc₂D
  have hS₁P : (⟨S₁, hS₁⟩ : (tauSegmentPartition D τ).parts) ∉ P :=
    fun h ↦ hc₁R (Finset.mem_biUnion.mpr ⟨⟨S₁, hS₁⟩, h, hc₁S⟩)
  have hS₂P : (⟨S₂, hS₂⟩ : (tauSegmentPartition D τ).parts) ∉ P :=
    fun h ↦ hc₂R (Finset.mem_biUnion.mpr ⟨⟨S₂, hS₂⟩, h, hc₂S⟩)
  obtain rfl : S₁ = S₂ := by
    by_contra hne
    exact (hP ((tauSegmentGraph_adj D τ _ _).mpr
      ⟨fun h ↦ hne (Subtype.mk.inj h), c₁, hc₁S, c₂, hc₂S, hcr⟩)).elim hS₁P hS₂P
  have hS_sub : S₁ ⊆ D'.arcs := fun c hcS ↦ by
    rw [arcs_deleteChords, Finset.mem_sdiff]
    refine ⟨(tauSegmentPartition D τ).le hS₁ hcS, fun hcR ↦ ?_⟩
    obtain ⟨Q, hQP, hcQ⟩ := Finset.mem_biUnion.mp hcR
    have hneQ : S₁ ≠ Q.1 := fun h ↦
      hS₁P (by rwa [show (⟨S₁, hS₁⟩ : (tauSegmentPartition D τ).parts) = Q from Subtype.ext h])
    exact Finset.disjoint_left.mp ((tauSegmentPartition D τ).disjoint hS₁ Q.2 hneQ) hcS hcQ
  have hSeg₁ := (isTauUnobstructedChain_def D τ S₁).mp
    (((isTauSegment_def D τ S₁).mp (mem_tauSegmentPartition_iff.mp hS₁)).1)
  have hChain' : IsTauUnobstructedChain D' n S₁ :=
    (isTauUnobstructedChain_def D' n S₁).mpr ⟨hSeg₁.1, hS_sub, hSeg₁.2.2.1,
      fun u hu v hv hlt hcon ↦ by
        obtain ⟨hrel, _, hunobs⟩ := (isTauNear_def D τ u v).mp (hSeg₁.2.2.2 u hu v hv hlt hcon)
        refine (isTauNear_def D' n u v).mpr ⟨hrel, chordDist_le u v, fun hobs' ↦ hunobs ?_⟩
        obtain ⟨w, hwD', hw⟩ := (isChordObstructed_def D' u v).mp hobs'
        exact (isChordObstructed_def D u v).mpr
          ⟨w, (Finset.mem_sdiff.mp (arcs_deleteChords D R ▸ hwD')).1, hw⟩⟩
  have heqv' : Relation.EqvGen (TauStep D' n) c₁ c₂ :=
    (lt_or_gt_of_ne (fst_ne_fst_of_mem_arcs_ne ((augSegmentPartition D').le T₁.2 hc₁T)
      ((augSegmentPartition D').le T₂.2 hc₂T) (fun h ↦ not_areCrossing_self c₁ (h ▸ hcr)))).elim
      (fun hlt ↦ eqvGen_tauStep_iff_rtc.mpr
        (Or.inl (rtc_tauStep_of_isTauUnobstructedChain hChain' hc₁S hc₂S hlt)))
      (fun hgt ↦ eqvGen_tauStep_iff_rtc.mpr
        (Or.inr (rtc_tauStep_of_isTauUnobstructedChain hChain' hc₂S hc₁S hgt)))
  exact Finset.disjoint_left.mp
    ((augSegmentPartition D').disjoint T₁.2 T₂.2 (Subtype.coe_ne_coe.mpr hneT))
    ((mem_part_tauSegmentPartition_iff (by simpa [augSegmentPartition_def] using T₁.2) hc₁T c₂).mpr
      ⟨(augSegmentPartition D').le T₂.2 hc₂T, heqv'⟩) hc₂T

private theorem tauSegmentGraph_eq_bot_of_le {D : PartialMatching n b} {τ₁ τ₂ : ℕ}
    (hle : tauSegmentPartition D τ₁ ≤ tauSegmentPartition D τ₂)
    (hbot : tauSegmentGraph D τ₁ = ⊥) : tauSegmentGraph D τ₂ = ⊥ := by
  rw [SimpleGraph.eq_bot_iff_forall_not_adj]
  intro T₁ T₂ hadj
  obtain ⟨hneT, c₁, hc₁, c₂, hc₂, hcr⟩ := (tauSegmentGraph_adj D τ₂ T₁ T₂).mp hadj
  obtain ⟨S₁, hS₁, hc₁S⟩ :=
    (tauSegmentPartition D τ₁).exists_mem ((tauSegmentPartition D τ₂).le T₁.2 hc₁)
  obtain ⟨S₂, hS₂, hc₂S⟩ :=
    (tauSegmentPartition D τ₁).exists_mem ((tauSegmentPartition D τ₂).le T₂.2 hc₂)
  obtain ⟨U, hU, hS₁U⟩ := hle hS₁
  have hUT₁ : U = T₁.1 := (tauSegmentPartition D τ₂).eq_of_mem_parts hU T₁.2 (hS₁U hc₁S) hc₁
  have hneS : (⟨S₁, hS₁⟩ : (tauSegmentPartition D τ₁).parts) ≠ ⟨S₂, hS₂⟩ := fun h ↦
    Finset.disjoint_left.mp
      ((tauSegmentPartition D τ₂).disjoint T₁.2 T₂.2 (Subtype.coe_ne_coe.mpr hneT))
      (hUT₁ ▸ hS₁U ((Subtype.mk.inj h) ▸ hc₂S)) hc₂
  exact (SimpleGraph.bot_adj _ _).mp
    (hbot ▸ (tauSegmentGraph_adj D τ₁ _ _).mpr ⟨hneS, c₁, hc₁S, c₂, hc₂S, hcr⟩)

/-- Unified two-stage pseudoknot-identification and secondary-structure classification workflow
specification: `tauPartitionAlg D τ` partitions `D.arcs` into segments (`τ = 0`) or $\tau$-segments
(`0 < τ`); when no segments cross (`= ⊥`), `D` is crossingless (so `unpaired_base_motif_unique`
classifies every unpaired base uniquely) at `τ = 0` and satisfies `augSegmentGraph D = ⊥` and
`numPseudoknotsTau D τ = 0` at `0 < τ`; when segments cross (`≠ ⊥`), `findPKsSeg` / `findPKsTau`
produces a canonical lexicographically first cover `P` of cardinality `numPseudoknotsTau D τ`,
and removing `P`'s chords (`D' = deleteChords D (P.biUnion Subtype.val)`) leaves `D'` crossingless
at `τ = 0` or satisfies `augSegmentGraph D' = ⊥` at `0 < τ` so looping back at `τ = ∞`
(`max 1 n ≤ τ'`) enters the non-crossing branch in one iteration. -/
theorem flowchart_process_spec (D : PartialMatching n b) (τ : ℕ) :
    (tauPartitionAlg D τ).Nodup ∧
    (τ = 0 →
      (tauPartitionAlg D 0).toFinset = (segmentPartition D).parts ∧
      (segmentGraph D = ⊥ →
        IsCrossingless D ∧ numPseudoknotsTau D 0 = 0 ∧
        ∀ x : Fin n, IsUnpairedBase D x →
          (IsExteriorLoopBase D x ∨ IsInteriorLoopBase D x ∨ IsBulgeBase D x ∨
            IsHairpinBase D x ∨ IsMultiloopBase D x) ∧
          (IsExteriorLoopBase D x → ¬ IsInteriorLoopBase D x ∧ ¬ IsBulgeBase D x ∧
            ¬ IsHairpinBase D x ∧ ¬ IsMultiloopBase D x) ∧
          (IsInteriorLoopBase D x → ¬ IsExteriorLoopBase D x ∧ ¬ IsBulgeBase D x ∧
            ¬ IsHairpinBase D x ∧ ¬ IsMultiloopBase D x) ∧
          (IsBulgeBase D x → ¬ IsExteriorLoopBase D x ∧ ¬ IsInteriorLoopBase D x ∧
            ¬ IsHairpinBase D x ∧ ¬ IsMultiloopBase D x) ∧
          (IsHairpinBase D x → ¬ IsExteriorLoopBase D x ∧ ¬ IsInteriorLoopBase D x ∧
            ¬ IsBulgeBase D x ∧ ¬ IsMultiloopBase D x) ∧
          (IsMultiloopBase D x → ¬ IsExteriorLoopBase D x ∧ ¬ IsInteriorLoopBase D x ∧
            ¬ IsBulgeBase D x ∧ ¬ IsHairpinBase D x)) ∧
      (segmentGraph D ≠ ⊥ →
        let P := findPKsSeg D
        let D' := deleteChords D (P.biUnion Subtype.val)
        P ∈ findPKsSegCandidates D ∧
        (∀ Q ∈ findPKsSegCandidates D, segCoverLexKey P ≤ segCoverLexKey Q) ∧
        P.card = numPseudoknotsTau D 0 ∧
        IsCrossingless D' ∧ numPseudoknotsSeg D' = 0 ∧
        ∀ x : Fin n, IsUnpairedBase D' x →
          (IsExteriorLoopBase D' x ∨ IsInteriorLoopBase D' x ∨ IsBulgeBase D' x ∨
            IsHairpinBase D' x ∨ IsMultiloopBase D' x) ∧
          (IsExteriorLoopBase D' x → ¬ IsInteriorLoopBase D' x ∧ ¬ IsBulgeBase D' x ∧
            ¬ IsHairpinBase D' x ∧ ¬ IsMultiloopBase D' x) ∧
          (IsInteriorLoopBase D' x → ¬ IsExteriorLoopBase D' x ∧ ¬ IsBulgeBase D' x ∧
            ¬ IsHairpinBase D' x ∧ ¬ IsMultiloopBase D' x) ∧
          (IsBulgeBase D' x → ¬ IsExteriorLoopBase D' x ∧ ¬ IsInteriorLoopBase D' x ∧
            ¬ IsHairpinBase D' x ∧ ¬ IsMultiloopBase D' x) ∧
          (IsHairpinBase D' x → ¬ IsExteriorLoopBase D' x ∧ ¬ IsInteriorLoopBase D' x ∧
            ¬ IsBulgeBase D' x ∧ ¬ IsMultiloopBase D' x) ∧
          (IsMultiloopBase D' x → ¬ IsExteriorLoopBase D' x ∧ ¬ IsInteriorLoopBase D' x ∧
            ¬ IsBulgeBase D' x ∧ ¬ IsHairpinBase D' x))) ∧
    (0 < τ →
      (tauPartitionAlg D τ).toFinset = (tauSegmentPartition D τ).parts ∧
      (tauSegmentGraph D τ = ⊥ →
        augSegmentGraph D = ⊥ ∧ numPseudoknotsTau D τ = 0) ∧
      (tauSegmentGraph D τ ≠ ⊥ →
        let P := findPKsTau D τ
        let D' := deleteChords D (P.biUnion Subtype.val)
        P ∈ findPKsTauCandidates D τ ∧
        (∀ Q ∈ findPKsTauCandidates D τ, tauCoverLexKey P ≤ tauCoverLexKey Q) ∧
        P.card = numPseudoknotsTau D τ ∧
        augSegmentGraph D' = ⊥ ∧ numPseudoknotsAug D' = 0 ∧
        ∀ τ' : ℕ, max 1 n ≤ τ' →
          (tauPartitionAlg D' τ').Nodup ∧
          (tauPartitionAlg D' τ').toFinset = (augSegmentPartition D').parts ∧
          tauSegmentGraph D' τ' = ⊥ ∧ numPseudoknotsTau D' τ' = 0)) := by
  refine ⟨tauPartitionAlg_nodup D τ, fun _ ↦ ⟨tauPartitionAlg_zero_toFinset D, fun hbot ↦ ?_,
      fun _ ↦ ?_⟩, fun hτ ↦ ⟨tauPartitionAlg_pos_toFinset hτ, fun hbot ↦ ⟨?_, ?_⟩, fun _ ↦ ?_⟩⟩
  · have hcr : IsCrossingless D := not_not.mp fun h ↦ (isPseudoknottedSeg_iff_ne_bot D).mp
      ((isPseudoknottedSeg_iff_not_isCrossingless D).mpr h) hbot
    exact ⟨hcr, (numPseudoknotsTau_eq_zero_iff D 0).mpr fun h ↦
      (isPseudoknottedSeg_iff_ne_bot D).mp ((isTauPseudoknotted_zero D).mp h) hbot,
      fun _ hx ↦ unpaired_base_motif_unique hcr hx⟩
  · obtain ⟨hvc, _, hcard⟩ := (mem_findPKsSegCandidates_iff D _).mp (findPKsSeg_mem_candidates D)
    let D' := deleteChords D ((findPKsSeg D).biUnion Subtype.val)
    have hcr' := isCrossingless_deleteChords_of_isVertexCover_segmentGraph hvc
    exact ⟨findPKsSeg_mem_candidates D, findPKsSeg_lex_le D,
      hcard.trans (numPseudoknotsTau_zero D).symm, hcr', (numPseudoknotsSeg_eq_zero_iff D').mpr
        (mt (isPseudoknottedSeg_iff_not_isCrossingless D').mp (not_not.mpr hcr')),
      fun _ hx ↦ unpaired_base_motif_unique hcr' hx⟩
  · exact tauSegmentGraph_eq_bot_of_le ((tauSegmentPartition_mono (le_max_left τ n)).trans_eq
      (tauSegmentPartition_eq_augSegmentPartition_of_le (le_max_right τ n))) hbot
  · exact (numPseudoknotsTau_eq_zero_iff D τ).mpr
      (fun h ↦ ((isTauPseudoknotted_of_pos_iff hτ).mp h) hbot)
  · obtain ⟨hvc, hcard, _⟩ :=
      (mem_findPKsTauCandidates_iff_of_pos hτ _).mp (findPKsTau_mem_candidates D τ)
    let D' := deleteChords D ((findPKsTau D τ).biUnion Subtype.val)
    have haug' := augSegmentGraph_deleteChords_eq_bot_of_isVertexCover_tauSegmentGraph hvc
    refine ⟨findPKsTau_mem_candidates D τ, findPKsTau_lex_le D τ, hcard, haug',
      (numPseudoknotsAug_eq_zero_iff D').mpr
        (fun h ↦ ((isAugPseudoknotted_iff_ne_bot D').mp h) haug'), fun τ' hτ' ↦ ?_⟩
    have hpos' := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 n).trans hτ')
    have hn' := (le_max_right 1 n).trans hτ'
    have hbot' := tauSegmentGraph_eq_bot_of_le (tauSegmentPartition_mono hn') haug'
    exact ⟨tauPartitionAlg_nodup D' τ', (tauPartitionAlg_pos_toFinset hpos').trans
        (congrArg Finpartition.parts (tauSegmentPartition_eq_augSegmentPartition_of_le hn')),
      hbot', (numPseudoknotsTau_eq_zero_iff D' τ').mpr
        (fun h ↦ ((isTauPseudoknotted_of_pos_iff hpos').mp h) hbot')⟩

end FindPKsProcess

/-! ### Genus, clique number, and forest theorems on reduced chord diagrams -/

section GenusAndCliqueReduced

variable {n b : ℕ}

private theorem isAcyclic_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) : G₁.IsAcyclic ↔ G₂.IsAcyclic :=
  ⟨fun h₁ _ w hw ↦ h₁ (w.map f.symm.toHom) (hw.map f.symm.injective),
    fun h₂ _ w hw ↦ h₂ (w.map f.toHom) (hw.map f.injective)⟩

/-- Reducing a linear chord diagram `D` to its segment representative diagram $D_{\mathcal{S}}$
preserves the genus: $\gamma(D_{\mathcal{S}}) = \gamma(D)$. -/
theorem genus_reducedChordDiagramSeg_eq (D : PartialMatching n b) :
    genus (reducedChordDiagramSeg D) = genus D :=
  genus_deleteChords_eq_of_forall_segment_inter_nonempty D _
    (forall_segment_inter_reduced_nonempty D)

/-- If `segmentGraph D` is acyclic, then $\gamma(D_{\mathcal{S}}) = \beta(G_{\mathcal{S}})$. -/
theorem genus_reducedChordDiagramSeg_eq_vertexCoverNum_of_isAcyclic {D : PartialMatching n b}
    (hA : (segmentGraph D).IsAcyclic) :
    genus (reducedChordDiagramSeg D) = (segmentGraph D).vertexCoverNum.toNat := by
  rw [genus_eq_vertexCoverNum_of_isAcyclic _ ((isAcyclic_congr
      (intersectionGraphReducedSegIso D)).mpr hA),
    SimpleGraph.vertexCoverNum_congr (intersectionGraphReducedSegIso D)]

/-- If `segmentGraph D` is acyclic, then the genus of `D` equals the vertex cover number of
`segmentGraph D`: $\gamma(D) = \beta(G_{\mathcal{S}})$. -/
theorem genus_eq_vertexCoverNum_segmentGraph_of_isAcyclic {D : PartialMatching n b}
    (hA : (segmentGraph D).IsAcyclic) : genus D = (segmentGraph D).vertexCoverNum.toNat :=
  (genus_reducedChordDiagramSeg_eq D).symm.trans
    (genus_reducedChordDiagramSeg_eq_vertexCoverNum_of_isAcyclic hA)

/-- For `1 ≤ τ`, if `tauSegmentGraph D τ` is acyclic, then the genus of the reduced chord diagram
$D_\tau$ equals `numPseudoknotsTau D τ`. -/
theorem genus_reducedChordDiagramTau_eq_numPseudoknotsTau_of_isAcyclic
    {D : PartialMatching n b} {τ : ℕ} (hτ : 1 ≤ τ) (hA : (tauSegmentGraph D τ).IsAcyclic) :
    genus (reducedChordDiagramTau D τ) = numPseudoknotsTau D τ := by
  rw [genus_eq_vertexCoverNum_of_isAcyclic _ ((isAcyclic_congr
      (intersectionGraphReducedTauIso D τ)).mpr hA),
    SimpleGraph.vertexCoverNum_congr (intersectionGraphReducedTauIso D τ),
    numPseudoknotsTau_of_pos (lt_of_lt_of_le Nat.zero_lt_one hτ)]

/-- If `augSegmentGraph D` is acyclic, then the genus of the reduced augmented chord diagram
$D_{\mathcal{A}}$ equals `numPseudoknotsAug D`. -/
theorem genus_reducedChordDiagramAug_eq_numPseudoknotsAug_of_isAcyclic
    {D : PartialMatching n b} (hA : (augSegmentGraph D).IsAcyclic) :
    genus (reducedChordDiagramAug D) = numPseudoknotsAug D := by
  rw [genus_eq_vertexCoverNum_of_isAcyclic _ ((isAcyclic_congr
      (intersectionGraphReducedAugIso D)).mpr hA),
    SimpleGraph.vertexCoverNum_congr (intersectionGraphReducedAugIso D), numPseudoknotsAug_def]

/-- The clique number of the intersection graph of $D_{\mathcal{S}}$ equals the clique number of
`segmentGraph D`. -/
theorem cliqueNum_intersectionGraph_reducedChordDiagramSeg (D : PartialMatching n b) :
    (intersectionGraph (reducedChordDiagramSeg D)).cliqueNum = (segmentGraph D).cliqueNum :=
  cliqueNum_congr (intersectionGraphReducedSegIso D)

/-- The clique number of the intersection graph of $D_\tau$ equals the clique number of
`tauSegmentGraph D τ`. -/
theorem cliqueNum_intersectionGraph_reducedChordDiagramTau (D : PartialMatching n b) (τ : ℕ) :
    (intersectionGraph (reducedChordDiagramTau D τ)).cliqueNum = (tauSegmentGraph D τ).cliqueNum :=
  cliqueNum_congr (intersectionGraphReducedTauIso D τ)

/-- The clique number of the intersection graph of $D_{\mathcal{A}}$ equals the clique number of
`augSegmentGraph D`. -/
theorem cliqueNum_intersectionGraph_reducedChordDiagramAug (D : PartialMatching n b) :
    (intersectionGraph (reducedChordDiagramAug D)).cliqueNum = (augSegmentGraph D).cliqueNum :=
  cliqueNum_congr (intersectionGraphReducedAugIso D)

end GenusAndCliqueReduced

end Papers.arxiv_2512_19939
