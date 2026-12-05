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

public import Papers.arxiv_2512_19939.ChordDiagrams
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Segment Graph, PK-Segments, Reduced Segment Diagram, and Pseudoknot Bounds

Segment crossing invariance, the weighted segment graph $G_{\mathcal{S}}$ and induced PK-segment
graph $H_{\mathcal{S}}$, duality between minimum-weight vertex covers of $G_{\mathcal{S}}$ and
maximum-weight independent sets of $H_{\mathcal{S}}$, pseudoknot quantification via the segment
graph method, the reduced segment chord diagram $D_{\mathcal{S}}$ with canonical intersection-graph
isomorphism, and the sharp $r - 1$ lower bound on pseudoknot number in the presence of an
$r$-crossing.

## Main declarations

- `Papers.arxiv_2512_19939.areCrossing_iff_of_not_isChordObstructed`,
  `Papers.arxiv_2512_19939.exists_areCrossing_segments_iff_forall`:
  invariance of crossing across non-chord-obstructed pairs and segment-level all-or-nothing
  crossing equivalence.
- `Papers.arxiv_2512_19939.segmentGraph`,
  `Papers.arxiv_2512_19939.segmentGraph_adj_iff_forall`,
  `Papers.arxiv_2512_19939.segmentWeight`,
  `Papers.arxiv_2512_19939.one_le_segmentWeight`,
  `Papers.arxiv_2512_19939.IsPKSegment`,
  `Papers.arxiv_2512_19939.pkSegmentGraph`,
  `Papers.arxiv_2512_19939.isPKSegment_of_mem_minWeightVertexCover`,
  `Papers.arxiv_2512_19939.isMinWeightVertexCover_segmentGraph_iff_compl_pkIndepSet`:
  weighted segment graph $G_{\mathcal{S}}$, PK-segment subgraph $H_{\mathcal{S}}$, and duality
  between minimum-weight vertex covers of $G_{\mathcal{S}}$ and maximum-weight independent sets of
  $H_{\mathcal{S}}$.
- `Papers.arxiv_2512_19939.IsPseudoknottedSeg`,
  `Papers.arxiv_2512_19939.isPseudoknottedSeg_iff_ne_bot`,
  `Papers.arxiv_2512_19939.numPseudoknotsSeg`,
  `Papers.arxiv_2512_19939.numPseudoknotsSeg_eq_zero_iff`:
  pseudoknottedness predicate and pseudoknot count under the segment graph method.
- `Papers.arxiv_2512_19939.segmentRepChord`,
  `Papers.arxiv_2512_19939.reducedChordDiagramSeg`,
  `Papers.arxiv_2512_19939.forall_segment_inter_reduced_nonempty`,
  `Papers.arxiv_2512_19939.intersectionGraphReducedSegIso`:
  outermost representative chord per segment, reduced chord diagram $D_{\mathcal{S}}$, and
  canonical isomorphism $\mathrm{intersectionGraph}(D_{\mathcal{S}}) \simeq_g G_{\mathcal{S}}$.
- `Papers.arxiv_2512_19939.r_sub_one_le_numPseudoknotsSeg_of_isKCrossing`,
  `Papers.arxiv_2512_19939.numPseudoknotsSeg_crossingWitnessPartialMatching`,
  `Papers.arxiv_2512_19939.rCrossingDiagram`,
  `Papers.arxiv_2512_19939.isKCrossing_rCrossingDiagram`,
  `Papers.arxiv_2512_19939.intersectionGraph_rCrossingDiagram_iso`,
  `Papers.arxiv_2512_19939.genus_rCrossingDiagram`,
  `Papers.arxiv_2512_19939.numPseudoknotsSeg_rCrossingDiagram`,
  `Papers.arxiv_2512_19939.not_forall_isKCrossing_le_numPseudoknotsSeg`:
  sharp $r - 1$ lower bound on `numPseudoknotsSeg` from an $r$-crossing, equality at $r = 2$ on
  `crossingWitnessPartialMatching`, the general parametric $r$-crossing family
  `rCrossingDiagram r` with $K_r$ intersection graph and genus $\mathrm{rank}_2(K_r)/2$ achieving
  `numPseudoknotsSeg (rCrossingDiagram r) = r - 1` for all $r$, and explicit refutation of the
  Section 2.4 remark claiming an $r$-crossing implies at least $r$ pseudoknots.

## Source correspondence

- `Modeling_RNA_arxiv1.tex` (`arXiv:2512.19939v1`, Sections 2.2,
  2.4, and 3.1):
  - `\label{thm:segment}`: `exists_areCrossing_segments_iff_forall`.
  - Section 2.2: `segmentGraph`, `segmentWeight`, `IsPKSegment`,
    `pkSegmentGraph`, `isPKSegment_of_mem_minWeightVertexCover`,
    `isMinWeightVertexCover_segmentGraph_iff_compl_pkIndepSet` (taking the complement inside the
    PK-segment vertex set `{S // IsPKSegment D S}`, since isolated segments have positive weight).
  - `\label{def:pseudoknot-segment}`: `IsPseudoknottedSeg`, `isPseudoknottedSeg_iff_ne_bot`,
    `numPseudoknotsSeg`, `numPseudoknotsSeg_eq_zero_iff`.
  - Section 2.4 and Section 3.1 (line 370):
    `reducedChordDiagramSeg`, `intersectionGraphReducedSegIso`,
    `r_sub_one_le_numPseudoknotsSeg_of_isKCrossing`,
    `numPseudoknotsSeg_crossingWitnessPartialMatching`, `rCrossingDiagram`,
    `isKCrossing_rCrossingDiagram`, `intersectionGraph_rCrossingDiagram_iso`,
    `genus_rCrossingDiagram`, `numPseudoknotsSeg_rCrossingDiagram`,
    `not_forall_isKCrossing_le_numPseudoknotsSeg`.

## Formalization notes

- In Section 2.2 (`arXiv:2512.19939v1`, `Modeling_RNA_arxiv1.tex`, line 265), the text states
  that if $I$ is a maximum-weight independent set in $H_{\mathcal{S}}$, then
  $P = V(G_{\mathcal{S}}) - I$ is a minimum-weight vertex cover of $G_{\mathcal{S}}$. When
  $G_{\mathcal{S}}$ contains isolated vertices (which have positive weight `segmentWeight ≥ 1`),
  taking $V(G_{\mathcal{S}}) \setminus I$ includes those isolated vertices and exceeds the minimum
  cover weight (e.g., weight `18` vs. `4` on `PDB_652`, witnessed in
  `RepeatsAndPDB652Examples.pdb652_fullDiff_not_minWeightCover`); the sharp duality theorem takes
  $P = V(H_{\mathcal{S}}) \setminus I$ (`isMinWeightVertexCover_segmentGraph_iff_compl_pkIndepSet`).
- In Section 2.4 (`arXiv:2512.19939v1`, `Modeling_RNA_arxiv1.tex`, line 301), the prose remarks
  that the existence of an $r$-crossing implies at least $r$ pseudoknots under the segment graph
  method. Because removing $r - 1$ chords from an unweighted $r$-crossing of single-chord segments
  leaves a single chord and hence a crossingless diagram (minimum vertex cover size $r - 1$ on
  $K_r$), the sharp general lower bound is $r - 1$, proved in
  `r_sub_one_le_numPseudoknotsSeg_of_isKCrossing` and witnessed at equality for $r = 2$ by
  `crossingWitnessPartialMatching` (`numPseudoknotsSeg = 1`) and uniformly for all $r \ge 1$ by
  the parametric family `rCrossingDiagram r` (`isKCrossing_rCrossingDiagram`,
  `intersectionGraph_rCrossingDiagram_iso`, `genus_rCrossingDiagram`,
  `numPseudoknotsSeg_rCrossingDiagram`, and the explicit refutation
  `not_forall_isKCrossing_le_numPseudoknotsSeg`).
-/

@[expose] public section

namespace Papers.arxiv_2512_19939

open Finset SimpleGraph TauCeti

/-! ### Segment crossing invariance -/

section SegmentCrossingInvariance

variable {n b : ℕ}

private theorem seg_lt_iff_lt_of_not_mem_uIoo {u v y : Fin n} (hyu : y ≠ u) (hyv : y ≠ v)
    (hnot : y ∉ Set.uIoo u v) : u < y ↔ v < y := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [Set.uIoo_of_lt huv, Set.mem_Ioo, not_and_or] at hnot
    exact ⟨fun huy ↦ lt_of_le_of_ne (not_lt.mp (hnot.resolve_left (not_not.mpr huy))) hyv.symm,
      fun hvy ↦ huv.trans hvy⟩
  · exact Iff.rfl
  · rw [Set.uIoo_of_gt hvu, Set.mem_Ioo, not_and_or] at hnot
    exact ⟨fun huy ↦ hvu.trans huy,
      fun hvy ↦ lt_of_le_of_ne (not_lt.mp (hnot.resolve_left (not_not.mpr hvy))) hyu.symm⟩

private theorem seg_lt_iff_lt_left_of_not_mem_uIoo {u v y : Fin n} (hyu : y ≠ u) (hyv : y ≠ v)
    (hnot : y ∉ Set.uIoo u v) : y < u ↔ y < v := by
  have h := seg_lt_iff_lt_of_not_mem_uIoo hyu hyv hnot
  refine ⟨fun hyu' ↦ ?_, fun hvy' ↦ ?_⟩
  · by_contra! hvy
    rcases eq_or_lt_of_le hvy with rfl | hvy'
    · exact hyv rfl
    · exact lt_asymm hyu' (h.mpr hvy')
  · by_contra! huy
    rcases eq_or_lt_of_le huy with rfl | huy'
    · exact hyu rfl
    · exact lt_asymm hvy' (h.mp huy')

/-- Crossing with an external chord `x ∈ D.arcs` is invariant across any non-chord-obstructed pair
of chords `a, c ∈ D.arcs` distinct from `x`. -/
theorem areCrossing_iff_of_not_isChordObstructed {D : PartialMatching n b}
    {a c x : Fin n × Fin n} (ha : a ∈ D.arcs) (hc : c ∈ D.arcs) (hx : x ∈ D.arcs)
    (hxa : x ≠ a) (hxc : x ≠ c) (hunobs : ¬ IsChordObstructed D a c) :
    AreCrossing a x ↔ AreCrossing c x := by
  have hx1_a1 := fst_ne_fst_of_mem_arcs_ne hx ha hxa
  have hx1_c1 := fst_ne_fst_of_mem_arcs_ne hx hc hxc
  have hx2_a2 := snd_ne_snd_of_mem_arcs_ne hx ha hxa
  have hx2_c2 := snd_ne_snd_of_mem_arcs_ne hx hc hxc
  have hx1_a2 := fst_ne_snd_of_mem_arcs hx ha
  have hx1_c2 := fst_ne_snd_of_mem_arcs hx hc
  have hx2_a1 := (fst_ne_snd_of_mem_arcs ha hx).symm
  have hx2_c1 := (fst_ne_snd_of_mem_arcs hc hx).symm
  have hx1_u1 : x.1 ∉ Set.uIoo a.1 c.1 := fun h ↦
    hunobs ((isChordObstructed_def D a c).mpr ⟨x, hx, Or.inl ((mem_chordBetweenSet_iff a c x.1).mpr
      (Or.inl h))⟩)
  have hx1_u2 : x.1 ∉ Set.uIoo a.2 c.2 := fun h ↦
    hunobs ((isChordObstructed_def D a c).mpr ⟨x, hx, Or.inl ((mem_chordBetweenSet_iff a c x.1).mpr
      (Or.inr h))⟩)
  have hx2_u1 : x.2 ∉ Set.uIoo a.1 c.1 := fun h ↦
    hunobs ((isChordObstructed_def D a c).mpr ⟨x, hx, Or.inr ((mem_chordBetweenSet_iff a c x.2).mpr
      (Or.inl h))⟩)
  have hx2_u2 : x.2 ∉ Set.uIoo a.2 c.2 := fun h ↦
    hunobs ((isChordObstructed_def D a c).mpr ⟨x, hx, Or.inr ((mem_chordBetweenSet_iff a c x.2).mpr
      (Or.inr h))⟩)
  have h1 : a.1 < x.1 ↔ c.1 < x.1 := seg_lt_iff_lt_of_not_mem_uIoo hx1_a1 hx1_c1 hx1_u1
  have h2 : x.1 < a.2 ↔ x.1 < c.2 := seg_lt_iff_lt_left_of_not_mem_uIoo hx1_a2 hx1_c2 hx1_u2
  have h3 : a.2 < x.2 ↔ c.2 < x.2 := seg_lt_iff_lt_of_not_mem_uIoo hx2_a2 hx2_c2 hx2_u2
  have h4 : x.1 < a.1 ↔ x.1 < c.1 := seg_lt_iff_lt_left_of_not_mem_uIoo hx1_a1 hx1_c1 hx1_u1
  have h5 : a.1 < x.2 ↔ c.1 < x.2 := seg_lt_iff_lt_of_not_mem_uIoo hx2_a1 hx2_c1 hx2_u1
  have h6 : x.2 < a.2 ↔ x.2 < c.2 := seg_lt_iff_lt_left_of_not_mem_uIoo hx2_a2 hx2_c2 hx2_u2
  simp only [areCrossing_def, h1, h2, h3, h4, h5, h6]

private theorem areCrossing_iff_of_eqvGen_segStep {D : PartialMatching n b}
    {a c x : Fin n × Fin n} (h : Relation.EqvGen (SegStep D) a c) (hx : x ∈ D.arcs)
    (hne : ∀ z ∈ D.arcs, Relation.EqvGen (SegStep D) a z → x ≠ z) :
    AreCrossing a x ↔ AreCrossing c x := by
  induction h with
  | rel u v huv =>
    have huv' := (segStep_def D u v).mp huv
    exact areCrossing_iff_of_not_isChordObstructed huv'.1 huv'.2.1 hx
      (hne u huv'.1 (Relation.EqvGen.refl _))
      (hne v huv'.2.1 (Relation.EqvGen.rel _ _ huv)) huv'.2.2.2.2
  | refl _ => exact Iff.rfl
  | symm u v huv ih =>
    exact (ih fun z hz huz ↦ hne z hz
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ huv) huz)).symm
  | trans u v w huv _ ih1 ih2 =>
    exact (ih1 hne).trans (ih2 fun z hz hvz ↦ hne z hz (Relation.EqvGen.trans _ _ _ huv hvz))

/-- For any two segments `S, S' ∈ (segmentPartition D).parts`, some chord of `S` crosses some
chord of `S'` if and only if every chord of `S` crosses every chord of `S'`. -/
theorem exists_areCrossing_segments_iff_forall {D : PartialMatching n b}
    {S S' : Finset (Fin n × Fin n)} (hS : S ∈ (segmentPartition D).parts)
    (hS' : S' ∈ (segmentPartition D).parts) :
    (∃ c ∈ S, ∃ c' ∈ S', AreCrossing c c') ↔ (∀ c ∈ S, ∀ c' ∈ S', AreCrossing c c') := by
  have hSeg := (isUnobstructedNesting_def D S).mp
    (((isSegment_def D S).mp (mem_segmentPartition_iff.mp hS)).1)
  have hSeg' := (isUnobstructedNesting_def D S').mp
    (((isSegment_def D S').mp (mem_segmentPartition_iff.mp hS')).1)
  constructor
  · rintro ⟨c₀, hc₀, c₀', hc₀', hcr₀⟩ c hc c' hc'
    have hneSS' : S ≠ S' := by
      rintro rfl
      rcases eq_or_ne c₀ c₀' with rfl | hne
      · exact not_areCrossing_self c₀ hcr₀
      · exact not_areNesting_of_areCrossing hcr₀ (hSeg.2.2.1 c₀ hc₀ c₀' hc₀' hne)
    have hdisj : Disjoint S S' := (segmentPartition D).disjoint hS hS' hneSS'
    have hstep1 : AreCrossing c c₀' := by
      refine (areCrossing_iff_of_eqvGen_segStep
        ((mem_part_segmentPartition_iff hS hc₀ c).mp hc).2 (hSeg'.2.1 hc₀') ?_).mp hcr₀
      rintro z hzD hc₀z rfl
      exact Finset.disjoint_left.mp hdisj
        ((mem_part_segmentPartition_iff hS hc₀ c₀').mpr ⟨hzD, hc₀z⟩) hc₀'
    refine ((areCrossing_iff_of_eqvGen_segStep
      ((mem_part_segmentPartition_iff hS' hc₀' c').mp hc').2 (hSeg.2.1 hc) ?_).mp
      hstep1.symm).symm
    rintro z hzD hc₀'z rfl
    exact Finset.disjoint_right.mp hdisj
      ((mem_part_segmentPartition_iff hS' hc₀' c).mpr ⟨hzD, hc₀'z⟩) hc
  · intro hall
    obtain ⟨c, hc⟩ := hSeg.1
    obtain ⟨c', hc'⟩ := hSeg'.1
    exact ⟨c, hc, c', hc', hall c hc c' hc'⟩

end SegmentCrossingInvariance

/-! ### Segment graph, PK-segment graph, and vertex-cover / independent-set duality -/

section SegmentAndPKGraphs

variable {n b : ℕ}

/-- The **segment graph** $G_{\mathcal{S}}$ of a linear chord diagram `D`: vertices are the
segments `(segmentPartition D).parts`, and two distinct segments are adjacent iff some pair of
chords between them crosses. -/
def segmentGraph (D : PartialMatching n b) : SimpleGraph (segmentPartition D).parts where
  Adj S₁ S₂ := S₁ ≠ S₂ ∧ ∃ c₁ ∈ S₁.1, ∃ c₂ ∈ S₂.1, AreCrossing c₁ c₂
  symm := ⟨fun _ _ ⟨hne, c₁, hc₁, c₂, hc₂, hcr⟩ ↦ ⟨hne.symm, c₂, hc₂, c₁, hc₁, hcr.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `segmentGraph D`. -/
@[simp]
theorem segmentGraph_adj (D : PartialMatching n b) (S₁ S₂ : (segmentPartition D).parts) :
    (segmentGraph D).Adj S₁ S₂ ↔ S₁ ≠ S₂ ∧ ∃ c₁ ∈ S₁.1, ∃ c₂ ∈ S₂.1, AreCrossing c₁ c₂ :=
  Iff.rfl

/-- Decidable adjacency instance for `segmentGraph D`. -/
noncomputable instance decidableRelSegmentGraphAdj (D : PartialMatching n b) :
    DecidableRel (segmentGraph D).Adj := fun S₁ S₂ ↦
  inferInstanceAs (Decidable (S₁ ≠ S₂ ∧ ∃ c₁ ∈ S₁.1, ∃ c₂ ∈ S₂.1, AreCrossing c₁ c₂))

/-- Two segments are adjacent in `segmentGraph D` iff every chord of the first crosses every chord
of the second. -/
theorem segmentGraph_adj_iff_forall {D : PartialMatching n b}
    {S₁ S₂ : (segmentPartition D).parts} :
    (segmentGraph D).Adj S₁ S₂ ↔ ∀ c₁ ∈ S₁.1, ∀ c₂ ∈ S₂.1, AreCrossing c₁ c₂ := by
  rw [segmentGraph_adj]
  constructor
  · rintro ⟨_, hex⟩
    exact (exists_areCrossing_segments_iff_forall S₁.2 S₂.2).mp hex
  · intro hall
    refine ⟨?_, (exists_areCrossing_segments_iff_forall S₁.2 S₂.2).mpr hall⟩
    rintro rfl
    have hne := ((isUnobstructedNesting_def D S₁.1).mp
      (((isSegment_def D S₁.1).mp (mem_segmentPartition_iff.mp S₁.2)).1)).1
    obtain ⟨c, hc⟩ := hne
    exact not_areCrossing_self c (hall c hc c hc)

/-- The vertex weight of a segment `S` in `segmentGraph D` is the number of chords `S.1.card`
contained in `S`. -/
def segmentWeight {D : PartialMatching n b} (S : (segmentPartition D).parts) : ℕ :=
  S.1.card

/-- Unfolding lemma for `segmentWeight`. -/
theorem segmentWeight_def {D : PartialMatching n b} (S : (segmentPartition D).parts) :
    segmentWeight S = S.1.card :=
  rfl

/-- Every segment in `(segmentPartition D).parts` has weight at least `1`. -/
theorem one_le_segmentWeight {D : PartialMatching n b} (S : (segmentPartition D).parts) :
    1 ≤ segmentWeight S :=
  Finset.card_pos.mpr (((isUnobstructedNesting_def D S.1).mp
    (((isSegment_def D S.1).mp (mem_segmentPartition_iff.mp S.2)).1)).1)

/-- A **PK-segment** of `D` is a segment that crosses at least one other segment in
`segmentGraph D`. -/
def IsPKSegment (D : PartialMatching n b) (S : (segmentPartition D).parts) : Prop :=
  ∃ S' : (segmentPartition D).parts, (segmentGraph D).Adj S S'

/-- Unfolding lemma for `IsPKSegment`. -/
theorem isPKSegment_def (D : PartialMatching n b) (S : (segmentPartition D).parts) :
    IsPKSegment D S ↔ ∃ S' : (segmentPartition D).parts, (segmentGraph D).Adj S S' :=
  Iff.rfl

/-- Decidable instance for `IsPKSegment`. -/
noncomputable instance decidableIsPKSegment (D : PartialMatching n b)
    (S : (segmentPartition D).parts) : Decidable (IsPKSegment D S) :=
  Fintype.decidableExistsFintype

/-- The **PK-segment graph** $H_{\mathcal{S}}$: the induced subgraph of `segmentGraph D` on the
set of non-isolated (PK) segments `{S // IsPKSegment D S}`. -/
def pkSegmentGraph (D : PartialMatching n b) :
    SimpleGraph {S : (segmentPartition D).parts // IsPKSegment D S} :=
  (segmentGraph D).induce {S | IsPKSegment D S}

/-- Adjacency characterization for `pkSegmentGraph D`. -/
@[simp]
theorem pkSegmentGraph_adj (D : PartialMatching n b)
    (S₁ S₂ : {S : (segmentPartition D).parts // IsPKSegment D S}) :
    (pkSegmentGraph D).Adj S₁ S₂ ↔ (segmentGraph D).Adj S₁.1 S₂.1 :=
  Iff.rfl

/-- Decidable adjacency instance for `pkSegmentGraph D`. -/
noncomputable instance decidableRelPkSegmentGraphAdj (D : PartialMatching n b) :
    DecidableRel (pkSegmentGraph D).Adj := fun S₁ S₂ ↦
  inferInstanceAs (Decidable ((segmentGraph D).Adj S₁.1 S₂.1))

/-- Restriction of `segmentWeight` to vertices of `pkSegmentGraph D`. -/
def pkSegmentWeight {D : PartialMatching n b}
    (S : {S : (segmentPartition D).parts // IsPKSegment D S}) : ℕ :=
  segmentWeight S.1

/-- Unfolding lemma for `pkSegmentWeight`. -/
theorem pkSegmentWeight_def {D : PartialMatching n b}
    (S : {S : (segmentPartition D).parts // IsPKSegment D S}) :
    pkSegmentWeight S = segmentWeight S.1 :=
  rfl

/-- Every segment belonging to a minimum-weight vertex cover `C` of `segmentGraph D` is a
PK-segment (removing an isolated segment preserves `IsVertexCover` while strictly decreasing
`vertexSetWeight segmentWeight`). -/
theorem isPKSegment_of_mem_minWeightVertexCover {D : PartialMatching n b}
    {C : Finset (segmentPartition D).parts}
    (hvc : (segmentGraph D).IsVertexCover (C : Set (segmentPartition D).parts))
    (hmin : ∀ C' : Finset (segmentPartition D).parts,
      (segmentGraph D).IsVertexCover (C' : Set (segmentPartition D).parts) →
      vertexSetWeight segmentWeight C ≤ vertexSetWeight segmentWeight C')
    {S : (segmentPartition D).parts} (hSC : S ∈ C) :
    IsPKSegment D S := by
  by_contra hnotPK
  have hvc_erase : (segmentGraph D).IsVertexCover ((C.erase S : Finset _) : Set _) := by
    intro u v hadj
    rcases hvc hadj with hu | hv
    · left
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun heq ↦ hnotPK ⟨v, heq ▸ hadj⟩, hu⟩)
    · right
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun heq ↦ hnotPK ⟨u, heq ▸ hadj.symm⟩, hv⟩)
  have hle := hmin (C.erase S) hvc_erase
  have hsum : vertexSetWeight segmentWeight C =
      segmentWeight S + vertexSetWeight segmentWeight (C.erase S) := by
    conv_lhs =>
      rw [vertexSetWeight_def, ← Finset.insert_erase hSC,
        Finset.sum_insert (Finset.notMem_erase S C)]
    rw [vertexSetWeight_def]
  have hpos := one_le_segmentWeight S
  omega

private theorem pkWeight_filter_mem_le {D : PartialMatching n b}
    (C : Finset (segmentPartition D).parts) :
    vertexSetWeight pkSegmentWeight
      (Finset.univ.filter fun S : {S : (segmentPartition D).parts // IsPKSegment D S} ↦ S.1 ∈ C) ≤
      vertexSetWeight segmentWeight C := by
  rw [vertexSetWeight_def, vertexSetWeight_def]
  simp only [pkSegmentWeight_def]
  have hinj : ∀ x ∈ (Finset.univ.filter
      fun S : {S : (segmentPartition D).parts // IsPKSegment D S} ↦ S.1 ∈ C),
      ∀ y ∈ (Finset.univ.filter
      fun S : {S : (segmentPartition D).parts // IsPKSegment D S} ↦ S.1 ∈ C),
      x.1 = y.1 → x = y := fun _ _ _ _ h ↦ Subtype.ext h
  rw [← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset ?_
  intro x hx
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp hS).2

private theorem pkWeight_filter_mem_eq_of_forall {D : PartialMatching n b}
    {C : Finset (segmentPartition D).parts} (hPK : ∀ S ∈ C, IsPKSegment D S) :
    vertexSetWeight pkSegmentWeight
      (Finset.univ.filter fun S : {S : (segmentPartition D).parts // IsPKSegment D S} ↦ S.1 ∈ C) =
      vertexSetWeight segmentWeight C := by
  rw [vertexSetWeight_def, vertexSetWeight_def]
  refine Finset.sum_bij (fun S _ ↦ S.1) ?_ ?_ ?_ ?_
  · intro S hS
    exact (Finset.mem_filter.mp hS).2
  · intro S₁ _ S₂ _ h
    exact Subtype.ext h
  · intro S hS
    exact ⟨⟨S, hPK S hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩
  · intro _ _
    rfl

/-- **Vertex-cover / independent-set duality between $G_{\mathcal{S}}$ and $H_{\mathcal{S}}$**:
a segment set `C` is a minimum-weight vertex cover of `(segmentGraph D, segmentWeight)` if and
only if `C` consists entirely of PK-segments and its complement inside `{S // IsPKSegment D S}` is
a maximum-weight independent set of `(pkSegmentGraph D, pkSegmentWeight)`. -/
theorem isMinWeightVertexCover_segmentGraph_iff_compl_pkIndepSet
    (D : PartialMatching n b) (C : Finset (segmentPartition D).parts) :
    ((segmentGraph D).IsVertexCover (C : Set (segmentPartition D).parts) ∧
      ∀ C' : Finset (segmentPartition D).parts,
        (segmentGraph D).IsVertexCover (C' : Set (segmentPartition D).parts) →
        vertexSetWeight segmentWeight C ≤ vertexSetWeight segmentWeight C') ↔
    ((∀ S ∈ C, IsPKSegment D S) ∧
      (pkSegmentGraph D).IsIndepSet
        (((Finset.univ.filter
          fun S : {S : (segmentPartition D).parts // IsPKSegment D S} ↦ S.1 ∉ C) :
            Finset _) : Set _) ∧
      ∀ I' : Finset {S : (segmentPartition D).parts // IsPKSegment D S},
        (pkSegmentGraph D).IsIndepSet (I' : Set {S // IsPKSegment D S}) →
        vertexSetWeight pkSegmentWeight I' ≤
          vertexSetWeight pkSegmentWeight
            (Finset.univ.filter fun S : {S // IsPKSegment D S} ↦ S.1 ∉ C)) := by
  set I : Finset {S : (segmentPartition D).parts // IsPKSegment D S} :=
    Finset.univ.filter fun S ↦ S.1 ∉ C
  set Cpk : Finset {S : (segmentPartition D).parts // IsPKSegment D S} :=
    Finset.univ.filter fun S ↦ S.1 ∈ C
  have hI_eq_compl : I = Finset.univ \ Cpk := by
    ext S
    simp only [I, Cpk, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hvc, hmin⟩
    have hPK : ∀ S ∈ C, IsPKSegment D S := fun S hS ↦
      isPKSegment_of_mem_minWeightVertexCover hvc hmin hS
    have hInd : (pkSegmentGraph D).IsIndepSet (I : Set _) := by
      intro u hu v hv _ hadj
      rw [pkSegmentGraph_adj] at hadj
      rcases hvc hadj with huC | hvC
      · exact (Finset.mem_filter.mp hu).2 huC
      · exact (Finset.mem_filter.mp hv).2 hvC
    refine ⟨hPK, hInd, fun I' hI' ↦ ?_⟩
    let C' : Finset (segmentPartition D).parts := (Finset.univ \ I').image Subtype.val
    have hvc' : (segmentGraph D).IsVertexCover (C' : Set _) := by
      intro u v hadj
      have huPK : IsPKSegment D u := ⟨v, hadj⟩
      have hvPK : IsPKSegment D v := ⟨u, hadj.symm⟩
      have hne : (⟨u, huPK⟩ : {S // IsPKSegment D S}) ≠ ⟨v, hvPK⟩ :=
        fun h ↦ ((segmentGraph D).ne_of_adj hadj) (congrArg Subtype.val h)
      by_cases huI' : (⟨u, huPK⟩ : {S // IsPKSegment D S}) ∈ I'
      · right
        have hvI' : (⟨v, hvPK⟩ : {S // IsPKSegment D S}) ∉ I' := fun hvI' ↦
          hI' huI' hvI' hne hadj
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨v, hvPK⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvI'⟩, rfl⟩)
      · left
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨u, huPK⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huI'⟩, rfl⟩)
    have hC'_wt : vertexSetWeight segmentWeight C' =
        vertexSetWeight pkSegmentWeight (Finset.univ \ I') := by
      rw [vertexSetWeight_def, vertexSetWeight_def,
        Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      rfl
    have hle := hmin C' hvc'
    rw [← pkWeight_filter_mem_eq_of_forall hPK, hC'_wt] at hle
    change vertexSetWeight pkSegmentWeight Cpk ≤
      vertexSetWeight pkSegmentWeight (Finset.univ \ I') at hle
    have hsum1 := vertexSetWeight_add_compl pkSegmentWeight Cpk
    have hsum2 := vertexSetWeight_add_compl pkSegmentWeight (Finset.univ \ I')
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ I')] at hsum2
    rw [hI_eq_compl]
    omega
  · rintro ⟨hPK, hInd, hmax⟩
    have hvc : (segmentGraph D).IsVertexCover (C : Set _) := by
      intro u v hadj
      have huPK : IsPKSegment D u := ⟨v, hadj⟩
      have hvPK : IsPKSegment D v := ⟨u, hadj.symm⟩
      have hne : (⟨u, huPK⟩ : {S // IsPKSegment D S}) ≠ ⟨v, hvPK⟩ :=
        fun h ↦ ((segmentGraph D).ne_of_adj hadj) (congrArg Subtype.val h)
      by_contra hnot
      rw [not_or] at hnot
      exact hInd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.2⟩) hne hadj
    refine ⟨hvc, fun C' hvc' ↦ ?_⟩
    let C'pk : Finset {S : (segmentPartition D).parts // IsPKSegment D S} :=
      Finset.univ.filter fun S ↦ S.1 ∈ C'
    have hInd' : (pkSegmentGraph D).IsIndepSet ((Finset.univ \ C'pk : Finset _) : Set _) := by
      intro u hu v hv _ hadj
      rw [pkSegmentGraph_adj] at hadj
      rcases hvc' hadj with huC' | hvC'
      · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC'⟩)
      · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC'⟩)
    have hle := hmax (Finset.univ \ C'pk) hInd'
    rw [hI_eq_compl] at hle
    have hsum1 := vertexSetWeight_add_compl pkSegmentWeight Cpk
    have hsum2 := vertexSetWeight_add_compl pkSegmentWeight C'pk
    have hCpk_le : vertexSetWeight pkSegmentWeight Cpk ≤ vertexSetWeight pkSegmentWeight C'pk := by
      omega
    exact (pkWeight_filter_mem_eq_of_forall hPK).symm.trans_le
      (hCpk_le.trans (pkWeight_filter_mem_le C'))

end SegmentAndPKGraphs

/-! ### Pseudoknot quantification under the segment graph method -/

section PseudoknotQuantificationSeg

variable {n b : ℕ}

/-- A linear chord diagram `D` is **pseudoknotted** under the segment graph method if
`segmentGraph D` contains at least one edge. -/
def IsPseudoknottedSeg (D : PartialMatching n b) : Prop :=
  ∃ S₁ S₂ : (segmentPartition D).parts, (segmentGraph D).Adj S₁ S₂

/-- Unfolding lemma for `IsPseudoknottedSeg`. -/
theorem isPseudoknottedSeg_def (D : PartialMatching n b) :
    IsPseudoknottedSeg D ↔ ∃ S₁ S₂ : (segmentPartition D).parts, (segmentGraph D).Adj S₁ S₂ :=
  Iff.rfl

/-- Decidable instance for `IsPseudoknottedSeg`. -/
noncomputable instance decidableIsPseudoknottedSeg (D : PartialMatching n b) :
    Decidable (IsPseudoknottedSeg D) :=
  Fintype.decidableExistsFintype

/-- `IsPseudoknottedSeg D` holds iff `segmentGraph D ≠ ⊥`. -/
theorem isPseudoknottedSeg_iff_ne_bot (D : PartialMatching n b) :
    IsPseudoknottedSeg D ↔ segmentGraph D ≠ ⊥ := by
  rw [isPseudoknottedSeg_def, ne_eq, SimpleGraph.eq_bot_iff_forall_not_adj]
  push Not
  rfl

/-- The **number of pseudoknots** of `D` under the segment graph method: the minimum cardinality
over all minimum-weight vertex covers of `(segmentGraph D, segmentWeight)`. -/
noncomputable def numPseudoknotsSeg (D : PartialMatching n b) : ℕ :=
  minCardMinWeightVertexCoverNum (segmentGraph D) segmentWeight

/-- Unfolding lemma for `numPseudoknotsSeg`. -/
theorem numPseudoknotsSeg_def (D : PartialMatching n b) :
    numPseudoknotsSeg D = minCardMinWeightVertexCoverNum (segmentGraph D) segmentWeight :=
  rfl

/-- Existence of an optimal finite vertex cover realizing both `minVertexCoverWeight G w` and
`minCardMinWeightVertexCoverNum G w`. -/
theorem exists_minCardMinWeightVertexCover {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℕ) :
    ∃ C : Finset V,
      G.IsVertexCover (C : Set V) ∧
      vertexSetWeight w C = minVertexCoverWeight G w ∧
      C.card = minCardMinWeightVertexCoverNum G w := by
  classical
  let F := (finsetVertexCovers G).filter fun C : Finset V ↦
    vertexSetWeight w C = minVertexCoverWeight G w
  have hF_ne : F.Nonempty := by
    have hmem : minVertexCoverWeight G w ∈ (finsetVertexCovers G).image (vertexSetWeight w) := by
      rw [minVertexCoverWeight_def]
      exact Finset.min'_mem _ _
    obtain ⟨C₁, hC₁, hw₁⟩ := Finset.mem_image.mp hmem
    exact ⟨C₁, Finset.mem_filter.mpr ⟨hC₁, hw₁⟩⟩
  obtain ⟨C₀, hC₀F, hmin_card⟩ := Finset.exists_min_image F Finset.card hF_ne
  obtain ⟨hC₀vc, hC₀w⟩ := Finset.mem_filter.mp hC₀F
  have hvc₀ : G.IsVertexCover (C₀ : Set V) := (mem_finsetVertexCovers_iff G C₀).mp hC₀vc
  refine ⟨C₀, hvc₀, hC₀w, (minCardMinWeightVertexCoverNum_eq_of_witness G w C₀
    (minVertexCoverWeight G w) C₀.card hvc₀ hC₀w rfl ?_ ?_).symm⟩
  · intro C hC
    rw [minVertexCoverWeight_def]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((mem_finsetVertexCovers_iff G C).mpr hC))
  · intro C hC hw
    exact hmin_card C (Finset.mem_filter.mpr ⟨(mem_finsetVertexCovers_iff G C).mpr hC, hw⟩)

/-- `numPseudoknotsSeg D = 0` holds if and only if `D` is pseudoknot-free under the segment graph
method (`¬ IsPseudoknottedSeg D`). -/
theorem numPseudoknotsSeg_eq_zero_iff (D : PartialMatching n b) :
    numPseudoknotsSeg D = 0 ↔ ¬ IsPseudoknottedSeg D := by
  rw [numPseudoknotsSeg_def, isPseudoknottedSeg_iff_ne_bot, not_not]
  constructor
  · intro h0
    obtain ⟨C, hvc, _, hcard⟩ :=
      exists_minCardMinWeightVertexCover (segmentGraph D) segmentWeight
    have hC_empty : C = ∅ := Finset.card_eq_zero.mp (hcard.trans h0)
    rw [SimpleGraph.eq_bot_iff_forall_not_adj]
    intro u v hadj
    rcases hvc hadj with hu | hv
    · simp [hC_empty] at hu
    · simp [hC_empty] at hv
  · intro hbot
    refine minCardMinWeightVertexCoverNum_eq_of_witness (segmentGraph D) segmentWeight ∅ 0 0
      ?_ (by simp [vertexSetWeight_def]) rfl (fun _ _ ↦ Nat.zero_le _) (fun _ _ _ ↦ Nat.zero_le _)
    intro u v hadj
    rw [hbot] at hadj
    exact hadj.elim

end PseudoknotQuantificationSeg

/-! ### Reduced segment chord diagram $D_{\mathcal{S}}$ -/

section ReducedSegmentDiagram

variable {n b : ℕ}

/-- The canonical outermost representative chord `(ℓ, D.val ℓ)` of a segment
`S : (segmentPartition D).parts`, chosen with minimum left endpoint `ℓ` among chords of `S`. -/
def segmentRepChord {D : PartialMatching n b} (S : (segmentPartition D).parts) :
    Fin n × Fin n :=
  let ℓ := (S.1.image Prod.fst).min'
    ((((isUnobstructedNesting_def D S.1).mp
      (((isSegment_def D S.1).mp (mem_segmentPartition_iff.mp S.2)).1)).1).image Prod.fst)
  (ℓ, D.val ℓ)

/-- Unfolding lemma for `segmentRepChord`. -/
theorem segmentRepChord_def {D : PartialMatching n b} (S : (segmentPartition D).parts) :
    segmentRepChord S =
      let ℓ := (S.1.image Prod.fst).min'
        ((((isUnobstructedNesting_def D S.1).mp
          (((isSegment_def D S.1).mp (mem_segmentPartition_iff.mp S.2)).1)).1).image Prod.fst)
      (ℓ, D.val ℓ) :=
  rfl

/-- For every segment `S`, `segmentRepChord S` belongs to `S.1`. -/
theorem segmentRepChord_mem {D : PartialMatching n b} (S : (segmentPartition D).parts) :
    segmentRepChord S ∈ S.1 := by
  have hne := (((isUnobstructedNesting_def D S.1).mp
    (((isSegment_def D S.1).mp (mem_segmentPartition_iff.mp S.2)).1)).1).image Prod.fst
  obtain ⟨c, hcS, hcfst⟩ := Finset.mem_image.mp (Finset.min'_mem (S.1.image Prod.fst) hne)
  have hcD : c ∈ D.arcs := (segmentPartition D).le S.2 hcS
  have hcval : D.val c.1 = c.2 := val_fst_eq_snd_of_mem_arcs hcD
  rw [segmentRepChord_def]
  dsimp only
  rwa [← hcfst, hcval, Prod.mk.eta]

/-- `segmentRepChord S` has the minimum left endpoint among all chords in `S.1`. -/
theorem segmentRepChord_fst_le {D : PartialMatching n b} (S : (segmentPartition D).parts)
    {c : Fin n × Fin n} (hc : c ∈ S.1) :
    (segmentRepChord S).1 ≤ c.1 := by
  rw [segmentRepChord_def]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hc)

/-- `segmentRepChord S` has the maximum right endpoint among all chords in `S.1`. -/
theorem le_segmentRepChord_snd {D : PartialMatching n b} (S : (segmentPartition D).parts)
    {c : Fin n × Fin n} (hc : c ∈ S.1) :
    c.2 ≤ (segmentRepChord S).2 := by
  rcases eq_or_ne c (segmentRepChord S) with rfl | hne
  · exact le_rfl
  · have hSeg := (isUnobstructedNesting_def D S.1).mp
      (((isSegment_def D S.1).mp (mem_segmentPartition_iff.mp S.2)).1)
    have hrep := segmentRepChord_mem S
    have hlt_fst : (segmentRepChord S).1 < c.1 := lt_of_le_of_ne (segmentRepChord_fst_le S hc)
      (fst_ne_fst_of_mem_arcs_ne (hSeg.2.1 hrep) (hSeg.2.1 hc) hne.symm)
    rcases (areNesting_def (segmentRepChord S) c).mp (hSeg.2.2.1 _ hrep _ hc hne.symm) with
        ⟨_, _, hr⟩ | ⟨h', _, _⟩
    · exact le_of_lt hr
    · exact absurd hlt_fst (lt_asymm h')

/-- Distinct segments have distinct representative chords. -/
theorem segmentRepChord_injective {D : PartialMatching n b} :
    Function.Injective (@segmentRepChord n b D) := by
  intro S₁ S₂ heq
  by_contra hne
  have hdisj := (segmentPartition D).disjoint S₁.2 S₂.2 (Subtype.coe_ne_coe.mpr hne)
  exact Finset.disjoint_left.mp hdisj (segmentRepChord_mem S₁) (heq ▸ segmentRepChord_mem S₂)

/-- The **reduced segment chord diagram** $D_{\mathcal{S}}$, obtained from `D` by deleting all
non-representative chords so that each segment corresponds to a single chord. -/
noncomputable def reducedChordDiagramSeg (D : PartialMatching n b) :
    PartialMatching n
      (D.arcs \ (D.arcs \ (segmentPartition D).parts.attach.image segmentRepChord)).card :=
  deleteChords D (D.arcs \ (segmentPartition D).parts.attach.image segmentRepChord)

/-- Unfolding lemma for `reducedChordDiagramSeg`. -/
theorem reducedChordDiagramSeg_def (D : PartialMatching n b) :
    reducedChordDiagramSeg D =
      deleteChords D (D.arcs \ (segmentPartition D).parts.attach.image segmentRepChord) :=
  rfl

/-- Every segment `S ∈ (segmentPartition D).parts` retains at least one chord (`segmentRepChord`)
after deleting `D.arcs \ (segmentPartition D).parts.attach.image segmentRepChord`. -/
theorem forall_segment_inter_reduced_nonempty (D : PartialMatching n b) :
    ∀ S ∈ (segmentPartition D).parts,
      (S \ (D.arcs \ (segmentPartition D).parts.attach.image segmentRepChord)).Nonempty := by
  intro S hS
  refine ⟨segmentRepChord ⟨S, hS⟩, Finset.mem_sdiff.mpr ⟨segmentRepChord_mem ⟨S, hS⟩, ?_⟩⟩
  intro hmem
  exact (Finset.mem_sdiff.mp hmem).2
    (Finset.mem_image_of_mem segmentRepChord (Finset.mem_attach _ ⟨S, hS⟩))

/-- Membership characterization for `(reducedChordDiagramSeg D).arcs`: its chords are precisely the
representative chords `segmentRepChord S` of the segments of `D`. -/
theorem mem_arcs_reducedChordDiagramSeg_iff {D : PartialMatching n b} {c : Fin n × Fin n} :
    c ∈ (reducedChordDiagramSeg D).arcs ↔
      c ∈ (segmentPartition D).parts.attach.image segmentRepChord := by
  rw [reducedChordDiagramSeg_def, mem_arcs_deleteChords_iff]
  have hsub : (segmentPartition D).parts.attach.image segmentRepChord ⊆ D.arcs := by
    intro x hx
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hx
    exact (segmentPartition D).le S.2 (segmentRepChord_mem S)
  rw [Finset.sdiff_sdiff_eq_self hsub]

/-- Bijection between `(segmentPartition D).parts` and the chord set of `reducedChordDiagramSeg D`
given by `segmentRepChord`. -/
noncomputable def segmentToReducedArcsEquiv (D : PartialMatching n b) :
    (segmentPartition D).parts ≃ (reducedChordDiagramSeg D).arcs :=
  Equiv.ofBijective
    (fun S ↦ ⟨segmentRepChord S, mem_arcs_reducedChordDiagramSeg_iff.mpr
      (Finset.mem_image_of_mem segmentRepChord (Finset.mem_attach _ S))⟩)
    ⟨fun _ _ h ↦ segmentRepChord_injective (congrArg Subtype.val h), fun ⟨_, hc⟩ ↦ by
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp (mem_arcs_reducedChordDiagramSeg_iff.mp hc)
      exact ⟨S, rfl⟩⟩

/-- Canonical graph isomorphism between the intersection graph of the reduced chord diagram
$D_{\mathcal{S}}$ and the segment graph $G_{\mathcal{S}}$. -/
noncomputable def intersectionGraphReducedSegIso (D : PartialMatching n b) :
    intersectionGraph (reducedChordDiagramSeg D) ≃g segmentGraph D :=
  SimpleGraph.Iso.symm
    { toEquiv := segmentToReducedArcsEquiv D
      map_rel_iff' := by
        intro S₁ S₂
        rw [intersectionGraph_adj, segmentGraph_adj_iff_forall]
        change AreCrossing (segmentRepChord S₁) (segmentRepChord S₂) ↔
          ∀ c₁ ∈ S₁.1, ∀ c₂ ∈ S₂.1, AreCrossing c₁ c₂
        constructor
        · intro hcr
          exact (exists_areCrossing_segments_iff_forall S₁.2 S₂.2).mp
            ⟨segmentRepChord S₁, segmentRepChord_mem S₁,
              segmentRepChord S₂, segmentRepChord_mem S₂, hcr⟩
        · intro hall
          exact hall _ (segmentRepChord_mem S₁) _ (segmentRepChord_mem S₂) }

/-- The inverse of `intersectionGraphReducedSegIso D` maps each segment `S` to its representative
chord `segmentRepChord S`. -/
@[simp]
theorem intersectionGraphReducedSegIso_symm_apply_coe (D : PartialMatching n b)
    (S : (segmentPartition D).parts) :
    ((intersectionGraphReducedSegIso D).symm S).1 = segmentRepChord S :=
  rfl

end ReducedSegmentDiagram

/-! ### Sharp $r$-crossing lower bound on `numPseudoknotsSeg` -/

section RCrossingLowerBound

variable {n b : ℕ}

/-- **Sharp $r$-crossing lower bound**: if `S ⊆ D.arcs` forms an $r$-crossing in `D`, then
`r - 1 ≤ numPseudoknotsSeg D`. -/
theorem r_sub_one_le_numPseudoknotsSeg_of_isKCrossing {D : PartialMatching n b} {r : ℕ}
    {S : Finset (Fin n × Fin n)} (hS : S ⊆ D.arcs) (hcr : IsKCrossing r S) :
    r - 1 ≤ numPseudoknotsSeg D := by
  classical
  obtain ⟨hcard, hpair⟩ := (isKCrossing_def r S).mp hcr
  obtain ⟨C₀, hvc₀, _, hC₀_card⟩ :=
    exists_minCardMinWeightVertexCover (segmentGraph D) segmentWeight
  rw [numPseudoknotsSeg_def, ← hC₀_card]
  let segOf : S → (segmentPartition D).parts := fun c ↦
    ⟨Exists.choose ((segmentPartition D).exists_mem (hS c.2)),
      (Exists.choose_spec ((segmentPartition D).exists_mem (hS c.2))).1⟩
  have hmem_segOf : ∀ c : S, c.1 ∈ (segOf c).1 := fun c ↦
    (Exists.choose_spec ((segmentPartition D).exists_mem (hS c.2))).2
  have hinj : Function.Injective segOf := by
    intro c₁ c₂ heq
    by_contra hne
    have hne_val : c₁.1 ≠ c₂.1 := Subtype.coe_ne_coe.mpr hne
    have hcr12 : AreCrossing c₁.1 c₂.1 := hpair c₁.1 c₁.2 c₂.1 c₂.2 hne_val
    have hSeg := (isUnobstructedNesting_def D (segOf c₁).1).mp
      (((isSegment_def D (segOf c₁).1).mp (mem_segmentPartition_iff.mp (segOf c₁).2)).1)
    exact not_areNesting_of_areCrossing hcr12
      (hSeg.2.2.1 c₁.1 (hmem_segOf c₁) c₂.1 (heq ▸ hmem_segOf c₂) hne_val)
  let K : Finset (segmentPartition D).parts := Finset.univ.image segOf
  have hK_card : K.card = r := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hcard]
  have hK_clique : ∀ P₁ ∈ K, ∀ P₂ ∈ K, P₁ ≠ P₂ → (segmentGraph D).Adj P₁ P₂ := by
    intro P₁ hP₁ P₂ hP₂ hne
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hP₁
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hP₂
    have hc_ne : c₁.1 ≠ c₂.1 := fun h ↦ hne (congrArg segOf (Subtype.ext h))
    exact ⟨hne, c₁.1, hmem_segOf c₁, c₂.1, hmem_segOf c₂, hpair c₁.1 c₁.2 c₂.1 c₂.2 hc_ne⟩
  have hsdiff_le_one : (K \ C₀).card ≤ 1 := by
    refine Finset.card_le_one_iff.mpr fun {P₁ P₂} hP₁ hP₂ ↦ ?_
    by_contra hne
    obtain ⟨hP₁K, hP₁C₀⟩ := Finset.mem_sdiff.mp hP₁
    obtain ⟨hP₂K, hP₂C₀⟩ := Finset.mem_sdiff.mp hP₂
    rcases hvc₀ (hK_clique P₁ hP₁K P₂ hP₂K hne) with h1 | h2
    · exact hP₁C₀ h1
    · exact hP₂C₀ h2
  have hpart := Finset.card_sdiff_add_card_inter K C₀
  have hinter_le : (K ∩ C₀).card ≤ C₀.card := Finset.card_le_card Finset.inter_subset_right
  omega

private theorem crossingWitnessPartialMatching_arcs :
    crossingWitnessPartialMatching.arcs = {(0, 2), (1, 3)} := by
  ext ⟨u, v⟩
  simp only [mem_arcs_iff_lt_val, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  fin_cases u <;> fin_cases v <;> decide

/-- The chord set of `crossingWitnessPartialMatching` forms a $2$-crossing. -/
theorem isKCrossing_two_crossingWitnessPartialMatching :
    IsKCrossing 2 crossingWitnessPartialMatching.arcs := by
  rw [crossingWitnessPartialMatching_arcs]
  decide

private theorem isSegment_singleton_zero_two :
    IsSegment crossingWitnessPartialMatching {(0, 2)} := by
  rw [isSegment_def]
  have hunobs : IsUnobstructedNesting crossingWitnessPartialMatching {(0, 2)} := by
    rw [isUnobstructedNesting_def, crossingWitnessPartialMatching_arcs]
    refine ⟨⟨(0, 2), Finset.mem_singleton_self _⟩, ?_, ?_, ?_⟩
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      exact Finset.mem_insert_self _ _
    · intro c₁ hc₁ c₂ hc₂ hne
      rw [Finset.mem_singleton.mp hc₁, Finset.mem_singleton.mp hc₂] at hne
      exact (hne rfl).elim
    · intro c₁ hc₁ c₂ hc₂ hlt _
      rw [Finset.mem_singleton.mp hc₁, Finset.mem_singleton.mp hc₂] at hlt
      exact (lt_irrefl _ hlt).elim
  refine ⟨hunobs, fun T hT hsub c hcT ↦ ?_⟩
  obtain ⟨_, hTsub, hTnest, _⟩ := (isUnobstructedNesting_def _ T).mp hT
  have hc_arcs := hTsub hcT
  rw [crossingWitnessPartialMatching_arcs, Finset.mem_insert, Finset.mem_singleton] at hc_arcs
  rcases hc_arcs with rfl | rfl
  · exact Finset.mem_singleton_self _
  · exfalso
    have h02T : ((0 : Fin 4), (2 : Fin 4)) ∈ T := hsub (Finset.mem_singleton_self _)
    have hnest := hTnest (0, 2) h02T (1, 3) hcT (by decide)
    rw [areNesting_def] at hnest
    exact absurd hnest (by decide)

private theorem isSegment_singleton_one_three :
    IsSegment crossingWitnessPartialMatching {(1, 3)} := by
  rw [isSegment_def]
  have hunobs : IsUnobstructedNesting crossingWitnessPartialMatching {(1, 3)} := by
    rw [isUnobstructedNesting_def, crossingWitnessPartialMatching_arcs]
    refine ⟨⟨(1, 3), Finset.mem_singleton_self _⟩, ?_, ?_, ?_⟩
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro c₁ hc₁ c₂ hc₂ hne
      rw [Finset.mem_singleton.mp hc₁, Finset.mem_singleton.mp hc₂] at hne
      exact (hne rfl).elim
    · intro c₁ hc₁ c₂ hc₂ hlt _
      rw [Finset.mem_singleton.mp hc₁, Finset.mem_singleton.mp hc₂] at hlt
      exact (lt_irrefl _ hlt).elim
  refine ⟨hunobs, fun T hT hsub c hcT ↦ ?_⟩
  obtain ⟨_, hTsub, hTnest, _⟩ := (isUnobstructedNesting_def _ T).mp hT
  have hc_arcs := hTsub hcT
  rw [crossingWitnessPartialMatching_arcs, Finset.mem_insert, Finset.mem_singleton] at hc_arcs
  rcases hc_arcs with rfl | rfl
  · exfalso
    have h13T : ((1 : Fin 4), (3 : Fin 4)) ∈ T := hsub (Finset.mem_singleton_self _)
    have hnest := hTnest (0, 2) hcT (1, 3) h13T (by decide)
    rw [areNesting_def] at hnest
    exact absurd hnest (by decide)
  · exact Finset.mem_singleton_self _

/-- `crossingWitnessPartialMatching` is pseudoknotted under the segment graph method. -/
theorem isPseudoknottedSeg_crossingWitnessPartialMatching :
    IsPseudoknottedSeg crossingWitnessPartialMatching := by
  have h0 : ({(0, 2)} : Finset (Fin 4 × Fin 4)) ∈
      (segmentPartition crossingWitnessPartialMatching).parts :=
    mem_segmentPartition_iff.mpr isSegment_singleton_zero_two
  have h1 : ({(1, 3)} : Finset (Fin 4 × Fin 4)) ∈
      (segmentPartition crossingWitnessPartialMatching).parts :=
    mem_segmentPartition_iff.mpr isSegment_singleton_one_three
  have hdiff : ({(0, 2)} : Finset (Fin 4 × Fin 4)) ≠ {(1, 3)} := by decide
  refine ⟨⟨{(0, 2)}, h0⟩, ⟨{(1, 3)}, h1⟩, ?_⟩
  rw [segmentGraph_adj]
  refine ⟨fun h ↦ hdiff (congrArg Subtype.val h), (0, 2), Finset.mem_singleton_self _, (1, 3),
    Finset.mem_singleton_self _, ?_⟩
  rw [areCrossing_def]
  decide

/-- Sharpness witness for `r_sub_one_le_numPseudoknotsSeg_of_isKCrossing` at `r = 2`:
`crossingWitnessPartialMatching` contains a $2$-crossing and satisfies
`numPseudoknotsSeg crossingWitnessPartialMatching = 1` (`= 2 - 1 < 2`). -/
theorem numPseudoknotsSeg_crossingWitnessPartialMatching :
    numPseudoknotsSeg crossingWitnessPartialMatching = 1 := by
  set D := crossingWitnessPartialMatching
  have h0 : ({(0, 2)} : Finset (Fin 4 × Fin 4)) ∈ (segmentPartition D).parts :=
    mem_segmentPartition_iff.mpr isSegment_singleton_zero_two
  have h1 : ({(1, 3)} : Finset (Fin 4 × Fin 4)) ∈ (segmentPartition D).parts :=
    mem_segmentPartition_iff.mpr isSegment_singleton_one_three
  have hparts : (segmentPartition D).parts = {{(0, 2)}, {(1, 3)}} := by
    ext S
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hS ↦ ?_, ?_⟩
    · obtain ⟨⟨c, hcS⟩, hSsub, _, _⟩ := (isUnobstructedNesting_def D S).mp
        (((isSegment_def D S).mp (mem_segmentPartition_iff.mp hS)).1)
      have hcD := hSsub hcS
      rw [crossingWitnessPartialMatching_arcs, Finset.mem_insert, Finset.mem_singleton] at hcD
      rcases hcD with rfl | rfl
      · left
        by_contra hne
        exact Finset.disjoint_left.mp ((segmentPartition D).disjoint hS h0 hne) hcS
          (Finset.mem_singleton_self _)
      · right
        by_contra hne
        exact Finset.disjoint_left.mp ((segmentPartition D).disjoint hS h1 hne) hcS
          (Finset.mem_singleton_self _)
    · rintro (rfl | rfl)
      · exact h0
      · exact h1
  let v₀ : (segmentPartition D).parts := ⟨{(0, 2)}, h0⟩
  let v₁ : (segmentPartition D).parts := ⟨{(1, 3)}, h1⟩
  have hdiff : ({(0, 2)} : Finset (Fin 4 × Fin 4)) ≠ {(1, 3)} := by decide
  have hadj : (segmentGraph D).Adj v₀ v₁ := by
    rw [segmentGraph_adj]
    refine ⟨fun h ↦ hdiff (congrArg Subtype.val h), (0, 2), Finset.mem_singleton_self _, (1, 3),
      Finset.mem_singleton_self _, ?_⟩
    rw [areCrossing_def]
    decide
  have hvc : (segmentGraph D).IsVertexCover (({v₀} : Finset _) : Set _) := by
    intro u w huw
    have hu_mem : u.1 = {(0, 2)} ∨ u.1 = {(1, 3)} := by
      simpa [hparts] using u.2
    have hw_mem : w.1 = {(0, 2)} ∨ w.1 = {(1, 3)} := by
      simpa [hparts] using w.2
    rcases hu_mem with hu0 | hu1
    · left
      exact Finset.mem_coe.mpr (Finset.mem_singleton.mpr (Subtype.ext hu0))
    · rcases hw_mem with hw0 | hw1
      · right
        exact Finset.mem_coe.mpr (Finset.mem_singleton.mpr (Subtype.ext hw0))
      · exact absurd (Subtype.ext (hu1.trans hw1.symm)) ((segmentGraph D).ne_of_adj huw)
  rw [numPseudoknotsSeg_def]
  refine minCardMinWeightVertexCoverNum_eq_of_witness (segmentGraph D) segmentWeight {v₀} 1 1
    hvc (by simp [vertexSetWeight_def, segmentWeight_def, v₀]) (Finset.card_singleton v₀) ?_ ?_
  · intro C hC
    rcases hC hadj with hv0 | hv1
    · rw [vertexSetWeight_def]
      exact (one_le_segmentWeight v₀).trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv0)
    · rw [vertexSetWeight_def]
      exact (one_le_segmentWeight v₁).trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv1)
  · intro C hC _
    rcases hC hadj with hv0 | hv1
    · exact Finset.card_pos.mpr ⟨v₀, hv0⟩
    · exact Finset.card_pos.mpr ⟨v₁, hv1⟩

/-- Involution on `Fin (2 * r)` pairing `i` with `i + r` for each `i < r`. -/
def rCrossingFun (r : ℕ) (x : Fin (2 * r)) : Fin (2 * r) :=
  if h : x.1 < r then ⟨x.1 + r, by omega⟩ else ⟨x.1 - r, by omega⟩

/-- `rCrossingFun r` is an involution on `Fin (2 * r)`. -/
theorem rCrossingFun_involutive (r : ℕ) : Function.Involutive (rCrossingFun r) := by
  intro x
  unfold rCrossingFun
  split_ifs with h1 h2 h2
  · simp only at h2; omega
  · ext; simp
  · ext; dsimp only; omega
  · simp only at h2; omega

/-- The opener count of `rCrossingFun r` equals `r`. -/
theorem rCrossingFun_card_openers (r : ℕ) :
    (Finset.univ.filter fun x : Fin (2 * r) ↦ x < rCrossingFun r x).card = r := by
  let f : Fin r → Fin (2 * r) := fun i ↦ ⟨i.1, by omega⟩
  have heq : (Finset.univ.filter fun x : Fin (2 * r) ↦ x < rCrossingFun r x) =
      (Finset.univ : Finset (Fin r)).image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Fin.ext_iff, f, rCrossingFun, Fin.lt_def]
    constructor
    · intro hlt
      split_ifs at hlt with hxr
      · exact ⟨⟨x.1, hxr⟩, rfl⟩
      · dsimp only at hlt; omega
    · rintro ⟨i, hi⟩
      have hxr : x.1 < r := hi ▸ i.2
      simp only [hxr, ↓reduceDIte]
      omega
  have hinj : Function.Injective f := fun a b h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
  rw [heq, Finset.card_image_of_injective (Finset.univ : Finset (Fin r)) hinj, Finset.card_fin]

/-- Parametric $r$-crossing linear chord diagram on `2 * r` endpoints with chords
`{(i, i + r) | 0 ≤ i < r}`. -/
def rCrossingDiagram (r : ℕ) : PartialMatching (2 * r) r where
  val := (rCrossingFun_involutive r).toPerm (rCrossingFun r)
  involutive := rCrossingFun_involutive r
  card_openers := by
    have hcoe : (((rCrossingFun_involutive r).toPerm (rCrossingFun r) : Equiv.Perm (Fin (2 * r))) :
        Fin (2 * r) → Fin (2 * r)) = rCrossingFun r :=
      Function.Involutive.coe_toPerm (rCrossingFun_involutive r)
    rw [hcoe]
    exact rCrossingFun_card_openers r

/-- Membership characterization for `(rCrossingDiagram r).arcs`. -/
theorem mem_arcs_rCrossingDiagram_iff (r : ℕ) (c : Fin (2 * r) × Fin (2 * r)) :
    c ∈ (rCrossingDiagram r).arcs ↔ c.1.1 < r ∧ c.2.1 = c.1.1 + r := by
  rw [mem_arcs_iff_lt_val]
  have hcoe : ((rCrossingDiagram r).val : Fin (2 * r) → Fin (2 * r)) = rCrossingFun r :=
    Function.Involutive.coe_toPerm (rCrossingFun_involutive r)
  rw [hcoe]
  unfold rCrossingFun
  simp only [Fin.lt_def, Fin.ext_iff]
  split_ifs with h
  · exact ⟨fun ⟨_, heq⟩ ↦ ⟨h, heq.symm⟩, fun ⟨_, heq⟩ ↦ ⟨by omega, heq.symm⟩⟩
  · have hlt_r : c.1.1 < 2 * r := c.1.2
    exact ⟨fun ⟨hlt, heq⟩ ↦ by dsimp only at heq; omega, fun ⟨hlt, _⟩ ↦ (h hlt).elim⟩

/-- The chord set of `rCrossingDiagram r` forms an $r$-crossing for every `r : ℕ`. -/
theorem isKCrossing_rCrossingDiagram (r : ℕ) :
    IsKCrossing r (rCrossingDiagram r).arcs := by
  rw [isKCrossing_def]
  refine ⟨(rCrossingDiagram r).card_arcs_eq, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
  obtain ⟨hl₁, hr₁⟩ := (mem_arcs_rCrossingDiagram_iff r c₁).mp hc₁
  obtain ⟨hl₂, hr₂⟩ := (mem_arcs_rCrossingDiagram_iff r c₂).mp hc₂
  have hfst_ne : c₁.1.1 ≠ c₂.1.1 :=
    Fin.val_ne_of_ne (fst_ne_fst_of_mem_arcs_ne hc₁ hc₂ hne)
  rw [areCrossing_def]
  rcases lt_or_gt_of_ne hfst_ne with hlt | hgt
  · left
    refine ⟨Fin.lt_def.mpr hlt, Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · right
    refine ⟨Fin.lt_def.mpr hgt, Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- The intersection graph of `rCrossingDiagram r` is isomorphic to `completeGraph (Fin r)`. -/
def intersectionGraph_rCrossingDiagram_iso (r : ℕ) :
    intersectionGraph (rCrossingDiagram r) ≃g completeGraph (Fin r) where
  toFun c := ⟨c.1.1.1, ((mem_arcs_rCrossingDiagram_iff r c.1).mp c.2).1⟩
  invFun i :=
    ⟨(⟨i.1, by omega⟩, ⟨i.1 + r, by omega⟩),
      (mem_arcs_rCrossingDiagram_iff r _).mpr ⟨i.2, rfl⟩⟩
  left_inv c := by
    obtain ⟨⟨u, v⟩, hc⟩ := c
    have hmem := (mem_arcs_rCrossingDiagram_iff r (u, v)).mp hc
    exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hmem.2.symm))
  right_inv i := Fin.ext rfl
  map_rel_iff' {c₁ c₂} := by
    simp only [Equiv.coe_fn_mk, top_adj, ne_eq, Fin.ext_iff, intersectionGraph_adj]
    constructor
    · intro hne_fst
      have hne : c₁.1 ≠ c₂.1 :=
        fun h ↦ hne_fst (congrArg (fun p : Fin (2 * r) × Fin (2 * r) ↦ p.1.1) h)
      exact (isKCrossing_rCrossingDiagram r).2 c₁.1 c₁.2 c₂.1 c₂.2 hne
    · intro hcr heq
      exact (not_areCrossing_self c₁.1) (by
        have hc_eq : c₁.1 = c₂.1 := by
          have h1 := ((mem_arcs_rCrossingDiagram_iff r c₁.1).mp c₁.2).2
          have h2 := ((mem_arcs_rCrossingDiagram_iff r c₂.1).mp c₂.2).2
          exact Prod.ext (Fin.ext heq) (Fin.ext (h1.trans (by omega)))
        rwa [← hc_eq] at hcr)

private theorem modTwoRank_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) :
    modTwoRank G₁ = modTwoRank G₂ := by
  classical
  have hadj : G₁.adjMatrix (ZMod 2) =
      (G₂.adjMatrix (ZMod 2)).submatrix f.toEquiv f.toEquiv := by
    ext x y
    simp only [Matrix.submatrix_apply, RelIso.coe_fn_toEquiv, SimpleGraph.adjMatrix_apply]
    by_cases h : G₁.Adj x y
    · have h' : G₂.Adj (f x) (f y) := f.map_rel_iff.mpr h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ G₂.Adj (f x) (f y) := fun hc ↦ h (f.map_rel_iff.mp hc)
      simp only [h, h', ↓reduceIte]
  rw [modTwoRank_def, modTwoRank_def, hadj, Matrix.rank_submatrix]

/-- The genus of `rCrossingDiagram r` equals half the $\mathbb{F}_2$-adjacency rank of
`completeGraph (Fin r)`. -/
theorem genus_rCrossingDiagram (r : ℕ) :
    genus (rCrossingDiagram r) = modTwoRank (completeGraph (Fin r)) / 2 := by
  rw [genus_def, modTwoRank_congr (intersectionGraph_rCrossingDiagram_iso r)]

/-- Sharpness witness for `r_sub_one_le_numPseudoknotsSeg_of_isKCrossing` for all `r : ℕ`:
`rCrossingDiagram r` contains an $r$-crossing and satisfies
`numPseudoknotsSeg (rCrossingDiagram r) = r - 1`. -/
theorem numPseudoknotsSeg_rCrossingDiagram (r : ℕ) :
    numPseudoknotsSeg (rCrossingDiagram r) = r - 1 := by
  classical
  set D := rCrossingDiagram r
  have hcr := isKCrossing_rCrossingDiagram r
  have hsingleton : ∀ S ∈ (segmentPartition D).parts, S.card = 1 := by
    intro S hS
    have hSeg := (isUnobstructedNesting_def D S).mp
      (((isSegment_def D S).mp (mem_segmentPartition_iff.mp hS)).1)
    refine Finset.card_eq_one.mpr ?_
    obtain ⟨c₀, hc₀⟩ := hSeg.1
    refine ⟨c₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hc₀, fun c hc ↦ ?_⟩⟩
    by_contra hne
    exact not_areNesting_of_areCrossing
      (hcr.2 c (hSeg.2.1 hc) c₀ (hSeg.2.1 hc₀) hne)
      (hSeg.2.2.1 c hc c₀ hc₀ hne)
  have hparts_card : (segmentPartition D).parts.card = r := by
    have hsum := (segmentPartition D).sum_card_parts
    simp only [Finset.sum_congr rfl hsingleton, Finset.sum_const, smul_eq_mul, mul_one,
      D.card_arcs_eq] at hsum
    exact hsum
  have hlb_all : ∀ C : Finset (segmentPartition D).parts,
      (segmentGraph D).IsVertexCover (C : Set (segmentPartition D).parts) →
      r - 1 ≤ C.card := by
    intro C hC
    have hnot_le_one : (Finset.univ \ C).card ≤ 1 := by
      refine Finset.card_le_one_iff.mpr fun {S₁ S₂} hS₁ hS₂ ↦ ?_
      by_contra hne
      obtain ⟨_, hS₁C⟩ := Finset.mem_sdiff.mp hS₁
      obtain ⟨_, hS₂C⟩ := Finset.mem_sdiff.mp hS₂
      obtain ⟨c₁, hc₁⟩ := ((isUnobstructedNesting_def D S₁.1).mp
        (((isSegment_def D S₁.1).mp (mem_segmentPartition_iff.mp S₁.2)).1)).1
      obtain ⟨c₂, hc₂⟩ := ((isUnobstructedNesting_def D S₂.1).mp
        (((isSegment_def D S₂.1).mp (mem_segmentPartition_iff.mp S₂.2)).1)).1
      have hc_ne : c₁ ≠ c₂ := fun h ↦
        Finset.disjoint_left.mp
          ((segmentPartition D).disjoint S₁.2 S₂.2 (Subtype.coe_ne_coe.mpr hne))
          hc₁ (h ▸ hc₂)
      have hadj : (segmentGraph D).Adj S₁ S₂ :=
        ⟨hne, c₁, hc₁, c₂, hc₂,
          hcr.2 c₁ ((segmentPartition D).le S₁.2 hc₁) c₂ ((segmentPartition D).le S₂.2 hc₂) hc_ne⟩
      rcases hC hadj with h1 | h2
      · exact hS₁C h1
      · exact hS₂C h2
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    rw [Finset.card_univ, Fintype.card_coe, hparts_card] at hsum
    omega
  by_cases hr0 : r = 0
  · subst hr0
    rw [numPseudoknotsSeg_def]
    refine minCardMinWeightVertexCoverNum_eq_of_witness (segmentGraph D) segmentWeight ∅ 0 0
      (fun S _ _ ↦ by
        have h0 : (segmentPartition D).parts = ∅ := Finset.card_eq_zero.mp hparts_card
        exact absurd (h0 ▸ S.2) (Finset.notMem_empty S.1))
      (by simp [vertexSetWeight_def]) Finset.card_empty
      (fun _ _ ↦ Nat.zero_le _) (fun _ _ _ ↦ Nat.zero_le _)
  · have hne_parts : (Finset.univ : Finset (segmentPartition D).parts).Nonempty := by
      rw [← Finset.card_pos, Finset.card_univ, Fintype.card_coe, hparts_card]
      exact Nat.pos_of_ne_zero hr0
    obtain ⟨S₀, _⟩ := hne_parts
    let C₀ : Finset (segmentPartition D).parts := Finset.univ.erase S₀
    have hC₀_card : C₀.card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ S₀), Finset.card_univ, Fintype.card_coe,
        hparts_card]
    have hC₀_vc : (segmentGraph D).IsVertexCover (C₀ : Set (segmentPartition D).parts) := by
      intro U V hadj
      by_cases hU : U = S₀
      · right
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hV ↦ hadj.ne (hU.trans hV.symm),
          Finset.mem_univ V⟩)
      · left
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hU, Finset.mem_univ U⟩)
    have hC₀_wt : vertexSetWeight segmentWeight C₀ = r - 1 := by
      have hsum : ∑ S ∈ C₀, segmentWeight S = ∑ _ ∈ C₀, 1 :=
        Finset.sum_congr rfl fun S _ ↦ by rw [segmentWeight_def]; exact hsingleton S.1 S.2
      rw [vertexSetWeight_def, hsum, Finset.sum_const, smul_eq_mul, mul_one, hC₀_card]
    have hlb_wt : ∀ C : Finset (segmentPartition D).parts,
        (segmentGraph D).IsVertexCover (C : Set (segmentPartition D).parts) →
        r - 1 ≤ vertexSetWeight segmentWeight C := by
      intro C hC
      refine (hlb_all C hC).trans ?_
      simpa [vertexSetWeight_def] using
        Finset.sum_le_sum fun S (_ : S ∈ C) ↦ one_le_segmentWeight S
    rw [numPseudoknotsSeg_def]
    exact minCardMinWeightVertexCoverNum_eq_of_witness (segmentGraph D) segmentWeight C₀ (r - 1)
      (r - 1) hC₀_vc hC₀_wt hC₀_card hlb_wt (fun C hC _ ↦ hlb_all C hC)

/-- Explicit refutation of the Section 2.4 remark (`Modeling_RNA_arxiv1.tex`, line 301)
claiming that an $r$-crossing implies at least $r$ pseudoknots under the segment graph
method: `rCrossingDiagram 2` (and `rCrossingDiagram r` for every `r ≥ 1`) contains an
$r$-crossing while `numPseudoknotsSeg (rCrossingDiagram r) = r - 1 < r`. -/
theorem not_forall_isKCrossing_le_numPseudoknotsSeg :
    ¬ ∀ {n b r : ℕ} (D : PartialMatching n b) (S : Finset (Fin n × Fin n)),
      1 ≤ r → S ⊆ D.arcs → IsKCrossing r S → r ≤ numPseudoknotsSeg D := by
  intro h
  have hle := h (rCrossingDiagram 2) (rCrossingDiagram 2).arcs (by decide) Subset.rfl
    (isKCrossing_rCrossingDiagram 2)
  rw [numPseudoknotsSeg_rCrossingDiagram] at hle
  omega

end RCrossingLowerBound

end Papers.arxiv_2512_19939
