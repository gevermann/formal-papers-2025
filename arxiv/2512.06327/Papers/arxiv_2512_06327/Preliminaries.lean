module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsen Galstyan, Alexey Tuzhilin, "Curves in
   hyperspaces obtained by intersection of $r$-neighborhoods with a fixed subset",
   arXiv:2512.06327, https://arxiv.org/abs/2512.06327. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.FermatSteiner.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.MetricSpace.Thickening

import TauCeti.Topology.MetricSpace.Thickening

/-!
# Preliminaries on Segments, Thickenings, Rays, and the Hausdorff Hyperspace

This module formalizes under standard Lean axioms the foundational definitions, geometric lemmas,
sharpness counterexamples, and Hausdorff hyperspace infrastructure from Section 2.1 and the opening
of Section 2.2 of Galstyan and Tuzhilin, *Curves in hyperspaces obtained by intersection of
$r$-neighborhoods with a fixed subset* (`arXiv:2512.06327`, `sn-article.tex` lines 101–333):

- **Half-open and closed/open segments**: definitions `halfOpenSegmentLeft` for $(a, b]$ and
  `halfOpenSegmentRight` for $[a, b)$ alongside Mathlib's `openSegment ℝ a b` and `segment ℝ a b`,
  with affine-parameter characterizations and the accessibility lemma
  (`halfOpenSegmentRight_subset_interior`) in any real topological vector space.
- **Frontiers and segment intersections**: nonemptiness of the frontier of any nonempty proper
  subset of a connected space (`frontier_nonempty_of_nonempty_ne_univ`) and intersection of closed
  segments with set frontiers in real normed spaces (`segment_inter_frontier_nonempty`).
- **Point-to-set distances and $r$-neighborhoods**: infimum characterizations, continuity, and empty
  values for `Metric.infEDist`, `Metric.infDist`, `Metric.cthickening`, and `Metric.thickening`,
  the subspace counterexample `InvNatWithNegOne` showing strict inclusion
  `⋃ a ∈ A, Metric.closedBall a 1 ⊂ Metric.cthickening 1 A` and failure of iterated-radius
  equality `Metric.cthickening 1 (Metric.cthickening 1 {-1}) ≠ Metric.cthickening 2 {-1}` in general
  metric spaces, union-of-balls and openness of `Metric.thickening`, convexity of thickenings and
  closures, homothety proof that `Metric.thickening r A = interior (Metric.cthickening r A)` for
  arbitrary (not necessarily compact) nonempty convex sets `A` in real normed spaces, and iterated
  closed-thickening inclusion and normed-space additivity.
- **Rays in convex sets**: closed rays `closedRay`, unbounded growth of `Metric.infDist` along rays
  leaving a convex set (`not_lineMap_Ici_subset_cthickening`, `not_closedRay_subset_cthickening`,
  `closedRay_subset_of_subset_cthickening`), invariance of asymptotic norm divergence and unit
  direction under origin shifts (`tendsto_norm_sub_and_unit_of_tendsto`), and stability of
  codirected rays inside convex and closed convex sets
  (`closedRay_subset_of_mem_halfOpenSegmentRight`, `closedRay_subset_of_isClosed`,
  `closedRay_subset_of_isClosed_of_mem_segment`).
- **Hausdorff hyperspace and decreasing compact families**: the hyperspace `Hyperspace X` of
  nonempty subsets of `X` endowed with `PseudoEMetricSpace` via `Metric.hausdorffEDist`, the
  infimum characterization `hausdorffEDist_eq_sInf_cthickening`, Hausdorff convergence of antitone
  sequences of nonempty subsets inside a compact envelope (`iInter_closure_nonempty_of_antitone`,
  `tendsto_hausdorffEDist_iInter_closure`, `tendsto_hyperspace_iInter_closure`), and the
  parameterized intersection family `thickeningInter A B r = Metric.cthickening r A ∩ B` together
  with `thickeningInterHyperspace`.

## Main declarations

- `halfOpenSegmentLeft`, `halfOpenSegmentLeft_def`, `mem_halfOpenSegmentLeft`,
  `halfOpenSegmentRight`, `halfOpenSegmentRight_def`, `mem_halfOpenSegmentRight`,
  `mem_openSegment_iff_Ioo`, `mem_segment_iff_Icc`, `halfOpenSegmentRight_subset_interior`
- `frontier_nonempty_of_nonempty_ne_univ`, `segment_inter_frontier_nonempty`
- `infDist_eq_sInf_image`, `infEDist_empty_eq_top`, `continuous_infDist_pt_set`,
  `cthickening_eq_setOf_infDist_le`, `thickening_eq_setOf_infDist_lt`,
  `cthickening_and_thickening_empty`, `cthickening_isClosed_and_zero`,
  `biUnion_closedBall_subset_cthickening`
- `invNatWithNegOneSet`, `InvNatWithNegOne`, `invNatSubset`, `negOnePoint`, `invNatPoint`,
  `negOneSingleton`, `biUnion_closedBall_ssubset_cthickening_invNatSubset`,
  `cthickening_cthickening_negOneSingleton_ne`
- `thickening_eq_biUnion_ball_set`, `isOpen_thickening_set`, `convex_thickening`,
  `convex_cthickening`, `convex_closure_of_convex`, `thickening_eq_interior_cthickening`,
  `cthickening_cthickening_subset_add`, `cthickening_cthickening_eq_add`
- `closedRay`, `closedRay_def`, `mem_closedRay`, `not_lineMap_Ici_subset_cthickening`,
  `not_closedRay_subset_cthickening`, `closedRay_subset_of_subset_cthickening`,
  `tendsto_norm_sub_and_unit_of_tendsto`, `closedRay_subset_of_mem_halfOpenSegmentRight`,
  `closedRay_subset_of_isClosed`, `closedRay_subset_of_isClosed_of_mem_segment`
- `Hyperspace`, `Hyperspace_def`, `Hyperspace.mk`, `Hyperspace.carrier`, `Hyperspace.ext`,
  `Hyperspace.edist_eq`, `Hyperspace.tendsto_nhds_iff`,
  `hausdorffEDist_le_ofReal_iff_subset_cthickening`, `hausdorffEDist_eq_sInf_cthickening`,
  `iInter_closure_nonempty_of_antitone`, `tendsto_hausdorffEDist_iInter_closure`,
  `iInter_closure_nonempty_and_tendsto_hausdorffEDist`, `tendsto_hyperspace_iInter_closure`
- `thickeningInter`, `thickeningInter_def`, `mem_thickeningInter`, `thickening_inter_nonempty`,
  `thickeningInter_nonempty`, `thickeningInter_mono`, `isClosed_thickeningInter`,
  `thickeningInter_isCompact`, `thickeningInter_convex`, `thickeningInterHyperspace`

## Source correspondence

In `sn-article.tex` (Section 2.1 `\label{Definitions}`, lines
101–328, and Section 2.2 `\label{Main}`, lines 330–333):
- Segment notations (lines 103–109): `halfOpenSegmentLeft`, `halfOpenSegmentRight`,
  `mem_openSegment_iff_Ioo`, `mem_segment_iff_Icc`.
- `\label{lem:Access}`: `halfOpenSegmentRight_subset_interior`.
- `\label{lem:top}`: `frontier_nonempty_of_nonempty_ne_univ`.
- `\label{light}`: `segment_inter_frontier_nonempty`.
- `\label{dfn:one}` and Remark (line 156): `infDist_eq_sInf_image`, `infEDist_empty_eq_top`,
  `continuous_infDist_pt_set`.
- `\label{dfn:balls}` and `\label{rk:2}`: `cthickening_eq_setOf_infDist_le`,
  `thickening_eq_setOf_infDist_lt`, `cthickening_and_thickening_empty`.
- `\label{lem:Closed}`: `cthickening_isClosed_and_zero`.
- Remark (line 185): `biUnion_closedBall_subset_cthickening`, `InvNatWithNegOne`, `invNatSubset`,
  `biUnion_closedBall_ssubset_cthickening_invNatSubset`.
- `\label{lem:Union}` and `\label{lem:Opened}`: `thickening_eq_biUnion_ball_set`,
  `isOpen_thickening_set`.
- `\label{lem:Opened_in_Closed}`: `thickening_eq_interior_cthickening`.
- `\label{lem:convexity}` and `\label{cor:closed_conv}`: `convex_thickening`, `convex_cthickening`,
  `convex_closure_of_convex`.
- `\label{sum_0}`, Remark (line 250), and `\label{sum_1}`: `cthickening_cthickening_subset_add`,
  `negOneSingleton`, `cthickening_cthickening_negOneSingleton_ne`, `cthickening_cthickening_eq_add`.
- `\label{as:ray}`: `not_lineMap_Ici_subset_cthickening`, `not_closedRay_subset_cthickening`,
  `closedRay_subset_of_subset_cthickening`.
- `\label{lem_invar}`: `tendsto_norm_sub_and_unit_of_tendsto`.
- `\label{two_abz}`: `closedRay_subset_of_mem_halfOpenSegmentRight`,
  `closedRay_subset_of_isClosed`, `closedRay_subset_of_isClosed_of_mem_segment`.
- `\label{distance_H}`: `Hyperspace`, `hausdorffEDist_le_ofReal_iff_subset_cthickening`,
  `hausdorffEDist_eq_sInf_cthickening`.
- `\label{Select}`: `iInter_closure_nonempty_of_antitone`,
  `tendsto_hausdorffEDist_iInter_closure`, `iInter_closure_nonempty_and_tendsto_hausdorffEDist`,
  `tendsto_hyperspace_iInter_closure`.
- Opening of `\label{Main}` (lines 330–333): `thickeningInter`, `thickeningInter_nonempty`,
  `thickeningInter_mono`, `thickeningInter_isCompact`, `thickeningInter_convex`,
  `thickeningInterHyperspace`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric PaperLib Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2512_06327

/-! ### Segments and the Accessibility Lemma -/

section Segments

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The left-open, right-closed segment `(a, b] = {(1 - t) • a + t • b | t ∈ (0, 1]}` in a real
vector space. -/
def halfOpenSegmentLeft (a b : X) : Set X :=
  (fun t : ℝ ↦ (1 - t) • a + t • b) '' Set.Ioc 0 1

/-- Definitional unfolding of `halfOpenSegmentLeft`. -/
theorem halfOpenSegmentLeft_def (a b : X) :
    halfOpenSegmentLeft a b = (fun t : ℝ ↦ (1 - t) • a + t • b) '' Set.Ioc 0 1 :=
  rfl

/-- The left-closed, right-open segment `[a, b) = {(1 - t) • a + t • b | t ∈ [0, 1)}` in a real
vector space. -/
def halfOpenSegmentRight (a b : X) : Set X :=
  (fun t : ℝ ↦ (1 - t) • a + t • b) '' Set.Ico 0 1

/-- Definitional unfolding of `halfOpenSegmentRight`. -/
theorem halfOpenSegmentRight_def (a b : X) :
    halfOpenSegmentRight a b = (fun t : ℝ ↦ (1 - t) • a + t • b) '' Set.Ico 0 1 :=
  rfl

@[simp, grind =]
theorem mem_halfOpenSegmentLeft {x a b : X} :
    x ∈ halfOpenSegmentLeft a b ↔ ∃ t ∈ Set.Ioc (0 : ℝ) 1, (1 - t) • a + t • b = x :=
  Iff.rfl

@[simp, grind =]
theorem mem_halfOpenSegmentRight {x a b : X} :
    x ∈ halfOpenSegmentRight a b ↔ ∃ t ∈ Set.Ico (0 : ℝ) 1, (1 - t) • a + t • b = x :=
  Iff.rfl

/-- Membership characterization of `openSegment ℝ a b` in terms of `t ∈ (0, 1)`. -/
theorem mem_openSegment_iff_Ioo {x a b : X} :
    x ∈ openSegment ℝ a b ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • a + t • b = x := by
  rw [openSegment_eq_image ℝ a b]
  rfl

/-- Membership characterization of `segment ℝ a b` in terms of `t ∈ [0, 1]`. -/
theorem mem_segment_iff_Icc {x a b : X} :
    x ∈ segment ℝ a b ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b = x := by
  rw [segment_eq_image ℝ a b]
  rfl

/-- The left endpoint `a` belongs to `[a, b)`. -/
theorem left_mem_halfOpenSegmentRight (a b : X) : a ∈ halfOpenSegmentRight a b :=
  ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp⟩

/-- The right endpoint `b` belongs to `(a, b]`. -/
theorem right_mem_halfOpenSegmentLeft (a b : X) : b ∈ halfOpenSegmentLeft a b :=
  ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp⟩

/-- Reversing endpoints exchanges `(a, b]` and `[b, a)`. -/
theorem halfOpenSegmentLeft_symm (a b : X) :
    halfOpenSegmentLeft a b = halfOpenSegmentRight b a := by
  ext x
  simp only [mem_halfOpenSegmentLeft, mem_halfOpenSegmentRight]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - t, ⟨sub_nonneg.mpr ht1, sub_lt_self 1 ht0⟩, ?_⟩
    rw [sub_sub_cancel, add_comm]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨1 - t, ⟨sub_pos.mpr ht1, sub_le_self 1 ht0⟩, ?_⟩
    rw [sub_sub_cancel, add_comm]

/-- The open segment `(a, b)` is contained in `(a, b]`. -/
theorem openSegment_subset_halfOpenSegmentLeft (a b : X) :
    openSegment ℝ a b ⊆ halfOpenSegmentLeft a b := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_openSegment_iff_Ioo.mp hx
  exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩

/-- The open segment `(a, b)` is contained in `[a, b)`. -/
theorem openSegment_subset_halfOpenSegmentRight (a b : X) :
    openSegment ℝ a b ⊆ halfOpenSegmentRight a b := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_openSegment_iff_Ioo.mp hx
  exact ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩

/-- The half-open segment `(a, b]` is contained in `[a, b]`. -/
theorem halfOpenSegmentLeft_subset_segment (a b : X) :
    halfOpenSegmentLeft a b ⊆ segment ℝ a b := by
  intro x ⟨t, ht, htx⟩
  exact mem_segment_iff_Icc.mpr ⟨t, ⟨ht.1.le, ht.2⟩, htx⟩

/-- The half-open segment `[a, b)` is contained in `[a, b]`. -/
theorem halfOpenSegmentRight_subset_segment (a b : X) :
    halfOpenSegmentRight a b ⊆ segment ℝ a b := by
  intro x ⟨t, ht, htx⟩
  exact mem_segment_iff_Icc.mpr ⟨t, ⟨ht.1, ht.2.le⟩, htx⟩

/-- Decomposition of the closed segment `[a, b]` as `[a, b) ∪ {b}`. -/
theorem insert_right_halfOpenSegmentRight (a b : X) :
    insert b (halfOpenSegmentRight a b) = segment ℝ a b := by
  ext x
  simp only [mem_insert_iff, mem_halfOpenSegmentRight, mem_segment_iff_Icc]
  constructor
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    · exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rcases ht1.eq_or_lt with rfl | hlt
    · left
      simp
    · exact Or.inr ⟨t, ⟨ht0, hlt⟩, rfl⟩

end Segments

section Accessibility

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [ContinuousAdd X] [ContinuousSMul ℝ X]

/-- **Accessibility lemma**: in a real topological vector space, if `M` is convex, `x ∈ interior M`,
and `y ∈ closure M`, then the half-open segment `[x, y)` is contained in `interior M`. -/
theorem halfOpenSegmentRight_subset_interior {M : Set X} (hM : Convex ℝ M)
    {x y : X} (hx : x ∈ interior M) (hy : y ∈ closure M) :
    halfOpenSegmentRight x y ⊆ interior M := by
  have hneg : ContinuousNeg X :=
    ⟨((continuous_id' (X := X)).const_smul (-1 : ℝ)).congr fun x ↦ neg_one_smul ℝ x⟩
  have htop : IsTopologicalAddGroup X := {}
  rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
  exact hM.combo_interior_closure_mem_interior hx hy (sub_pos.mpr ht1) ht0 (sub_add_cancel 1 t)

end Accessibility

/-! ### Frontiers and Segment Intersections -/

section FrontierSegment

/-- In a connected topological space `X`, every nonempty proper subset `M` has nonempty
frontier. -/
theorem frontier_nonempty_of_nonempty_ne_univ {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {M : Set X} (hM_ne : M.Nonempty) (hM_ne_univ : M ≠ Set.univ) :
    (frontier M).Nonempty := by
  by_contra hfr
  rw [not_nonempty_iff_eq_empty] at hfr
  have hcl_eq : closure M = interior M := by
    rw [closure_eq_interior_union_frontier, hfr, union_empty]
  have hclopen : IsClopen M :=
    ⟨closure_subset_iff_isClosed.mp (hcl_eq.trans_subset interior_subset),
      subset_interior_iff_isOpen.mp (subset_closure.trans_eq hcl_eq)⟩
  rcases isClopen_iff.mp hclopen with rfl | rfl
  · exact hM_ne.ne_empty rfl
  · exact hM_ne_univ rfl

/-- In a real normed space `X`, if `a ∉ interior B` and `b ∈ closure B`, then the closed segment
`[a, b]` intersects `frontier B`. -/
theorem segment_inter_frontier_nonempty {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : Set X} {a b : X} (ha : a ∉ interior B) (hb : b ∈ closure B) :
    (segment ℝ a b ∩ frontier B).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  let I : Type := Set.Icc (0 : ℝ) 1
  have hI_conn : ConnectedSpace I :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  let g : I → X := fun t ↦ (1 - t.1) • a + t.1 • b
  have hg_cont : Continuous g := by fun_prop
  have hg_mem_seg (t : I) : g t ∈ segment ℝ a b :=
    mem_segment_iff_Icc.mpr ⟨t.1, t.2, rfl⟩
  let U : Set I := g ⁻¹' closure B
  have hU_eq : U = g ⁻¹' interior B := by
    ext t
    simp only [U, mem_preimage]
    refine ⟨fun hcl ↦ ?_, fun hint ↦ interior_subset_closure hint⟩
    by_contra hint
    have hfr : g t ∈ segment ℝ a b ∩ frontier B := ⟨hg_mem_seg t, hcl, hint⟩
    rw [hempty] at hfr
    exact hfr
  have hU_cl : IsClosed U := isClosed_closure.preimage hg_cont
  have hU_op : IsOpen U := hU_eq ▸ isOpen_interior.preimage hg_cont
  have h1_mem : (⟨1, zero_le_one, le_rfl⟩ : I) ∈ U := by
    change (1 - (1 : ℝ)) • a + (1 : ℝ) • b ∈ closure B
    simpa using hb
  have h0_notMem : (⟨0, le_rfl, zero_le_one⟩ : I) ∉ U := by
    rw [hU_eq]
    change (1 - (0 : ℝ)) • a + (0 : ℝ) • b ∉ interior B
    simpa using ha
  have hU_ne : U.Nonempty := ⟨⟨1, zero_le_one, le_rfl⟩, h1_mem⟩
  have hU_ne_univ : U ≠ Set.univ := fun huniv ↦ h0_notMem (huniv ▸ mem_univ _)
  obtain ⟨t, ht_cl, ht_int⟩ := frontier_nonempty_of_nonempty_ne_univ hU_ne hU_ne_univ
  exact ht_int (hU_op.interior_eq.symm ▸ hU_cl.closure_eq ▸ ht_cl)

end FrontierSegment

/-! ### Point-to-Set Distances and $r$-Neighborhoods -/

section MetricNeighborhoods

variable {X : Type*} [PseudoMetricSpace X]

/-- For a nonempty set `A`, the real point-to-set distance `Metric.infDist p A` equals the infimum
of `{dist p a | a ∈ A}`. -/
theorem infDist_eq_sInf_image {A : Set X} (hA : A.Nonempty) (p : X) :
    Metric.infDist p A = sInf ((dist p ·) '' A) :=
  ((Metric.isGLB_infDist hA).csInf_eq (hA.image _)).symm

/-- For the empty set, the extended point-to-set distance is `⊤`. -/
theorem infEDist_empty_eq_top (p : X) : Metric.infEDist p (∅ : Set X) = ⊤ :=
  Metric.infEDist_empty

/-- Continuity of the point-to-set distance `x ↦ Metric.infDist x A`. -/
theorem continuous_infDist_pt_set (A : Set X) : Continuous (fun x : X ↦ Metric.infDist x A) :=
  Metric.continuous_infDist_pt A

/-- For a nonempty set `A` and `0 ≤ r`, the closed `r`-neighborhood `Metric.cthickening r A`
consists precisely of points at distance at most `r` from `A`. -/
theorem cthickening_eq_setOf_infDist_le {A : Set X} (hA : A.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    Metric.cthickening r A = {p : X | Metric.infDist p A ≤ r} := by
  ext p
  exact TauCeti.mem_cthickening_iff_infDist_le hA hr

/-- For a nonempty set `A`, the open `r`-neighborhood `Metric.thickening r A` consists precisely of
points at distance strictly less than `r` from `A`. -/
theorem thickening_eq_setOf_infDist_lt {A : Set X} (hA : A.Nonempty) (r : ℝ) :
    Metric.thickening r A = {p : X | Metric.infDist p A < r} := by
  ext p
  exact Metric.mem_thickening_iff_infDist_lt hA

/-- Both the closed and open `r`-neighborhoods of the empty set are empty. -/
theorem cthickening_and_thickening_empty (r : ℝ) :
    Metric.cthickening r (∅ : Set X) = ∅ ∧ Metric.thickening r (∅ : Set X) = ∅ :=
  ⟨Metric.cthickening_empty r, Metric.thickening_empty r⟩

/-- The closed `r`-neighborhood `Metric.cthickening r A` is closed, and at radius `0` equals
`closure A`. -/
theorem cthickening_isClosed_and_zero (A : Set X) (r : ℝ) :
    IsClosed (Metric.cthickening r A) ∧ Metric.cthickening 0 A = closure A :=
  ⟨Metric.isClosed_cthickening, Metric.cthickening_zero A⟩

/-- The union of closed balls of radius `r` centered at points of `A` is contained in
`Metric.cthickening r A`. -/
theorem biUnion_closedBall_subset_cthickening (A : Set X) (r : ℝ) :
    (⋃ a ∈ A, Metric.closedBall a r) ⊆ Metric.cthickening r A :=
  iUnion₂_subset fun _ ha ↦ Metric.closedBall_subset_cthickening ha r

/-- The open `r`-neighborhood `Metric.thickening r A` equals the union of open balls of radius `r`
centered at points of `A`. -/
theorem thickening_eq_biUnion_ball_set (A : Set X) (r : ℝ) :
    Metric.thickening r A = ⋃ a ∈ A, Metric.ball a r :=
  Metric.thickening_eq_biUnion_ball

/-- Every open `r`-neighborhood `Metric.thickening r A` is an open set. -/
theorem isOpen_thickening_set (A : Set X) (r : ℝ) : IsOpen (Metric.thickening r A) :=
  Metric.isOpen_thickening

/-- Iterated closed thickenings in an arbitrary pseudometric space satisfy
`Metric.cthickening r (Metric.cthickening r' A) ⊆ Metric.cthickening (r + r') A` for `0 ≤ r, r'`. -/
theorem cthickening_cthickening_subset_add (A : Set X) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    Metric.cthickening r (Metric.cthickening r' A) ⊆ Metric.cthickening (r + r') A :=
  Metric.cthickening_cthickening_subset hr hr' A

end MetricNeighborhoods

/-! ### Metric Subspace Counterexamples on `{-1} ∪ {1 / (n + 1)}` -/

section SubspaceCounterexamples

/-- The subset `{-1} ∪ {1 / (n + 1) | n : ℕ}` of `ℝ`. -/
noncomputable def invNatWithNegOneSet : Set ℝ :=
  {-1} ∪ Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))

/-- Definitional unfolding of `invNatWithNegOneSet`. -/
theorem invNatWithNegOneSet_def :
    invNatWithNegOneSet = {-1} ∪ Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) :=
  rfl

/-- The metric space `{-1} ∪ {1 / (n + 1) | n : ℕ}` equipped with the subspace metric from `ℝ`. -/
abbrev InvNatWithNegOne : Type :=
  invNatWithNegOneSet

/-- The point `-1` in `InvNatWithNegOne`. -/
def negOnePoint : InvNatWithNegOne :=
  ⟨-1, Or.inl rfl⟩

/-- Definitional unfolding of `negOnePoint`. -/
theorem negOnePoint_def : (negOnePoint : ℝ) = -1 :=
  rfl

/-- The point `1 / (n + 1)` in `InvNatWithNegOne`. -/
noncomputable def invNatPoint (n : ℕ) : InvNatWithNegOne :=
  ⟨1 / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩

/-- Definitional unfolding of `invNatPoint`. -/
theorem invNatPoint_def (n : ℕ) : (invNatPoint n : ℝ) = 1 / ((n : ℝ) + 1) :=
  rfl

/-- The subset `A = {1 / (n + 1) | n : ℕ}` inside `InvNatWithNegOne`. -/
noncomputable def invNatSubset : Set InvNatWithNegOne :=
  Subtype.val ⁻¹' Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))

/-- Definitional unfolding of `invNatSubset`. -/
theorem invNatSubset_def :
    invNatSubset = Subtype.val ⁻¹' Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) :=
  rfl

/-- The singleton `{-1}` inside `InvNatWithNegOne`. -/
def negOneSingleton : Set InvNatWithNegOne :=
  {negOnePoint}

/-- Definitional unfolding of `negOneSingleton`. -/
theorem negOneSingleton_def : negOneSingleton = {negOnePoint} :=
  rfl

private lemma invNatPoint_mem_invNatSubset (n : ℕ) : invNatPoint n ∈ invNatSubset :=
  ⟨n, rfl⟩

private lemma negOnePoint_notMem_invNatSubset : negOnePoint ∉ invNatSubset := by
  rintro ⟨n, hn⟩
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  change 1 / ((n : ℝ) + 1) = -1 at hn
  linarith

private lemma dist_negOnePoint_invNatPoint (n : ℕ) :
    dist negOnePoint (invNatPoint n) = 1 + 1 / ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [Subtype.dist_eq, negOnePoint_def, invNatPoint_def, Real.dist_eq]
  have hneg : -1 - 1 / ((n : ℝ) + 1) < 0 := by linarith
  rw [abs_of_neg hneg]
  ring

/-- Counterexample in `InvNatWithNegOne`: for `A = invNatSubset`, the closed `1`-neighborhood
`Metric.cthickening 1 A` is the entire space `Set.univ`, whereas `⋃ a ∈ A, Metric.closedBall a 1`
equals `{negOnePoint}ᶜ` and is therefore a strict subset of `Metric.cthickening 1 A`. -/
theorem biUnion_closedBall_ssubset_cthickening_invNatSubset :
    Metric.cthickening 1 invNatSubset = Set.univ ∧
      (⋃ a ∈ invNatSubset, Metric.closedBall a 1) = {negOnePoint}ᶜ ∧
      (⋃ a ∈ invNatSubset, Metric.closedBall a 1) ⊂ Metric.cthickening 1 invNatSubset := by
  have hne : invNatSubset.Nonempty := ⟨invNatPoint 0, invNatPoint_mem_invNatSubset 0⟩
  have hcthick : Metric.cthickening 1 invNatSubset = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    rcases x.2 with hx | ⟨n, hn⟩
    · have hx_eq : x = negOnePoint := Subtype.ext hx
      rw [hx_eq, TauCeti.mem_cthickening_iff_infDist_le hne zero_le_one]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn_lt⟩ := exists_nat_one_div_lt hε
      calc
        Metric.infDist negOnePoint invNatSubset
            ≤ dist negOnePoint (invNatPoint n) :=
          Metric.infDist_le_dist_of_mem (invNatPoint_mem_invNatSubset n)
        _ = 1 + 1 / ((n : ℝ) + 1) := dist_negOnePoint_invNatPoint n
        _ ≤ 1 + ε := by linarith
    · exact Metric.self_subset_cthickening invNatSubset ⟨n, hn⟩
  have hunion : (⋃ a ∈ invNatSubset, Metric.closedBall a 1) = {negOnePoint}ᶜ := by
    ext x
    simp only [mem_iUnion, mem_closedBall, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨a, ⟨n, ha⟩, hdist⟩ rfl
      rw [Subtype.dist_eq, negOnePoint_def, ← ha, Real.dist_eq] at hdist
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hneg : -1 - 1 / ((n : ℝ) + 1) < 0 := by linarith
      rw [abs_of_neg hneg] at hdist
      linarith
    · intro hx_ne
      rcases x.2 with hx | ⟨n, hn⟩
      · exact False.elim (hx_ne (Subtype.ext hx))
      · refine ⟨x, ⟨n, hn⟩, ?_⟩
        simp
  refine ⟨hcthick, hunion, ?_⟩
  rw [hcthick, hunion, ssubset_iff_subset_ne]
  refine ⟨subset_univ _, fun h ↦ ?_⟩
  have hmem : negOnePoint ∈ ({negOnePoint}ᶜ : Set InvNatWithNegOne) := h ▸ mem_univ negOnePoint
  exact hmem rfl

/-- Counterexample in `InvNatWithNegOne`: for `A = {-1}`, `Metric.cthickening 1 A = A` and
`Metric.cthickening 1 (Metric.cthickening 1 A) = A`, whereas `Metric.cthickening 2 A = Set.univ`,
so `Metric.cthickening 1 (Metric.cthickening 1 A) ≠ Metric.cthickening (1 + 1) A`. -/
theorem cthickening_cthickening_negOneSingleton_ne :
    Metric.cthickening 1 negOneSingleton = negOneSingleton ∧
      Metric.cthickening 1 (Metric.cthickening 1 negOneSingleton) = negOneSingleton ∧
      Metric.cthickening 2 negOneSingleton = Set.univ ∧
      Metric.cthickening 1 (Metric.cthickening 1 negOneSingleton) ≠
        Metric.cthickening (1 + 1) negOneSingleton := by
  have h1 : Metric.cthickening 1 negOneSingleton = negOneSingleton := by
    rw [negOneSingleton_def, Metric.cthickening_singleton negOnePoint zero_le_one]
    ext x
    simp only [mem_closedBall, mem_singleton_iff]
    constructor
    · intro hdist
      rcases x.2 with hx | ⟨n, hn⟩
      · exact Subtype.ext hx
      · have hx_eq : x = invNatPoint n := Subtype.ext hn.symm
        rw [hx_eq, dist_comm, dist_negOnePoint_invNatPoint] at hdist
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    · rintro rfl
      simp
  have h11 : Metric.cthickening 1 (Metric.cthickening 1 negOneSingleton) = negOneSingleton := by
    rw [h1, h1]
  have h2 : Metric.cthickening 2 negOneSingleton = Set.univ := by
    rw [negOneSingleton_def, Metric.cthickening_singleton negOnePoint (by positivity)]
    refine eq_univ_of_forall fun x ↦ ?_
    rw [mem_closedBall]
    rcases x.2 with hx | ⟨n, hn⟩
    · have hx_eq : x = negOnePoint := Subtype.ext hx
      simp [hx_eq]
    · have hx_eq : x = invNatPoint n := Subtype.ext hn.symm
      rw [hx_eq, dist_comm, dist_negOnePoint_invNatPoint]
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
  refine ⟨h1, h11, h2, ?_⟩
  rw [h11, show (1 : ℝ) + 1 = 2 by norm_num, h2]
  intro heq
  have hp0 : invNatPoint 0 ∈ negOneSingleton := heq.symm ▸ mem_univ (invNatPoint 0)
  rw [negOneSingleton_def, mem_singleton_iff] at hp0
  have hval := congrArg Subtype.val hp0
  norm_num [invNatPoint_def, negOnePoint_def] at hval

end SubspaceCounterexamples

/-! ### Convexity and Interior of $r$-Neighborhoods in Normed Spaces -/

section NormedConvexNeighborhoods

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `A` is convex in a real normed space, then its open `r`-neighborhood `Metric.thickening r A`
is convex. -/
theorem convex_thickening {A : Set X} (hA : Convex ℝ A) (r : ℝ) :
    Convex ℝ (Metric.thickening r A) := by
  intro x hx y hy u v hu hv huv
  obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨b, hb, hyb⟩ := Metric.mem_thickening_iff.mp hy
  refine Metric.mem_thickening_iff.mpr ⟨u • a + v • b, hA ha hb hu hv huv, ?_⟩
  have hsub : (u • x + v • y) - (u • a + v • b) = u • (x - a) + v • (y - b) := by module
  calc
    dist (u • x + v • y) (u • a + v • b)
        = ‖u • (x - a) + v • (y - b)‖ := by rw [dist_eq_norm, hsub]
    _ ≤ ‖u • (x - a)‖ + ‖v • (y - b)‖ := norm_add_le _ _
    _ = u * dist x a + v * dist y b := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv,
          ← dist_eq_norm, ← dist_eq_norm]
    _ < u * r + v * r := by
        rcases hu.eq_or_lt with rfl | hu_pos
        · have hv1 : v = 1 := by linarith
          simp [hv1, hyb]
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxa hu_pos)
            (mul_le_mul_of_nonneg_left hyb.le hv)
    _ = r := by rw [← add_mul, huv, one_mul]

/-- If `A` is convex in a real normed space, then its closed `r`-neighborhood
`Metric.cthickening r A` is convex. -/
theorem convex_cthickening {A : Set X} (hA : Convex ℝ A) (r : ℝ) :
    Convex ℝ (Metric.cthickening r A) := by
  rw [Metric.cthickening_eq_iInter_thickening'' r A]
  exact convex_iInter fun ε ↦ convex_iInter fun _ ↦ convex_thickening hA ε

/-- In a real normed space, the closure of a convex set is convex. -/
theorem convex_closure_of_convex {A : Set X} (hA : Convex ℝ A) : Convex ℝ (closure A) := by
  rw [← Metric.cthickening_zero]
  exact convex_cthickening hA 0

/-- For any nonempty convex subset `A` of a real normed space `X` and any `0 < r`, the open
`r`-neighborhood `Metric.thickening r A` coincides with `interior (Metric.cthickening r A)`. -/
theorem thickening_eq_interior_cthickening {A : Set X} (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    {r : ℝ} (hr : 0 < r) :
    Metric.thickening r A = interior (Metric.cthickening r A) := by
  refine Subset.antisymm (Metric.thickening_subset_interior_cthickening r A) fun x hx ↦ ?_
  by_contra hx_not
  have hx_le : Metric.infDist x A ≤ r :=
    (TauCeti.mem_cthickening_iff_infDist_le hA_ne hr.le).mp (interior_subset hx)
  have hx_ge : r ≤ Metric.infDist x A :=
    not_lt.mp (hx_not ∘ (Metric.mem_thickening_iff_infDist_lt hA_ne).mpr)
  have hx_eq : Metric.infDist x A = r := le_antisymm hx_le hx_ge
  obtain ⟨s, hs_pos, hs_ball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
  obtain ⟨a, ha, hxa_lt⟩ := (Metric.infDist_lt_iff hA_ne).mp (hx_eq ▸ lt_add_of_pos_right r hs_pos)
  let d : ℝ := dist x a
  have hd_ge : r ≤ d := hx_eq ▸ Metric.infDist_le_dist_of_mem ha
  have hd_pos : 0 < d := hr.trans_le hd_ge
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hds_pos : 0 < d + s := add_pos hd_pos hs_pos
  have hds_ne : d + s ≠ 0 := hds_pos.ne'
  let y : X := x + (s / d) • (x - a)
  have hyx_dist : dist y x = s := by
    have hsub : y - x = (s / d) • (x - a) := by
      dsimp [y]
      abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hs_pos.le hd_pos.le),
      ← dist_eq_norm, div_mul_cancel₀ s hd_ne]
  have hy_mem : y ∈ Metric.cthickening r A :=
    interior_subset (hs_ball (Metric.mem_closedBall.mpr hyx_dist.le))
  have hy_inf : Metric.infDist y A ≤ r :=
    (TauCeti.mem_cthickening_iff_infDist_le hA_ne hr.le).mp hy_mem
  let β : ℝ := r * s / (2 * d)
  have hβ_pos : 0 < β := by positivity
  obtain ⟨b, hb, hyb_lt⟩ :=
    (Metric.infDist_lt_iff hA_ne).mp (hy_inf.trans_lt (lt_add_of_pos_right r hβ_pos))
  let k : ℝ := d / (d + s)
  have hk_pos : 0 < k := div_pos hd_pos hds_pos
  have hk_lt_one : k < 1 := (div_lt_one hds_pos).mpr (lt_add_of_pos_right d hs_pos)
  let c : X := (1 - k) • a + k • b
  have hc_mem : c ∈ A :=
    hA_conv ha hb (sub_nonneg.mpr hk_lt_one.le) hk_pos.le (sub_add_cancel 1 k)
  have hx_hom : (1 - k) • a + k • y = x := by
    dsimp [y]
    have hk_mul : k * (1 + s / d) = 1 := by
      dsimp [k]
      field_simp
    calc
      (1 - k) • a + k • (x + (s / d) • (x - a))
          = a + (k * (1 + s / d)) • (x - a) := by module
      _ = a + (1 : ℝ) • (x - a) := by rw [hk_mul]
      _ = x := by simp
  have hxc_sub : x - c = k • (y - b) := by
    rw [← hx_hom]
    dsimp [c]
    module
  have hxc_dist : dist x c = k * dist y b := by
    rw [dist_eq_norm, hxc_sub, norm_smul, Real.norm_of_nonneg hk_pos.le, ← dist_eq_norm]
  have hxc_lt : dist x c < r := by
    calc
      dist x c = k * dist y b := hxc_dist
      _ < k * (r + β) := mul_lt_mul_of_pos_left hyb_lt hk_pos
      _ = r * (2 * d + s) / (2 * (d + s)) := by
          dsimp [k, β]
          field_simp
      _ < r := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
  exact hxc_lt.not_ge (hx_eq ▸ Metric.infDist_le_dist_of_mem hc_mem)

/-- In a real normed space, iterated closed thickenings satisfy
`Metric.cthickening r (Metric.cthickening r' A) = Metric.cthickening (r + r') A` for `0 ≤ r, r'`. -/
theorem cthickening_cthickening_eq_add (A : Set X) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    Metric.cthickening r (Metric.cthickening r' A) = Metric.cthickening (r + r') A :=
  cthickening_cthickening hr hr' A

end NormedConvexNeighborhoods

/-! ### Rays in Convex Sets -/

section Rays

/-- The closed ray `{p + t • v | 0 ≤ t}` emitted from `p` in direction `v` in a real vector
space. -/
def closedRay {X : Type*} [AddCommGroup X] [Module ℝ X] (p v : X) : Set X :=
  (fun t : ℝ ↦ p + t • v) '' Set.Ici 0

/-- Definitional unfolding of `closedRay`. -/
theorem closedRay_def {X : Type*} [AddCommGroup X] [Module ℝ X] (p v : X) :
    closedRay p v = (fun t : ℝ ↦ p + t • v) '' Set.Ici 0 :=
  rfl

@[simp, grind =]
theorem mem_closedRay {X : Type*} [AddCommGroup X] [Module ℝ X] {y p v : X} :
    y ∈ closedRay p v ↔ ∃ t ≥ (0 : ℝ), p + t • v = y :=
  Iff.rfl

/-- The base point `p` belongs to `closedRay p v`. -/
theorem left_mem_closedRay {X : Type*} [AddCommGroup X] [Module ℝ X] (p v : X) :
    p ∈ closedRay p v :=
  ⟨0, le_rfl, by simp⟩

/-- Equivalence between the ray `closedRay p (x - p)` and `{(1 - t) • p + t • x | 0 ≤ t}`. -/
theorem closedRay_sub_eq_setOf_lineMap {X : Type*} [AddCommGroup X] [Module ℝ X] (p x : X) :
    closedRay p (x - p) = {y : X | ∃ t : ℝ, 0 ≤ t ∧ (1 - t) • p + t • x = y} := by
  ext y
  simp only [mem_closedRay, mem_ofPred_eq]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have heq : p + t • (x - p) = (1 - t) • p + t • x := by module
  rw [heq]

/-- Every closed ray `closedRay p v` in a real vector space is convex. -/
theorem convex_closedRay {X : Type*} [AddCommGroup X] [Module ℝ X] (p v : X) :
    Convex ℝ (closedRay p v) := by
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
  exact ⟨a * t₁ + b * t₂, add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂), by
    calc
      p + (a * t₁ + b * t₂) • v = (a + b) • p + (a * t₁ + b * t₂) • v := by rw [hab, one_smul]
      _ = a • (p + t₁ • v) + b • (p + t₂ • v) := by module⟩

section NormedRays

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Quantitative linear lower bound on `Metric.infDist` along the ray through `p ∈ A` and `x` for
a convex set `A` and parameter `1 ≤ k`. -/
theorem mul_infDist_le_infDist_lineMap {A : Set X} (hA : Convex ℝ A) {p : X} (hp : p ∈ A)
    (x : X) {k : ℝ} (hk : 1 ≤ k) :
    k * Metric.infDist x A ≤ Metric.infDist ((1 - k) • p + k • x) A := by
  have hA_ne : A.Nonempty := ⟨p, hp⟩
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hinv_nonneg : 0 ≤ k⁻¹ := inv_nonneg.mpr hk_pos.le
  have hinv_le : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  refine (Metric.le_infDist hA_ne).mpr fun b hb ↦ ?_
  let a : X := (1 - k⁻¹) • p + k⁻¹ • b
  have ha : a ∈ A :=
    hA hp hb (sub_nonneg.mpr hinv_le) hinv_nonneg (sub_add_cancel 1 k⁻¹)
  have hsub : x - a = k⁻¹ • (((1 - k) • p + k • x) - b) := by
    dsimp [a]
    rw [smul_sub, smul_add, smul_smul, smul_smul, mul_sub, mul_one, inv_mul_cancel₀ hk_ne,
      one_smul]
    module
  have hdist : dist x a = k⁻¹ * dist ((1 - k) • p + k • x) b := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hinv_nonneg, ← dist_eq_norm]
  calc
    k * Metric.infDist x A ≤ k * dist x a :=
      mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem ha) hk_pos.le
    _ = dist ((1 - k) • p + k • x) b := by
      rw [hdist, ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]

/-- If `A` is convex in a real normed space, `p ∈ A`, and `x ∉ closure A`, then for every `0 ≤ r`
the ray `{(1 - t) • p + t • x | 0 ≤ t}` is not contained in `Metric.cthickening r A`. -/
theorem not_lineMap_Ici_subset_cthickening {A : Set X} (hA : Convex ℝ A)
    {x p : X} (hx : x ∉ closure A) (hp : p ∈ A) {r : ℝ} (hr : 0 ≤ r) :
    ¬ ({y : X | ∃ t : ℝ, 0 ≤ t ∧ (1 - t) • p + t • x = y} ⊆ Metric.cthickening r A) := by
  intro hsub
  have hA_ne : A.Nonempty := ⟨p, hp⟩
  have hd_pos : 0 < Metric.infDist x A := (Metric.infDist_pos_iff_notMem_closure hA_ne).mp hx
  let k : ℝ := max 1 ((r + 1) / Metric.infDist x A)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk0 : 0 ≤ k := zero_le_one.trans hk1
  let yk : X := (1 - k) • p + k • x
  have hyk_mem : yk ∈ Metric.cthickening r A := hsub ⟨k, hk0, rfl⟩
  have hyk_le : Metric.infDist yk A ≤ r :=
    (TauCeti.mem_cthickening_iff_infDist_le hA_ne hr).mp hyk_mem
  have hyk_ge : k * Metric.infDist x A ≤ Metric.infDist yk A :=
    mul_infDist_le_infDist_lineMap hA hp x hk1
  have hk_mul : r + 1 ≤ k * Metric.infDist x A := by
    calc
      r + 1 = ((r + 1) / Metric.infDist x A) * Metric.infDist x A :=
        (div_mul_cancel₀ (r + 1) hd_pos.ne').symm
      _ ≤ k * Metric.infDist x A :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hd_pos.le
  linarith

/-- Direction-form restatement: if `A` is convex, `p ∈ A`, and `p + v ∉ closure A`, then
`closedRay p v` is not contained in `Metric.cthickening r A` for any `0 ≤ r`. -/
theorem not_closedRay_subset_cthickening {A : Set X} (hA : Convex ℝ A)
    {p v : X} (hp : p ∈ A) (hv : p + v ∉ closure A) {r : ℝ} (hr : 0 ≤ r) :
    ¬ (closedRay p v ⊆ Metric.cthickening r A) := by
  have hv_eq : (p + v) - p = v := add_sub_cancel_left p v
  rw [← hv_eq, closedRay_sub_eq_setOf_lineMap]
  exact not_lineMap_Ici_subset_cthickening hA hv hp hr

/-- If `S` is a closed convex subset of a real normed space, `p ∈ S`, `0 ≤ r`, and a ray
`closedRay p v` lies inside `Metric.cthickening r S`, then `closedRay p v ⊆ S`. -/
theorem closedRay_subset_of_subset_cthickening {S : Set X} (hS_cl : IsClosed S)
    (hS_conv : Convex ℝ S) {p v : X} (hp : p ∈ S) {r : ℝ} (hr : 0 ≤ r)
    (hsub : closedRay p v ⊆ Metric.cthickening r S) :
    closedRay p v ⊆ S := by
  intro q hq
  by_contra hqS
  obtain ⟨t₀, ht₀, rfl⟩ := hq
  have hq_cl : p + t₀ • v ∉ closure S := by rwa [hS_cl.closure_eq]
  refine not_lineMap_Ici_subset_cthickening hS_conv hq_cl hp hr fun w ⟨u, hu, hw⟩ ↦ hsub ?_
  refine ⟨u * t₀, mul_nonneg hu ht₀, ?_⟩
  rw [← hw]
  module

/-- **Invariance of asymptotic norm growth and direction**: if `‖x i - p‖ → ∞` and
`‖x i - p‖⁻¹ • (x i - p) → y` as `i → ∞` in a real normed space, then for every `q : X` we also
have `‖x i - q‖ → ∞` and `‖x i - q‖⁻¹ • (x i - q) → y`. -/
theorem tendsto_norm_sub_and_unit_of_tendsto {x : ℕ → X} {p y : X}
    (hnorm : Filter.Tendsto (fun i ↦ ‖x i - p‖) Filter.atTop Filter.atTop)
    (hdir : Filter.Tendsto (fun i ↦ ‖x i - p‖⁻¹ • (x i - p)) Filter.atTop (𝓝 y))
    (q : X) :
    Filter.Tendsto (fun i ↦ ‖x i - q‖) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun i ↦ ‖x i - q‖⁻¹ • (x i - q)) Filter.atTop (𝓝 y) := by
  let u : ℕ → X := fun i ↦ x i - p
  let w : X := q - p
  have huw_eq (i : ℕ) : x i - q = u i - w := by
    dsimp [u, w]
    abel
  have hnorm_q : Filter.Tendsto (fun i ↦ ‖x i - q‖) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun i ↦ ?_)
      (Filter.tendsto_atTop_add_const_right Filter.atTop (-‖w‖) hnorm)
    rw [huw_eq i]
    have htri := norm_sub_norm_le (u i) w
    linarith
  refine ⟨hnorm_q, ?_⟩
  have hinv_u : Filter.Tendsto (fun i ↦ ‖u i‖⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnorm
  have hw_div : Filter.Tendsto (fun i ↦ ‖w‖ * ‖u i‖⁻¹) Filter.atTop (𝓝 0) := by
    simpa using hinv_u.const_mul ‖w‖
  have hu_pos : ∀ᶠ i in Filter.atTop, 0 < ‖u i‖ := hnorm.eventually_gt_atTop 0
  have huq_pos : ∀ᶠ i in Filter.atTop, 0 < ‖u i - w‖ := by
    simpa only [huw_eq] using hnorm_q.eventually_gt_atTop 0
  have hratio : Filter.Tendsto (fun i ↦ ‖u i - w‖ / ‖u i‖) Filter.atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub hw_div)
      (by simpa using tendsto_const_nhds.add hw_div) ?_ ?_
    · filter_upwards [hu_pos] with i hi
      rw [div_eq_mul_inv, show 1 - ‖w‖ * ‖u i‖⁻¹ = (‖u i‖ - ‖w‖) * ‖u i‖⁻¹ by
        rw [sub_mul, mul_inv_cancel₀ hi.ne']]
      exact mul_le_mul_of_nonneg_right (norm_sub_norm_le (u i) w) (inv_nonneg.mpr hi.le)
    · filter_upwards [hu_pos] with i hi
      rw [div_eq_mul_inv, show 1 + ‖w‖ * ‖u i‖⁻¹ = (‖u i‖ + ‖w‖) * ‖u i‖⁻¹ by
        rw [add_mul, mul_inv_cancel₀ hi.ne']]
      exact mul_le_mul_of_nonneg_right (norm_sub_le (u i) w) (inv_nonneg.mpr hi.le)
  have hratio_inv : Filter.Tendsto (fun i ↦ ‖u i‖ / ‖u i - w‖) Filter.atTop (𝓝 1) := by
    simpa [inv_div] using hratio.inv₀ one_ne_zero
  have hw_smul : Filter.Tendsto (fun i ↦ ‖u i‖⁻¹ • w) Filter.atTop (𝓝 0) := by
    simpa using hinv_u.smul_const w
  have hdiff : Filter.Tendsto (fun i ↦ ‖u i‖⁻¹ • u i - ‖u i‖⁻¹ • w) Filter.atTop (𝓝 y) := by
    simpa using hdir.sub hw_smul
  have hprod :
      Filter.Tendsto
        (fun i ↦ (‖u i‖ / ‖u i - w‖) • (‖u i‖⁻¹ • u i - ‖u i‖⁻¹ • w))
        Filter.atTop (𝓝 y) := by
    simpa using hratio_inv.smul hdiff
  refine hprod.congr' ?_
  filter_upwards [hu_pos, huq_pos] with i hi hiq
  rw [huw_eq i, ← smul_sub, smul_smul]
  congr 1
  have hi_ne : ‖u i‖ ≠ 0 := hi.ne'
  have hiq_ne : ‖u i - w‖ ≠ 0 := hiq.ne'
  field_simp

/-- **Codirected ray stability on `[x, y)`**: if `A` is convex in a real normed space,
`closedRay x v ⊆ A`, `y ∈ A`, and `z ∈ halfOpenSegmentRight x y`, then `closedRay z v ⊆ A`. -/
theorem closedRay_subset_of_mem_halfOpenSegmentRight {A : Set X} (hA : Convex ℝ A)
    {x y z v : X} (hy : y ∈ A) (hray : closedRay x v ⊆ A)
    (hz : z ∈ halfOpenSegmentRight x y) :
    closedRay z v ⊆ A := by
  obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hz
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
  rintro p ⟨t, ht, rfl⟩
  let q : X := x + (t / (1 - u)) • v
  have hq : q ∈ A := hray ⟨t / (1 - u), div_nonneg ht h1u_pos.le, rfl⟩
  have hcomb : (1 - u) • q + u • y = ((1 - u) • x + u • y) + t • v := by
    dsimp [q]
    have hmul : (1 - u) * (t / (1 - u)) = t := mul_div_cancel₀ t h1u_pos.ne'
    calc
      (1 - u) • (x + (t / (1 - u)) • v) + u • y
          = ((1 - u) • x + u • y) + ((1 - u) * (t / (1 - u))) • v := by module
      _ = ((1 - u) • x + u • y) + t • v := by rw [hmul]
  dsimp only
  rw [← hcomb]
  exact hA hq hy h1u_pos.le hu0 (sub_add_cancel 1 u)

/-- **Codirected ray stability in closed convex sets**: if `A` is closed and convex in a real
normed space, `closedRay x v ⊆ A`, and `y ∈ A`, then `closedRay y v ⊆ A`. -/
theorem closedRay_subset_of_isClosed {A : Set X} (hA : Convex ℝ A) (hA_cl : IsClosed A)
    {x y v : X} (hy : y ∈ A) (hray : closedRay x v ⊆ A) :
    closedRay y v ⊆ A := by
  rintro p ⟨t, ht, rfl⟩
  let α : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let z : ℕ → X := fun n ↦ (1 - α n) • x + α n • y
  have hz_mem (n : ℕ) : z n ∈ halfOpenSegmentRight x y := by
    refine ⟨α n, ⟨?_, ?_⟩, rfl⟩
    · have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      dsimp [α]
      linarith
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      dsimp [α]
      linarith
  have hp_mem (n : ℕ) : z n + t • v ∈ A :=
    closedRay_subset_of_mem_halfOpenSegmentRight hA hy hray (hz_mem n) ⟨t, ht, rfl⟩
  have hinv_lim : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
    have hshift : Filter.Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun n ↦ ?_
    push_cast
    ring
  have hα_lim : Filter.Tendsto α Filter.atTop (𝓝 1) := by
    simpa [α] using tendsto_const_nhds.sub hinv_lim
  have hz_lim : Filter.Tendsto z Filter.atTop (𝓝 y) := by
    have h1 : Filter.Tendsto (fun n ↦ (1 - α n) • x) Filter.atTop (𝓝 ((1 - (1 : ℝ)) • x)) :=
      (tendsto_const_nhds.sub hα_lim).smul_const x
    have h2 : Filter.Tendsto (fun n ↦ α n • y) Filter.atTop (𝓝 ((1 : ℝ) • y)) :=
      hα_lim.smul_const y
    simpa [z] using h1.add h2
  exact hA_cl.mem_of_tendsto (hz_lim.add tendsto_const_nhds) (Eventually.of_forall hp_mem)

/-- **Codirected ray stability on `[x, y]` for closed convex sets**: if `A` is closed and convex
in a real normed space, `closedRay x v ⊆ A`, `y ∈ A`, and `z ∈ segment ℝ x y`, then
`closedRay z v ⊆ A`. -/
theorem closedRay_subset_of_isClosed_of_mem_segment {A : Set X} (hA : Convex ℝ A)
    (hA_cl : IsClosed A) {x y z v : X} (hy : y ∈ A) (hray : closedRay x v ⊆ A)
    (hz : z ∈ segment ℝ x y) :
    closedRay z v ⊆ A :=
  closedRay_subset_of_isClosed hA hA_cl
    (hA.segment_subset (hray (left_mem_closedRay x v)) hy hz) hray

end NormedRays

end Rays

/-! ### Hausdorff Hyperspace and Decreasing Compact Sequences -/

section Hyperspace

/-- The hyperspace $\mathcal{P}_0(X)$ of all nonempty subsets of `X`. -/
def Hyperspace (X : Type*) : Type _ :=
  { s : Set X // s.Nonempty }

/-- Definitional unfolding of `Hyperspace`. -/
theorem Hyperspace_def (X : Type*) : Hyperspace X = { s : Set X // s.Nonempty } :=
  rfl

namespace Hyperspace

/-- Construct an element of `Hyperspace X` from a subset `s` and a proof `s.Nonempty`. -/
def mk {X : Type*} (s : Set X) (hs : s.Nonempty) : Hyperspace X :=
  ⟨s, hs⟩

/-- The underlying nonempty subset of an element of `Hyperspace X`. -/
def carrier {X : Type*} (s : Hyperspace X) : Set X :=
  s.1

/-- `SetLike` structure identifying elements of `Hyperspace X` with their underlying sets. -/
instance instSetLike (X : Type*) : SetLike (Hyperspace X) X where
  coe s := s.1
  coe_injective := Subtype.val_injective

@[ext]
theorem ext {X : Type*} {s t : Hyperspace X} (h : (s : Set X) = (t : Set X)) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk {X : Type*} (s : Set X) (hs : s.Nonempty) :
    (mk s hs : Set X) = s :=
  rfl

@[simp]
theorem coe_subtypeMk {X : Type*} (s : Set X) (hs : s.Nonempty) :
    ((⟨s, hs⟩ : Hyperspace X) : Set X) = s :=
  rfl

@[simp]
theorem carrier_eq_coe {X : Type*} (s : Hyperspace X) : s.carrier = (s : Set X) :=
  rfl

/-- Every element of `Hyperspace X` is nonempty as a subset of `X`. -/
theorem nonempty {X : Type*} (s : Hyperspace X) : (s : Set X).Nonempty :=
  s.2

/-- `PseudoEMetricSpace` structure on `Hyperspace X` induced by the Hausdorff extended distance
`Metric.hausdorffEDist`. -/
noncomputable instance instPseudoEMetricSpace {X : Type*} [PseudoEMetricSpace X] :
    PseudoEMetricSpace (Hyperspace X) :=
  PseudoEMetricSpace.hausdorff.induced SetLike.coe

@[simp]
theorem edist_eq {X : Type*} [PseudoEMetricSpace X] (s t : Hyperspace X) :
    edist s t = Metric.hausdorffEDist (s : Set X) (t : Set X) :=
  rfl

/-- Convergence in `Hyperspace X` is equivalent to convergence of `Metric.hausdorffEDist` to `0`. -/
theorem tendsto_nhds_iff {ι X : Type*} [PseudoEMetricSpace X] {l : Filter ι}
    {f : ι → Hyperspace X} {t : Hyperspace X} :
    Filter.Tendsto f l (𝓝 t) ↔
      Filter.Tendsto (fun i ↦ Metric.hausdorffEDist (f i : Set X) (t : Set X)) l (𝓝 0) := by
  rw [EMetric.tendsto_nhds, ENNReal.tendsto_nhds_zero]
  simp only [edist_eq]
  refine ⟨fun h ε hε ↦ (h ε hε).mono fun _ hi ↦ hi.le, fun h ε hε ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_between hε
  exact (h δ hδ_pos).mono fun _ hi ↦ hi.trans_lt hδ_lt

end Hyperspace

/-- Equivalence between `Metric.hausdorffEDist s t ≤ ENNReal.ofReal r` and mutual closed
`r`-thickening inclusions `s ⊆ Metric.cthickening r t` and `t ⊆ Metric.cthickening r s`. -/
theorem hausdorffEDist_le_ofReal_iff_subset_cthickening {X : Type*} [PseudoEMetricSpace X]
    (s t : Set X) (r : ℝ) :
    Metric.hausdorffEDist s t ≤ ENNReal.ofReal r ↔
      s ⊆ Metric.cthickening r t ∧ t ⊆ Metric.cthickening r s := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ (Metric.infEDist_le_hausdorffEDist_of_mem hx).trans h, fun y hy ↦ ?_⟩
    rw [Metric.hausdorffEDist_comm] at h
    exact (Metric.infEDist_le_hausdorffEDist_of_mem hy).trans h
  · rintro ⟨hst, hts⟩
    exact Metric.hausdorffEDist_le_of_infEDist (fun x hx ↦ hst hx) (fun y hy ↦ hts hy)

/-- Infimum characterization of `Metric.hausdorffEDist s t` over all nonnegative radii `r` such
that `s ⊆ Metric.cthickening r t` and `t ⊆ Metric.cthickening r s`, valid for both finite and
infinite Hausdorff distances. -/
theorem hausdorffEDist_eq_sInf_cthickening {X : Type*} [PseudoEMetricSpace X] (s t : Set X) :
    Metric.hausdorffEDist s t =
      sInf (ENNReal.ofReal '' {r : ℝ | 0 ≤ r ∧ s ⊆ Metric.cthickening r t ∧
        t ⊆ Metric.cthickening r s}) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨r, hr, rfl⟩
    exact (hausdorffEDist_le_ofReal_iff_subset_cthickening s t r).mpr hr.2
  · by_cases htop : Metric.hausdorffEDist s t = ⊤
    · have hempty :
        {r : ℝ | 0 ≤ r ∧ s ⊆ Metric.cthickening r t ∧ t ⊆ Metric.cthickening r s} = ∅ := by
        ext r
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _ hst hts
        have hle := (hausdorffEDist_le_ofReal_iff_subset_cthickening s t r).mpr ⟨hst, hts⟩
        rw [htop] at hle
        exact ENNReal.ofReal_ne_top (top_unique hle)
      simp [htop, hempty]
    · let d : ℝ := (Metric.hausdorffEDist s t).toReal
      have hd_eq : ENNReal.ofReal d = Metric.hausdorffEDist s t := ENNReal.ofReal_toReal htop
      rw [← hd_eq]
      refine sInf_le ⟨d, ⟨ENNReal.toReal_nonneg, ?_⟩, rfl⟩
      exact (hausdorffEDist_le_ofReal_iff_subset_cthickening s t d).mp hd_eq.ge

/-- In a metric space `X`, for any antitone sequence `A : ℕ → Set X` of nonempty sets with `A 0`
compact, the intersection `⋂ n, closure (A n)` is nonempty. -/
theorem iInter_closure_nonempty_of_antitone {X : Type*} [MetricSpace X]
    {A : ℕ → Set X} (hA_anti : Antitone A) (hA_ne : ∀ k, (A k).Nonempty)
    (hA0_cpct : IsCompact (A 0)) :
    (⋂ n, closure (A n)).Nonempty := by
  have hC0 : closure (A 0) = A 0 := hA0_cpct.isClosed.closure_eq
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ closure (A n))
    (fun n ↦ closure_mono (hA_anti (Nat.le_succ n)))
    (fun n ↦ (hA_ne n).closure)
    (hC0.symm ▸ hA0_cpct)
    (fun _ ↦ isClosed_closure)

/-- In a metric space `X`, any antitone sequence `A : ℕ → Set X` of subsets with `A 0` compact
converges in Hausdorff distance to `⋂ n, closure (A n)`. -/
theorem tendsto_hausdorffEDist_iInter_closure {X : Type*} [MetricSpace X]
    {A : ℕ → Set X} (hA_anti : Antitone A) (hA0_cpct : IsCompact (A 0)) :
    Filter.Tendsto
      (fun k ↦ Metric.hausdorffEDist (A k) (⋂ n, closure (A n)))
      Filter.atTop (𝓝 0) := by
  let K : Set X := ⋂ n, closure (A n)
  have hC0 : closure (A 0) = A 0 := hA0_cpct.isClosed.closure_eq
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  let D : ℕ → Set X := fun n ↦ closure (A n) \ Metric.thickening r K
  have hD_cl (n : ℕ) : IsClosed (D n) :=
    isClosed_closure.sdiff Metric.isOpen_thickening
  have hD0_cpct : IsCompact (D 0) :=
    hA0_cpct.of_isClosed_subset (hD_cl 0)
      (Set.sdiff_subset.trans hC0.le)
  have hD_inter_empty : (⋂ n, D n) = ∅ := by
    ext x
    simp only [D, mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall, not_and,
      not_not]
    by_cases hxK : x ∈ K
    · exact ⟨0, fun _ ↦ Metric.self_subset_thickening hr_pos K hxK⟩
    · obtain ⟨n, hn⟩ := not_forall.mp (hxK ∘ mem_iInter.mpr)
      exact ⟨n, fun hxn ↦ False.elim (hn hxn)⟩
  have h_exists_empty : ∃ N, D N = ∅ := by
    by_contra hall
    push Not at hall
    have hne : (⋂ n, D n).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
        (fun n ↦ Set.sdiff_subset_sdiff_left (closure_mono (hA_anti (Nat.le_succ n))))
        hall
        hD0_cpct
        hD_cl
    exact hne.ne_empty hD_inter_empty
  obtain ⟨N, hN⟩ := h_exists_empty
  have hCN_sub : closure (A N) ⊆ Metric.cthickening r K :=
    (Set.sdiff_eq_empty.mp hN).trans (Metric.thickening_subset_cthickening r K)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [← Metric.hausdorffEDist_closure_left]
  refine ((hausdorffEDist_le_ofReal_iff_subset_cthickening (closure (A k)) K r).mpr ⟨?_, ?_⟩).trans
    hr_le
  · exact (closure_mono (hA_anti hk)).trans hCN_sub
  · exact (iInter_subset (fun n ↦ closure (A n)) k).trans (Metric.self_subset_cthickening _)

/-- In a metric space `X`, for any antitone sequence `A : ℕ → Set X` of nonempty sets with `A 0`
compact, the intersection `⋂ n, closure (A n)` is nonempty and `A k` converges to it in Hausdorff
distance. -/
theorem iInter_closure_nonempty_and_tendsto_hausdorffEDist {X : Type*} [MetricSpace X]
    {A : ℕ → Set X} (hA_anti : Antitone A) (hA_ne : ∀ k, (A k).Nonempty)
    (hA0_cpct : IsCompact (A 0)) :
    (⋂ n, closure (A n)).Nonempty ∧
      Filter.Tendsto
        (fun k ↦ Metric.hausdorffEDist (A k) (⋂ n, closure (A n)))
        Filter.atTop (𝓝 0) :=
  ⟨iInter_closure_nonempty_of_antitone hA_anti hA_ne hA0_cpct,
    tendsto_hausdorffEDist_iInter_closure hA_anti hA0_cpct⟩

/-- Hyperspace version of Hausdorff convergence for an antitone sequence `A : ℕ → Set X` of
nonempty subsets with `A 0` compact. -/
theorem tendsto_hyperspace_iInter_closure {X : Type*} [MetricSpace X]
    {A : ℕ → Set X} (hA_anti : Antitone A) (hA_ne : ∀ k, (A k).Nonempty)
    (hA0_cpct : IsCompact (A 0)) :
    Filter.Tendsto
      (fun k ↦ Hyperspace.mk (A k) (hA_ne k))
      Filter.atTop
      (𝓝 (Hyperspace.mk (⋂ n, closure (A n))
        (iInter_closure_nonempty_of_antitone hA_anti hA_ne hA0_cpct))) := by
  rw [Hyperspace.tendsto_nhds_iff]
  exact tendsto_hausdorffEDist_iInter_closure hA_anti hA0_cpct

end Hyperspace

/-! ### Parameterized Intersection Family $F_r(A, B) = B_r(A) \cap B$ -/

section ThickeningInter

/-- The intersection $F_r(A, B) = B_r(A) \cap B$ of the closed `r`-neighborhood of `A` with `B`. -/
def thickeningInter {X : Type*} [PseudoEMetricSpace X] (A B : Set X) (r : ℝ) : Set X :=
  Metric.cthickening r A ∩ B

/-- Definitional unfolding of `thickeningInter`. -/
theorem thickeningInter_def {X : Type*} [PseudoEMetricSpace X] (A B : Set X) (r : ℝ) :
    thickeningInter A B r = Metric.cthickening r A ∩ B :=
  rfl

@[simp, grind =]
theorem mem_thickeningInter {X : Type*} [PseudoEMetricSpace X] {A B : Set X} {r : ℝ} {x : X} :
    x ∈ thickeningInter A B r ↔ x ∈ Metric.cthickening r A ∧ x ∈ B :=
  Iff.rfl

/-- Distance characterization of membership in `thickeningInter A B r` for nonempty `A` and
`0 ≤ r`. -/
theorem mem_thickeningInter_iff_infDist_le {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) {r : ℝ} (hr : 0 ≤ r) {x : X} :
    x ∈ thickeningInter A B r ↔ Metric.infDist x A ≤ r ∧ x ∈ B := by
  rw [mem_thickeningInter, TauCeti.mem_cthickening_iff_infDist_le hA hr]

/-- For nonempty sets `A, B` and `Metric.setDist A B < r`, the open-neighborhood intersection
`Metric.thickening r A ∩ B` is nonempty. -/
theorem thickening_inter_nonempty {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ} (hr : Metric.setDist A B < r) :
    (Metric.thickening r A ∩ B).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := (Metric.setDist_lt_iff hA hB).mp hr
  exact ⟨b, Metric.mem_thickening_iff.mpr ⟨a, ha, dist_comm b a ▸ hab⟩, hb⟩

/-- For nonempty sets `A, B` and `Metric.setDist A B < r`, the intersection `thickeningInter A B r`
is nonempty. -/
theorem thickeningInter_nonempty {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ} (hr : Metric.setDist A B < r) :
    (thickeningInter A B r).Nonempty :=
  (thickening_inter_nonempty hA hB hr).mono
    (inter_subset_inter_left B (Metric.thickening_subset_cthickening r A))

/-- Monotonicity of `thickeningInter A B r` with respect to the radius `r`. -/
theorem thickeningInter_mono {X : Type*} [PseudoEMetricSpace X] (A B : Set X)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    thickeningInter A B r₁ ⊆ thickeningInter A B r₂ :=
  inter_subset_inter_left B (Metric.cthickening_mono hr A)

/-- If `B` is closed, then `thickeningInter A B r` is closed. -/
theorem isClosed_thickeningInter {X : Type*} [PseudoEMetricSpace X]
    (A : Set X) {B : Set X} (hB : IsClosed B) (r : ℝ) :
    IsClosed (thickeningInter A B r) :=
  Metric.isClosed_cthickening.inter hB

/-- If `B` is compact, then `thickeningInter A B r` is compact. -/
theorem thickeningInter_isCompact {X : Type*} [PseudoEMetricSpace X]
    (A : Set X) {B : Set X} (hB : IsCompact B) (r : ℝ) :
    IsCompact (thickeningInter A B r) :=
  hB.inter_left Metric.isClosed_cthickening

/-- If `A` and `B` are convex in a real normed space, then `thickeningInter A B r` is convex. -/
theorem thickeningInter_convex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : Set X} (hA : Convex ℝ A) (hB : Convex ℝ B) (r : ℝ) :
    Convex ℝ (thickeningInter A B r) :=
  (convex_cthickening hA r).inter hB

/-- The `Hyperspace X`-valued mapping $r \mapsto F_r(A, B)$ defined on `{r : ℝ | setDist A B < r}`
for nonempty sets `A` and `B`. -/
def thickeningInterHyperspace {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (r : Set.Ioi (Metric.setDist A B)) : Hyperspace X :=
  ⟨thickeningInter A B r.1, thickeningInter_nonempty hA hB r.2⟩

/-- Definitional unfolding of `thickeningInterHyperspace`. -/
theorem thickeningInterHyperspace_def {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (r : Set.Ioi (Metric.setDist A B)) :
    thickeningInterHyperspace hA hB r =
      ⟨thickeningInter A B r.1, thickeningInter_nonempty hA hB r.2⟩ :=
  rfl

@[simp]
theorem coe_thickeningInterHyperspace {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (r : Set.Ioi (Metric.setDist A B)) :
    (thickeningInterHyperspace hA hB r : Set X) = thickeningInter A B r.1 :=
  rfl

end ThickeningInter

end Papers.arxiv_2512_06327
