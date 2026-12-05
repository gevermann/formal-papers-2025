module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nivasch, "On the complexity of the
   free space of a translating box in R^3", arXiv:2510.22386, https://arxiv.org/abs/2510.22386.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper and Lower Envelopes of Planar Line Segments

This module formalizes Section 3 of Gabriel Nivasch,
*"On the complexity of the free space of a translating box in R^3"* (`arXiv:2510.22386`),
together with the 1-dimensional sliding-interval bound reused in Sections 5–7.

## Main definitions

* `Papers.arxiv_2510_22386.Point2`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2510_22386.NonverticalSegment`: a non-degenerate nonvertical line segment
  in `Point2` parameterized as `{(x, slope * x + intercept) | x ∈ [xLeft, xRight]}`.
* `Papers.arxiv_2510_22386.OnLowerEnvelope`, `Papers.arxiv_2510_22386.OnUpperEnvelope`,
  `Papers.arxiv_2510_22386.OnEnvelope`, and their open-domain variants
  `Papers.arxiv_2510_22386.OnOpenLowerEnvelope`, `Papers.arxiv_2510_22386.OnOpenUpperEnvelope`,
  `Papers.arxiv_2510_22386.OnOpenEnvelope`.
* `Papers.arxiv_2510_22386.EnvelopeIntersections` and
  `Papers.arxiv_2510_22386.OpenEnvelopeIntersections`.

## Main results

* `Papers.arxiv_2510_22386.exists_bipartition_ge_half_pairs`: Remark (Section 3, `main.tex:146`).
* `Papers.arxiv_2510_22386.card_envelopeIntersections_two_nonintersecting`:
  Lemma (`\label{lem_seg_noint}`, `main.tex:150`).
* `Papers.arxiv_2510_22386.card_envelopeIntersections_one_nonintersecting`:
  Lemma (`\label{lem_seg_one_noint}`, `main.tex:160`).
* `Papers.arxiv_2510_22386.card_sliding_legal_le` and
  `Papers.arxiv_2510_22386.card_sliding_legal_le_two`: 1D sliding-interval bounds used in
  Lemma and Sections 5–7.
-/

public section

namespace Papers.arxiv_2510_22386

open Set Finset

/-- The Euclidean plane `ℝ²` modeled via `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Point2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in `Point2` from its `x` and `y` coordinates. -/
noncomputable def mkPoint2 (x y : ℝ) : Point2 :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPoint2_zero (x y : ℝ) : mkPoint2 x y 0 = x := by
  simp [mkPoint2]

@[simp]
theorem mkPoint2_one (x y : ℝ) : mkPoint2 x y 1 = y := by
  simp [mkPoint2]

theorem point2_ext {p q : Point2} (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- A non-degenerate nonvertical closed line segment in the plane `Point2`, given as the graph
of `x ↦ slope * x + intercept` over `[xLeft, xRight]` with `xLeft < xRight`. -/
@[ext]
structure NonverticalSegment where
  /-- Left `x`-endpoint of the segment. -/
  xLeft : ℝ
  /-- Right `x`-endpoint of the segment. -/
  xRight : ℝ
  /-- Slope of the supporting line. -/
  slope : ℝ
  /-- Vertical intercept of the supporting line. -/
  intercept : ℝ
  /-- Non-degeneracy: the segment has strictly positive horizontal span. -/
  hx : xLeft < xRight

namespace NonverticalSegment

/-- Evaluate the supporting affine function of a nonvertical segment at `x`. -/
@[expose] def eval (s : NonverticalSegment) (x : ℝ) : ℝ :=
  s.slope * x + s.intercept

theorem eval_eq_linear (s : NonverticalSegment) (x : ℝ) :
    s.eval x = s.slope * x + s.intercept := rfl

/-- Left endpoint of `s` in `Point2`. -/
@[expose] noncomputable def leftEndpoint (s : NonverticalSegment) : Point2 :=
  mkPoint2 s.xLeft (s.eval s.xLeft)

/-- Right endpoint of `s` in `Point2`. -/
@[expose] noncomputable def rightEndpoint (s : NonverticalSegment) : Point2 :=
  mkPoint2 s.xRight (s.eval s.xRight)

/-- The closed point set of `s` in `Point2`. -/
@[expose] def toSet (s : NonverticalSegment) : Set Point2 :=
  {p | p 0 ∈ Icc s.xLeft s.xRight ∧ p 1 = s.eval (p 0)}

/-- The relative interior (open segment) of `s` in `Point2`. -/
@[expose] def openSet (s : NonverticalSegment) : Set Point2 :=
  {p | p 0 ∈ Ioo s.xLeft s.xRight ∧ p 1 = s.eval (p 0)}

theorem mem_openSet_iff (s : NonverticalSegment) {p : Point2} :
    p ∈ s.openSet ↔ p 0 ∈ Ioo s.xLeft s.xRight ∧ p 1 = s.eval (p 0) := Iff.rfl

theorem openSet_subset_toSet (s : NonverticalSegment) : s.openSet ⊆ s.toSet :=
  fun _ hp => ⟨Ioo_subset_Icc_self hp.1, hp.2⟩

theorem leftEndpoint_mem (s : NonverticalSegment) : s.leftEndpoint ∈ s.toSet :=
  ⟨⟨le_rfl, s.hx.le⟩, rfl⟩

theorem rightEndpoint_mem (s : NonverticalSegment) : s.rightEndpoint ∈ s.toSet :=
  ⟨⟨s.hx.le, le_rfl⟩, rfl⟩

theorem toSet_eq_segment (s : NonverticalSegment) :
    s.toSet = segment ℝ s.leftEndpoint s.rightEndpoint := by
  ext p
  rw [segment_eq_image]
  constructor
  · rintro ⟨⟨hL, hR⟩, hy⟩
    have hpos : 0 < s.xRight - s.xLeft := sub_pos.mpr s.hx
    refine ⟨(p 0 - s.xLeft) / (s.xRight - s.xLeft),
      ⟨div_nonneg (sub_nonneg.mpr hL) hpos.le, (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
    apply point2_ext
    · change (1 - (p 0 - s.xLeft) / (s.xRight - s.xLeft)) * s.xLeft +
        ((p 0 - s.xLeft) / (s.xRight - s.xLeft)) * s.xRight = p 0
      field_simp [hpos.ne']; ring
    · change (1 - (p 0 - s.xLeft) / (s.xRight - s.xLeft)) * s.eval s.xLeft +
        ((p 0 - s.xLeft) / (s.xRight - s.xLeft)) * s.eval s.xRight = p 1
      rw [hy, eval, eval, eval]; field_simp [hpos.ne']; ring
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    have hx0 : ((1 - θ) • s.leftEndpoint + θ • s.rightEndpoint) 0 =
        (1 - θ) * s.xLeft + θ * s.xRight := rfl
    have hy0 : ((1 - θ) • s.leftEndpoint + θ • s.rightEndpoint) 1 =
        (1 - θ) * s.eval s.xLeft + θ * s.eval s.xRight := rfl
    refine ⟨⟨by rw [hx0]; nlinarith [s.hx], by rw [hx0]; nlinarith [s.hx]⟩, ?_⟩
    rw [hx0, hy0, eval, eval, eval]; ring

theorem openSet_eq_openSegment (s : NonverticalSegment) :
    s.openSet = openSegment ℝ s.leftEndpoint s.rightEndpoint := by
  ext p
  rw [openSegment_eq_image]
  constructor
  · rintro ⟨⟨hL, hR⟩, hy⟩
    have hpos : 0 < s.xRight - s.xLeft := sub_pos.mpr s.hx
    refine ⟨(p 0 - s.xLeft) / (s.xRight - s.xLeft),
      ⟨div_pos (sub_pos.mpr hL) hpos, (div_lt_one hpos).mpr (by linarith)⟩, ?_⟩
    apply point2_ext
    · change (1 - (p 0 - s.xLeft) / (s.xRight - s.xLeft)) * s.xLeft +
        ((p 0 - s.xLeft) / (s.xRight - s.xLeft)) * s.xRight = p 0
      field_simp [hpos.ne']; ring
    · change (1 - (p 0 - s.xLeft) / (s.xRight - s.xLeft)) * s.eval s.xLeft +
        ((p 0 - s.xLeft) / (s.xRight - s.xLeft)) * s.eval s.xRight = p 1
      rw [hy, eval, eval, eval]; field_simp [hpos.ne']; ring
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    have hx0 : ((1 - θ) • s.leftEndpoint + θ • s.rightEndpoint) 0 =
        (1 - θ) * s.xLeft + θ * s.xRight := rfl
    have hy0 : ((1 - θ) • s.leftEndpoint + θ • s.rightEndpoint) 1 =
        (1 - θ) * s.eval s.xLeft + θ * s.eval s.xRight := rfl
    refine ⟨⟨by rw [hx0]; nlinarith [s.hx], by rw [hx0]; nlinarith [s.hx]⟩, ?_⟩
    rw [hx0, hy0, eval, eval, eval]; ring

/-- A `NonverticalSegment` is uniquely determined by its underlying point set. -/
theorem toSet_injective : Function.Injective NonverticalSegment.toSet := by
  intro s₁ s₂ h
  have h1L : s₁.leftEndpoint ∈ s₂.toSet := h ▸ s₁.leftEndpoint_mem
  have h1R : s₁.rightEndpoint ∈ s₂.toSet := h ▸ s₁.rightEndpoint_mem
  have h2L : s₂.leftEndpoint ∈ s₁.toSet := h.symm ▸ s₂.leftEndpoint_mem
  have h2R : s₂.rightEndpoint ∈ s₁.toSet := h.symm ▸ s₂.rightEndpoint_mem
  have hxL : s₁.xLeft = s₂.xLeft := le_antisymm h2L.1.1 h1L.1.1
  have hxR : s₁.xRight = s₂.xRight := le_antisymm h1R.1.2 h2R.1.2
  have heL : s₁.eval s₁.xLeft = s₂.eval s₁.xLeft := h1L.2
  have heR : s₁.eval s₁.xRight = s₂.eval s₁.xRight := h1R.2
  have hdiff : (s₁.slope - s₂.slope) * (s₁.xRight - s₁.xLeft) = 0 := by
    simp only [eval] at heL heR; linarith
  have hslope : s₁.slope = s₂.slope := by
    rcases mul_eq_zero.mp hdiff with hs | hx0 <;> linarith [s₁.hx]
  have hint : s₁.intercept = s₂.intercept := by
    simp only [eval, hslope] at heL; linarith
  exact NonverticalSegment.ext hxL hxR hslope hint

/-- Reflect a segment across the `x`-axis: `(x, y) ↦ (x, -y)`. -/
def reflectY (s : NonverticalSegment) : NonverticalSegment where
  xLeft := s.xLeft
  xRight := s.xRight
  slope := -s.slope
  intercept := -s.intercept
  hx := s.hx

@[simp]
theorem reflectY_eval (s : NonverticalSegment) (x : ℝ) : s.reflectY.eval x = -s.eval x := by
  simp only [reflectY, eval]; ring

@[simp]
theorem reflectY_reflectY (s : NonverticalSegment) : s.reflectY.reflectY = s := by
  ext <;> simp [reflectY]

/-- Reflect a segment across the `y`-axis: `(x, y) ↦ (-x, y)`. -/
def reflectX (s : NonverticalSegment) : NonverticalSegment where
  xLeft := -s.xRight
  xRight := -s.xLeft
  slope := -s.slope
  intercept := s.intercept
  hx := neg_lt_neg s.hx

@[simp]
theorem reflectX_eval (s : NonverticalSegment) (x : ℝ) : s.reflectX.eval x = s.eval (-x) := by
  simp only [reflectX, eval]; ring

@[simp]
theorem reflectX_reflectX (s : NonverticalSegment) : s.reflectX.reflectX = s := by
  ext <;> simp [reflectX]

/-- Pointwise reflection `(x, y) ↦ (x, -y)` in `Point2`. -/
noncomputable def flipY (p : Point2) : Point2 := mkPoint2 (p 0) (-p 1)

/-- Pointwise reflection `(x, y) ↦ (-x, y)` in `Point2`. -/
noncomputable def flipX (p : Point2) : Point2 := mkPoint2 (-p 0) (p 1)

@[simp]
theorem flipY_flipY (p : Point2) : flipY (flipY p) = p := point2_ext rfl (neg_neg _)

@[simp]
theorem flipX_flipX (p : Point2) : flipX (flipX p) = p := point2_ext (neg_neg _) rfl

theorem flipY_mem_reflectY_toSet_iff {s : NonverticalSegment} {p : Point2} :
    flipY p ∈ s.reflectY.toSet ↔ p ∈ s.toSet := by
  have hxL : s.reflectY.xLeft = s.xLeft := rfl
  have hxR : s.reflectY.xRight = s.xRight := rfl
  simp only [toSet, flipY, mkPoint2_zero, mkPoint2_one, hxL, hxR, reflectY_eval, mem_ofPred_eq,
    neg_inj]

theorem flipY_mem_reflectY_openSet_iff {s : NonverticalSegment} {p : Point2} :
    flipY p ∈ s.reflectY.openSet ↔ p ∈ s.openSet := by
  have hxL : s.reflectY.xLeft = s.xLeft := rfl
  have hxR : s.reflectY.xRight = s.xRight := rfl
  simp only [openSet, flipY, mkPoint2_zero, mkPoint2_one, hxL, hxR, reflectY_eval, mem_ofPred_eq,
    neg_inj]

theorem flipX_mem_reflectX_toSet_iff {s : NonverticalSegment} {p : Point2} :
    flipX p ∈ s.reflectX.toSet ↔ p ∈ s.toSet := by
  simp only [toSet, flipX, mkPoint2_zero, mkPoint2_one, reflectX, eval, mem_ofPred_eq,
    Set.mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, hy⟩ <;> refine ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem flipX_mem_reflectX_openSet_iff {s : NonverticalSegment} {p : Point2} :
    flipX p ∈ s.reflectX.openSet ↔ p ∈ s.openSet := by
  simp only [openSet, flipX, mkPoint2_zero, mkPoint2_one, reflectX, eval, mem_ofPred_eq,
    Set.mem_Ioo]
  constructor <;> rintro ⟨⟨h1, h2⟩, hy⟩ <;> refine ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Two segments with distinct slopes intersect in at most one point. -/
theorem eq_of_mem_toSet_of_slope_ne {s₁ s₂ : NonverticalSegment} {p q : Point2}
    (hs : s₁.slope ≠ s₂.slope) (hp₁ : p ∈ s₁.toSet) (hp₂ : p ∈ s₂.toSet)
    (hq₁ : q ∈ s₁.toSet) (hq₂ : q ∈ s₂.toSet) : p = q := by
  have hp : s₁.slope * p 0 + s₁.intercept = s₂.slope * p 0 + s₂.intercept :=
    hp₁.2.symm.trans hp₂.2
  have hq : s₁.slope * q 0 + s₁.intercept = s₂.slope * q 0 + s₂.intercept :=
    hq₁.2.symm.trans hq₂.2
  have hx : p 0 = q 0 := by
    have hmul : (s₁.slope - s₂.slope) * (p 0 - q 0) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hs
    · exact sub_eq_zero.mp h0
  exact point2_ext hx (by rw [hp₁.2, hq₁.2, hx])

/-- Two segments of equal slope that intersect in at most one point can only meet at an endpoint
of one of them. -/
theorem mem_endpoints_of_slope_eq_of_subsingleton {s₁ s₂ : NonverticalSegment} {p : Point2}
    (hs : s₁.slope = s₂.slope) (hsub : (s₁.toSet ∩ s₂.toSet).Subsingleton)
    (hp₁ : p ∈ s₁.toSet) (hp₂ : p ∈ s₂.toSet) :
    p 0 = s₁.xLeft ∨ p 0 = s₁.xRight ∨ p 0 = s₂.xLeft ∨ p 0 = s₂.xRight := by
  by_contra h
  push Not at h
  rcases h with ⟨h1L, h1R, h2L, h2R⟩
  have hint : s₁.intercept = s₂.intercept := by
    have := hp₁.2.symm.trans hp₂.2
    simp only [eval, hs] at this; linarith
  have hRt : p 0 < min s₁.xRight s₂.xRight :=
    lt_min (lt_of_le_of_ne hp₁.1.2 h1R) (lt_of_le_of_ne hp₂.1.2 h2R)
  let x' : ℝ := (p 0 + min s₁.xRight s₂.xRight) / 2
  let q : Point2 := mkPoint2 x' (s₁.eval x')
  have hq₁ : q ∈ s₁.toSet := by
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · have : s₁.xLeft < p 0 := lt_of_le_of_ne hp₁.1.1 (Ne.symm h1L)
      simp only [q, mkPoint2_zero, x']; linarith [min_le_left s₁.xRight s₂.xRight]
    · simp only [q, mkPoint2_zero, x']; linarith [min_le_left s₁.xRight s₂.xRight]
  have hq₂ : q ∈ s₂.toSet := by
    refine ⟨⟨?_, ?_⟩, by simp only [q, mkPoint2_zero, mkPoint2_one, eval, hs, hint]⟩
    · have : s₂.xLeft < p 0 := lt_of_le_of_ne hp₂.1.1 (Ne.symm h2L)
      simp only [q, mkPoint2_zero, x']; linarith [min_le_right s₁.xRight s₂.xRight]
    · simp only [q, mkPoint2_zero, x']; linarith [min_le_right s₁.xRight s₂.xRight]
  have hpq : p = q := hsub ⟨hp₁, hp₂⟩ ⟨hq₁, hq₂⟩
  have hx' : p 0 = x' := by simpa [q] using congrArg (fun r : Point2 => r 0) hpq
  dsimp only [x'] at hx'
  linarith

end NonverticalSegment

/-- Closed **lower envelope** of `S`. -/
@[expose] def OnLowerEnvelope (S : Finset NonverticalSegment) (p : Point2) : Prop :=
  (∃ s ∈ S, p ∈ s.toSet) ∧ ∀ s ∈ S, p 0 ∈ Icc s.xLeft s.xRight → p 1 ≤ s.eval (p 0)

/-- Closed **upper envelope** of `S`. -/
@[expose] def OnUpperEnvelope (S : Finset NonverticalSegment) (p : Point2) : Prop :=
  (∃ s ∈ S, p ∈ s.toSet) ∧ ∀ s ∈ S, p 0 ∈ Icc s.xLeft s.xRight → s.eval (p 0) ≤ p 1

/-- Closed envelope (lower or upper) of `S`. -/
@[expose] def OnEnvelope (S : Finset NonverticalSegment) (p : Point2) : Prop :=
  OnLowerEnvelope S p ∨ OnUpperEnvelope S p

/-- Open-domain **lower envelope** of `S`. -/
@[expose] def OnOpenLowerEnvelope (S : Finset NonverticalSegment) (p : Point2) : Prop :=
  (∃ s ∈ S, p ∈ s.toSet) ∧ ∀ s ∈ S, p 0 ∈ Ioo s.xLeft s.xRight → p 1 ≤ s.eval (p 0)

/-- Open-domain **upper envelope** of `S`. -/
@[expose] def OnOpenUpperEnvelope (S : Finset NonverticalSegment) (p : Point2) : Prop :=
  (∃ s ∈ S, p ∈ s.toSet) ∧ ∀ s ∈ S, p 0 ∈ Ioo s.xLeft s.xRight → s.eval (p 0) ≤ p 1

/-- Open-domain envelope (lower or upper) of `S`. -/
@[expose] def OnOpenEnvelope (S : Finset NonverticalSegment) (p : Point2) : Prop :=
  OnOpenLowerEnvelope S p ∨ OnOpenUpperEnvelope S p

theorem OnLowerEnvelope.toOpen {S : Finset NonverticalSegment} {p : Point2}
    (h : OnLowerEnvelope S p) : OnOpenLowerEnvelope S p :=
  ⟨h.1, fun s hs hx => h.2 s hs (Ioo_subset_Icc_self hx)⟩

theorem OnUpperEnvelope.toOpen {S : Finset NonverticalSegment} {p : Point2}
    (h : OnUpperEnvelope S p) : OnOpenUpperEnvelope S p :=
  ⟨h.1, fun s hs hx => h.2 s hs (Ioo_subset_Icc_self hx)⟩

theorem OnEnvelope.toOpen {S : Finset NonverticalSegment} {p : Point2}
    (h : OnEnvelope S p) : OnOpenEnvelope S p :=
  h.elim (fun hL => Or.inl hL.toOpen) (fun hU => Or.inr hU.toOpen)

/-- No two distinct segments in `S` intersect at all. -/
@[expose] def PairwiseDisjointSegs (S : Finset NonverticalSegment) : Prop :=
  ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Disjoint s₁.toSet s₂.toSet

/-- No two distinct segments in `S` intersect in their open interiors. -/
@[expose] def PairwiseOpenDisjointSegs (S : Finset NonverticalSegment) : Prop :=
  ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Disjoint s₁.openSet s₂.openSet

theorem PairwiseDisjointSegs.toOpen {S : Finset NonverticalSegment}
    (h : PairwiseDisjointSegs S) : PairwiseOpenDisjointSegs S :=
  fun s₁ hs₁ s₂ hs₂ hne =>
    (h s₁ hs₁ s₂ hs₂ hne).mono s₁.openSet_subset_toSet s₂.openSet_subset_toSet

/-- Intersections between `S₁` and `S₂` lying in an envelope of `S₁` and an envelope of `S₂`. -/
@[expose] def EnvelopeIntersections (S₁ S₂ : Finset NonverticalSegment) : Set Point2 :=
  {p | (∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, p ∈ s₁.toSet ∧ p ∈ s₂.toSet) ∧
    OnEnvelope S₁ p ∧ OnEnvelope S₂ p}

/-- Open-domain envelope intersections between `S₁` and `S₂`. -/
@[expose] def OpenEnvelopeIntersections (S₁ S₂ : Finset NonverticalSegment) : Set Point2 :=
  {p | (∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, p ∈ s₁.toSet ∧ p ∈ s₂.toSet) ∧
    OnOpenEnvelope S₁ p ∧ OnOpenEnvelope S₂ p}

theorem envelopeIntersections_subset_open (S₁ S₂ : Finset NonverticalSegment) :
    EnvelopeIntersections S₁ S₂ ⊆ OpenEnvelopeIntersections S₁ S₂ :=
  fun _ hp => ⟨hp.1, hp.2.1.toOpen, hp.2.2.toOpen⟩

section SlabHelpers

private noncomputable def endpointsX (S : Finset NonverticalSegment) : Finset ℝ := by
  classical
  exact S.image NonverticalSegment.xLeft ∪ S.image NonverticalSegment.xRight

private lemma card_endpointsX_le (S : Finset NonverticalSegment) :
    (endpointsX S).card ≤ 2 * S.card := by
  classical
  calc (endpointsX S).card
      ≤ (S.image NonverticalSegment.xLeft).card + (S.image NonverticalSegment.xRight).card :=
        Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * S.card := by ring

private lemma xLeft_mem_endpointsX {S : Finset NonverticalSegment} {s : NonverticalSegment}
    (hs : s ∈ S) : s.xLeft ∈ endpointsX S := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)

private lemma xRight_mem_endpointsX {S : Finset NonverticalSegment} {s : NonverticalSegment}
    (hs : s ∈ S) : s.xRight ∈ endpointsX S := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)

private noncomputable def slabIdx (xs : Finset ℝ) (x : ℝ) : ℕ := by
  classical
  exact (xs.filter (· < x)).card

private lemma slabIdx_mono {xs : Finset ℝ} {x y : ℝ} (hxy : x ≤ y) :
    slabIdx xs x ≤ slabIdx xs y := by
  classical
  refine Finset.card_le_card fun z hz => ?_
  simp only [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, lt_of_lt_of_le hz.2 hxy⟩

private lemma no_breakpoint_between_of_slabIdx_eq {xs : Finset ℝ} {x y : ℝ}
    (hxy : x ≤ y) (heq : slabIdx xs x = slabIdx xs y) {z : ℝ} (hz : z ∈ xs) :
    ¬ (x ≤ z ∧ z < y) := by
  classical
  rintro ⟨hxz, hzy⟩
  have hsub : xs.filter (· < x) ⊆ xs.filter (· < y) := fun w hw => by
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, lt_of_lt_of_le hw.2 hxy⟩
  have hfeq : xs.filter (· < x) = xs.filter (· < y) :=
    Finset.eq_of_subset_of_card_le hsub heq.ge
  have hzmem : z ∈ xs.filter (· < y) := Finset.mem_filter.mpr ⟨hz, hzy⟩
  rw [← hfeq, Finset.mem_filter] at hzmem
  linarith [hzmem.2]

private lemma active_iff_of_slabIdx_eq {S : Finset NonverticalSegment} {xs : Finset ℝ}
    (hsub : endpointsX S ⊆ xs) {x y : ℝ} (hxy : x ≤ y) (hx : x ∉ xs) (hy : y ∉ xs)
    (heq : slabIdx xs x = slabIdx xs y) {s : NonverticalSegment} (hs : s ∈ S) :
    x ∈ Ioo s.xLeft s.xRight ↔ y ∈ Ioo s.xLeft s.xRight := by
  have hLmem : s.xLeft ∈ xs := hsub (xLeft_mem_endpointsX hs)
  have hRmem : s.xRight ∈ xs := hsub (xRight_mem_endpointsX hs)
  have hnoL := no_breakpoint_between_of_slabIdx_eq hxy heq hLmem
  have hnoR := no_breakpoint_between_of_slabIdx_eq hxy heq hRmem
  constructor <;> rintro ⟨h1, h2⟩
  · refine ⟨lt_of_lt_of_le h1 hxy, ?_⟩
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hy hRmem
    · exact hnoR ⟨h2.le, hlt⟩
  · refine ⟨?_, lt_of_le_of_lt hxy h2⟩
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hx hLmem
    · exact hnoL ⟨hlt.le, h1⟩

private lemma eval_lt_of_eval_lt_of_open_disjoint {s₁ s₂ : NonverticalSegment}
    (hdisj : Disjoint s₁.openSet s₂.openSet) {x y : ℝ} (hxy : x < y)
    (hx₁ : x ∈ Ioo s₁.xLeft s₁.xRight) (hy₁ : y ∈ Ioo s₁.xLeft s₁.xRight)
    (hx₂ : x ∈ Ioo s₂.xLeft s₂.xRight) (hy₂ : y ∈ Ioo s₂.xLeft s₂.xRight)
    (hlt : s₁.eval x < s₂.eval x) : s₁.eval y < s₂.eval y := by
  by_contra hge; push Not at hge
  set d₁ := s₂.eval x - s₁.eval x
  set d₂ := s₁.eval y - s₂.eval y
  have hd₁ : 0 < d₁ := sub_pos.mpr hlt
  have hd₂ : 0 ≤ d₂ := sub_nonneg.mpr hge
  have hden : 0 < d₁ + d₂ := by linarith
  let t : ℝ := d₁ / (d₁ + d₂)
  have ht0 : 0 < t := div_pos hd₁ hden
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  let x' : ℝ := (1 - t) * x + t * y
  have hlin : ∀ s : NonverticalSegment, s.eval x' = (1 - t) * s.eval x + t * s.eval y := fun s => by
    simp only [NonverticalSegment.eval, x']; ring
  have heq : s₁.eval x' = s₂.eval x' := by
    rw [hlin s₁, hlin s₂]
    have hmul : t * (d₁ + d₂) = d₁ := div_mul_cancel₀ d₁ hden.ne'
    have hdiff : s₂.eval x - s₁.eval x = d₁ := rfl
    have hdiff2 : s₁.eval y - s₂.eval y = d₂ := rfl
    linear_combination hmul - (1 - t) * hdiff + t * hdiff2
  have hx'1 : x' ∈ Ioo s₁.xLeft s₁.xRight :=
    ⟨by dsimp only [x']; nlinarith [hx₁.1, hy₁.1], by dsimp only [x']; nlinarith [hx₁.2, hy₁.2]⟩
  have hx'2 : x' ∈ Ioo s₂.xLeft s₂.xRight :=
    ⟨by dsimp only [x']; nlinarith [hx₂.1, hy₂.1], by dsimp only [x']; nlinarith [hx₂.2, hy₂.2]⟩
  have hp1 : mkPoint2 x' (s₁.eval x') ∈ s₁.openSet := ⟨by simpa using hx'1, by simp⟩
  have hp2 : mkPoint2 x' (s₁.eval x') ∈ s₂.openSet := ⟨by simpa using hx'2, by simpa using heq⟩
  exact Set.disjoint_left.mp hdisj hp1 hp2

private lemma pairwiseOpenDisjoint_image_reflectY [DecidableEq NonverticalSegment]
    {S : Finset NonverticalSegment} (hdisj : PairwiseOpenDisjointSegs S) :
    PairwiseOpenDisjointSegs (S.image NonverticalSegment.reflectY) := by
  intro a ha b hb hne
  rcases Finset.mem_image.mp ha with ⟨s, hs, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
  have hst : s ≠ t := fun h => hne (by rw [h])
  rw [Set.disjoint_left]
  intro r hr1 hr2
  have h1 : NonverticalSegment.flipY r ∈ s.openSet := by
    simpa [NonverticalSegment.flipY_flipY] using
      (NonverticalSegment.flipY_mem_reflectY_openSet_iff (s := s)
        (p := NonverticalSegment.flipY r)).mp (by simpa using hr1)
  have h2 : NonverticalSegment.flipY r ∈ t.openSet := by
    simpa [NonverticalSegment.flipY_flipY] using
      (NonverticalSegment.flipY_mem_reflectY_openSet_iff (s := t)
        (p := NonverticalSegment.flipY r)).mp (by simpa using hr2)
  exact Set.disjoint_left.mp (hdisj s hs t ht hst) h1 h2

private lemma pairwiseOpenDisjoint_image_reflectX [DecidableEq NonverticalSegment]
    {S : Finset NonverticalSegment} (hdisj : PairwiseOpenDisjointSegs S) :
    PairwiseOpenDisjointSegs (S.image NonverticalSegment.reflectX) := by
  intro a ha b hb hne
  rcases Finset.mem_image.mp ha with ⟨s, hs, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
  have hst : s ≠ t := fun h => hne (by rw [h])
  rw [Set.disjoint_left]
  intro r hr1 hr2
  have h1 : NonverticalSegment.flipX r ∈ s.openSet := by
    simpa [NonverticalSegment.flipX_flipX] using
      (NonverticalSegment.flipX_mem_reflectX_openSet_iff (s := s)
        (p := NonverticalSegment.flipX r)).mp (by simpa using hr1)
  have h2 : NonverticalSegment.flipX r ∈ t.openSet := by
    simpa [NonverticalSegment.flipX_flipX] using
      (NonverticalSegment.flipX_mem_reflectX_openSet_iff (s := t)
        (p := NonverticalSegment.flipX r)).mp (by simpa using hr2)
  exact Set.disjoint_left.mp (hdisj s hs t ht hst) h1 h2

private lemma same_lower_segment_in_slab {S : Finset NonverticalSegment} {xs : Finset ℝ}
    (hdisj : PairwiseOpenDisjointSegs S) (hsub : endpointsX S ⊆ xs)
    {p q : Point2} {s₁ s₂ : NonverticalSegment}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hp₁ : p ∈ s₁.openSet) (hq₂ : q ∈ s₂.openSet)
    (hpEnv : OnOpenLowerEnvelope S p) (hqEnv : OnOpenLowerEnvelope S q)
    (hpx : p 0 ∉ xs) (hqx : q 0 ∉ xs)
    (hslab : slabIdx xs (p 0) = slabIdx xs (q 0)) : s₁ = s₂ := by
  by_contra hne
  rcases lt_trichotomy (p 0) (q 0) with hlt | heq | hgt
  · have hq₁ := (active_iff_of_slabIdx_eq hsub hlt.le hpx hqx hslab hs₁).mp hp₁.1
    have hp₂ := (active_iff_of_slabIdx_eq hsub hlt.le hpx hqx hslab hs₂).mpr hq₂.1
    have hle₁ : s₁.eval (p 0) ≤ s₂.eval (p 0) := hp₁.2 ▸ hpEnv.2 s₂ hs₂ hp₂
    have hne_p : s₁.eval (p 0) ≠ s₂.eval (p 0) := fun hEq =>
      Set.disjoint_left.mp (hdisj s₁ hs₁ s₂ hs₂ hne) hp₁ ⟨hp₂, hp₁.2.trans hEq⟩
    have hlt_q := eval_lt_of_eval_lt_of_open_disjoint (hdisj s₁ hs₁ s₂ hs₂ hne) hlt hp₁.1 hq₁
      hp₂ hq₂.1 (lt_of_le_of_ne hle₁ hne_p)
    have hle₂ : s₂.eval (q 0) ≤ s₁.eval (q 0) := hq₂.2 ▸ hqEnv.2 s₁ hs₁ hq₁
    linarith
  · have hp₂ : p 0 ∈ Ioo s₂.xLeft s₂.xRight := heq ▸ hq₂.1
    have hq₁ : q 0 ∈ Ioo s₁.xLeft s₁.xRight := heq ▸ hp₁.1
    have h1 := hpEnv.2 s₂ hs₂ hp₂
    have h2 := hqEnv.2 s₁ hs₁ hq₁
    have hy : p 1 = q 1 := by
      have hp1' := hp₁.2; have hq1' := hq₂.2; rw [heq] at hp1' h1; linarith
    exact Set.disjoint_left.mp (hdisj s₁ hs₁ s₂ hs₂ hne) hp₁ (point2_ext heq hy ▸ hq₂)
  · have hp₂ := (active_iff_of_slabIdx_eq hsub hgt.le hqx hpx hslab.symm hs₂).mp hq₂.1
    have hq₁ := (active_iff_of_slabIdx_eq hsub hgt.le hqx hpx hslab.symm hs₁).mpr hp₁.1
    have hle₂ : s₂.eval (q 0) ≤ s₁.eval (q 0) := hq₂.2 ▸ hqEnv.2 s₁ hs₁ hq₁
    have hne_q : s₂.eval (q 0) ≠ s₁.eval (q 0) := fun hEq =>
      Set.disjoint_left.mp (hdisj s₂ hs₂ s₁ hs₁ (Ne.symm hne)) hq₂ ⟨hq₁, hq₂.2.trans hEq⟩
    have hlt_p := eval_lt_of_eval_lt_of_open_disjoint (hdisj s₂ hs₂ s₁ hs₁ (Ne.symm hne)) hgt hq₂.1
      hp₂ hq₁ hp₁.1 (lt_of_le_of_ne hle₂ hne_q)
    have hle₁ : s₁.eval (p 0) ≤ s₂.eval (p 0) := hp₁.2 ▸ hpEnv.2 s₂ hs₂ hp₂
    linarith

private lemma same_upper_segment_in_slab {S : Finset NonverticalSegment} {xs : Finset ℝ}
    (hdisj : PairwiseOpenDisjointSegs S) (hsub : endpointsX S ⊆ xs)
    {p q : Point2} {s₁ s₂ : NonverticalSegment}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hp₁ : p ∈ s₁.openSet) (hq₂ : q ∈ s₂.openSet)
    (hpEnv : OnOpenUpperEnvelope S p) (hqEnv : OnOpenUpperEnvelope S q)
    (hpx : p 0 ∉ xs) (hqx : q 0 ∉ xs)
    (hslab : slabIdx xs (p 0) = slabIdx xs (q 0)) : s₁ = s₂ := by
  classical
  let S' := S.image NonverticalSegment.reflectY
  have hsub' : endpointsX S' ⊆ xs := by
    intro x hx; apply hsub
    simp only [endpointsX, S', Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with ⟨_, ⟨s, hs, rfl⟩, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩
  have hEnvY : ∀ {r : Point2}, OnOpenUpperEnvelope S r →
      OnOpenLowerEnvelope S' (NonverticalSegment.flipY r) := fun hr => by
    refine ⟨?_, ?_⟩
    · rcases hr.1 with ⟨s, hs, hrs⟩
      exact ⟨s.reflectY, Finset.mem_image_of_mem _ hs,
        NonverticalSegment.flipY_mem_reflectY_toSet_iff.mpr hrs⟩
    · intro s' hs' hrx
      rcases Finset.mem_image.mp hs' with ⟨s, hs, rfl⟩
      simp only [NonverticalSegment.flipY, mkPoint2_zero, mkPoint2_one,
        NonverticalSegment.reflectY_eval, neg_le_neg_iff]
      exact hr.2 s hs hrx
  have heqY := same_lower_segment_in_slab (pairwiseOpenDisjoint_image_reflectY hdisj) hsub'
    (Finset.mem_image_of_mem _ hs₁) (Finset.mem_image_of_mem _ hs₂)
    (NonverticalSegment.flipY_mem_reflectY_openSet_iff.mpr hp₁)
    (NonverticalSegment.flipY_mem_reflectY_openSet_iff.mpr hq₂)
    (hEnvY hpEnv) (hEnvY hqEnv) hpx hqx hslab
  simpa using congrArg NonverticalSegment.reflectY heqY

private lemma same_env_segment_in_slab {S : Finset NonverticalSegment} {xs : Finset ℝ}
    (hdisj : PairwiseOpenDisjointSegs S) (hsub : endpointsX S ⊆ xs) (b : Bool)
    {p q : Point2} {s₁ s₂ : NonverticalSegment}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hp₁ : p ∈ s₁.openSet) (hq₂ : q ∈ s₂.openSet)
    (hpEnv : if b then OnOpenLowerEnvelope S p else OnOpenUpperEnvelope S p)
    (hqEnv : if b then OnOpenLowerEnvelope S q else OnOpenUpperEnvelope S q)
    (hpx : p 0 ∉ xs) (hqx : q 0 ∉ xs)
    (hslab : slabIdx xs (p 0) = slabIdx xs (q 0)) : s₁ = s₂ := by
  cases b
  · exact same_upper_segment_in_slab hdisj hsub hs₁ hs₂ hp₁ hq₂ hpEnv hqEnv hpx hqx hslab
  · exact same_lower_segment_in_slab hdisj hsub hs₁ hs₂ hp₁ hq₂ hpEnv hqEnv hpx hqx hslab

/-- On a pairwise open-disjoint family `S` of nonvertical segments, two points `p ∈ s₁.openSet`
and `q ∈ s₂.openSet` lying on the same open envelope (lower if `b = true`, upper if `b = false`)
and separated from all segment endpoint `x`-coordinates by the same cut must belong to the same
segment `s₁ = s₂`. -/
theorem unique_env_segment_of_same_left_breakpoints {S : Finset NonverticalSegment}
    (hdisj : PairwiseOpenDisjointSegs S) (b : Bool)
    {p q : Point2} {s₁ s₂ : NonverticalSegment}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hp₁ : p ∈ s₁.openSet) (hq₂ : q ∈ s₂.openSet)
    (hpEnv : if b then OnOpenLowerEnvelope S p else OnOpenUpperEnvelope S p)
    (hqEnv : if b then OnOpenLowerEnvelope S q else OnOpenUpperEnvelope S q)
    (hpx : ∀ s ∈ S, p 0 ≠ s.xLeft ∧ p 0 ≠ s.xRight)
    (hqx : ∀ s ∈ S, q 0 ≠ s.xLeft ∧ q 0 ≠ s.xRight)
    (hsame : ∀ s ∈ S, (s.xLeft < p 0 ↔ s.xLeft < q 0) ∧ (s.xRight < p 0 ↔ s.xRight < q 0)) :
    s₁ = s₂ := by
  classical
  have hpx' : p 0 ∉ endpointsX S := by
    simp only [endpointsX, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨fun s hs h => (hpx s hs).1 h.symm, fun s hs h => (hpx s hs).2 h.symm⟩
  have hqx' : q 0 ∉ endpointsX S := by
    simp only [endpointsX, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨fun s hs h => (hqx s hs).1 h.symm, fun s hs h => (hqx s hs).2 h.symm⟩
  have hslab : slabIdx (endpointsX S) (p 0) = slabIdx (endpointsX S) (q 0) := by
    simp only [slabIdx]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    refine and_congr_right fun hx => ?_
    simp only [endpointsX, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact (hsame s hs).1
    · exact (hsame s hs).2
  exact same_env_segment_in_slab hdisj (Finset.Subset.refl _) b hs₁ hs₂ hp₁ hq₂ hpEnv hqEnv
    hpx' hqx' hslab

private lemma finite_openEnvelopeIntersections {S₁ S₂ : Finset NonverticalSegment}
    (hno : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton) :
    (OpenEnvelopeIntersections S₁ S₂).Finite := by
  classical
  have hsub : OpenEnvelopeIntersections S₁ S₂ ⊆
      ⋃ s₁ ∈ (S₁ : Set NonverticalSegment), ⋃ s₂ ∈ (S₂ : Set NonverticalSegment),
        (s₁.toSet ∩ s₂.toSet) := by
    rintro p ⟨⟨s₁, hs₁, s₂, hs₂, hp₁, hp₂⟩, _, _⟩
    exact Set.mem_biUnion hs₁ (Set.mem_biUnion hs₂ ⟨hp₁, hp₂⟩)
  exact (S₁.finite_toSet.biUnion fun s₁ hs₁ =>
    S₂.finite_toSet.biUnion fun s₂ hs₂ => (hno s₁ hs₁ s₂ hs₂).finite).subset hsub

private lemma card_openEnv_at_endpointsX_le {S₁ S₂ : Finset NonverticalSegment}
    (hno : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton) {xs : Finset ℝ} :
    {p ∈ OpenEnvelopeIntersections S₁ S₂ |
      p 0 ∈ xs ∧ ∃ s₁ ∈ S₁, p ∈ s₁.openSet}.ncard ≤ 2 * xs.card := by
  classical
  have hfin : ({p ∈ OpenEnvelopeIntersections S₁ S₂ |
      p 0 ∈ xs ∧ ∃ s₁ ∈ S₁, p ∈ s₁.openSet}).Finite :=
    (finite_openEnvelopeIntersections hno).subset (fun _ h => h.1)
  let F := hfin.toFinset
  rw [Set.ncard_eq_toFinset_card _ hfin]
  let FL := F.filter (fun p => OnOpenLowerEnvelope S₁ p)
  let FU := F.filter (fun p => OnOpenUpperEnvelope S₁ p)
  have hsub : F ⊆ FL ∪ FU := fun p hp => by
    rcases ((Set.Finite.mem_toFinset hfin).mp hp).1.2.1 with hL | hU
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hL⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hU⟩)
  have hFL : FL.card ≤ xs.card := by
    refine Finset.card_le_card_of_injOn (fun p => p 0)
      (fun p hp => ((Set.Finite.mem_toFinset hfin).mp (Finset.mem_filter.mp hp).1).2.1)
      (fun p hp q hq heq => ?_)
    dsimp only at heq
    have hpF := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_filter.mp hp).1
    have hqF := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_filter.mp hq).1
    rcases hpF.2.2 with ⟨s₁, hs₁, hp₁⟩
    rcases hqF.2.2 with ⟨s₂, hs₂, hq₂⟩
    have h1 : p 1 ≤ q 1 := by
      have := (Finset.mem_filter.mp hp).2.2 s₂ hs₂ (heq ▸ hq₂.1)
      rwa [heq, ← hq₂.2] at this
    have h2 : q 1 ≤ p 1 := by
      have := (Finset.mem_filter.mp hq).2.2 s₁ hs₁ (heq ▸ hp₁.1)
      rwa [← heq, ← hp₁.2] at this
    exact point2_ext heq (le_antisymm h1 h2)
  have hFU : FU.card ≤ xs.card := by
    refine Finset.card_le_card_of_injOn (fun p => p 0)
      (fun p hp => ((Set.Finite.mem_toFinset hfin).mp (Finset.mem_filter.mp hp).1).2.1)
      (fun p hp q hq heq => ?_)
    dsimp only at heq
    have hpF := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_filter.mp hp).1
    have hqF := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_filter.mp hq).1
    rcases hpF.2.2 with ⟨s₁, hs₁, hp₁⟩
    rcases hqF.2.2 with ⟨s₂, hs₂, hq₂⟩
    have h1 : q 1 ≤ p 1 := by
      have := (Finset.mem_filter.mp hp).2.2 s₂ hs₂ (heq ▸ hq₂.1)
      rwa [heq, ← hq₂.2] at this
    have h2 : p 1 ≤ q 1 := by
      have := (Finset.mem_filter.mp hq).2.2 s₁ hs₁ (heq ▸ hp₁.1)
      rwa [← heq, ← hp₁.2] at this
    exact point2_ext heq (le_antisymm h2 h1)
  calc F.card ≤ (FL ∪ FU).card := Finset.card_le_card hsub
    _ ≤ FL.card + FU.card := Finset.card_union_le _ _
    _ ≤ xs.card + xs.card := Nat.add_le_add hFL hFU
    _ = 2 * xs.card := by ring

private noncomputable def endpointPts (S : Finset NonverticalSegment) : Finset Point2 := by
  classical
  exact S.image NonverticalSegment.leftEndpoint ∪ S.image NonverticalSegment.rightEndpoint

private lemma card_endpointPts_le (S : Finset NonverticalSegment) :
    (endpointPts S).card ≤ 2 * S.card := by
  classical
  calc (endpointPts S).card
      ≤ (S.image NonverticalSegment.leftEndpoint).card +
          (S.image NonverticalSegment.rightEndpoint).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * S.card := by ring

private lemma mem_openSet_or_mem_endpointPts {S : Finset NonverticalSegment}
    {s : NonverticalSegment} (hs : s ∈ S) {p : Point2} (hp : p ∈ s.toSet) :
    p ∈ s.openSet ∨ p ∈ endpointPts S := by
  classical
  by_cases hL : p 0 = s.xLeft
  · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs,
      point2_ext hL.symm (by simp [NonverticalSegment.leftEndpoint, hp.2, hL])⟩))
  · by_cases hR : p 0 = s.xRight
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs,
        point2_ext hR.symm (by simp [NonverticalSegment.rightEndpoint, hp.2, hR])⟩))
    · exact Or.inl ⟨⟨lt_of_le_of_ne hp.1.1 (Ne.symm hL), lt_of_le_of_ne hp.1.2 hR⟩, hp.2⟩

end SlabHelpers

section Lemma5

/-- **Lemma 5** (`\label{lem_seg_noint}`, `main.tex:150–156`), open-envelope version:
when both `S₁` and `S₂` are pairwise open-interior-disjoint and no pair overlaps in more than
one point, `(OpenEnvelopeIntersections S₁ S₂).ncard ≤ 20 * ((S₁ : Set _) ∪ S₂).ncard`. -/
theorem card_openEnvelopeIntersections_two_nonintersecting
    {S₁ S₂ : Finset NonverticalSegment}
    (hdisj₁ : PairwiseOpenDisjointSegs S₁) (hdisj₂ : PairwiseOpenDisjointSegs S₂)
    (hno : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton) :
    (OpenEnvelopeIntersections S₁ S₂).ncard ≤
      20 * ((S₁ : Set NonverticalSegment) ∪ S₂).ncard := by
  classical
  rw [← Finset.coe_union, Set.ncard_coe_finset]
  let xs : Finset ℝ := endpointsX (S₁ ∪ S₂)
  have hxs_le : xs.card ≤ 2 * (S₁ ∪ S₂).card := card_endpointsX_le (S₁ ∪ S₂)
  have hsub₁ : endpointsX S₁ ⊆ xs := fun x hx => by
    simp only [endpointsX, xs, Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact Or.inl ⟨s, Or.inl hs, rfl⟩
    · exact Or.inr ⟨s, Or.inl hs, rfl⟩
  have hsub₂ : endpointsX S₂ ⊆ xs := fun x hx => by
    simp only [endpointsX, xs, Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact Or.inl ⟨s, Or.inr hs, rfl⟩
    · exact Or.inr ⟨s, Or.inr hs, rfl⟩
  have hfin := finite_openEnvelopeIntersections hno
  let Epts : Set Point2 := (endpointPts (S₁ ∪ S₂) : Set Point2)
  let Bnd : Set Point2 :=
    {p ∈ OpenEnvelopeIntersections S₁ S₂ | p 0 ∈ xs ∧ ∃ s₁ ∈ S₁, p ∈ s₁.openSet}
  let Slab (b₁ b₂ : Bool) : Set Point2 :=
    {p ∈ OpenEnvelopeIntersections S₁ S₂ | p 0 ∉ xs ∧
      (if b₁ then OnOpenLowerEnvelope S₁ p else OnOpenUpperEnvelope S₁ p) ∧
      (if b₂ then OnOpenLowerEnvelope S₂ p else OnOpenUpperEnvelope S₂ p)}
  have hcover : OpenEnvelopeIntersections S₁ S₂ ⊆
      Epts ∪ Bnd ∪ (Slab true true ∪ Slab true false ∪ Slab false true ∪ Slab false false) := by
    intro p hp
    rcases hp.1 with ⟨s₁, hs₁, s₂, hs₂, hp₁, _⟩
    by_cases hx : p 0 ∈ xs
    · rcases mem_openSet_or_mem_endpointPts (Finset.mem_union_left _ hs₁) hp₁ with hopen | hept
      · exact Or.inl (Or.inr ⟨hp, hx, s₁, hs₁, hopen⟩)
      · exact Or.inl (Or.inl hept)
    · right
      rcases hp.2.1 with h1L | h1U <;> rcases hp.2.2 with h2L | h2U
      · exact Or.inl (Or.inl (Or.inl ⟨hp, hx, h1L, h2L⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hp, hx, h1L, h2U⟩))
      · exact Or.inl (Or.inr ⟨hp, hx, h1U, h2L⟩)
      · exact Or.inr ⟨hp, hx, h1U, h2U⟩
  have hSlab_le : ∀ b₁ b₂ : Bool, (Slab b₁ b₂).ncard ≤ xs.card := by
    intro b₁ b₂
    have hSfin : (Slab b₁ b₂).Finite := hfin.subset (fun _ h => h.1)
    rw [Set.ncard_eq_toFinset_card _ hSfin]
    have hcard_Ico : (Finset.Ico 1 xs.card).card ≤ xs.card := by simp
    refine (Finset.card_le_card_of_injOn (fun p => slabIdx xs (p 0)) (t := Finset.Ico 1 xs.card)
      ?_ ?_).trans hcard_Ico
    · intro p hp
      have hpS := (Set.Finite.mem_toFinset hSfin).mp hp
      rcases hpS.1.1 with ⟨s₁, hs₁, _, _, hp₁, _⟩
      have hLmem : s₁.xLeft ∈ xs := hsub₁ (xLeft_mem_endpointsX hs₁)
      have hRmem : s₁.xRight ∈ xs := hsub₁ (xRight_mem_endpointsX hs₁)
      rw [Finset.mem_coe, Finset.mem_Ico]
      refine ⟨Finset.card_pos.mpr ⟨s₁.xLeft, Finset.mem_filter.mpr
        ⟨hLmem, lt_of_le_of_ne hp₁.1.1 (fun h => hpS.2.1 (h ▸ hLmem))⟩⟩,
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq => by
            have : s₁.xRight ∈ xs.filter (· < p 0) := heq.symm ▸ hRmem
            have hRgt : p 0 < s₁.xRight :=
              lt_of_le_of_ne hp₁.1.2 (fun h => hpS.2.1 (h ▸ hRmem))
            linarith [(Finset.mem_filter.mp this).2]⟩)⟩
    · intro p hp q hq hslab
      have hpS := (Set.Finite.mem_toFinset hSfin).mp hp
      have hqS := (Set.Finite.mem_toFinset hSfin).mp hq
      rcases hpS.1.1 with ⟨s₁, hs₁, s₂, hs₂, hp₁, hp₂⟩
      rcases hqS.1.1 with ⟨t₁, ht₁, t₂, ht₂, hq₁, hq₂⟩
      have openOf : ∀ {T : Finset NonverticalSegment} {r : Point2} {s : NonverticalSegment},
          endpointsX T ⊆ xs → s ∈ T → r ∈ s.toSet → r 0 ∉ xs → r ∈ s.openSet :=
        fun hT hs hr hrx =>
          ⟨⟨lt_of_le_of_ne hr.1.1 (fun h => hrx (h ▸ hT (xLeft_mem_endpointsX hs))),
            lt_of_le_of_ne hr.1.2 (fun h => hrx (h ▸ hT (xRight_mem_endpointsX hs)))⟩, hr.2⟩
      have heq1 := same_env_segment_in_slab hdisj₁ hsub₁ b₁ hs₁ ht₁
        (openOf hsub₁ hs₁ hp₁ hpS.2.1) (openOf hsub₁ ht₁ hq₁ hqS.2.1)
        hpS.2.2.1 hqS.2.2.1 hpS.2.1 hqS.2.1 hslab
      have heq2 := same_env_segment_in_slab hdisj₂ hsub₂ b₂ hs₂ ht₂
        (openOf hsub₂ hs₂ hp₂ hpS.2.1) (openOf hsub₂ ht₂ hq₂ hqS.2.1)
        hpS.2.2.2 hqS.2.2.2 hpS.2.1 hqS.2.1 hslab
      subst heq1; subst heq2
      exact hno s₁ hs₁ s₂ hs₂ ⟨hp₁, hp₂⟩ ⟨hq₁, hq₂⟩
  have hEpts : Epts.ncard ≤ 2 * (S₁ ∪ S₂).card := by
    rw [Set.ncard_coe_finset]; exact card_endpointPts_le (S₁ ∪ S₂)
  have hBnd : Bnd.ncard ≤ 2 * xs.card := card_openEnv_at_endpointsX_le hno
  have hBnd_fin : Bnd.Finite := hfin.subset (fun _ h => h.1)
  have hSlab_fin : ∀ b₁ b₂ : Bool, (Slab b₁ b₂).Finite := fun _ _ => hfin.subset (fun _ h => h.1)
  have hU1 : (Epts ∪ Bnd ∪ (Slab true true ∪ Slab true false ∪
      Slab false true ∪ Slab false false)).Finite :=
    ((Finset.finite_toSet _).union hBnd_fin).union
      ((((hSlab_fin true true).union (hSlab_fin true false)).union
        (hSlab_fin false true)).union (hSlab_fin false false))
  have h1 := Set.ncard_le_ncard hcover hU1
  have h2 := Set.ncard_union_le (Epts ∪ Bnd)
    (Slab true true ∪ Slab true false ∪ Slab false true ∪ Slab false false)
  have h3 := Set.ncard_union_le Epts Bnd
  have h4 := Set.ncard_union_le (Slab true true ∪ Slab true false ∪ Slab false true)
    (Slab false false)
  have h5 := Set.ncard_union_le (Slab true true ∪ Slab true false) (Slab false true)
  have h6 := Set.ncard_union_le (Slab true true) (Slab true false)
  have hTT := hSlab_le true true
  have hTF := hSlab_le true false
  have hFT := hSlab_le false true
  have hFF := hSlab_le false false
  omega

/-- **Lemma 5** (`\label{lem_seg_noint}`, `main.tex:150–156`):
Let `S₁` and `S₂` be two collections of nonvertical line segments in the plane with
`|S₁ ∪ S₂| = n`, such that within each `Sᵢ` no two segments intersect (and no pair overlaps in
more than one point). Then the number of envelope intersections between `S₁` and `S₂` is at
most `20 * ((S₁ : Set NonverticalSegment) ∪ S₂).ncard` (`O(n)`). -/
theorem card_envelopeIntersections_two_nonintersecting
    {S₁ S₂ : Finset NonverticalSegment}
    (hdisj₁ : PairwiseDisjointSegs S₁) (hdisj₂ : PairwiseDisjointSegs S₂)
    (hno : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton) :
    (EnvelopeIntersections S₁ S₂).ncard ≤
      20 * ((S₁ : Set NonverticalSegment) ∪ S₂).ncard :=
  (Set.ncard_le_ncard (envelopeIntersections_subset_open S₁ S₂)
    (finite_openEnvelopeIntersections hno)).trans
    (card_openEnvelopeIntersections_two_nonintersecting hdisj₁.toOpen hdisj₂.toOpen hno)

end Lemma5

section Lemma6

/-- Unified core bound for **Lemma 6**: points `p` strictly between
endpoint `x`-coordinates of `S₁`, lying on the `b₁`-envelope of `S₁` and the lower envelope of
`S₂`, witnessed by `s₁ ∈ S₁, s₂ ∈ S₂` with `s₁.slope < s₂.slope`. -/
private lemma card_relevant_base_le {S₁ S₂ : Finset NonverticalSegment}
    (hdisj₁ : PairwiseOpenDisjointSegs S₁)
    (hno : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton) (b₁ : Bool) :
    {p ∈ OpenEnvelopeIntersections S₁ S₂ |
      p 0 ∉ endpointsX S₁ ∧
      (if b₁ then OnOpenLowerEnvelope S₁ p else OnOpenUpperEnvelope S₁ p) ∧
      OnOpenLowerEnvelope S₂ p ∧
      ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, p ∈ s₁.openSet ∧ p ∈ s₂.toSet ∧ s₁.slope < s₂.slope}.ncard
      ≤ 2 * S₁.card + S₂.card := by
  classical
  let xs := endpointsX S₁
  let A : Set Point2 :=
    {p ∈ OpenEnvelopeIntersections S₁ S₂ |
      p 0 ∉ xs ∧ (if b₁ then OnOpenLowerEnvelope S₁ p else OnOpenUpperEnvelope S₁ p) ∧
      OnOpenLowerEnvelope S₂ p ∧
      ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, p ∈ s₁.openSet ∧ p ∈ s₂.toSet ∧ s₁.slope < s₂.slope}
  have hAfin : A.Finite := (finite_openEnvelopeIntersections hno).subset (fun _ h => h.1)
  let P := hAfin.toFinset
  rw [Set.ncard_eq_toFinset_card A hAfin]
  have hw_ex : ∀ p : Point2, p ∈ P →
      ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, p ∈ s₁.openSet ∧ p ∈ s₂.toSet ∧ s₁.slope < s₂.slope :=
    fun p hp => ((Set.Finite.mem_toFinset hAfin).mp hp).2.2.2.2
  let w₁ : ∀ p ∈ P, NonverticalSegment := fun p hp => (hw_ex p hp).choose
  let w₂ : ∀ p ∈ P, NonverticalSegment := fun p hp => (hw_ex p hp).choose_spec.2.choose
  have hw₁_mem : ∀ p (hp : p ∈ P), w₁ p hp ∈ S₁ := fun p hp => (hw_ex p hp).choose_spec.1
  have hw₂_mem : ∀ p (hp : p ∈ P), w₂ p hp ∈ S₂ :=
    fun p hp => (hw_ex p hp).choose_spec.2.choose_spec.1
  have hw_prop : ∀ p (hp : p ∈ P),
      p ∈ (w₁ p hp).openSet ∧ p ∈ (w₂ p hp).toSet ∧ (w₁ p hp).slope < (w₂ p hp).slope :=
    fun p hp => (hw_ex p hp).choose_spec.2.choose_spec.2
  let wit₂ : Point2 → Option NonverticalSegment := fun p =>
    if hp : p ∈ P then some (w₂ p hp) else none
  let P_first := P.filter (fun p => ∀ q ∈ P, wit₂ q = wit₂ p → p 0 ≤ q 0)
  let P_rest := P.filter (fun p => ¬ ∀ q ∈ P, wit₂ q = wit₂ p → p 0 ≤ q 0)
  have hPsplit : P.card = P_first.card + P_rest.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hfirst_le : P_first.card ≤ S₂.card := by
    refine Finset.card_le_card_of_injOn
      (fun p => (wit₂ p).getD ⟨0, 1, 0, 0, zero_lt_one⟩) ?_ ?_
    · intro p hp
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      simp only [wit₂, hpP, ↓reduceDIte, Option.getD_some]
      exact hw₂_mem p hpP
    · intro p hp q hq heq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hweq : w₂ p hp'.1 = w₂ q hq'.1 := by simpa [wit₂, hp'.1, hq'.1] using heq
      have hwit_eq : wit₂ q = wit₂ p := by simp [wit₂, hp'.1, hq'.1, hweq]
      have hx : p 0 = q 0 :=
        le_antisymm (hp'.2 q hq'.1 hwit_eq) (hq'.2 p hp'.1 hwit_eq.symm)
      have hp2 := (hw_prop p hp'.1).2.1
      have hq2 := (hw_prop q hq'.1).2.1
      rw [← hweq] at hq2
      exact point2_ext hx (hp2.2.trans ((congrArg (w₂ p hp'.1).eval hx).trans hq2.2.symm))
  have hrest_le : P_rest.card ≤ 2 * S₁.card := by
    have hIco : (Finset.Ico 1 xs.card).card ≤ 2 * S₁.card := by
      have hxs_le : xs.card ≤ 2 * S₁.card := card_endpointsX_le S₁
      simp only [Nat.card_Ico]; omega
    refine (Finset.card_le_card_of_injOn (fun p => slabIdx xs (p 0))
      (t := Finset.Ico 1 xs.card) ?_ ?_).trans hIco
    · intro p hp
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hmem1 := hw₁_mem p hpP
      have hop1 := (hw_prop p hpP).1
      rw [Finset.mem_coe, Finset.mem_Ico]
      refine ⟨Finset.card_pos.mpr
        ⟨(w₁ p hpP).xLeft, Finset.mem_filter.mpr ⟨xLeft_mem_endpointsX hmem1, hop1.1.1⟩⟩,
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq => by
            have : (w₁ p hpP).xRight ∈ xs.filter (· < p 0) :=
              heq.symm ▸ xRight_mem_endpointsX hmem1
            linarith [(Finset.mem_filter.mp this).2, hop1.1.2]⟩)⟩
    · intro p hp q hq hslab
      by_contra hpq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hpA := (Set.Finite.mem_toFinset hAfin).mp hp'.1
      have hqA := (Set.Finite.mem_toFinset hAfin).mp hq'.1
      have hsame := same_env_segment_in_slab hdisj₁ (Finset.Subset.refl _) b₁
        (hw₁_mem p hp'.1) (hw₁_mem q hq'.1) (hw_prop p hp'.1).1 (hw_prop q hq'.1).1
        hpA.2.2.1 hqA.2.2.1 hpA.2.1 hqA.2.1 hslab
      have hxne : p 0 ≠ q 0 := fun hx => hpq (point2_ext hx
        (by rw [(hw_prop p hp'.1).1.2, (hw_prop q hq'.1).1.2, hsame, hx]))
      have key : ∀ (a b : Point2) (ha : a ∈ P_rest) (hb : b ∈ P_rest),
          slabIdx xs (a 0) = slabIdx xs (b 0) → a 0 < b 0 → False := by
        intro a b ha hb hsb hab
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        have haA := (Set.Finite.mem_toFinset hAfin).mp ha'.1
        have hbA := (Set.Finite.mem_toFinset hAfin).mp hb'.1
        have hs1eq := same_env_segment_in_slab hdisj₁ (Finset.Subset.refl _) b₁
          (hw₁_mem a ha'.1) (hw₁_mem b hb'.1) (hw_prop a ha'.1).1 (hw_prop b hb'.1).1
          haA.2.2.1 hbA.2.2.1 haA.2.1 hbA.2.1 hsb
        have hnot := hb'.2; push Not at hnot
        rcases hnot with ⟨r, hrP, hrwit, hrb⟩
        have hrA := (Set.Finite.mem_toFinset hAfin).mp hrP
        have hs2eq : w₂ r hrP = w₂ b hb'.1 := by simpa [wit₂, hrP, hb'.1] using hrwit
        let s₁ := w₁ b hb'.1
        let s₂ := w₂ b hb'.1
        have hsl : s₁.slope < s₂.slope := (hw_prop b hb'.1).2.2
        have ha1 : a ∈ s₁.openSet := by simpa [s₁, ← hs1eq] using (hw_prop a ha'.1).1
        have hb1 : b ∈ s₁.openSet := (hw_prop b hb'.1).1
        have hb2 : b ∈ s₂.toSet := (hw_prop b hb'.1).2.1
        have hr2 : r ∈ s₂.toSet := by simpa [s₂, ← hs2eq] using (hw_prop r hrP).2.1
        rcases lt_or_ge (r 0) (a 0) with hra | har
        · have ha_in_s2 : a 0 ∈ Ioo s₂.xLeft s₂.xRight :=
            ⟨lt_of_le_of_lt hr2.1.1 hra, lt_of_lt_of_le hab hb2.1.2⟩
          have hbelow : s₂.eval (a 0) < a 1 := by
            have hb_eq : s₁.eval (b 0) = s₂.eval (b 0) := hb1.2.symm.trans hb2.2
            have ha_eq : a 1 = s₁.eval (a 0) := ha1.2
            simp only [NonverticalSegment.eval] at hb_eq ha_eq ⊢; nlinarith
          linarith [haA.2.2.2.1.2 s₂ (hw₂_mem b hb'.1) ha_in_s2]
        · have hsb_r : slabIdx xs (r 0) = slabIdx xs (b 0) := by
            have h1 := slabIdx_mono (xs := xs) har
            have h2 := slabIdx_mono (xs := xs) hrb.le
            omega
          have hr1_eq := same_env_segment_in_slab hdisj₁ (Finset.Subset.refl _) b₁
            (hw₁_mem r hrP) (hw₁_mem b hb'.1) (hw_prop r hrP).1 hb1
            hrA.2.2.1 hbA.2.2.1 hrA.2.1 hbA.2.1 hsb_r
          have hr1 : r ∈ s₁.toSet :=
            ⟨Ioo_subset_Icc_self (by simpa [s₁, ← hr1_eq] using (hw_prop r hrP).1.1),
              by simpa [s₁, ← hr1_eq] using (hw_prop r hrP).1.2⟩
          have hrb_eq := NonverticalSegment.eq_of_mem_toSet_of_slope_ne hsl.ne
            hr1 hr2 (s₁.openSet_subset_toSet hb1) hb2
          linarith [congrArg (fun u : Point2 => u 0) hrb_eq]
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · exact key p q hp hq hslab hlt
      · exact key q p hq hp hslab.symm hgt
  change P.card ≤ 2 * S₁.card + S₂.card
  omega

private lemma card_relevant_case_le {S₁ S₂ : Finset NonverticalSegment}
    (hdisj₁ : PairwiseOpenDisjointSegs S₁)
    (hno : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton)
    (e₁ e₂ sl : Bool) :
    {p ∈ OpenEnvelopeIntersections S₁ S₂ |
      p 0 ∉ endpointsX S₁ ∧
      (if e₁ then OnOpenLowerEnvelope S₁ p else OnOpenUpperEnvelope S₁ p) ∧
      (if e₂ then OnOpenLowerEnvelope S₂ p else OnOpenUpperEnvelope S₂ p) ∧
      ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, p ∈ s₁.openSet ∧ p ∈ s₂.toSet ∧
        (if sl then s₁.slope < s₂.slope else s₂.slope < s₁.slope)}.ncard
      ≤ 2 * S₁.card + S₂.card := by
  classical
  have core_sl : ∀ (T₁ T₂ : Finset NonverticalSegment),
      PairwiseOpenDisjointSegs T₁ →
      (∀ s₁ ∈ T₁, ∀ s₂ ∈ T₂, (s₁.toSet ∩ s₂.toSet).Subsingleton) →
      ∀ b₁ sl' : Bool,
      {p ∈ OpenEnvelopeIntersections T₁ T₂ |
        p 0 ∉ endpointsX T₁ ∧
        (if b₁ then OnOpenLowerEnvelope T₁ p else OnOpenUpperEnvelope T₁ p) ∧
        OnOpenLowerEnvelope T₂ p ∧
        ∃ s₁ ∈ T₁, ∃ s₂ ∈ T₂, p ∈ s₁.openSet ∧ p ∈ s₂.toSet ∧
          (if sl' then s₁.slope < s₂.slope else s₂.slope < s₁.slope)}.ncard
        ≤ 2 * T₁.card + T₂.card := by
    intro T₁ T₂ hD₁ hN b₁ sl'
    cases sl' with
    | true => exact card_relevant_base_le hD₁ hN b₁
    | false =>
      let R₁ := T₁.image NonverticalSegment.reflectX
      let R₂ := T₂.image NonverticalSegment.reflectX
      have hD₁R := pairwiseOpenDisjoint_image_reflectX hD₁
      have hNR : ∀ s₁ ∈ R₁, ∀ s₂ ∈ R₂, (s₁.toSet ∩ s₂.toSet).Subsingleton := by
        intro a ha b hb p hp q hq
        rcases Finset.mem_image.mp ha with ⟨s, hs, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
        have hfx : ∀ r ∈ s.reflectX.toSet ∩ t.reflectX.toSet,
            NonverticalSegment.flipX r ∈ s.toSet ∩ t.toSet := fun r hr =>
          ⟨(NonverticalSegment.flipX_mem_reflectX_toSet_iff (s := s)
              (p := NonverticalSegment.flipX r)).mp (by simpa using hr.1),
           (NonverticalSegment.flipX_mem_reflectX_toSet_iff (s := t)
              (p := NonverticalSegment.flipX r)).mp (by simpa using hr.2)⟩
        simpa [NonverticalSegment.flipX_flipX] using
          congrArg NonverticalSegment.flipX (hN s hs t ht (hfx p hp) (hfx q hq))
      have hEnvL : ∀ (U : Finset NonverticalSegment) {p : Point2}, OnOpenLowerEnvelope U p →
          OnOpenLowerEnvelope (U.image NonverticalSegment.reflectX) (NonverticalSegment.flipX p) :=
        fun U p hp => ⟨let ⟨s, hs, hps⟩ := hp.1
          ⟨s.reflectX, Finset.mem_image_of_mem _ hs,
            NonverticalSegment.flipX_mem_reflectX_toSet_iff.mpr hps⟩,
          fun s' hs' hx => by
            rcases Finset.mem_image.mp hs' with ⟨s, hs, rfl⟩
            simp only [NonverticalSegment.flipX, mkPoint2_zero, mkPoint2_one,
              NonverticalSegment.reflectX_eval, neg_neg]
            simp only [NonverticalSegment.flipX, mkPoint2_zero, NonverticalSegment.reflectX,
              Set.mem_Ioo] at hx
            exact hp.2 s hs ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩⟩
      have hEnvU : ∀ (U : Finset NonverticalSegment) {p : Point2}, OnOpenUpperEnvelope U p →
          OnOpenUpperEnvelope (U.image NonverticalSegment.reflectX) (NonverticalSegment.flipX p) :=
        fun U p hp => ⟨let ⟨s, hs, hps⟩ := hp.1
          ⟨s.reflectX, Finset.mem_image_of_mem _ hs,
            NonverticalSegment.flipX_mem_reflectX_toSet_iff.mpr hps⟩,
          fun s' hs' hx => by
            rcases Finset.mem_image.mp hs' with ⟨s, hs, rfl⟩
            simp only [NonverticalSegment.flipX, mkPoint2_zero, mkPoint2_one,
              NonverticalSegment.reflectX_eval, neg_neg]
            simp only [NonverticalSegment.flipX, mkPoint2_zero, NonverticalSegment.reflectX,
              Set.mem_Ioo] at hx
            exact hp.2 s hs ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩⟩
      let S_src := {p ∈ OpenEnvelopeIntersections T₁ T₂ |
        p 0 ∉ endpointsX T₁ ∧
        (if b₁ then OnOpenLowerEnvelope T₁ p else OnOpenUpperEnvelope T₁ p) ∧
        OnOpenLowerEnvelope T₂ p ∧
        ∃ s₁ ∈ T₁, ∃ s₂ ∈ T₂, p ∈ s₁.openSet ∧ p ∈ s₂.toSet ∧ s₂.slope < s₁.slope}
      let S_dst := {p ∈ OpenEnvelopeIntersections R₁ R₂ |
        p 0 ∉ endpointsX R₁ ∧
        (if b₁ then OnOpenLowerEnvelope R₁ p else OnOpenUpperEnvelope R₁ p) ∧
        OnOpenLowerEnvelope R₂ p ∧
        ∃ s₁ ∈ R₁, ∃ s₂ ∈ R₂, p ∈ s₁.openSet ∧ p ∈ s₂.toSet ∧ s₁.slope < s₂.slope}
      have himg : NonverticalSegment.flipX '' S_src ⊆ S_dst := by
        rintro _ ⟨p, ⟨_, hpx, hp1, hp2, s₁, hs₁, s₂, hs₂, hp1o, hp2t, hsl⟩, rfl⟩
        have hpxR : (NonverticalSegment.flipX p) 0 ∉ endpointsX R₁ := fun hmem => hpx (by
          simp only [endpointsX, R₁, NonverticalSegment.flipX, mkPoint2_zero,
            NonverticalSegment.reflectX, Finset.mem_union, Finset.mem_image] at hmem ⊢
          rcases hmem with ⟨_, ⟨s, hs, rfl⟩, heq⟩ | ⟨_, ⟨s, hs, rfl⟩, heq⟩
          · exact Or.inr ⟨s, hs, by linarith⟩
          · exact Or.inl ⟨s, hs, by linarith⟩)
        refine ⟨⟨⟨s₁.reflectX, Finset.mem_image_of_mem _ hs₁,
            s₂.reflectX, Finset.mem_image_of_mem _ hs₂,
            NonverticalSegment.flipX_mem_reflectX_toSet_iff.mpr (s₁.openSet_subset_toSet hp1o),
            NonverticalSegment.flipX_mem_reflectX_toSet_iff.mpr hp2t⟩,
            by cases b₁ <;> [exact Or.inr (hEnvU T₁ hp1); exact Or.inl (hEnvL T₁ hp1)],
            Or.inl (hEnvL T₂ hp2)⟩, hpxR,
            by cases b₁ <;> [exact hEnvU T₁ hp1; exact hEnvL T₁ hp1],
            hEnvL T₂ hp2, s₁.reflectX, Finset.mem_image_of_mem _ hs₁,
            s₂.reflectX, Finset.mem_image_of_mem _ hs₂,
            NonverticalSegment.flipX_mem_reflectX_openSet_iff.mpr hp1o,
            NonverticalSegment.flipX_mem_reflectX_toSet_iff.mpr hp2t,
            by simp only [NonverticalSegment.reflectX]; linarith⟩
      have hinjX : Function.Injective NonverticalSegment.flipX := fun p q h => by
        simpa [NonverticalSegment.flipX_flipX] using congrArg NonverticalSegment.flipX h
      have hcard_le : S_src.ncard ≤ S_dst.ncard := by
        rw [← Set.ncard_image_of_injective S_src hinjX]
        exact Set.ncard_le_ncard himg
          ((finite_openEnvelopeIntersections hNR).subset (fun _ h => h.1))
      have hR1 : R₁.card ≤ T₁.card := Finset.card_image_le
      have hR2 : R₂.card ≤ T₂.card := Finset.card_image_le
      have hbase : S_dst.ncard ≤ 2 * R₁.card + R₂.card := card_relevant_base_le hD₁R hNR b₁
      exact hcard_le.trans (hbase.trans (by omega))
  cases e₂ with
  | true => exact core_sl S₁ S₂ hdisj₁ hno e₁ sl
  | false =>
    let R₁ := S₁.image NonverticalSegment.reflectY
    let R₂ := S₂.image NonverticalSegment.reflectY
    have hD₁R := pairwiseOpenDisjoint_image_reflectY hdisj₁
    have hNR : ∀ s₁ ∈ R₁, ∀ s₂ ∈ R₂, (s₁.toSet ∩ s₂.toSet).Subsingleton := by
      intro a ha b hb p hp q hq
      rcases Finset.mem_image.mp ha with ⟨s, hs, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
      have hfy : ∀ r ∈ s.reflectY.toSet ∩ t.reflectY.toSet,
          NonverticalSegment.flipY r ∈ s.toSet ∩ t.toSet := fun r hr =>
        ⟨(NonverticalSegment.flipY_mem_reflectY_toSet_iff (s := s)
            (p := NonverticalSegment.flipY r)).mp (by simpa using hr.1),
         (NonverticalSegment.flipY_mem_reflectY_toSet_iff (s := t)
            (p := NonverticalSegment.flipY r)).mp (by simpa using hr.2)⟩
      simpa [NonverticalSegment.flipY_flipY] using
        congrArg NonverticalSegment.flipY (hno s hs t ht (hfy p hp) (hfy q hq))
    have hEnvLU : ∀ (U : Finset NonverticalSegment) {p : Point2}, OnOpenLowerEnvelope U p →
        OnOpenUpperEnvelope (U.image NonverticalSegment.reflectY) (NonverticalSegment.flipY p) :=
      fun U p hp => ⟨let ⟨s, hs, hps⟩ := hp.1
        ⟨s.reflectY, Finset.mem_image_of_mem _ hs,
          NonverticalSegment.flipY_mem_reflectY_toSet_iff.mpr hps⟩,
        fun s' hs' hx => by
          rcases Finset.mem_image.mp hs' with ⟨s, hs, rfl⟩
          simp only [NonverticalSegment.flipY, mkPoint2_zero, mkPoint2_one,
            NonverticalSegment.reflectY_eval, neg_le_neg_iff]
          exact hp.2 s hs hx⟩
    have hEnvUL : ∀ (U : Finset NonverticalSegment) {p : Point2}, OnOpenUpperEnvelope U p →
        OnOpenLowerEnvelope (U.image NonverticalSegment.reflectY) (NonverticalSegment.flipY p) :=
      fun U p hp => ⟨let ⟨s, hs, hps⟩ := hp.1
        ⟨s.reflectY, Finset.mem_image_of_mem _ hs,
          NonverticalSegment.flipY_mem_reflectY_toSet_iff.mpr hps⟩,
        fun s' hs' hx => by
          rcases Finset.mem_image.mp hs' with ⟨s, hs, rfl⟩
          simp only [NonverticalSegment.flipY, mkPoint2_zero, mkPoint2_one,
            NonverticalSegment.reflectY_eval, neg_le_neg_iff]
          exact hp.2 s hs hx⟩
    let S_src := {p ∈ OpenEnvelopeIntersections S₁ S₂ |
      p 0 ∉ endpointsX S₁ ∧
      (if e₁ then OnOpenLowerEnvelope S₁ p else OnOpenUpperEnvelope S₁ p) ∧
      OnOpenUpperEnvelope S₂ p ∧
      ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, p ∈ s₁.openSet ∧ p ∈ s₂.toSet ∧
        (if sl then s₁.slope < s₂.slope else s₂.slope < s₁.slope)}
    let S_dst := {p ∈ OpenEnvelopeIntersections R₁ R₂ |
      p 0 ∉ endpointsX R₁ ∧
      (if !e₁ then OnOpenLowerEnvelope R₁ p else OnOpenUpperEnvelope R₁ p) ∧
      OnOpenLowerEnvelope R₂ p ∧
      ∃ s₁ ∈ R₁, ∃ s₂ ∈ R₂, p ∈ s₁.openSet ∧ p ∈ s₂.toSet ∧
        (if !sl then s₁.slope < s₂.slope else s₂.slope < s₁.slope)}
    have himg : NonverticalSegment.flipY '' S_src ⊆ S_dst := by
      rintro _ ⟨p, ⟨_, hpx, hp1, hp2, s₁, hs₁, s₂, hs₂, hp1o, hp2t, hsl⟩, rfl⟩
      have hpxR : (NonverticalSegment.flipY p) 0 ∉ endpointsX R₁ := fun hmem => hpx (by
        simp only [endpointsX, R₁, NonverticalSegment.flipY, mkPoint2_zero,
          NonverticalSegment.reflectY, Finset.mem_union, Finset.mem_image] at hmem ⊢
        rcases hmem with ⟨_, ⟨s, hs, rfl⟩, heq⟩ | ⟨_, ⟨s, hs, rfl⟩, heq⟩
        · exact Or.inl ⟨s, hs, heq⟩
        · exact Or.inr ⟨s, hs, heq⟩)
      refine ⟨⟨⟨s₁.reflectY, Finset.mem_image_of_mem _ hs₁,
          s₂.reflectY, Finset.mem_image_of_mem _ hs₂,
          NonverticalSegment.flipY_mem_reflectY_toSet_iff.mpr (s₁.openSet_subset_toSet hp1o),
          NonverticalSegment.flipY_mem_reflectY_toSet_iff.mpr hp2t⟩,
          by cases e₁ <;> [exact Or.inl (hEnvUL S₁ hp1); exact Or.inr (hEnvLU S₁ hp1)],
          Or.inl (hEnvUL S₂ hp2)⟩, hpxR,
          by cases e₁ <;> [exact hEnvUL S₁ hp1; exact hEnvLU S₁ hp1],
          hEnvUL S₂ hp2, s₁.reflectY, Finset.mem_image_of_mem _ hs₁,
          s₂.reflectY, Finset.mem_image_of_mem _ hs₂,
          NonverticalSegment.flipY_mem_reflectY_openSet_iff.mpr hp1o,
          NonverticalSegment.flipY_mem_reflectY_toSet_iff.mpr hp2t,
          by cases sl <;> simp only [NonverticalSegment.reflectY, Bool.not_false, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte] at hsl ⊢ <;> linarith⟩
    have hinjY : Function.Injective NonverticalSegment.flipY := fun p q h => by
      simpa [NonverticalSegment.flipY_flipY] using congrArg NonverticalSegment.flipY h
    have hcard_le : S_src.ncard ≤ S_dst.ncard := by
      rw [← Set.ncard_image_of_injective S_src hinjY]
      exact Set.ncard_le_ncard himg ((finite_openEnvelopeIntersections hNR).subset (fun _ h => h.1))
    have hR1 : R₁.card ≤ S₁.card := Finset.card_image_le
    have hR2 : R₂.card ≤ S₂.card := Finset.card_image_le
    exact hcard_le.trans ((core_sl R₁ R₂ hD₁R hNR (!e₁) (!sl)).trans (by omega))

/-- **Lemma 6** (`\label{lem_seg_one_noint}`, `main.tex:160–181`), open-envelope version:
if `S₁` is pairwise open-interior-disjoint (while segments in `S₂` may intersect) and no pair
overlaps in more than one point, then
`(OpenEnvelopeIntersections S₁ S₂).ncard ≤ 24 * S₁.card + 10 * S₂.card`. -/
theorem card_openEnvelopeIntersections_one_nonintersecting
    {S₁ S₂ : Finset NonverticalSegment}
    (hdisj₁ : PairwiseOpenDisjointSegs S₁)
    (hno : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton) :
    (OpenEnvelopeIntersections S₁ S₂).ncard ≤ 24 * S₁.card + 10 * S₂.card := by
  classical
  have hfin := finite_openEnvelopeIntersections hno
  let Epts : Set Point2 := (endpointPts S₁ ∪ endpointPts S₂ : Finset Point2)
  let Bnd : Set Point2 :=
    {p ∈ OpenEnvelopeIntersections S₁ S₂ | p 0 ∈ endpointsX S₁ ∧ ∃ s₁ ∈ S₁, p ∈ s₁.openSet}
  let Rel (e₁ e₂ sl : Bool) : Set Point2 :=
    {p ∈ OpenEnvelopeIntersections S₁ S₂ |
      p 0 ∉ endpointsX S₁ ∧
      (if e₁ then OnOpenLowerEnvelope S₁ p else OnOpenUpperEnvelope S₁ p) ∧
      (if e₂ then OnOpenLowerEnvelope S₂ p else OnOpenUpperEnvelope S₂ p) ∧
      ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, p ∈ s₁.openSet ∧ p ∈ s₂.toSet ∧
        (if sl then s₁.slope < s₂.slope else s₂.slope < s₁.slope)}
  have hcover : OpenEnvelopeIntersections S₁ S₂ ⊆
      Epts ∪ Bnd ∪
      (((Rel true true true ∪ Rel true true false) ∪
        (Rel true false true ∪ Rel true false false)) ∪
       ((Rel false true true ∪ Rel false true false) ∪
        (Rel false false true ∪ Rel false false false))) := by
    intro p hp
    rcases hp.1 with ⟨s₁, hs₁, s₂, hs₂, hp₁, hp₂⟩
    rcases mem_openSet_or_mem_endpointPts hs₁ hp₁ with hopen₁ | hept₁
    · by_cases hx : p 0 ∈ endpointsX S₁
      · exact Or.inl (Or.inr ⟨hp, hx, s₁, hs₁, hopen₁⟩)
      · rcases lt_trichotomy s₁.slope s₂.slope with hlt | heq | hgt
        · right
          rcases hp.2.1 with h1L | h1U <;> rcases hp.2.2 with h2L | h2U
          · exact Or.inl (Or.inl (Or.inl ⟨hp, hx, h1L, h2L, s₁, hs₁, s₂, hs₂, hopen₁, hp₂, hlt⟩))
          · exact Or.inl (Or.inr (Or.inl ⟨hp, hx, h1L, h2U, s₁, hs₁, s₂, hs₂, hopen₁, hp₂, hlt⟩))
          · exact Or.inr (Or.inl (Or.inl ⟨hp, hx, h1U, h2L, s₁, hs₁, s₂, hs₂, hopen₁, hp₂, hlt⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hp, hx, h1U, h2U, s₁, hs₁, s₂, hs₂, hopen₁, hp₂, hlt⟩))
        · rcases NonverticalSegment.mem_endpoints_of_slope_eq_of_subsingleton heq
              (hno s₁ hs₁ s₂ hs₂) hp₁ hp₂ with h1L | h1R | h2L | h2R
          · exact absurd h1L hopen₁.1.1.ne'
          · exact absurd h1R hopen₁.1.2.ne
          · exact Or.inl (Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s₂, hs₂,
                point2_ext h2L.symm (by simp [NonverticalSegment.leftEndpoint, hp₂.2, h2L])⟩)))))
          · exact Or.inl (Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s₂, hs₂,
                point2_ext h2R.symm (by simp [NonverticalSegment.rightEndpoint, hp₂.2, h2R])⟩)))))
        · right
          rcases hp.2.1 with h1L | h1U <;> rcases hp.2.2 with h2L | h2U
          · exact Or.inl (Or.inl (Or.inr ⟨hp, hx, h1L, h2L, s₁, hs₁, s₂, hs₂, hopen₁, hp₂, hgt⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨hp, hx, h1L, h2U, s₁, hs₁, s₂, hs₂, hopen₁, hp₂, hgt⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨hp, hx, h1U, h2L, s₁, hs₁, s₂, hs₂, hopen₁, hp₂, hgt⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hp, hx, h1U, h2U, s₁, hs₁, s₂, hs₂, hopen₁, hp₂, hgt⟩))
    · exact Or.inl (Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hept₁)))
  have hEpts : Epts.ncard ≤ 2 * S₁.card + 2 * S₂.card := by
    rw [Set.ncard_coe_finset]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_endpointPts_le S₁) (card_endpointPts_le S₂))
  have hBnd : Bnd.ncard ≤ 4 * S₁.card :=
    (card_openEnv_at_endpointsX_le hno).trans (by have := card_endpointsX_le S₁; omega)
  have hR : ∀ e₁ e₂ sl, (Rel e₁ e₂ sl).ncard ≤ 2 * S₁.card + S₂.card :=
    fun e₁ e₂ sl => card_relevant_case_le hdisj₁ hno e₁ e₂ sl
  have hRfin : ∀ e₁ e₂ sl, (Rel e₁ e₂ sl).Finite :=
    fun e₁ e₂ sl => hfin.subset (fun _ h => h.1)
  have hBnd_fin : Bnd.Finite := hfin.subset (fun _ h => h.1)
  have hUfin : (Epts ∪ Bnd ∪
      (((Rel true true true ∪ Rel true true false) ∪
        (Rel true false true ∪ Rel true false false)) ∪
       ((Rel false true true ∪ Rel false true false) ∪
        (Rel false false true ∪ Rel false false false)))).Finite :=
    ((Finset.finite_toSet _).union hBnd_fin).union
      ((((hRfin _ _ _).union (hRfin _ _ _)).union ((hRfin _ _ _).union (hRfin _ _ _))).union
       (((hRfin _ _ _).union (hRfin _ _ _)).union ((hRfin _ _ _).union (hRfin _ _ _))))
  have h1 := Set.ncard_le_ncard hcover hUfin
  have h2 := Set.ncard_union_le (Epts ∪ Bnd)
    ((((Rel true true true ∪ Rel true true false) ∪
       (Rel true false true ∪ Rel true false false)) ∪
      ((Rel false true true ∪ Rel false true false) ∪
       (Rel false false true ∪ Rel false false false))))
  have h3 := Set.ncard_union_le Epts Bnd
  have h4 := Set.ncard_union_le
    ((Rel true true true ∪ Rel true true false) ∪ (Rel true false true ∪ Rel true false false))
    ((Rel false true true ∪ Rel false true false) ∪ (Rel false false true ∪ Rel false false false))
  have h5 := Set.ncard_union_le (Rel true true true ∪ Rel true true false)
    (Rel true false true ∪ Rel true false false)
  have h6 := Set.ncard_union_le (Rel false true true ∪ Rel false true false)
    (Rel false false true ∪ Rel false false false)
  have h7 := Set.ncard_union_le (Rel true true true) (Rel true true false)
  have h8 := Set.ncard_union_le (Rel true false true) (Rel true false false)
  have h9 := Set.ncard_union_le (Rel false true true) (Rel false true false)
  have h10 := Set.ncard_union_le (Rel false false true) (Rel false false false)
  have hTTT := hR true true true
  have hTTF := hR true true false
  have hTFT := hR true false true
  have hTFF := hR true false false
  have hFTT := hR false true true
  have hFTF := hR false true false
  have hFFT := hR false false true
  have hFFF := hR false false false
  omega

/-- **Lemma 6** (`\label{lem_seg_one_noint}`, `main.tex:160–181`):
Let `S₁` and `S₂` be two collections of nonvertical line segments in the plane with
`|S₁ ∪ S₂| = n`, such that within `S₁` no two segments intersect (though segments within `S₂`
may intersect), and no pair overlaps in more than one point. Then the number of envelope
intersections between `S₁` and `S₂` is at most
`34 * ((S₁ : Set NonverticalSegment) ∪ S₂).ncard` (`O(n)`). -/
theorem card_envelopeIntersections_one_nonintersecting
    {S₁ S₂ : Finset NonverticalSegment}
    (hdisj₁ : PairwiseDisjointSegs S₁)
    (hno : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (s₁.toSet ∩ s₂.toSet).Subsingleton) :
    (EnvelopeIntersections S₁ S₂).ncard ≤
      34 * ((S₁ : Set NonverticalSegment) ∪ S₂).ncard := by
  classical
  rw [← Finset.coe_union, Set.ncard_coe_finset]
  have hfin := finite_openEnvelopeIntersections hno
  have h1 : S₁.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card Finset.subset_union_left
  have h2 : S₂.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card Finset.subset_union_right
  have hle := (Set.ncard_le_ncard (envelopeIntersections_subset_open S₁ S₂) hfin).trans
    (card_openEnvelopeIntersections_one_nonintersecting hdisj₁.toOpen hno)
  omega

end Lemma6

section RemarkBipartition

/-- **Remark** (Section 3, `main.tex:146–148`): Probabilistic bipartition bound.
Given a finite set `S` and a finite collection `E` of distinct pairs `(a, b)` in `S × S` with
`a ≠ b`, there exists a subset `S₁ ⊆ S` such that at least half of the pairs in `E` cross
between `S₁` and `S \ S₁`. -/
theorem exists_bipartition_ge_half_pairs {α : Type*} [DecidableEq α]
    (S : Finset α) (E : Finset (α × α))
    (hE : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2) :
    ∃ S₁ ⊆ S,
      E.card ≤ 2 * (E.filter (fun e => (e.1 ∈ S₁ ∧ e.2 ∉ S₁) ∨ (e.1 ∉ S₁ ∧ e.2 ∈ S₁))).card := by
  classical
  let cross : Finset α → Finset (α × α) :=
    fun S₁ => E.filter (fun e => (e.1 ∈ S₁ ∧ e.2 ∉ S₁) ∨ (e.1 ∉ S₁ ∧ e.2 ∈ S₁))
  have hsum : ∑ S₁ ∈ S.powerset, 2 * (cross S₁).card = S.powerset.card * E.card := by
    calc ∑ S₁ ∈ S.powerset, 2 * (cross S₁).card
        = ∑ S₁ ∈ S.powerset, ∑ e ∈ E,
            if (e.1 ∈ S₁ ∧ e.2 ∉ S₁) ∨ (e.1 ∉ S₁ ∧ e.2 ∈ S₁) then 2 else 0 := by
          refine Finset.sum_congr rfl fun S₁ _ => ?_
          rw [Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
      _ = ∑ e ∈ E, ∑ S₁ ∈ S.powerset,
            if (e.1 ∈ S₁ ∧ e.2 ∉ S₁) ∨ (e.1 ∉ S₁ ∧ e.2 ∈ S₁) then 2 else 0 := Finset.sum_comm
      _ = ∑ _e ∈ E, S.powerset.card := by
          refine Finset.sum_congr rfl fun e he => ?_
          rcases hE e he with ⟨h1, _, hne⟩
          let toggle : Finset α → Finset α :=
            fun A => if e.1 ∈ A then A.erase e.1 else insert e.1 A
          have htoggle_mem : ∀ A ∈ S.powerset, toggle A ∈ S.powerset := fun A hA => by
            rw [Finset.mem_powerset] at hA ⊢; dsimp only [toggle]; split_ifs
            · exact (Finset.erase_subset _ _).trans hA
            · exact Finset.insert_subset h1 hA
          have htoggle_inv : ∀ A ∈ S.powerset, toggle (toggle A) = A := fun A _ => by
            dsimp only [toggle]; split_ifs with hA1 hA2 hA3
            · exact absurd hA2 (Finset.notMem_erase e.1 A)
            · exact Finset.insert_erase hA1
            · exact Finset.erase_insert hA1
            · exact absurd (Finset.mem_insert_self e.1 A) hA3
          have htoggle_cross : ∀ A ∈ S.powerset,
              (((e.1 ∈ toggle A ∧ e.2 ∉ toggle A) ∨ (e.1 ∉ toggle A ∧ e.2 ∈ toggle A)) ↔
              ¬ ((e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.1 ∉ A ∧ e.2 ∈ A))) := fun A _ => by
            dsimp only [toggle]
            by_cases hA1 : e.1 ∈ A <;> by_cases hA2 : e.2 ∈ A <;> simp [hA1, hA2, hne.symm]
          let good := S.powerset.filter
            (fun A => (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.1 ∉ A ∧ e.2 ∈ A))
          let bad := S.powerset.filter
            (fun A => ¬ ((e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.1 ∉ A ∧ e.2 ∈ A)))
          have hgb : good.card = bad.card := by
            refine Finset.card_bij (fun A _ => toggle A) ?_ ?_ ?_
            · intro A hA
              have hA' := Finset.mem_filter.mp hA
              exact Finset.mem_filter.mpr
                ⟨htoggle_mem A hA'.1, fun h => (htoggle_cross A hA'.1).mp h hA'.2⟩
            · intro A hA B hB heq
              have := congrArg toggle heq
              rwa [htoggle_inv A (Finset.mem_filter.mp hA).1,
                htoggle_inv B (Finset.mem_filter.mp hB).1] at this
            · intro B hB
              have hB' := Finset.mem_filter.mp hB
              exact ⟨toggle B, Finset.mem_filter.mpr
                ⟨htoggle_mem B hB'.1, (htoggle_cross B hB'.1).mpr hB'.2⟩, htoggle_inv B hB'.1⟩
          have htot : good.card + bad.card = S.powerset.card :=
            Finset.card_filter_add_card_filter_not _
          have hsum_eq : (∑ S₁ ∈ S.powerset,
              if (e.1 ∈ S₁ ∧ e.2 ∉ S₁) ∨ (e.1 ∉ S₁ ∧ e.2 ∈ S₁) then 2 else 0) =
              2 * good.card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
          rw [hsum_eq]; omega
      _ = E.card * S.powerset.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = S.powerset.card * E.card := mul_comm _ _
  have hne : S.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset S⟩
  by_contra hlt; push Not at hlt
  have hstrict : ∑ S₁ ∈ S.powerset, 2 * (cross S₁).card < ∑ _S₁ ∈ S.powerset, E.card :=
    Finset.sum_lt_sum_of_nonempty hne fun S₁ hS₁ => hlt S₁ (Finset.mem_powerset.mp hS₁)
  rw [Finset.sum_const, smul_eq_mul, hsum] at hstrict
  exact lt_irrefl _ hstrict

end RemarkBipartition

section SlidingIntervalBound

/-- **1D Sliding-Interval Bound**: Suppose `T ⊆ Icc a b` (`b - a ≤ D`, `0 < d`) is a set of
legal parameters on a 1-dimensional motion segment, and every `t ∈ T` either blocks all
parameters in `(t, t + d)` or blocks all parameters in `(t - d, t)`. Then `T` is finite and
`T.ncard ≤ 2 * (Nat.floor (D / d) + 1)`. -/
theorem card_sliding_legal_le {a b D d : ℝ} (hd : 0 < d) (hab : b - a ≤ D)
    {T : Set ℝ} (hTsub : T ⊆ Icc a b)
    (hblock : ∀ t ∈ T, Disjoint T (Ioo t (t + d)) ∨ Disjoint T (Ioo (t - d) t)) :
    T.Finite ∧ T.ncard ≤ 2 * (Nat.floor (D / d) + 1) := by
  classical
  let K : ℕ := Nat.floor (D / d) + 1
  let Tpos : Set ℝ := {t ∈ T | Disjoint T (Ioo t (t + d))}
  let Tneg : Set ℝ := {t ∈ T | Disjoint T (Ioo (t - d) t)}
  have hbucket : ∀ (U : Set ℝ), U ⊆ T →
      (∀ t₁ ∈ U, ∀ t₂ ∈ U, t₁ < t₂ → d ≤ t₂ - t₁) → U.Finite ∧ U.ncard ≤ K := by
    intro U hUT hgap
    let f : ℝ → ℕ := fun t => Nat.floor ((t - a) / d)
    have hmaps : MapsTo f U (Finset.range K : Set ℕ) := by
      intro t ht
      have htI := hTsub (hUT ht)
      rw [Finset.mem_coe, Finset.mem_range]
      have hfl := Nat.floor_mono (div_le_div_of_nonneg_right (show t - a ≤ D by linarith [htI.2])
        hd.le)
      dsimp only [f, K]
      omega
    have hinj : InjOn f U := by
      intro t₁ ht₁ t₂ ht₂ heq
      by_contra hne
      have hstep : ∀ x y, x ∈ U → y ∈ U → x < y → f x < f y := fun x y hx hy hxy => by
        have h1 := hgap x hx y hy hxy
        have hxa : 0 ≤ (x - a) / d := div_nonneg (sub_nonneg.mpr (hTsub (hUT hx)).1) hd.le
        have hadd : (x - a) / d + 1 ≤ (y - a) / d := by
          rw [← div_self hd.ne', ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hd.le
        have hfl := Nat.floor_mono hadd
        rw [Nat.floor_add_one hxa] at hfl
        dsimp only [f]
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hstep t₁ t₂ ht₁ ht₂ hlt).ne heq
      · exact (hstep t₂ t₁ ht₂ ht₁ hgt).ne heq.symm
    have hUfin : U.Finite :=
      ((Finset.finite_toSet (Finset.range K)).subset
        (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj
    refine ⟨hUfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card U hUfin]
    calc hUfin.toFinset.card ≤ (Finset.range K).card :=
          Finset.card_le_card_of_injOn f
            (fun t ht => hmaps ((Set.Finite.mem_toFinset hUfin).mp ht))
            (fun t₁ ht₁ t₂ ht₂ h =>
              hinj ((Set.Finite.mem_toFinset hUfin).mp ht₁)
                ((Set.Finite.mem_toFinset hUfin).mp ht₂) h)
      _ = K := Finset.card_range K
  have hpos := hbucket Tpos (fun _ h => h.1) (fun t₁ ht₁ t₂ ht₂ hlt => by
    by_contra hlt_d; push Not at hlt_d
    exact Set.disjoint_left.mp ht₁.2 ht₂.1 ⟨hlt, by linarith⟩)
  have hneg := hbucket Tneg (fun _ h => h.1) (fun t₁ ht₁ t₂ ht₂ hlt => by
    by_contra hlt_d; push Not at hlt_d
    exact Set.disjoint_left.mp ht₂.2 ht₁.1 ⟨by linarith, hlt⟩)
  have hTcov : T ⊆ Tpos ∪ Tneg := fun t ht =>
    (hblock t ht).elim (fun hp => Or.inl ⟨ht, hp⟩) (fun hn => Or.inr ⟨ht, hn⟩)
  refine ⟨(hpos.1.union hneg.1).subset hTcov, ?_⟩
  have hle := (Set.ncard_le_ncard hTcov (hpos.1.union hneg.1)).trans (Set.ncard_union_le Tpos Tneg)
  omega

/-- Special case of the 1D sliding-interval bound on an open interval `Ioo a b` with `b - a ≤ d`
(as in Lemma 10 for strict generic contacts of a unit square or unit cube): at most `2` legal
placements exist along the 1D sliding segment. -/
theorem card_sliding_legal_le_two {a b d : ℝ} (hab : b - a ≤ d)
    {T : Set ℝ} (hTsub : T ⊆ Ioo a b)
    (hblock : ∀ t ∈ T, Disjoint T (Ioo t (t + d)) ∨ Disjoint T (Ioo (t - d) t)) :
    T.Finite ∧ T.ncard ≤ 2 := by
  classical
  let Tpos : Set ℝ := {t ∈ T | Disjoint T (Ioo t (t + d))}
  let Tneg : Set ℝ := {t ∈ T | Disjoint T (Ioo (t - d) t)}
  have hpos_sub : Tpos.Subsingleton := fun t₁ ht₁ t₂ ht₂ => by
    by_contra hne
    have h1 := hTsub ht₁.1; have h2 := hTsub ht₂.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mp ht₁.2 ht₂.1 ⟨hlt, by linarith [h1.1, h1.2, h2.1, h2.2, hab]⟩
    · exact Set.disjoint_left.mp ht₂.2 ht₁.1 ⟨hgt, by linarith [h1.1, h1.2, h2.1, h2.2, hab]⟩
  have hneg_sub : Tneg.Subsingleton := fun t₁ ht₁ t₂ ht₂ => by
    by_contra hne
    have h1 := hTsub ht₁.1; have h2 := hTsub ht₂.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mp ht₂.2 ht₁.1 ⟨by linarith [h1.1, h1.2, h2.1, h2.2, hab], hlt⟩
    · exact Set.disjoint_left.mp ht₁.2 ht₂.1 ⟨by linarith [h1.1, h1.2, h2.1, h2.2, hab], hgt⟩
  have hTcov : T ⊆ Tpos ∪ Tneg := fun t ht =>
    (hblock t ht).elim (fun hp => Or.inl ⟨ht, hp⟩) (fun hn => Or.inr ⟨ht, hn⟩)
  have hfin : (Tpos ∪ Tneg).Finite := hpos_sub.finite.union hneg_sub.finite
  refine ⟨hfin.subset hTcov, ?_⟩
  have h1 := (Set.ncard_le_ncard hTcov hfin).trans (Set.ncard_union_le Tpos Tneg)
  have hsub_le_one : ∀ {U : Set ℝ}, U.Subsingleton → U.ncard ≤ 1 := fun hU => by
    rcases hU.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp
  have h2 := hsub_le_one hpos_sub
  have h3 := hsub_le_one hneg_sub
  omega

end SlidingIntervalBound

end Papers.arxiv_2510_22386
