/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Betken, Aljosa Marjanovic, Katharina
   Proksch, "Extending Characterizations of Multivariate Laws via Distance Distributions",
   arXiv:2511.04870, https://arxiv.org/abs/2511.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2511_04870.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Quantitative $L^2$-Stability Bounds and Dimension-Dependent Rates

Quantitative stability inequalities bounding the $L^2(\mu)$ discrepancy between two probability
densities `f` and `g` in terms of Kolmogorov discrepancies between within-sample and
between-sample interpoint distance distributions (`\label{thm::inequality}`), together with the
dimension-aware convergence rate under Ahlfors $\alpha$-regularity and $\beta$-Hölder continuity
(`\label{cor::dim_corollary}`) and its specialization to Euclidean spaces with Lipschitz densities
(Section 2, Remark 4).

## Main declarations

- `Papers.«arxiv-2511.04870».distCdf`: interpoint distance distribution function
  `F_{X₁,X₂}(u) := P(h(X₁, X₂) < u)`.
- `Papers.«arxiv-2511.04870».kolmogorovDiscrepancy`,
  `Papers.«arxiv-2511.04870».globalKolmogorovDiscrepancy`: truncated and global Kolmogorov
  discrepancies `Δ_K(t)` and `Δ_K(∞)`.
- `Papers.«arxiv-2511.04870».l2OscRemainder`: local $h$-ball oscillation remainder `r(ξ, t)`.
- `Papers.«arxiv-2511.04870».IsHHolderContinuous`: $\beta$-Hölder continuity with respect to `h`.
- `Papers.«arxiv-2511.04870».tendsto_l2OscRemainder_zero`: convergence `r(ξ, t) → 0` as `t → 0⁺`.
- `Papers.«arxiv-2511.04870».l2_sq_le_kolmogorov_add_remainder`: $L^2$ upper bound in terms of
  `Δ_K(t) / Φ(ξ, t) + r(ξ, t)` (`\label{eqn::ineq_L2}`).
- `Papers.«arxiv-2511.04870».kolmogorov_le_mul_l2`: upper bound on `Δ_K(t)` by
  `C δ_hi Φ(ξ, t) (‖f‖_{L^2} + ‖g‖_{L^2}) ‖f - g‖_{L^2}` (`\label{eqn::ineq_delta}`).
- `Papers.«arxiv-2511.04870».quantitative_l2_kolmogorov_bounds`: combined quantitative stability
  theorem (Theorem 4, `\label{thm::inequality}`).
- `Papers.«arxiv-2511.04870».ahlfors_holder_kolmogorov_rate`: dimension-dependent rate
  `‖f - g‖_{L^2}^2 ≤ C_dim Δ_K(∞)^{β / (α + β)}` (Corollary 3, `\label{cor::dim_corollary}`,
  `\label{eqn::ineq_kolmogorov}`).
- `Papers.«arxiv-2511.04870».lp_lipschitz_kolmogorov_rate`: Euclidean specialization with rate
  `Δ_K(∞)^{1 / (k + 1)}` (Section 2, Remark 4).

## Source correspondence

- `main.tex` (`arXiv:2511.04870`):
  - Section 2, Theorem 4 (`\label{thm::inequality}`, `\label{eqn::ineq_L2}`,
    `\label{eqn::ineq_delta}`): `distCdf`, `kolmogorovDiscrepancy`, `l2OscRemainder`,
    `tendsto_l2OscRemainder_zero`, `l2_sq_le_kolmogorov_add_remainder`, `kolmogorov_le_mul_l2`,
    `quantitative_l2_kolmogorov_bounds`
  - Section 2, Corollary 3 (`\label{cor::dim_corollary}`, `\label{eqn::ineq_kolmogorov}`):
    `globalKolmogorovDiscrepancy`, `IsHHolderContinuous`, `ahlfors_holder_kolmogorov_rate`
  - Section 2, Remark 4: `lp_lipschitz_kolmogorov_rate`

## Formalization notes

None.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04870

section QuantitativeDefinitions

/-- Distribution function `F_{X₁,X₂}(u) := P(h(X₁, X₂) < u)` of the interpoint distance
`h(X₁, X₂)` (Section 2). -/
@[expose] noncomputable def distCdf {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : X → X → ℝ) (X₁ X₂ : Ω → X) (u : ℝ) : ℝ :=
  (P {ω | h (X₁ ω) (X₂ ω) < u}).toReal

/-- Evaluation of `distCdf`. -/
@[simp, grind =]
theorem distCdf_apply {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : X → X → ℝ) (X₁ X₂ : Ω → X) (u : ℝ) :
    distCdf P h X₁ X₂ u = (P {ω | h (X₁ ω) (X₂ ω) < u}).toReal := rfl

/-- Truncated Kolmogorov discrepancy `Δ_K(t)` comparing within-sample distance CDFs `F_{XX}`,
`F_{YY}` against the between-sample distance CDF `F_{XY}` over `0 < u ≤ t`
(Theorem 4, `\label{thm::inequality}`). -/
@[expose] noncomputable def kolmogorovDiscrepancy {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : X → X → ℝ) (X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X) (t : ℝ) : ℝ :=
  sSup ((fun u ↦ |distCdf P h X₁ X₂ u - distCdf P h X₃ Y₁ u|) '' Ioc 0 t) +
    sSup ((fun u ↦ |distCdf P h Y₂ Y₃ u - distCdf P h X₃ Y₁ u|) '' Ioc 0 t)

/-- Evaluation of `kolmogorovDiscrepancy`. -/
@[simp, grind =]
theorem kolmogorovDiscrepancy_apply {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : X → X → ℝ) (X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X) (t : ℝ) :
    kolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ t =
      sSup ((fun u ↦ |distCdf P h X₁ X₂ u - distCdf P h X₃ Y₁ u|) '' Ioc 0 t) +
        sSup ((fun u ↦ |distCdf P h Y₂ Y₃ u - distCdf P h X₃ Y₁ u|) '' Ioc 0 t) := rfl

/-- Global Kolmogorov discrepancy `Δ_K(∞)` comparing within-sample and between-sample distance
CDFs over all `u > 0` (Corollary 3, `\label{cor::dim_corollary}`). -/
@[expose] noncomputable def globalKolmogorovDiscrepancy {Ω X : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : X → X → ℝ) (X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X) : ℝ :=
  sSup ((fun u ↦ |distCdf P h X₁ X₂ u - distCdf P h X₃ Y₁ u|) '' Ioi 0) +
    sSup ((fun u ↦ |distCdf P h Y₂ Y₃ u - distCdf P h X₃ Y₁ u|) '' Ioi 0)

/-- Evaluation of `globalKolmogorovDiscrepancy`. -/
@[simp, grind =]
theorem globalKolmogorovDiscrepancy_apply {Ω X : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : X → X → ℝ) (X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X) :
    globalKolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ =
      sSup ((fun u ↦ |distCdf P h X₁ X₂ u - distCdf P h X₃ Y₁ u|) '' Ioi 0) +
        sSup ((fun u ↦ |distCdf P h Y₂ Y₃ u - distCdf P h X₃ Y₁ u|) '' Ioi 0) := rfl

/-- Quantitative oscillation remainder `r(ξ, t)` measuring local $h$-ball fluctuations of `f - g`
normalized by the reference ball volume `Φ(ξ, t)` (Theorem 4, `\label{thm::inequality}`). -/
@[expose] noncomputable def l2OscRemainder {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (h : X → X → ℝ) (f g : X → ℝ) (ξ : X) (t : ℝ) : ℝ :=
  (1 / hBallVolume μ h ξ t) *
    ∫ x, |f x - g x| * ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ ∂μ

/-- Evaluation of `l2OscRemainder`. -/
@[simp, grind =]
theorem l2OscRemainder_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (h : X → X → ℝ) (f g : X → ℝ) (ξ : X) (t : ℝ) :
    l2OscRemainder μ h f g ξ t =
      (1 / hBallVolume μ h ξ t) *
        ∫ x, |f x - g x| * ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ ∂μ := rfl

/-- Global `β`-Hölder continuity of `f` with respect to a generalized distance function `h`
(Corollary 3, `\label{cor::dim_corollary}`). -/
@[expose] def IsHHolderContinuous {X : Type*} (h : X → X → ℝ) (f : X → ℝ) (β C_f : ℝ) : Prop :=
  ∀ x y, |f x - f y| ≤ C_f * (h x y) ^ β

/-- Characterization of `IsHHolderContinuous`. -/
@[simp, grind =]
theorem isHHolderContinuous_iff {X : Type*} {h : X → X → ℝ} {f : X → ℝ} {β C_f : ℝ} :
    IsHHolderContinuous h f β C_f ↔ ∀ x y, |f x - f y| ≤ C_f * (h x y) ^ β := Iff.rfl

end QuantitativeDefinitions

section PrivateAnalyticHelpers

private lemma isProbabilityMeasure_of_hasDensityLaw {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {μ : Measure X} {Y : Ω → X} {f : X → ℝ}
    (hY : HasDensityLaw P μ Y f) : IsProbabilityMeasure P where
  measure_univ := by
    have hν : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hY.1.2.2.1
          (Filter.Eventually.of_forall hY.1.2.1),
        hY.1.2.2.2, ENNReal.ofReal_one]
    have hmap : (P.map Y) univ = 1 := by rw [hY.2.map_eq]; exact measure_univ
    rwa [Measure.map_apply_of_aemeasurable hY.2.aemeasurable MeasurableSet.univ,
      preimage_univ] at hmap

private lemma abs_distCdf_sub_le_one {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : X → X → ℝ) (X₁ X₂ Y₁ Y₂ : Ω → X) (u : ℝ) :
    |distCdf P h X₁ X₂ u - distCdf P h Y₁ Y₂ u| ≤ 1 := by
  have h1 : distCdf P h X₁ X₂ u ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have h2 : distCdf P h Y₁ Y₂ u ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have h1_nn : 0 ≤ distCdf P h X₁ X₂ u := ENNReal.toReal_nonneg
  have h2_nn : 0 ≤ distCdf P h Y₁ Y₂ u := ENNReal.toReal_nonneg
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma bddAbove_abs_distCdf_image {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : X → X → ℝ) (X₁ X₂ Y₁ Y₂ : Ω → X) (S : Set ℝ) :
    BddAbove ((fun u ↦ |distCdf P h X₁ X₂ u - distCdf P h Y₁ Y₂ u|) '' S) :=
  ⟨1, by rintro _ ⟨u, _, rfl⟩; exact abs_distCdf_sub_le_one P h X₁ X₂ Y₁ Y₂ u⟩

private lemma globalKolmogorovDiscrepancy_bounds {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : X → X → ℝ) (X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X) :
    0 ≤ globalKolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ ∧
      globalKolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ ≤ 2 := by
  rw [globalKolmogorovDiscrepancy_apply]
  have hne1 : ((fun u ↦ |distCdf P h X₁ X₂ u - distCdf P h X₃ Y₁ u|) '' Ioi 0).Nonempty :=
    ⟨_, ⟨1, zero_lt_one, rfl⟩⟩
  have hne2 : ((fun u ↦ |distCdf P h Y₂ Y₃ u - distCdf P h X₃ Y₁ u|) '' Ioi 0).Nonempty :=
    ⟨_, ⟨1, zero_lt_one, rfl⟩⟩
  have hlo1 : 0 ≤ sSup ((fun u ↦ |distCdf P h X₁ X₂ u - distCdf P h X₃ Y₁ u|) '' Ioi 0) :=
    le_trans (abs_nonneg _)
      (le_csSup (bddAbove_abs_distCdf_image P h X₁ X₂ X₃ Y₁ (Ioi 0)) ⟨1, zero_lt_one, rfl⟩)
  have hlo2 : 0 ≤ sSup ((fun u ↦ |distCdf P h Y₂ Y₃ u - distCdf P h X₃ Y₁ u|) '' Ioi 0) :=
    le_trans (abs_nonneg _)
      (le_csSup (bddAbove_abs_distCdf_image P h Y₂ Y₃ X₃ Y₁ (Ioi 0)) ⟨1, zero_lt_one, rfl⟩)
  have hhi1 : sSup ((fun u ↦ |distCdf P h X₁ X₂ u - distCdf P h X₃ Y₁ u|) '' Ioi 0) ≤ 1 :=
    csSup_le hne1 (by rintro _ ⟨u, _, rfl⟩; exact abs_distCdf_sub_le_one P h X₁ X₂ X₃ Y₁ u)
  have hhi2 : sSup ((fun u ↦ |distCdf P h Y₂ Y₃ u - distCdf P h X₃ Y₁ u|) '' Ioi 0) ≤ 1 :=
    csSup_le hne2 (by rintro _ ⟨u, _, rfl⟩; exact abs_distCdf_sub_le_one P h Y₂ Y₃ X₃ Y₁ u)
  exact ⟨by linarith, by linarith⟩

private lemma kolmogorovDiscrepancy_le_global {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : X → X → ℝ) (X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X) (t : ℝ) :
    kolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ t ≤
      globalKolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ := by
  by_cases ht : 0 < t
  · rw [kolmogorovDiscrepancy_apply, globalKolmogorovDiscrepancy_apply]
    have hsub : Ioc (0 : ℝ) t ⊆ Ioi 0 := Ioc_subset_Ioi_self
    have hne1 : ((fun u ↦ |distCdf P h X₁ X₂ u - distCdf P h X₃ Y₁ u|) '' Ioc 0 t).Nonempty :=
      ⟨_, ⟨t, ⟨ht, le_rfl⟩, rfl⟩⟩
    have hne2 : ((fun u ↦ |distCdf P h Y₂ Y₃ u - distCdf P h X₃ Y₁ u|) '' Ioc 0 t).Nonempty :=
      ⟨_, ⟨t, ⟨ht, le_rfl⟩, rfl⟩⟩
    exact add_le_add
      (csSup_le_csSup (bddAbove_abs_distCdf_image P h X₁ X₂ X₃ Y₁ (Ioi 0)) hne1 (image_mono hsub))
      (csSup_le_csSup (bddAbove_abs_distCdf_image P h Y₂ Y₃ X₃ Y₁ (Ioi 0)) hne2 (image_mono hsub))
  · have hemp : Ioc (0 : ℝ) t = ∅ := Ioc_eq_empty ht
    simp only [kolmogorovDiscrepancy_apply, hemp, image_empty, Real.sSup_empty, add_zero]
    exact (globalKolmogorovDiscrepancy_bounds P h X₁ X₂ X₃ Y₁ Y₂ Y₃).1

private lemma delta_upper_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {δ : X → X → ℝ} {ξ : X} {f : X → ℝ} (hf : IsProbDensity μ f)
    {δ_lo δ_hi : ℝ} (hδ_lo : 0 < δ_lo) (hδ_bounds : ∀ᵐ x ∂μ, δ_lo ≤ δ x ξ ∧ δ x ξ ≤ δ_hi) :
    0 < δ_hi := by
  have hne : μ ≠ 0 := fun h0 ↦ by
    have hint := hf.2.2.2; rw [h0, integral_zero_measure] at hint; norm_num at hint
  have : NeZero μ := ⟨hne⟩
  obtain ⟨x, hx⟩ := hδ_bounds.exists
  linarith [hx.1, hx.2]

private lemma integrable_sq_of_sq_mul_delta {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {δ : X → X → ℝ} {ξ : X} {f : X → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf2δ : Integrable (fun x ↦ f x ^ 2 * δ x ξ) μ)
    {δ_lo δ_hi : ℝ} (hδ_lo : 0 < δ_lo) (hδ_bounds : ∀ᵐ x ∂μ, δ_lo ≤ δ x ξ ∧ δ x ξ ≤ δ_hi) :
    Integrable (fun x ↦ f x ^ 2) μ := by
  refine (hf2δ.const_mul (1 / δ_lo)).mono' (hf_meas.pow 2) ?_
  filter_upwards [hδ_bounds] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_div, inv_mul_eq_div, le_div_iff₀ hδ_lo]
  exact mul_le_mul_of_nonneg_left hx.1 (sq_nonneg _)

private lemma integrable_sub_sq_of_sq_mul_delta {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {δ : X → X → ℝ} {ξ : X} {f g : X → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf2δ : Integrable (fun x ↦ f x ^ 2 * δ x ξ) μ)
    (hg2δ : Integrable (fun x ↦ g x ^ 2 * δ x ξ) μ)
    {δ_lo δ_hi : ℝ} (hδ_lo : 0 < δ_lo) (hδ_bounds : ∀ᵐ x ∂μ, δ_lo ≤ δ x ξ ∧ δ x ξ ≤ δ_hi) :
    Integrable (fun x ↦ (f x - g x) ^ 2) μ := by
  have hf2 := integrable_sq_of_sq_mul_delta hf_meas hf2δ hδ_lo hδ_bounds
  have hg2 := integrable_sq_of_sq_mul_delta hg_meas hg2δ hδ_lo hδ_bounds
  refine ((hf2.add hg2).const_mul 2).mono' ((hf_meas.sub hg_meas).pow 2) ?_
  filter_upwards with x
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x - g x))]
  nlinarith [sq_nonneg (f x + g x)]

private lemma integrable_mul_ballIntegral_of_prob {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {h : X → X → ℝ} (hh : Measurable (Function.uncurry h)) {f g : X → ℝ}
    (hf : IsProbDensity μ f) (hg : IsProbDensity μ g) (t : ℝ) :
    Integrable (fun x ↦ f x * ∫ y in hBall h x t, g y ∂μ) μ := by
  refine hf.2.2.1.mono' (aestronglyMeasurable_mul_ballIntegral hh hf.1 hg.1 t) ?_
  filter_upwards with x
  have h_le : ∫ y in hBall h x t, g y ∂μ ≤ 1 := by
    have h1 := setIntegral_le_integral hg.2.2.1 (Filter.Eventually.of_forall hg.2.1)
      (s := hBall h x t)
    rwa [hg.2.2.2] at h1
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hf.2.1 x) (integral_nonneg fun y ↦ hg.2.1 y))]
  exact mul_le_mul_of_nonneg_left h_le (hf.2.1 x) |>.trans_eq (mul_one _)

private lemma ballIntegral_symm {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h)) (hsym : ∀ x y, h x y = h y x)
    {f g : X → ℝ} (hf : IsProbDensity μ f) (hg : IsProbDensity μ g) (t : ℝ) :
    ∫ x, f x * ∫ y in hBall h x t, g y ∂μ ∂μ =
      ∫ x, g x * ∫ y in hBall h x t, f y ∂μ ∂μ := by
  let S : Set (X × X) := {p : X × X | h p.1 p.2 < t}
  have hS : MeasurableSet S := hh measurableSet_Iio
  let F : X → X → ℝ := fun x y ↦ S.indicator (fun p ↦ f p.1 * g p.2) (x, y)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
    ((hf.1.comp_fst (μ := μ)).mul (hg.1.comp_snd (μ := μ))).indicator hS
  have hF_int_y : ∀ x : X, Integrable (F x) μ := fun x ↦ by
    have hx_meas : MeasurableSet (hBall h x t) :=
      (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
    have heq : F x = (hBall h x t).indicator (fun y ↦ f x * g y) := by
      ext y; by_cases hy : h x y < t <;> simp [F, S, hBall_def, hy]
    rw [heq, integrable_indicator_iff hx_meas]
    exact (hg.2.2.1.const_mul (f x)).integrableOn
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨Filter.Eventually.of_forall hF_int_y,
      (integrable_mul_ballIntegral_of_prob hh hf hg t).congr ?_⟩
    filter_upwards with x
    have hx_meas : MeasurableSet (hBall h x t) :=
      (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
    have heq : (fun y ↦ ‖F x y‖) = (hBall h x t).indicator (fun y ↦ f x * g y) := by
      ext y; by_cases hy : h x y < t
      · simp [F, S, hBall_def, hy, Real.norm_eq_abs,
          abs_of_nonneg (hf.2.1 x), abs_of_nonneg (hg.2.1 y)]
      · simp [F, S, hBall_def, hy]
    dsimp only [Function.uncurry_apply_pair]
    rw [heq, integral_indicator hx_meas, integral_const_mul]
  have hlhs : ∫ x, ∫ y, F x y ∂μ ∂μ = ∫ x, f x * ∫ y in hBall h x t, g y ∂μ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx_meas : MeasurableSet (hBall h x t) :=
      (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
    have heq : F x = (hBall h x t).indicator (fun y ↦ f x * g y) := by
      ext y; by_cases hy : h x y < t <;> simp [F, S, hBall_def, hy]
    dsimp only
    rw [heq, integral_indicator hx_meas, integral_const_mul]
  have hrhs : ∫ y, ∫ x, F x y ∂μ ∂μ = ∫ y, g y * ∫ x in hBall h y t, f x ∂μ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hy_meas : MeasurableSet (hBall h y t) :=
      (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
    have heq : (fun x ↦ F x y) = (hBall h y t).indicator (fun x ↦ g y * f x) := by
      ext x; by_cases hx : h y x < t
      · have hx' : h x y < t := by rwa [hsym x y]
        simp [F, S, hBall_def, hx, hx', mul_comm]
      · have hx' : ¬ h x y < t := by rwa [hsym x y]
        simp [F, S, hBall_def, hx, hx']
    dsimp only
    rw [heq, integral_indicator hy_meas, integral_const_mul]
  rw [← hlhs, ← hrhs, integral_integral_swap hF_int]

private lemma setIntegral_abs_sub_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (hs_fin : μ s < ⊤) {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (x : X) :
    ∫ y in s, |(f y - g y) - (f x - g x)| ∂μ ≤
      (∫ y in s, |f y - f x| ∂μ) + (∫ y in s, |g y - g x| ∂μ) := by
  have h1 : IntegrableOn (fun y ↦ |(f y - g y) - (f x - g x)|) s μ :=
    ((hf.sub hg).integrableOn.sub (integrableOn_const hs_fin.ne)).norm
  have hf_x : IntegrableOn (fun y ↦ |f y - f x|) s μ :=
    (hf.integrableOn.sub (integrableOn_const hs_fin.ne)).norm
  have hg_x : IntegrableOn (fun y ↦ |g y - g x|) s μ :=
    (hg.integrableOn.sub (integrableOn_const hs_fin.ne)).norm
  calc ∫ y in s, |(f y - g y) - (f x - g x)| ∂μ
      ≤ ∫ y in s, (|f y - f x| + |g y - g x|) ∂μ := by
        refine setIntegral_mono_on h1 (hf_x.add hg_x) hs fun y _ ↦ ?_
        have heq : (f y - g y) - (f x - g x) = (f y - f x) - (g y - g x) := by ring
        rw [heq]; exact abs_sub _ _
    _ = (∫ y in s, |f y - f x| ∂μ) + (∫ y in s, |g y - g x| ∂μ) := integral_add hf_x hg_x

private lemma aestronglyMeasurable_ball_abs_sub_sub {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {h : X → X → ℝ} (hh : Measurable (Function.uncurry h))
    {f g : X → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ) μ := by
  have hd : AEStronglyMeasurable (fun x ↦ f x - g x) μ := hf_meas.sub hg_meas
  have hset : MeasurableSet {p : X × X | h p.1 p.2 < t} := hh measurableSet_Iio
  have hprod : AEStronglyMeasurable
      (fun p : X × X ↦ |(f p.2 - g p.2) - (f p.1 - g p.1)|) (μ.prod μ) :=
    ((hd.comp_snd (μ := μ)).sub (hd.comp_fst (μ := μ))).norm
  refine (hprod.indicator hset).integral_prod_right'.congr ?_
  filter_upwards with x
  have hx_meas : MeasurableSet (hBall h x t) :=
    (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
  have hind : (fun y ↦ Set.indicator {p : X × X | h p.1 p.2 < t}
      (fun p ↦ |(f p.2 - g p.2) - (f p.1 - g p.1)|) (x, y)) =
      (hBall h x t).indicator (fun y ↦ |(f y - g y) - (f x - g x)|) := by
    ext y; by_cases hy : h x y < t <;> simp [hBall_def, hy]
  change (∫ y, Set.indicator {p : X × X | h p.1 p.2 < t}
    (fun p ↦ |(f p.2 - g p.2) - (f p.1 - g p.1)|) (x, y) ∂μ) =
    ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ
  rw [hind, integral_indicator hx_meas]

private lemma integrable_l2OscIntegrand {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {h : X → X → ℝ} (hh : Measurable (Function.uncurry h))
    {δ : X → X → ℝ} {ξ : X} {c C ε : ℝ}
    (hξ_meas : ∀ s ∈ Ioo (0 : ℝ) ε, 0 < μ (hBall h ξ s) ∧ μ (hBall h ξ s) < ⊤)
    (hae_reg : ∀ᵐ x ∂μ, Tendsto (fun s ↦ hBallVolume μ h x s) (𝓝[>] 0) (𝓝 0) ∧
      0 < δ x ξ ∧ ∀ s ∈ Ioo (0 : ℝ) ε, 0 < μ (hBall h x s) ∧ μ (hBall h x s) < ⊤ ∧
      c * δ x ξ ≤ volumeRatio μ h x ξ s ∧ volumeRatio μ h x ξ s ≤ C * δ x ξ)
    {f g : X → ℝ} (hf : IsProbDensity μ f) (hg : IsProbDensity μ g)
    (hf2δ : Integrable (fun x ↦ f x ^ 2 * δ x ξ) μ)
    (hg2δ : Integrable (fun x ↦ g x ^ 2 * δ x ξ) μ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) ε) :
    Integrable (fun x ↦ |f x - g x| *
      ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ) μ := by
  have hm : AEStronglyMeasurable
      (fun x ↦ |f x - g x| * ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ) μ :=
    (hf.1.sub hg.1).norm.mul (aestronglyMeasurable_ball_abs_sub_sub hh hf.1 hg.1 t)
  have hΦξ_pos : 0 < hBallVolume μ h ξ t :=
    ENNReal.toReal_pos (hξ_meas t ht).1.ne' (hξ_meas t ht).2.ne
  have hdom : Integrable (fun x ↦ 2 * (f x + g x) +
      2 * C * hBallVolume μ h ξ t * (f x ^ 2 * δ x ξ + g x ^ 2 * δ x ξ)) μ :=
    ((hf.2.2.1.add hg.2.2.1).const_mul 2).add
      ((hf2δ.add hg2δ).const_mul (2 * C * hBallVolume μ h ξ t))
  refine hdom.mono' hm ?_
  filter_upwards [hae_reg] with x hx_reg
  obtain ⟨_, hδ_pos, hvol⟩ := hx_reg
  obtain ⟨_, hx_fin, _, hrat_hi⟩ := hvol t ht
  have hball_meas : MeasurableSet (hBall h x t) :=
    (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
  have h1 : IntegrableOn (fun y ↦ |(f y - g y) - (f x - g x)|) (hBall h x t) μ :=
    ((hf.2.2.1.sub hg.2.2.1).integrableOn.sub (integrableOn_const hx_fin.ne)).norm
  have hfg_on : IntegrableOn (fun y ↦ f y + g y) (hBall h x t) μ :=
    hf.2.2.1.integrableOn.add hg.2.2.1.integrableOn
  have h2 : IntegrableOn (fun y ↦ f y + g y + |f x - g x|) (hBall h x t) μ :=
    hfg_on.add (integrableOn_const hx_fin.ne)
  have hmono : ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ ≤
      ∫ y in hBall h x t, (f y + g y + |f x - g x|) ∂μ := by
    refine setIntegral_mono_on h1 h2 hball_meas fun y _ ↦ ?_
    calc |(f y - g y) - (f x - g x)| ≤ |f y - g y| + |f x - g x| := abs_sub _ _
      _ ≤ (|f y| + |g y|) + |f x - g x| := by gcongr; exact abs_sub _ _
      _ = f y + g y + |f x - g x| := by
        rw [abs_of_nonneg (hf.2.1 y), abs_of_nonneg (hg.2.1 y)]
  rw [integral_add hfg_on (integrableOn_const hx_fin.ne),
    integral_add hf.2.2.1.integrableOn hg.2.2.1.integrableOn,
    setIntegral_const, Measure.real, smul_eq_mul, mul_comm, ← hBallVolume_def] at hmono
  have hf_le : ∫ y in hBall h x t, f y ∂μ ≤ 1 := by
    have h := setIntegral_le_integral hf.2.2.1
      (Filter.Eventually.of_forall hf.2.1) (s := hBall h x t)
    rwa [hf.2.2.2] at h
  have hg_le : ∫ y in hBall h x t, g y ∂μ ≤ 1 := by
    have h := setIntegral_le_integral hg.2.2.1
      (Filter.Eventually.of_forall hg.2.1) (s := hBall h x t)
    rwa [hg.2.2.2] at h
  have hΦx_le : hBallVolume μ h x t ≤ C * δ x ξ * hBallVolume μ h ξ t := by
    rw [volumeRatio_def, div_le_iff₀ hΦξ_pos] at hrat_hi; exact hrat_hi
  have hint_le : ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ ≤
      2 + |f x - g x| * (C * δ x ξ * hBallVolume μ h ξ t) := by
    calc ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ
        ≤ (∫ y in hBall h x t, f y ∂μ) + (∫ y in hBall h x t, g y ∂μ) +
            |f x - g x| * hBallVolume μ h x t := hmono
      _ ≤ 1 + 1 + |f x - g x| * (C * δ x ξ * hBallVolume μ h ξ t) := by gcongr
      _ = 2 + |f x - g x| * (C * δ x ξ * hBallVolume μ h ξ t) := by ring
  have habs_fg : |f x - g x| ≤ f x + g x := by
    calc |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
      _ = f x + g x := by rw [abs_of_nonneg (hf.2.1 x), abs_of_nonneg (hg.2.1 x)]
  have hsq_fg : |f x - g x| ^ 2 ≤ 2 * (f x ^ 2 + g x ^ 2) := by
    rw [sq_abs]; nlinarith [sq_nonneg (f x + g x)]
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  calc |f x - g x| * ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ
      ≤ |f x - g x| * (2 + |f x - g x| * (C * δ x ξ * hBallVolume μ h ξ t)) :=
        mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
    _ = 2 * |f x - g x| + C * hBallVolume μ h ξ t * (|f x - g x| ^ 2 * δ x ξ) := by ring
    _ ≤ 2 * (f x + g x) + C * hBallVolume μ h ξ t * ((2 * (f x ^ 2 + g x ^ 2)) * δ x ξ) := by
        have hC_nn : 0 ≤ C := nonneg_of_mul_nonneg_left
          (le_trans (div_nonneg (hBallVolume_nonneg _ _ _ _) (hBallVolume_nonneg _ _ _ _)) hrat_hi)
          hδ_pos
        have _hδ_nn : 0 ≤ δ x ξ := hδ_pos.le
        gcongr
    _ = 2 * (f x + g x) + 2 * C * hBallVolume μ h ξ t * (f x ^ 2 * δ x ξ + g x ^ 2 * δ x ξ) := by
        ring

private lemma integral_mul_le_sqrt_mul_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ ψ : X → ℝ} (hφ_meas : AEStronglyMeasurable φ μ) (hψ_meas : AEStronglyMeasurable ψ μ)
    (hφ2 : Integrable (fun x ↦ φ x ^ 2) μ) (hψ2 : Integrable (fun x ↦ ψ x ^ 2) μ) :
    |∫ x, φ x * ψ x ∂μ| ≤ Real.sqrt (∫ x, φ x ^ 2 ∂μ) * Real.sqrt (∫ x, ψ x ^ 2 ∂μ) := by
  set A := ∫ x, φ x ^ 2 ∂μ
  set B := ∫ x, ψ x ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hae : (fun x ↦ φ x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hφ2).mp hA0.symm
    have hprod0 : (fun x ↦ φ x * ψ x) =ᵐ[μ] 0 :=
      hae.mono fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]
    simp [integral_congr_ae hprod0, ← hA0]
  rcases hB_nn.eq_or_lt with hB0 | hB_pos
  · have hae : (fun x ↦ ψ x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hψ2).mp hB0.symm
    have hprod0 : (fun x ↦ φ x * ψ x) =ᵐ[μ] 0 :=
      hae.mono fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]
    simp [integral_congr_ae hprod0, ← hB0]
  set a := Real.sqrt A
  set b := Real.sqrt B
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hA_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hB_pos
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hpt : ∀ x : X, |φ x| * |ψ x| ≤ ((a * b) / 2) * (φ x ^ 2 / A + ψ x ^ 2 / B) := fun x ↦ by
    have hsq : 0 ≤ (|φ x| / a - |ψ x| / b) ^ 2 := sq_nonneg _
    have hexp : (|φ x| / a - |ψ x| / b) ^ 2 =
        φ x ^ 2 / a ^ 2 + ψ x ^ 2 / b ^ 2 - 2 * (|φ x| * |ψ x| / (a * b)) := by
      rw [sub_sq, div_pow, div_pow, sq_abs, sq_abs]; ring
    rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn] at hexp
    have hrearr : |φ x| * |ψ x| / (a * b) ≤ (1 / 2 : ℝ) * (φ x ^ 2 / A + ψ x ^ 2 / B) := by linarith
    rw [div_le_iff₀ hab_pos] at hrearr; linarith
  have hdom_int : Integrable (fun x ↦ ((a * b) / 2) * (φ x ^ 2 / A + ψ x ^ 2 / B)) μ :=
    ((hφ2.div_const A).add (hψ2.div_const B)).const_mul ((a * b) / 2)
  have hprod_int : Integrable (fun x ↦ φ x * ψ x) μ := by
    refine hdom_int.mono' (hφ_meas.mul hψ_meas) ?_
    filter_upwards with x; rw [Real.norm_eq_abs, abs_mul]; exact hpt x
  have hmono : ∫ x, |φ x * ψ x| ∂μ ≤ ∫ x, ((a * b) / 2) * (φ x ^ 2 / A + ψ x ^ 2 / B) ∂μ :=
    integral_mono hprod_int.norm hdom_int fun x ↦ by rw [abs_mul]; exact hpt x
  rw [integral_const_mul, integral_add (hφ2.div_const A) (hψ2.div_const B),
    integral_div, integral_div] at hmono
  change ∫ x, |φ x * ψ x| ∂μ ≤ ((a * b) / 2) * (A / A + B / B) at hmono
  rw [div_self hA_pos.ne', div_self hB_pos.ne'] at hmono
  exact abs_integral_le_integral_abs.trans (by linarith)

private lemma sq_setIntegral_le_ballVolume_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h : X → X → ℝ} (x : X) (u : ℝ) (hu_fin : μ (hBall h x u) < ⊤)
    {d : X → ℝ} (hd_meas : AEStronglyMeasurable d μ) (hd2 : Integrable (fun y ↦ d y ^ 2) μ) :
    (∫ y in hBall h x u, d y ∂μ) ^ 2 ≤
      hBallVolume μ h x u * ∫ y in hBall h x u, d y ^ 2 ∂μ := by
  have h1_int : Integrable (fun _ : X ↦ (1 : ℝ) ^ 2) (μ.restrict (hBall h x u)) := by
    simp only [one_pow]; exact integrableOn_const hu_fin.ne
  have hcs := integral_mul_le_sqrt_mul_sqrt (μ := μ.restrict (hBall h x u))
    aestronglyMeasurable_const hd_meas.restrict h1_int hd2.integrableOn
  simp only [one_mul, one_pow, integral_const, MeasurableSet.univ, Measure.restrict_apply,
    univ_inter, Measure.real, smul_eq_mul, mul_one] at hcs
  calc (∫ y in hBall h x u, d y ∂μ) ^ 2
      = |∫ y in hBall h x u, d y ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (hBallVolume μ h x u) * Real.sqrt (∫ y in hBall h x u, d y ^ 2 ∂μ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = hBallVolume μ h x u * ∫ y in hBall h x u, d y ^ 2 ∂μ := by
        rw [mul_pow, Real.sq_sqrt (hBallVolume_nonneg _ _ _ _),
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma integral_ball_sq_swap {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h)) (hsym : ∀ x y, h x y = h y x)
    {d : X → ℝ} (hd_meas : AEStronglyMeasurable d μ) (hd2 : Integrable (fun y ↦ d y ^ 2) μ)
    {u M : ℝ} (hvol_fin : ∀ᵐ y ∂μ, μ (hBall h y u) < ⊤)
    (hvol_bound : ∀ᵐ y ∂μ, hBallVolume μ h y u ≤ M) :
    Integrable (fun x ↦ ∫ y in hBall h x u, d y ^ 2 ∂μ) μ ∧
      ∫ x, ∫ y in hBall h x u, d y ^ 2 ∂μ ∂μ ≤ M * ∫ y, d y ^ 2 ∂μ := by
  let S : Set (X × X) := {p : X × X | h p.1 p.2 < u}
  have hS : MeasurableSet S := hh measurableSet_Iio
  let G : X → X → ℝ := fun x y ↦ S.indicator (fun p ↦ d p.2 ^ 2) (x, y)
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) :=
    ((hd_meas.pow 2).comp_snd (μ := μ)).indicator hS
  have hG_int_x : ∀ᵐ y ∂μ, Integrable (fun x ↦ G x y) μ := by
    filter_upwards [hvol_fin] with y hy_fin
    have hy_meas : MeasurableSet (hBall h y u) :=
      (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
    have heq : (fun x ↦ G x y) = (hBall h y u).indicator (fun _ ↦ d y ^ 2) := by
      ext x; by_cases hx : h y x < u
      · have hx' : h x y < u := by rwa [hsym x y]
        simp [G, S, hBall_def, hx, hx']
      · have hx' : ¬ h x y < u := by rwa [hsym x y]
        simp [G, S, hBall_def, hx, hx']
    rw [heq, integrable_indicator_iff hy_meas]
    exact integrableOn_const hy_fin.ne
  have hdom : Integrable (fun y ↦ d y ^ 2 * hBallVolume μ h y u) μ := by
    refine (hd2.const_mul M).mono' ((hd_meas.pow 2).mul (aestronglyMeasurable_hBallVolume hh u)) ?_
    filter_upwards [hvol_bound] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hBallVolume_nonneg _ _ _ _)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨hG_int_x, hdom.congr ?_⟩
    filter_upwards [hvol_fin] with y _
    have hy_meas : MeasurableSet (hBall h y u) :=
      (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
    have heq : (fun x ↦ ‖G x y‖) = (hBall h y u).indicator (fun _ ↦ d y ^ 2) := by
      ext x; by_cases hx : h y x < u
      · have hx' : h x y < u := by rwa [hsym x y]
        simp [G, S, hBall_def, hx, hx']
      · have hx' : ¬ h x y < u := by rwa [hsym x y]
        simp [G, S, hBall_def, hx, hx']
    dsimp only [Function.uncurry_apply_pair]
    rw [heq, integral_indicator hy_meas, setIntegral_const, Measure.real, smul_eq_mul, mul_comm,
      hBallVolume_def]
  have hlhs_fn : (fun x ↦ ∫ y, G x y ∂μ) = fun x ↦ ∫ y in hBall h x u, d y ^ 2 ∂μ := by
    ext x
    have hx_meas : MeasurableSet (hBall h x u) :=
      (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
    have heq : G x = (hBall h x u).indicator (fun y ↦ d y ^ 2) := by
      ext y; by_cases hy : h x y < u <;> simp [G, S, hBall_def, hy]
    rw [heq, integral_indicator hx_meas]
  refine ⟨by rw [← hlhs_fn]; exact hG_int.integral_prod_left, ?_⟩
  have hrhs : ∫ y, ∫ x, G x y ∂μ ∂μ = ∫ y, d y ^ 2 * hBallVolume μ h y u ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hvol_fin] with y _
    have hy_meas : MeasurableSet (hBall h y u) :=
      (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
    have heq : (fun x ↦ G x y) = (hBall h y u).indicator (fun _ ↦ d y ^ 2) := by
      ext x; by_cases hx : h y x < u
      · have hx' : h x y < u := by rwa [hsym x y]
        simp [G, S, hBall_def, hx, hx']
      · have hx' : ¬ h x y < u := by rwa [hsym x y]
        simp [G, S, hBall_def, hx, hx']
    rw [heq, integral_indicator hy_meas, setIntegral_const, Measure.real, smul_eq_mul, mul_comm,
      hBallVolume_def]
  rw [← hlhs_fn, integral_integral_swap hG_int, hrhs]
  calc ∫ y, d y ^ 2 * hBallVolume μ h y u ∂μ
      ≤ ∫ y, M * d y ^ 2 ∂μ :=
        integral_mono_ae hdom (hd2.const_mul M)
          (hvol_bound.mono fun y hy ↦ by
            dsimp only; rw [mul_comm]; exact mul_le_mul_of_nonneg_right hy (sq_nonneg _))
    _ = M * ∫ y, d y ^ 2 ∂μ := integral_const_mul _ _

end PrivateAnalyticHelpers

section TheoremFour

/-- Convergence `r(ξ, t) → 0` as `t → 0⁺` under the regularity and integrability hypotheses of
Theorem 3 (Theorem 4, `\label{thm::inequality}`). -/
theorem tendsto_l2OscRemainder_zero {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h))
    {δ : X → X → ℝ} {ξ : X} (hreg : IsVolumeRegular μ h δ ξ)
    {f g : X → ℝ} (hf : IsProbDensity μ f) (hg : IsProbDensity μ g)
    (hf_diff : ∀ᵐ x ∂μ, IsHLebesgueDiffAt μ h f x)
    (hg_diff : ∀ᵐ x ∂μ, IsHLebesgueDiffAt μ h g x)
    (hf_osc : HasUnifBoundedCenteredOsc μ h f)
    (hg_osc : HasUnifBoundedCenteredOsc μ h g)
    (hfδ : Integrable (fun x ↦ f x * δ x ξ) μ)
    (hgδ : Integrable (fun x ↦ g x * δ x ξ) μ) :
    Tendsto (fun t ↦ l2OscRemainder μ h f g ξ t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε₁, _, C₁, hε₁, _, hC₁, _, hξ_meas, hae_reg⟩ := hreg.exists_bounds
  obtain ⟨ε₂, C₂, hε₂, hC₂, hae_osc_f⟩ := (hasUnifBoundedCenteredOsc_iff _ _ _).mp hf_osc
  obtain ⟨ε₃, C₃, hε₃, hC₃, hae_osc_g⟩ := (hasUnifBoundedCenteredOsc_iff _ _ _).mp hg_osc
  let ε := min ε₁ (min ε₂ ε₃)
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
  let F : ℝ → X → ℝ := fun t x ↦
    |f x - g x| * volumeRatio μ h x ξ t *
      ((∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ) / hBallVolume μ h x t)
  have hmeas : ∀ᶠ t in 𝓝[>] 0, AEStronglyMeasurable (F t) μ := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t _
    exact ((hf.1.sub hg.1).norm.mul (aestronglyMeasurable_volumeRatio hh ξ t)).mul
      (((aestronglyMeasurable_ball_abs_sub_sub hh hf.1 hg.1 t).aemeasurable.div
        (aestronglyMeasurable_hBallVolume hh t).aemeasurable).aestronglyMeasurable)
  have hbound_int : Integrable (fun x ↦ (C₁ * (C₂ + C₃)) * ((f x + g x) * δ x ξ)) μ :=
    ((hfδ.add hgδ).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]; ring)).const_mul (C₁ * (C₂ + C₃))
  have htend : Tendsto (fun t ↦ ∫ x, F t x ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have h0 := tendsto_integral_filter_of_dominated_convergence (f := fun _ : X ↦ (0 : ℝ))
      (fun x ↦ (C₁ * (C₂ + C₃)) * ((f x + g x) * δ x ξ)) hmeas ?_ hbound_int ?_
    · simpa using h0
    · filter_upwards [Ioo_mem_nhdsGT hε] with t ht
      have ht₁ : t ∈ Ioo 0 ε₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
      have ht₂ : t ∈ Ioo 0 ε₂ :=
        ⟨ht.1, lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
      have ht₃ : t ∈ Ioo 0 ε₃ :=
        ⟨ht.1, lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
      filter_upwards [hae_reg, hae_osc_f, hae_osc_g] with x hx_reg hx_oscf hx_oscg
      obtain ⟨_, hδ_pos, hvol⟩ := hx_reg
      obtain ⟨hx_pos, hx_fin, _, hrat_hi⟩ := hvol t ht₁
      have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
      have hrat_nn : 0 ≤ volumeRatio μ h x ξ t :=
        div_nonneg (hBallVolume_nonneg μ h x t) (hBallVolume_nonneg μ h ξ t)
      have hball_meas : MeasurableSet (hBall h x t) :=
        (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
      have hint_sub := setIntegral_abs_sub_sub_le hball_meas hx_fin hf.2.2.1 hg.2.2.1 x
      have havg_le : (∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ) /
          hBallVolume μ h x t ≤ C₂ + C₃ := by
        calc (∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ) / hBallVolume μ h x t
            ≤ ((∫ y in hBall h x t, |f y - f x| ∂μ) +
                (∫ y in hBall h x t, |g y - g x| ∂μ)) / hBallVolume μ h x t :=
              div_le_div_of_nonneg_right hint_sub hΦx_pos.le
          _ = (∫ y in hBall h x t, |f y - f x| ∂μ) / hBallVolume μ h x t +
                (∫ y in hBall h x t, |g y - g x| ∂μ) / hBallVolume μ h x t := add_div _ _ _
          _ ≤ C₂ + C₃ := add_le_add (hx_oscf t ht₂) (hx_oscg t ht₃)
      have habs_fg : |f x - g x| ≤ f x + g x := by
        calc |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
          _ = f x + g x := by rw [abs_of_nonneg (hf.2.1 x), abs_of_nonneg (hg.2.1 x)]
      have hF_nn : 0 ≤ F t x :=
        mul_nonneg (mul_nonneg (abs_nonneg _) hrat_nn)
          (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hΦx_pos.le)
      rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
      calc F t x ≤ (f x + g x) * (C₁ * δ x ξ) * (C₂ + C₃) :=
            mul_le_mul (mul_le_mul habs_fg hrat_hi hrat_nn (add_nonneg (hf.2.1 x) (hg.2.1 x)))
              havg_le (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hΦx_pos.le)
              (mul_nonneg (add_nonneg (hf.2.1 x) (hg.2.1 x)) (mul_nonneg hC₁.le hδ_pos.le))
        _ = (C₁ * (C₂ + C₃)) * ((f x + g x) * δ x ξ) := by ring
    · filter_upwards [hae_reg, hf_diff, hg_diff] with x hx_reg hxf hxg
      obtain ⟨_, hδ_pos, hvol⟩ := hx_reg
      have havg0 : Tendsto (fun t ↦
          (∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ) / hBallVolume μ h x t)
          (𝓝[>] 0) (𝓝 0) := by
        rw [isHLebesgueDiffAt_iff] at hxf hxg
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using Filter.Tendsto.add hxf hxg) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t _
          exact div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (hBallVolume_nonneg _ _ _ _)
        · filter_upwards [Ioo_mem_nhdsGT hε₁] with t ht
          obtain ⟨hx_pos, hx_fin, _, _⟩ := hvol t ht
          have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
          have hball_meas : MeasurableSet (hBall h x t) :=
            (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
          have hint_sub := setIntegral_abs_sub_sub_le hball_meas hx_fin hf.2.2.1 hg.2.2.1 x
          calc (∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ) / hBallVolume μ h x t
              ≤ ((∫ y in hBall h x t, |f y - f x| ∂μ) +
                  (∫ y in hBall h x t, |g y - g x| ∂μ)) / hBallVolume μ h x t :=
                div_le_div_of_nonneg_right hint_sub hΦx_pos.le
            _ = (∫ y in hBall h x t, |f y - f x| ∂μ) / hBallVolume μ h x t +
                  (∫ y in hBall h x t, |g y - g x| ∂μ) / hBallVolume μ h x t := add_div _ _ _
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using havg0.const_mul (|f x - g x| * (C₁ * δ x ξ))) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hε₁] with t ht
        obtain ⟨hx_pos, hx_fin, _, _⟩ := hvol t ht
        have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
        have hrat_nn : 0 ≤ volumeRatio μ h x ξ t :=
          div_nonneg (hBallVolume_nonneg μ h x t) (hBallVolume_nonneg μ h ξ t)
        exact mul_nonneg (mul_nonneg (abs_nonneg _) hrat_nn)
          (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hΦx_pos.le)
      · filter_upwards [Ioo_mem_nhdsGT hε₁] with t ht
        obtain ⟨hx_pos, hx_fin, _, hrat_hi⟩ := hvol t ht
        have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
        have havg_nn : 0 ≤ (∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ) /
            hBallVolume μ h x t :=
          div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hΦx_pos.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrat_hi (abs_nonneg _)) havg_nn
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε₁] with t ht
  have hΦξ_pos : 0 < hBallVolume μ h ξ t :=
    ENNReal.toReal_pos (hξ_meas t ht).1.ne' (hξ_meas t ht).2.ne
  rw [l2OscRemainder_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae_reg] with x hx_reg
  obtain ⟨hx_pos, hx_fin, _, _⟩ := hx_reg.2.2 t ht
  have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
  dsimp only [F]; rw [volumeRatio_def]; field_simp [hΦξ_pos.ne', hΦx_pos.ne']

/-- Upper bound on the squared $L^2(\mu)$ distance `∫ x, (f x - g x) ^ 2 ∂μ` in terms of the
truncated Kolmogorov discrepancy `Δ_K(t)` and oscillation remainder `r(ξ, t)`
(Theorem 4, `\label{eqn::ineq_L2}`). -/
theorem l2_sq_le_kolmogorov_add_remainder {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h)) (hsym : ∀ x y, h x y = h y x)
    {δ : X → X → ℝ} {ξ : X} {ε c C : ℝ} (hc : 0 < c)
    (hξ_meas : ∀ s ∈ Ioo (0 : ℝ) ε, 0 < μ (hBall h ξ s) ∧ μ (hBall h ξ s) < ⊤)
    (hae_reg : ∀ᵐ x ∂μ, Tendsto (fun s ↦ hBallVolume μ h x s) (𝓝[>] 0) (𝓝 0) ∧
      0 < δ x ξ ∧ ∀ s ∈ Ioo (0 : ℝ) ε, 0 < μ (hBall h x s) ∧ μ (hBall h x s) < ⊤ ∧
      c * δ x ξ ≤ volumeRatio μ h x ξ s ∧ volumeRatio μ h x ξ s ≤ C * δ x ξ)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X} {f g : X → ℝ}
    (hX₁ : HasDensityLaw P μ X₁ f) (hX₂ : HasDensityLaw P μ X₂ f)
    (hX₃ : HasDensityLaw P μ X₃ f) (hY₁ : HasDensityLaw P μ Y₁ g)
    (hY₂ : HasDensityLaw P μ Y₂ g) (hY₃ : HasDensityLaw P μ Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY23 : IndepFun Y₂ Y₃ P) (hX3Y1 : IndepFun X₃ Y₁ P)
    (hf2δ : Integrable (fun x ↦ f x ^ 2 * δ x ξ) μ)
    (hg2δ : Integrable (fun x ↦ g x ^ 2 * δ x ξ) μ)
    {δ_lo δ_hi : ℝ} (hδ_lo : 0 < δ_lo) (hδ_bounds : ∀ᵐ x ∂μ, δ_lo ≤ δ x ξ ∧ δ x ξ ≤ δ_hi)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) ε) :
    ∫ x, (f x - g x) ^ 2 ∂μ ≤
      (1 / (c * δ_lo)) *
        (kolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ t / hBallVolume μ h ξ t +
          l2OscRemainder μ h f g ξ t) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasDensityLaw hX₁
  have hΦξ_pos : 0 < hBallVolume μ h ξ t :=
    ENNReal.toReal_pos (hξ_meas t ht).1.ne' (hξ_meas t ht).2.ne
  have hΦx : ∀ᵐ x ∂μ, 0 < μ (hBall h x t) ∧ μ (hBall h x t) < ⊤ :=
    hae_reg.mono fun _ hx ↦ ⟨(hx.2.2 t ht).1, (hx.2.2 t ht).2.1⟩
  have hprod_of_sq : ∀ {u v : X → ℝ} (hu : IsProbDensity μ u) (hv : IsProbDensity μ v)
      (hu2δ : Integrable (fun x ↦ u x ^ 2 * δ x ξ) μ)
      (hv2δ : Integrable (fun x ↦ v x ^ 2 * δ x ξ) μ),
      Integrable (fun x ↦ u x * v x * volumeRatio μ h x ξ t) μ := by
    intro u v hu hv hu2δ hv2δ
    refine ((hu2δ.add hv2δ).const_mul (C / 2)).mono'
      ((hu.1.mul hv.1).mul (aestronglyMeasurable_volumeRatio hh ξ t)) ?_
    filter_upwards [hae_reg] with x hx
    have hrat_nn : 0 ≤ volumeRatio μ h x ξ t :=
      div_nonneg (hBallVolume_nonneg _ _ _ _) (hBallVolume_nonneg _ _ _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrat_nn, abs_mul,
      abs_of_nonneg (hu.2.1 x), abs_of_nonneg (hv.2.1 x)]
    have hab : u x * v x ≤ (1 / 2 : ℝ) * (u x ^ 2 + v x ^ 2) := by nlinarith [sq_nonneg (u x - v x)]
    calc u x * v x * volumeRatio μ h x ξ t
        ≤ ((1 / 2 : ℝ) * (u x ^ 2 + v x ^ 2)) * (C * δ x ξ) :=
          mul_le_mul hab (hx.2.2 t ht).2.2.2 hrat_nn (by positivity)
      _ = (C / 2) * (u x ^ 2 * δ x ξ + v x ^ 2 * δ x ξ) := by ring
  have hff_prod := hprod_of_sq hX₁.1 hX₁.1 hf2δ hf2δ
  have hgg_prod := hprod_of_sq hY₁.1 hY₁.1 hg2δ hg2δ
  have hfg_prod := hprod_of_sq hX₃.1 hY₁.1 hf2δ hg2δ
  have hgf_prod := hprod_of_sq hY₁.1 hX₃.1 hg2δ hf2δ
  have hosc_of_diff : ∀ {u v : X → ℝ} (hu : IsProbDensity μ u) (hv : IsProbDensity μ v)
      (huv_prod : Integrable (fun x ↦ u x * v x * volumeRatio μ h x ξ t) μ),
      Integrable (fun x ↦ u x * volumeRatio μ h x ξ t *
        ((∫ y in hBall h x t, (v y - v x) ∂μ) / hBallVolume μ h x t)) μ := by
    intro u v hu hv huv_prod
    refine (((integrable_mul_ballIntegral_of_prob hh hu hv t).const_mul
      (1 / hBallVolume μ h ξ t)).sub huv_prod).congr ?_
    filter_upwards [hΦx] with x ⟨hx_pos, hx_fin⟩
    have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
    have hsub : ∫ y in hBall h x t, (v y - v x) ∂μ =
        (∫ y in hBall h x t, v y ∂μ) - v x * hBallVolume μ h x t := by
      rw [integral_sub hv.2.2.1.integrableOn (integrableOn_const hx_fin.ne),
        setIntegral_const, Measure.real, smul_eq_mul, mul_comm, hBallVolume_def]
    dsimp only [Pi.sub_apply]
    rw [hsub, volumeRatio_def]; field_simp [hΦξ_pos.ne', hΦx_pos.ne']
  have hosc_ff := hosc_of_diff hX₁.1 hX₁.1 hff_prod
  have hosc_gg := hosc_of_diff hY₂.1 hY₂.1 hgg_prod
  have hosc_fg := hosc_of_diff hX₃.1 hY₁.1 hfg_prod
  have hosc_gf := hosc_of_diff hY₁.1 hX₃.1 hgf_prod
  have h1 := prob_h_lt_div_phi_eq hh hX12 hX₁ hX₂ ξ t hΦξ_pos hΦx
    (Filter.Eventually.of_forall fun _ ↦ hX₁.1.2.2.1.integrableOn)
    (integrable_mul_ballIntegral_of_prob hh hX₁.1 hX₁.1 t) hosc_ff hff_prod
  have h2 := prob_h_lt_div_phi_eq hh hY23 hY₂ hY₃ ξ t hΦξ_pos hΦx
    (Filter.Eventually.of_forall fun _ ↦ hY₁.1.2.2.1.integrableOn)
    (integrable_mul_ballIntegral_of_prob hh hY₁.1 hY₁.1 t) hosc_gg hgg_prod
  have h3 := prob_h_lt_div_phi_eq hh hX3Y1 hX₃ hY₁ ξ t hΦξ_pos hΦx
    (Filter.Eventually.of_forall fun _ ↦ hY₁.1.2.2.1.integrableOn)
    (integrable_mul_ballIntegral_of_prob hh hX₃.1 hY₁.1 t) hosc_fg hfg_prod
  have h3_symm : distCdf P h X₃ Y₁ t / hBallVolume μ h ξ t =
      (∫ x, g x * volumeRatio μ h x ξ t *
        ((∫ y in hBall h x t, (f y - f x) ∂μ) / hBallVolume μ h x t) ∂μ) +
      ∫ x, g x * f x * volumeRatio μ h x ξ t ∂μ := by
    rw [distCdf_apply, prob_h_lt_eq_integral hh hX3Y1 hX₃ hY₁ t
        (Filter.Eventually.of_forall fun _ ↦ hY₁.1.2.2.1.integrableOn)
        (integrable_mul_ballIntegral_of_prob hh hX₃.1 hY₁.1 t),
      ballIntegral_symm hh hsym hX₃.1 hY₁.1 t, ← integral_div, ← integral_add hosc_gf hgf_prod]
    refine integral_congr_ae ?_
    filter_upwards [hΦx] with x ⟨hx_pos, hx_fin⟩
    have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
    have hsub : ∫ y in hBall h x t, f y ∂μ =
        (∫ y in hBall h x t, (f y - f x) ∂μ) + f x * hBallVolume μ h x t := by
      rw [integral_sub hX₃.1.2.2.1.integrableOn (integrableOn_const hx_fin.ne),
        setIntegral_const, Measure.real, smul_eq_mul, mul_comm, hBallVolume_def]; ring
    rw [hsub, volumeRatio_def]; field_simp [hΦξ_pos.ne', hΦx_pos.ne']
  have hrem_int := integrable_l2OscIntegrand hh hξ_meas hae_reg hX₁.1 hY₁.1 hf2δ hg2δ ht
  have h_weighted_eq :
      ∫ x, (f x - g x) ^ 2 * volumeRatio μ h x ξ t ∂μ =
        ((distCdf P h X₁ X₂ t - distCdf P h X₃ Y₁ t) +
          (distCdf P h Y₂ Y₃ t - distCdf P h X₃ Y₁ t)) / hBallVolume μ h ξ t -
        (1 / hBallVolume μ h ξ t) *
          ∫ x, (f x - g x) * ∫ y in hBall h x t, ((f y - g y) - (f x - g x)) ∂μ ∂μ := by
    have hcomb_int :
        (∫ x, f x * f x * volumeRatio μ h x ξ t ∂μ) +
          (∫ x, g x * g x * volumeRatio μ h x ξ t ∂μ) -
          (∫ x, f x * g x * volumeRatio μ h x ξ t ∂μ) -
          (∫ x, g x * f x * volumeRatio μ h x ξ t ∂μ) =
        ∫ x, (f x - g x) ^ 2 * volumeRatio μ h x ξ t ∂μ := by
      have h12 : Integrable (fun x ↦ f x * f x * volumeRatio μ h x ξ t +
          g x * g x * volumeRatio μ h x ξ t) μ :=
        (hff_prod.add hgg_prod).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
      have h123 : Integrable (fun x ↦ (f x * f x * volumeRatio μ h x ξ t +
          g x * g x * volumeRatio μ h x ξ t) - f x * g x * volumeRatio μ h x ξ t) μ :=
        (h12.sub hfg_prod).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [← integral_add hff_prod hgg_prod, ← integral_sub h12 hfg_prod,
        ← integral_sub h123 hgf_prod]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    have hosc_comb :
        (∫ x, f x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (f y - f x) ∂μ) / hBallVolume μ h x t) ∂μ) +
          (∫ x, g x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) ∂μ) -
          (∫ x, f x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) ∂μ) -
          (∫ x, g x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (f y - f x) ∂μ) / hBallVolume μ h x t) ∂μ) =
        (1 / hBallVolume μ h ξ t) *
          ∫ x, (f x - g x) * ∫ y in hBall h x t, ((f y - g y) - (f x - g x)) ∂μ ∂μ := by
      have ho12 : Integrable (fun x ↦
          f x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (f y - f x) ∂μ) / hBallVolume μ h x t) +
          g x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t)) μ :=
        (hosc_ff.add hosc_gg).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
      have ho123 : Integrable (fun x ↦
          (f x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (f y - f x) ∂μ) / hBallVolume μ h x t) +
          g x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t)) -
          f x * volumeRatio μ h x ξ t *
            ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t)) μ :=
        (ho12.sub hosc_fg).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [← integral_add hosc_ff hosc_gg, ← integral_sub ho12 hosc_fg,
        ← integral_sub ho123 hosc_gf, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hΦx] with x ⟨hx_pos, hx_fin⟩
      have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
      have hsub : ∫ y in hBall h x t, ((f y - g y) - (f x - g x)) ∂μ =
          (∫ y in hBall h x t, (f y - f x) ∂μ) - (∫ y in hBall h x t, (g y - g x) ∂μ) := by
        have hf_on : IntegrableOn (fun y ↦ f y - f x) (hBall h x t) μ :=
          (hX₁.1.2.2.1.integrableOn.sub (integrableOn_const hx_fin.ne)).congr
            (Filter.Eventually.of_forall fun _ ↦ rfl)
        have hg_on : IntegrableOn (fun y ↦ g y - g x) (hBall h x t) μ :=
          (hY₁.1.2.2.1.integrableOn.sub (integrableOn_const hx_fin.ne)).congr
            (Filter.Eventually.of_forall fun _ ↦ rfl)
        calc ∫ y in hBall h x t, ((f y - g y) - (f x - g x)) ∂μ
            = ∫ y in hBall h x t, ((f y - f x) - (g y - g x)) ∂μ :=
              setIntegral_congr_fun
                ((hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio)
                fun y _ ↦ by ring
          _ = (∫ y in hBall h x t, (f y - f x) ∂μ) - (∫ y in hBall h x t, (g y - g x) ∂μ) :=
              integral_sub hf_on hg_on
      rw [hsub, volumeRatio_def]; field_simp [hΦξ_pos.ne', hΦx_pos.ne']; ring
    have h1' : distCdf P h X₁ X₂ t / hBallVolume μ h ξ t = _ := h1
    have h2' : distCdf P h Y₂ Y₃ t / hBallVolume μ h ξ t = _ := h2
    have h3' : distCdf P h X₃ Y₁ t / hBallVolume μ h ξ t = _ := h3
    have hdiv_add : ((distCdf P h X₁ X₂ t - distCdf P h X₃ Y₁ t) +
          (distCdf P h Y₂ Y₃ t - distCdf P h X₃ Y₁ t)) / hBallVolume μ h ξ t =
        distCdf P h X₁ X₂ t / hBallVolume μ h ξ t + distCdf P h Y₂ Y₃ t / hBallVolume μ h ξ t -
          distCdf P h X₃ Y₁ t / hBallVolume μ h ξ t -
          distCdf P h X₃ Y₁ t / hBallVolume μ h ξ t := by
      ring
    linarith [h1', h2', h3', h3_symm, hcomb_int, hosc_comb, hdiv_add]
  have h_osc_bound :
      -((1 / hBallVolume μ h ξ t) *
          ∫ x, (f x - g x) * ∫ y in hBall h x t, ((f y - g y) - (f x - g x)) ∂μ ∂μ) ≤
        l2OscRemainder μ h f g ξ t := by
    rw [l2OscRemainder_apply]
    have hsigned_meas : AEStronglyMeasurable
        (fun x ↦ ∫ y in hBall h x t, ((f y - g y) - (f x - g x)) ∂μ) μ := by
      have hd : AEStronglyMeasurable (fun x ↦ f x - g x) μ := hX₁.1.1.sub hY₁.1.1
      have hset : MeasurableSet {p : X × X | h p.1 p.2 < t} := hh measurableSet_Iio
      have hprod : AEStronglyMeasurable
          (fun p : X × X ↦ (f p.2 - g p.2) - (f p.1 - g p.1)) (μ.prod μ) :=
        (hd.comp_snd (μ := μ)).sub (hd.comp_fst (μ := μ))
      refine (hprod.indicator hset).integral_prod_right'.congr ?_
      filter_upwards with x
      have hx_meas : MeasurableSet (hBall h x t) :=
        (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
      have hind : (fun y ↦ Set.indicator {p : X × X | h p.1 p.2 < t}
          (fun p ↦ (f p.2 - g p.2) - (f p.1 - g p.1)) (x, y)) =
          (hBall h x t).indicator (fun y ↦ (f y - g y) - (f x - g x)) := by
        ext y; by_cases hy : h x y < t <;> simp [hBall_def, hy]
      change (∫ y, Set.indicator {p : X × X | h p.1 p.2 < t}
        (fun p ↦ (f p.2 - g p.2) - (f p.1 - g p.1)) (x, y) ∂μ) =
        ∫ y in hBall h x t, ((f y - g y) - (f x - g x)) ∂μ
      rw [hind, integral_indicator hx_meas]
    have h2 : |∫ x, (f x - g x) * ∫ y in hBall h x t, ((f y - g y) - (f x - g x)) ∂μ ∂μ| ≤
        ∫ x, |f x - g x| * ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ ∂μ := by
      refine abs_integral_le_integral_abs.trans (integral_mono_ae ?_ hrem_int ?_)
      · refine hrem_int.mono' ((hX₁.1.1.sub hY₁.1.1).mul hsigned_meas).norm ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (abs_integral_le_integral_abs (f := fun y ↦ (f y - g y) - (f x - g x))) (abs_nonneg _)
      · filter_upwards with x; rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_integral_le_integral_abs (f := fun y ↦ (f y - g y) - (f x - g x))) (abs_nonneg _)
    calc -((1 / hBallVolume μ h ξ t) *
          ∫ x, (f x - g x) * ∫ y in hBall h x t, ((f y - g y) - (f x - g x)) ∂μ ∂μ)
        = (1 / hBallVolume μ h ξ t) *
            (-(∫ x, (f x - g x) * ∫ y in hBall h x t, ((f y - g y) - (f x - g x)) ∂μ ∂μ)) := by
          ring
      _ ≤ (1 / hBallVolume μ h ξ t) *
            ∫ x, |f x - g x| * ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ ∂μ :=
          mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h2) (one_div_nonneg.mpr hΦξ_pos.le)
  have h_kol_bound :
      ((distCdf P h X₁ X₂ t - distCdf P h X₃ Y₁ t) +
        (distCdf P h Y₂ Y₃ t - distCdf P h X₃ Y₁ t)) / hBallVolume μ h ξ t ≤
      kolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ t / hBallVolume μ h ξ t := by
    refine div_le_div_of_nonneg_right ?_ hΦξ_pos.le
    rw [kolmogorovDiscrepancy_apply]
    have ht_mem : t ∈ Ioc 0 t := ⟨ht.1, le_rfl⟩
    have h1 := (le_abs_self _).trans
      (le_csSup (bddAbove_abs_distCdf_image P h X₁ X₂ X₃ Y₁ (Ioc 0 t)) ⟨t, ht_mem, rfl⟩)
    have h2 := (le_abs_self _).trans
      (le_csSup (bddAbove_abs_distCdf_image P h Y₂ Y₃ X₃ Y₁ (Ioc 0 t)) ⟨t, ht_mem, rfl⟩)
    linarith [h1, h2]
  have hsq_int := integrable_sub_sq_of_sq_mul_delta hX₁.1.1 hY₁.1.1 hf2δ hg2δ hδ_lo hδ_bounds
  have hw_sq_int : Integrable (fun x ↦ (f x - g x) ^ 2 * volumeRatio μ h x ξ t) μ :=
    ((hff_prod.add hgg_prod).sub (hfg_prod.add hgf_prod)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have h_lower : c * δ_lo * ∫ x, (f x - g x) ^ 2 ∂μ ≤
      ∫ x, (f x - g x) ^ 2 * volumeRatio μ h x ξ t ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hsq_int.const_mul (c * δ_lo)) hw_sq_int ?_
    filter_upwards [hae_reg, hδ_bounds] with x hx_reg hx_δ
    have hrat_lo : c * δ_lo ≤ volumeRatio μ h x ξ t :=
      le_trans (mul_le_mul_of_nonneg_left hx_δ.1 hc.le) (hx_reg.2.2 t ht).2.2.1
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hrat_lo (sq_nonneg _)
  have hcδ : 0 < c * δ_lo := mul_pos hc hδ_lo
  have h_tot : c * δ_lo * ∫ x, (f x - g x) ^ 2 ∂μ ≤
      kolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ t / hBallVolume μ h ξ t +
        l2OscRemainder μ h f g ξ t := by
    linarith [h_lower, h_weighted_eq, h_osc_bound, h_kol_bound]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hcδ]; linarith

/-- Upper bound on the truncated Kolmogorov discrepancy `Δ_K(t)` in terms of the $L^2(\mu)$
distance `‖f - g‖_{L^2}` (Theorem 4, `\label{eqn::ineq_delta}`). -/
theorem kolmogorov_le_mul_l2 {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h)) (hsym : ∀ x y, h x y = h y x)
    {δ : X → X → ℝ} {ξ : X} {ε c C : ℝ} (hC : 0 < C)
    (hξ_meas : ∀ s ∈ Ioo (0 : ℝ) ε, 0 < μ (hBall h ξ s) ∧ μ (hBall h ξ s) < ⊤)
    (hae_reg : ∀ᵐ x ∂μ, Tendsto (fun s ↦ hBallVolume μ h x s) (𝓝[>] 0) (𝓝 0) ∧
      0 < δ x ξ ∧ ∀ s ∈ Ioo (0 : ℝ) ε, 0 < μ (hBall h x s) ∧ μ (hBall h x s) < ⊤ ∧
      c * δ x ξ ≤ volumeRatio μ h x ξ s ∧ volumeRatio μ h x ξ s ≤ C * δ x ξ)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X} {f g : X → ℝ}
    (hX₁ : HasDensityLaw P μ X₁ f) (hX₂ : HasDensityLaw P μ X₂ f)
    (hX₃ : HasDensityLaw P μ X₃ f) (hY₁ : HasDensityLaw P μ Y₁ g)
    (hY₂ : HasDensityLaw P μ Y₂ g) (hY₃ : HasDensityLaw P μ Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY23 : IndepFun Y₂ Y₃ P) (hX3Y1 : IndepFun X₃ Y₁ P)
    (hf2δ : Integrable (fun x ↦ f x ^ 2 * δ x ξ) μ)
    (hg2δ : Integrable (fun x ↦ g x ^ 2 * δ x ξ) μ)
    {δ_lo δ_hi : ℝ} (hδ_lo : 0 < δ_lo) (hδ_bounds : ∀ᵐ x ∂μ, δ_lo ≤ δ x ξ ∧ δ x ξ ≤ δ_hi)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) ε) :
    kolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ t ≤
      C * δ_hi * hBallVolume μ h ξ t *
        (Real.sqrt (∫ x, f x ^ 2 ∂μ) + Real.sqrt (∫ x, g x ^ 2 ∂μ)) *
        Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasDensityLaw hX₁
  have hδ_hi_pos : 0 < δ_hi := delta_upper_pos hX₁.1 hδ_lo hδ_bounds
  have hf2 := integrable_sq_of_sq_mul_delta hX₁.1.1 hf2δ hδ_lo hδ_bounds
  have hg2 := integrable_sq_of_sq_mul_delta hY₁.1.1 hg2δ hδ_lo hδ_bounds
  have hfg2 := integrable_sub_sq_of_sq_mul_delta hX₁.1.1 hY₁.1.1 hf2δ hg2δ hδ_lo hδ_bounds
  have hpair_bound : ∀ {a b : X → ℝ} (ha : IsProbDensity μ a) (hb : IsProbDensity μ b)
      (ha2 : Integrable (fun x ↦ a x ^ 2) μ)
      (hab_sq : ∀ x : X, (a x - b x) ^ 2 = (f x - g x) ^ 2)
      {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) t),
      |∫ x, a x * ∫ y in hBall h x u, (a y - b y) ∂μ ∂μ| ≤
        C * δ_hi * hBallVolume μ h ξ t * Real.sqrt (∫ x, a x ^ 2 ∂μ) *
          Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) := by
    intro a b ha hb ha2 hab_sq u hu
    have hu_ε : u ∈ Ioo 0 ε := ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
    have hΦξu_pos : 0 < hBallVolume μ h ξ u :=
      ENNReal.toReal_pos (hξ_meas u hu_ε).1.ne' (hξ_meas u hu_ε).2.ne
    let M : ℝ := C * δ_hi * hBallVolume μ h ξ u
    have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg hC.le hδ_hi_pos.le) hΦξu_pos.le
    have hvol_fin : ∀ᵐ x ∂μ, μ (hBall h x u) < ⊤ :=
      hae_reg.mono fun _ hx ↦ (hx.2.2 u hu_ε).2.1
    have hvol_bound : ∀ᵐ x ∂μ, hBallVolume μ h x u ≤ M := by
      filter_upwards [hae_reg, hδ_bounds] with x hx_reg hx_δ
      have hrat_hi := (hx_reg.2.2 u hu_ε).2.2.2
      rw [volumeRatio_def, div_le_iff₀ hΦξu_pos] at hrat_hi
      exact hrat_hi.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx_δ.2 hC.le) hΦξu_pos.le)
    let ψ : X → ℝ := fun x ↦ ∫ y in hBall h x u, (a y - b y) ∂μ
    have hψ_meas : AEStronglyMeasurable ψ μ := by
      have hm1 := aestronglyMeasurable_mul_ballIntegral hh
        (aestronglyMeasurable_const (b := (1 : ℝ))) ha.1 u
      have hm2 := aestronglyMeasurable_mul_ballIntegral hh
        (aestronglyMeasurable_const (b := (1 : ℝ))) hb.1 u
      refine (hm1.sub hm2).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply, one_mul, ψ]
      rw [integral_sub ha.2.2.1.integrableOn hb.2.2.1.integrableOn]
    have hd2 : Integrable (fun y ↦ (a y - b y) ^ 2) μ :=
      hfg2.congr (Filter.Eventually.of_forall fun y ↦ (hab_sq y).symm)
    obtain ⟨hint_ball_sq, hswap_le⟩ :=
      integral_ball_sq_swap hh hsym (ha.1.sub hb.1) hd2 hvol_fin hvol_bound
    have hψ2_int : Integrable (fun x ↦ ψ x ^ 2) μ := by
      refine (hint_ball_sq.const_mul M).mono' (hψ_meas.pow 2) ?_
      filter_upwards [hvol_fin, hvol_bound] with x hx_fin hx_vol
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_setIntegral_le_ballVolume_mul x u hx_fin (ha.1.sub hb.1) hd2).trans
        (mul_le_mul_of_nonneg_right hx_vol (integral_nonneg fun _ ↦ sq_nonneg _))
    have hψ2_bound : ∫ x, ψ x ^ 2 ∂μ ≤ M ^ 2 * ∫ y, (f y - g y) ^ 2 ∂μ := by
      calc ∫ x, ψ x ^ 2 ∂μ ≤ ∫ x, M * ∫ y in hBall h x u, (a y - b y) ^ 2 ∂μ ∂μ := by
            refine integral_mono_ae hψ2_int (hint_ball_sq.const_mul M) ?_
            filter_upwards [hvol_fin, hvol_bound] with x hx_fin hx_vol
            exact (sq_setIntegral_le_ballVolume_mul x u hx_fin (ha.1.sub hb.1) hd2).trans
              (mul_le_mul_of_nonneg_right hx_vol (integral_nonneg fun _ ↦ sq_nonneg _))
        _ = M * ∫ x, ∫ y in hBall h x u, (a y - b y) ^ 2 ∂μ ∂μ := integral_const_mul _ _
        _ ≤ M * (M * ∫ y, (a y - b y) ^ 2 ∂μ) := mul_le_mul_of_nonneg_left hswap_le hM_nn
        _ = M ^ 2 * ∫ y, (f y - g y) ^ 2 ∂μ := by
            rw [integral_congr_ae (Filter.Eventually.of_forall hab_sq)]; ring
    have hsqrt_ψ : Real.sqrt (∫ x, ψ x ^ 2 ∂μ) ≤ M * Real.sqrt (∫ y, (f y - g y) ^ 2 ∂μ) :=
      (Real.sqrt_le_sqrt hψ2_bound).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_nn])
    have hM_le : M ≤ C * δ_hi * hBallVolume μ h ξ t :=
      mul_le_mul_of_nonneg_left (hBallVolume_mono μ h ξ hu.2 (hξ_meas t ht).2.ne)
        (mul_nonneg hC.le hδ_hi_pos.le)
    calc |∫ x, a x * ψ x ∂μ|
        ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, ψ x ^ 2 ∂μ) :=
          integral_mul_le_sqrt_mul_sqrt ha.1 hψ_meas ha2 hψ2_int
      _ ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * (M * Real.sqrt (∫ y, (f y - g y) ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_left hsqrt_ψ (Real.sqrt_nonneg _)
      _ = M * Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ y, (f y - g y) ^ 2 ∂μ) := by ring
      _ ≤ (C * δ_hi * hBallVolume μ h ξ t) * Real.sqrt (∫ x, a x ^ 2 ∂μ) *
            Real.sqrt (∫ y, (f y - g y) ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hM_le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hne1 : ((fun u ↦ |distCdf P h X₁ X₂ u - distCdf P h X₃ Y₁ u|) '' Ioc 0 t).Nonempty :=
    ⟨_, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩⟩
  have hne2 : ((fun u ↦ |distCdf P h Y₂ Y₃ u - distCdf P h X₃ Y₁ u|) '' Ioc 0 t).Nonempty :=
    ⟨_, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩⟩
  have hsup1 : sSup ((fun u ↦ |distCdf P h X₁ X₂ u - distCdf P h X₃ Y₁ u|) '' Ioc 0 t) ≤
      C * δ_hi * hBallVolume μ h ξ t * Real.sqrt (∫ x, f x ^ 2 ∂μ) *
        Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) := by
    refine csSup_le hne1 ?_; rintro _ ⟨u, hu, rfl⟩; dsimp only
    have hF1 := prob_h_lt_eq_integral hh hX12 hX₁ hX₂ u
      (Filter.Eventually.of_forall fun _ ↦ hX₂.1.2.2.1.integrableOn)
      (integrable_mul_ballIntegral_of_prob hh hX₁.1 hX₂.1 u)
    have hF2 := prob_h_lt_eq_integral hh hX3Y1 hX₃ hY₁ u
      (Filter.Eventually.of_forall fun _ ↦ hY₁.1.2.2.1.integrableOn)
      (integrable_mul_ballIntegral_of_prob hh hX₃.1 hY₁.1 u)
    have hdiff : distCdf P h X₁ X₂ u - distCdf P h X₃ Y₁ u =
        ∫ x, f x * ∫ y in hBall h x u, (f y - g y) ∂μ ∂μ := by
      rw [distCdf_apply, distCdf_apply, hF1, hF2,
        ← integral_sub (integrable_mul_ballIntegral_of_prob hh hX₁.1 hX₂.1 u)
          (integrable_mul_ballIntegral_of_prob hh hX₃.1 hY₁.1 u)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, ← integral_sub hX₂.1.2.2.1.integrableOn hY₁.1.2.2.1.integrableOn]
    rw [hdiff]; exact hpair_bound hX₁.1 hY₁.1 hf2 (fun _ ↦ rfl) hu
  have hsup2 : sSup ((fun u ↦ |distCdf P h Y₂ Y₃ u - distCdf P h X₃ Y₁ u|) '' Ioc 0 t) ≤
      C * δ_hi * hBallVolume μ h ξ t * Real.sqrt (∫ x, g x ^ 2 ∂μ) *
        Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) := by
    refine csSup_le hne2 ?_; rintro _ ⟨u, hu, rfl⟩; dsimp only
    have hF1 := prob_h_lt_eq_integral hh hY23 hY₂ hY₃ u
      (Filter.Eventually.of_forall fun _ ↦ hY₃.1.2.2.1.integrableOn)
      (integrable_mul_ballIntegral_of_prob hh hY₂.1 hY₃.1 u)
    have hF2 := prob_h_lt_eq_integral hh hX3Y1 hX₃ hY₁ u
      (Filter.Eventually.of_forall fun _ ↦ hY₁.1.2.2.1.integrableOn)
      (integrable_mul_ballIntegral_of_prob hh hX₃.1 hY₁.1 u)
    have hdiff : distCdf P h Y₂ Y₃ u - distCdf P h X₃ Y₁ u =
        ∫ x, g x * ∫ y in hBall h x u, (g y - f y) ∂μ ∂μ := by
      rw [distCdf_apply, distCdf_apply, hF1, hF2, ballIntegral_symm hh hsym hX₃.1 hY₁.1 u,
        ← integral_sub (integrable_mul_ballIntegral_of_prob hh hY₂.1 hY₃.1 u)
          (integrable_mul_ballIntegral_of_prob hh hY₁.1 hX₃.1 u)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, ← integral_sub hY₃.1.2.2.1.integrableOn hX₃.1.2.2.1.integrableOn]
    rw [hdiff]; exact hpair_bound hY₂.1 hX₃.1 hg2 (fun x ↦ by ring) hu
  rw [kolmogorovDiscrepancy_apply]; linarith

/-- **Theorem 4** (`\label{thm::inequality}`, `\label{eqn::ineq_L2}`, `\label{eqn::ineq_delta}`):
For a symmetric volume-regular generalized distance `h` with bounded asymptotic volume ratio
`0 < δ_lo ≤ δ(x, ξ) ≤ δ_hi`, there exist uniform Definition-2 volume-regularity constants
`ε, c, C > 0` for `(μ, h, δ, ξ)` (independent of `(Ω, P, X₁..Y₃, f, g)`) satisfying the ball
measurability, reference-ball positivity/finiteness, and a.e. shrinkage and two-sided volume-ratio
bounds, such that for every probability space `(Ω, P)` and densities `f, g` satisfying the Theorem-4
hypotheses, `r(ξ, t) → 0` as `t → 0⁺` and for all `0 < t < ε`, both the $L^2$ upper bound in terms
of `Δ_K(t) / Φ(ξ, t) + r(ξ, t)` and the reverse Kolmogorov bound in terms of `‖f - g‖_{L^2}`
hold. -/
theorem quantitative_l2_kolmogorov_bounds.{u, v}
    {X : Type v} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h)) (hsym : ∀ x y, h x y = h y x)
    {δ : X → X → ℝ} {ξ : X} (hreg : IsVolumeRegular μ h δ ξ)
    {δ_lo δ_hi : ℝ} (hδ_lo : 0 < δ_lo) (hδ_bounds : ∀ᵐ x ∂μ, δ_lo ≤ δ x ξ ∧ δ x ξ ≤ δ_hi) :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
      (∀ x : X, ∀ t ∈ Ico (0 : ℝ) ε, MeasurableSet (hBall h x t)) ∧
      (∀ t ∈ Ioo (0 : ℝ) ε, 0 < μ (hBall h ξ t) ∧ μ (hBall h ξ t) < ⊤) ∧
      (∀ᵐ x ∂μ,
        Tendsto (fun t ↦ hBallVolume μ h x t) (𝓝[>] 0) (𝓝 0) ∧
        0 < δ x ξ ∧
        ∀ t ∈ Ioo (0 : ℝ) ε,
          0 < μ (hBall h x t) ∧ μ (hBall h x t) < ⊤ ∧
          c * δ x ξ ≤ volumeRatio μ h x ξ t ∧ volumeRatio μ h x ξ t ≤ C * δ x ξ) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
        {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X} {f g : X → ℝ},
        HasDensityLaw P μ X₁ f → HasDensityLaw P μ X₂ f →
        HasDensityLaw P μ X₃ f → HasDensityLaw P μ Y₁ g →
        HasDensityLaw P μ Y₂ g → HasDensityLaw P μ Y₃ g →
        IndepFun X₁ X₂ P → IndepFun Y₂ Y₃ P → IndepFun X₃ Y₁ P →
        (∀ᵐ x ∂μ, IsHLebesgueDiffAt μ h f x) →
        (∀ᵐ x ∂μ, IsHLebesgueDiffAt μ h g x) →
        HasUnifBoundedCenteredOsc μ h f →
        HasUnifBoundedCenteredOsc μ h g →
        Integrable (fun x ↦ f x * δ x ξ) μ →
        Integrable (fun x ↦ g x * δ x ξ) μ →
        Integrable (fun x ↦ f x ^ 2 * δ x ξ) μ →
        Integrable (fun x ↦ g x ^ 2 * δ x ξ) μ →
        Tendsto (fun t ↦ l2OscRemainder μ h f g ξ t) (𝓝[>] 0) (𝓝 0) ∧
        ∀ t ∈ Ioo (0 : ℝ) ε,
          (∫ x, (f x - g x) ^ 2 ∂μ ≤
            (1 / (c * δ_lo)) *
              (kolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ t / hBallVolume μ h ξ t +
                l2OscRemainder μ h f g ξ t)) ∧
          (kolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ t ≤
            C * δ_hi * hBallVolume μ h ξ t *
              (Real.sqrt (∫ x, f x ^ 2 ∂μ) + Real.sqrt (∫ x, g x ^ 2 ∂μ)) *
              Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ)) := by
  obtain ⟨ε, c, C, hε, hc, hC, hball_meas, hξ_meas, hae_reg⟩ := hreg.exists_bounds
  refine ⟨ε, c, C, hε, hc, hC, hball_meas, hξ_meas, hae_reg, ?_⟩
  intro Ω _ P X₁ X₂ X₃ Y₁ Y₂ Y₃ f g hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY23 hX3Y1
    hf_diff hg_diff hf_osc hg_osc hfδ hgδ hf2δ hg2δ
  refine ⟨tendsto_l2OscRemainder_zero hh hreg hX₁.1 hY₁.1 hf_diff hg_diff hf_osc hg_osc hfδ hgδ,
    fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact l2_sq_le_kolmogorov_add_remainder hh hsym hc hξ_meas hae_reg
      hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY23 hX3Y1 hf2δ hg2δ hδ_lo hδ_bounds ht
  · exact kolmogorov_le_mul_l2 hh hsym hC hξ_meas hae_reg
      hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY23 hX3Y1 hf2δ hg2δ hδ_lo hδ_bounds ht

end TheoremFour

section CorollaryThreeAndRemarkFour

/-- **Corollary 3** (`\label{cor::dim_corollary}`, `\label{eqn::ineq_kolmogorov}`):
If in addition `h` is locally Ahlfors `α`-regular (`α > 0`), then for fixed Hölder parameters
`β, C_f, C_g > 0`, there exists a uniform constant `C_dim > 0` (independent of
`(Ω, P, X₁..Y₃, f, g)`) such that for every probability space `(Ω, P)` and every pair of
`β`-Hölder densities `f, g` with constants `C_f, C_g`,
`‖f - g‖_{L^2}^2 ≤ C_dim Δ_K(∞)^{β / (α + β)}`. -/
theorem ahlfors_holder_kolmogorov_rate.{u, v}
    {X : Type v} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h)) (hsym : ∀ x y, h x y = h y x)
    {δ : X → X → ℝ} {ξ : X} (hreg : IsVolumeRegular μ h δ ξ)
    {δ_lo δ_hi : ℝ} (hδ_lo : 0 < δ_lo) (hδ_bounds : ∀ᵐ x ∂μ, δ_lo ≤ δ x ξ ∧ δ x ξ ≤ δ_hi)
    {α : ℝ} (hAhl : IsAhlforsRegularDist μ h α)
    {β C_f C_g : ℝ} (hβ : 0 < β) (hCf : 0 < C_f) (hCg : 0 < C_g) :
    ∃ C_dim > 0,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
        {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → X} {f g : X → ℝ},
        HasDensityLaw P μ X₁ f → HasDensityLaw P μ X₂ f →
        HasDensityLaw P μ X₃ f → HasDensityLaw P μ Y₁ g →
        HasDensityLaw P μ Y₂ g → HasDensityLaw P μ Y₃ g →
        IndepFun X₁ X₂ P → IndepFun Y₂ Y₃ P → IndepFun X₃ Y₁ P →
        Integrable (fun x ↦ f x ^ 2 * δ x ξ) μ →
        Integrable (fun x ↦ g x ^ 2 * δ x ξ) μ →
        IsHHolderContinuous h f β C_f →
        IsHHolderContinuous h g β C_g →
        ∫ x, (f x - g x) ^ 2 ∂μ ≤
          C_dim * (globalKolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃) ^ (β / (α + β)) := by
  obtain ⟨_, hα, c_lo, c_hi, ε_A, hc_lo, hc_hi, hε_A, hAhl_bounds⟩ :=
    isAhlforsRegularDist_iff.mp hAhl
  obtain ⟨ε_R, c_R, _, hε_R, hc_R, _, _, hξ_meas, hae_reg⟩ := hreg.exists_bounds
  let ε := min ε_A ε_R
  have hε : 0 < ε := lt_min hε_A hε_R
  let c_H := C_f + C_g
  have hc_H : 0 < c_H := add_pos hCf hCg
  have hball_Ahl : ∀ (x : X) {t : ℝ}, t ∈ Ioo (0 : ℝ) ε →
      c_lo * t ^ α ≤ hBallVolume μ h x t ∧ hBallVolume μ h x t ≤ c_hi * t ^ α := by
    intro x t ht
    have htA : t ∈ Ioo 0 ε_A := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    obtain ⟨hlo, hhi⟩ := (hAhl_bounds x t ⟨htA.1.le, htA.2⟩).2 htA
    have hpow_hi : 0 ≤ c_hi * t ^ α := (mul_pos hc_hi (Real.rpow_pos_of_pos htA.1 α)).le
    have hfin : μ (hBall h x t) < ⊤ := lt_of_le_of_lt hhi ENNReal.ofReal_lt_top
    exact ⟨(ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hlo,
      ENNReal.toReal_le_of_le_ofReal hpow_hi hhi⟩
  let s := α + β
  have hs : 0 < s := add_pos hα hβ
  let κ := α / (2 * β * c_hi * c_H)
  have hκ : 0 < κ := by positivity
  let C_small := (1 / (c_R * δ_lo * c_lo)) * (κ ^ (-α / s) + 2 * c_hi * c_H * κ ^ (β / s))
  have hC_small : 0 < C_small := by positivity
  let Δ_crit := (ε / 2) ^ s / κ
  have hΔ_crit : 0 < Δ_crit := by positivity
  let B_half := (1 / (c_R * δ_lo * c_lo)) * (2 * (ε / 2) ^ (-α) + 2 * c_hi * c_H * (ε / 2) ^ β)
  have hB_half : 0 < B_half := by positivity
  let C_large := B_half / Δ_crit ^ (β / s)
  have hC_large : 0 < C_large := div_pos hB_half (Real.rpow_pos_of_pos hΔ_crit _)
  refine ⟨max C_small C_large, lt_of_lt_of_le hC_small (le_max_left _ _), ?_⟩
  intro Ω _ P X₁ X₂ X₃ Y₁ Y₂ Y₃ f g hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY23 hX3Y1 hf2δ hg2δ
    hf_holder hg_holder
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasDensityLaw hX₁
  let Δ := globalKolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃
  obtain ⟨hΔ_nn, hΔ_le_two⟩ := globalKolmogorovDiscrepancy_bounds P h X₁ X₂ X₃ Y₁ Y₂ Y₃
  have h_scale_bound : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) ε →
      ∫ x, (f x - g x) ^ 2 ∂μ ≤
        (1 / (c_R * δ_lo * c_lo)) * (Δ * t ^ (-α) + 2 * c_hi * c_H * t ^ β) := by
    intro t ht
    have htR : t ∈ Ioo 0 ε_R := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    have hl2 := l2_sq_le_kolmogorov_add_remainder hh hsym hc_R hξ_meas hae_reg
      hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY23 hX3Y1 hf2δ hg2δ hδ_lo hδ_bounds htR
    have hΦξ_lo : c_lo * t ^ α ≤ hBallVolume μ h ξ t := (hball_Ahl ξ ht).1
    have hpow_pos : 0 < c_lo * t ^ α := mul_pos hc_lo (Real.rpow_pos_of_pos ht.1 α)
    have hΦξ_pos : 0 < hBallVolume μ h ξ t := lt_of_lt_of_le hpow_pos hΦξ_lo
    have hkol_term : kolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ t / hBallVolume μ h ξ t ≤
        Δ / (c_lo * t ^ α) :=
      (div_le_div_of_nonneg_right
        (kolmogorovDiscrepancy_le_global P h X₁ X₂ X₃ Y₁ Y₂ Y₃ t) hΦξ_pos.le).trans
        (div_le_div_of_nonneg_left hΔ_nn hpow_pos hΦξ_lo)
    have hrem_int := integrable_l2OscIntegrand hh hξ_meas hae_reg hX₁.1 hY₁.1 hf2δ hg2δ htR
    have hrem_num : ∫ x, |f x - g x| * ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ ∂μ ≤
        2 * c_hi * c_H * t ^ α * t ^ β := by
      have hdom : Integrable (fun x ↦ (f x + g x) * (c_H * t ^ β * (c_hi * t ^ α))) μ :=
        (hX₁.1.2.2.1.add hY₁.1.2.2.1).mul_const _
      have hmono : ∫ x, |f x - g x| * ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ ∂μ ≤
          ∫ x, (f x + g x) * (c_H * t ^ β * (c_hi * t ^ α)) ∂μ := by
        refine integral_mono_ae hrem_int hdom ?_
        filter_upwards [hae_reg] with x hx_reg
        obtain ⟨_, hx_fin, _, _⟩ := hx_reg.2.2 t htR
        have hball_meas : MeasurableSet (hBall h x t) :=
          (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
        have h1 : IntegrableOn (fun y ↦ |(f y - g y) - (f x - g x)|) (hBall h x t) μ :=
          ((hX₁.1.2.2.1.sub hY₁.1.2.2.1).integrableOn.sub (integrableOn_const hx_fin.ne)).norm
        have hinner : ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ ≤
            c_H * t ^ β * (c_hi * t ^ α) := by
          have hm : ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ ≤
              ∫ _ in hBall h x t, (c_H * t ^ β) ∂μ := by
            refine setIntegral_mono_on h1 (integrableOn_const hx_fin.ne) hball_meas fun y hy ↦ ?_
            rw [mem_hBall] at hy
            have hrpow := Real.rpow_le_rpow (hreg.isGenDist.nonneg x y) hy.le hβ.le
            calc |(f y - g y) - (f x - g x)|
                ≤ |f x - f y| + |g x - g y| := by
                  have heq : (f y - g y) - (f x - g x) = -((f x - f y) - (g x - g y)) := by ring
                  rw [heq, abs_neg]; exact abs_sub _ _
              _ ≤ C_f * (h x y) ^ β + C_g * (h x y) ^ β :=
                  add_le_add (hf_holder x y) (hg_holder x y)
              _ = c_H * (h x y) ^ β := by dsimp [c_H]; ring
              _ ≤ c_H * t ^ β := mul_le_mul_of_nonneg_left hrpow hc_H.le
          rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm, ← hBallVolume_def] at hm
          exact hm.trans (mul_le_mul_of_nonneg_left (hball_Ahl x ht).2
            (mul_nonneg hc_H.le (Real.rpow_nonneg ht.1.le β)))
        have habs_fg : |f x - g x| ≤ f x + g x := by
          calc |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
            _ = f x + g x := by rw [abs_of_nonneg (hX₁.1.2.1 x), abs_of_nonneg (hY₁.1.2.1 x)]
        exact mul_le_mul habs_fg hinner (integral_nonneg fun _ ↦ abs_nonneg _)
          (add_nonneg (hX₁.1.2.1 x) (hY₁.1.2.1 x))
      rw [integral_mul_const, integral_add hX₁.1.2.2.1 hY₁.1.2.2.1,
        hX₁.1.2.2.2, hY₁.1.2.2.2] at hmono
      calc ∫ x, |f x - g x| * ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ ∂μ
          ≤ (1 + 1) * (c_H * t ^ β * (c_hi * t ^ α)) := hmono
        _ = 2 * c_hi * c_H * t ^ α * t ^ β := by ring
    have hrem_term : l2OscRemainder μ h f g ξ t ≤ (2 * c_hi * c_H / c_lo) * t ^ β := by
      rw [l2OscRemainder_apply, one_div, inv_mul_eq_div]
      have hnum_nn : 0 ≤ 2 * c_hi * c_H * t ^ α * t ^ β :=
        mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le α))
          (Real.rpow_nonneg ht.1.le β)
      calc (∫ x, |f x - g x| * ∫ y in hBall h x t, |(f y - g y) - (f x - g x)| ∂μ ∂μ) /
            hBallVolume μ h ξ t
          ≤ (2 * c_hi * c_H * t ^ α * t ^ β) / (c_lo * t ^ α) :=
            div_le_div₀ hnum_nn hrem_num hpow_pos hΦξ_lo
        _ = (2 * c_hi * c_H / c_lo) * t ^ β := by
            have htα_ne : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht.1 α).ne'
            field_simp [hc_lo.ne', htα_ne]
    have hdiv_rpow : Δ / (c_lo * t ^ α) = (1 / c_lo) * (Δ * t ^ (-α)) := by
      rw [Real.rpow_neg ht.1.le]
      field_simp [hc_lo.ne', (Real.rpow_pos_of_pos ht.1 α).ne']
    have hsum_le : kolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ t / hBallVolume μ h ξ t +
        l2OscRemainder μ h f g ξ t ≤
        (1 / c_lo) * (Δ * t ^ (-α) + 2 * c_hi * c_H * t ^ β) := by
      have hr : (2 * c_hi * c_H / c_lo) * t ^ β = (1 / c_lo) * (2 * c_hi * c_H * t ^ β) := by ring
      linarith [hkol_term, hrem_term, hdiv_rpow, hr]
    calc ∫ x, (f x - g x) ^ 2 ∂μ
        ≤ (1 / (c_R * δ_lo)) *
            (kolmogorovDiscrepancy P h X₁ X₂ X₃ Y₁ Y₂ Y₃ t / hBallVolume μ h ξ t +
              l2OscRemainder μ h f g ξ t) := hl2
      _ ≤ (1 / (c_R * δ_lo)) * ((1 / c_lo) * (Δ * t ^ (-α) + 2 * c_hi * c_H * t ^ β)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / (c_R * δ_lo * c_lo)) * (Δ * t ^ (-α) + 2 * c_hi * c_H * t ^ β) := by ring
  rcases hΔ_nn.eq_or_lt with hΔ0 | hΔ_pos
  · rw [← hΔ0, Real.zero_rpow (div_pos hβ hs).ne', mul_zero]
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    rw [zero_add]
    let K := (2 * c_hi * c_H) / (c_R * δ_lo * c_lo)
    have hK : 0 < K := by positivity
    let t := min (ε / 2) ((r / K) ^ (1 / β))
    have ht_pos : 0 < t := lt_min (half_pos hε) (Real.rpow_pos_of_pos (div_pos hr hK) _)
    have ht_lt : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have htβ : t ^ β ≤ r / K := by
      calc t ^ β ≤ ((r / K) ^ (1 / β)) ^ β :=
            Real.rpow_le_rpow ht_pos.le (min_le_right _ _) hβ.le
        _ = r / K := by
            rw [← Real.rpow_mul (div_pos hr hK).le, one_div_mul_cancel hβ.ne', Real.rpow_one]
    have hbound := h_scale_bound ⟨ht_pos, ht_lt⟩
    dsimp only [Δ] at hbound
    rw [← hΔ0, zero_mul, zero_add] at hbound
    have hrew : (1 / (c_R * δ_lo * c_lo)) * (2 * c_hi * c_H * t ^ β) = K * t ^ β := by
      dsimp [K]; ring
    rw [hrew] at hbound
    exact hbound.trans ((mul_le_mul_of_nonneg_left htβ hK.le).trans_eq (mul_div_cancel₀ r hK.ne'))
  by_cases hΔ_small : Δ < Δ_crit
  · let t₀ := (κ * Δ) ^ (1 / s)
    have hκΔ_pos : 0 < κ * Δ := mul_pos hκ hΔ_pos
    have hκΔ_lt : κ * Δ < (ε / 2) ^ s := by rw [lt_div_iff₀ hκ] at hΔ_small; linarith
    have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hκΔ_pos _
    have ht₀_lt : t₀ < ε := by
      have h1 : t₀ < ((ε / 2) ^ s) ^ (1 / s) :=
        Real.rpow_lt_rpow hκΔ_pos.le hκΔ_lt (one_div_pos.mpr hs)
      have h2 : ((ε / 2) ^ s) ^ (1 / s) = ε / 2 := by
        rw [← Real.rpow_mul (half_pos hε).le, mul_one_div_cancel hs.ne', Real.rpow_one]
      linarith [half_lt_self hε]
    have hbound := h_scale_bound ⟨ht₀_pos, ht₀_lt⟩
    have ht₀_neg_α : t₀ ^ (-α) = κ ^ (-α / s) * Δ ^ (-α / s) := by
      dsimp only [t₀, Δ]
      rw [← Real.rpow_mul hκΔ_pos.le, show (1 / s) * (-α) = -α / s by ring,
        Real.mul_rpow hκ.le hΔ_pos.le]
    have ht₀_β : t₀ ^ β = κ ^ (β / s) * Δ ^ (β / s) := by
      dsimp only [t₀, Δ]
      rw [← Real.rpow_mul hκΔ_pos.le, show (1 / s) * β = β / s by ring,
        Real.mul_rpow hκ.le hΔ_pos.le]
    have hΔ_pow : Δ * Δ ^ (-α / s) = Δ ^ (β / s) := by
      calc Δ * Δ ^ (-α / s) = Δ ^ (1 : ℝ) * Δ ^ (-α / s) := by rw [Real.rpow_one]
        _ = Δ ^ (1 + -α / s) := (Real.rpow_add hΔ_pos (1 : ℝ) (-α / s)).symm
        _ = Δ ^ (β / s) := by congr 1; dsimp [s]; field_simp [hs.ne']; ring
    have hsimp : (1 / (c_R * δ_lo * c_lo)) * (Δ * t₀ ^ (-α) + 2 * c_hi * c_H * t₀ ^ β) =
        C_small * Δ ^ (β / s) := by
      rw [ht₀_neg_α, ht₀_β]
      have h1 : Δ * (κ ^ (-α / s) * Δ ^ (-α / s)) = κ ^ (-α / s) * (Δ * Δ ^ (-α / s)) := by ring
      rw [h1, hΔ_pow]; dsimp [C_small]; ring
    rw [hsimp] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hΔ_nn _))
  · push Not at hΔ_small
    have hbound : ∫ x, (f x - g x) ^ 2 ∂μ ≤ B_half :=
      (h_scale_bound ⟨half_pos hε, half_lt_self hε⟩).trans (by dsimp [B_half]; gcongr)
    have hrpow_le : Δ_crit ^ (β / s) ≤ Δ ^ (β / s) :=
      Real.rpow_le_rpow hΔ_crit.le hΔ_small (div_pos hβ hs).le
    have hB_eq : B_half = C_large * Δ_crit ^ (β / s) := by
      dsimp [C_large]; rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hΔ_crit _).ne']
    calc ∫ x, (f x - g x) ^ 2 ∂μ ≤ C_large * Δ_crit ^ (β / s) := by rwa [← hB_eq]
      _ ≤ C_large * Δ ^ (β / s) := mul_le_mul_of_nonneg_left hrpow_le hC_large.le
      _ ≤ max C_small C_large * Δ ^ (β / s) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hΔ_nn _)

/-- **Section 2, Remark 4**: Specialization of `ahlfors_holder_kolmogorov_rate` to `k`-dimensional
Euclidean space `EuclideanSpace ℝ (Fin k)` (`1 ≤ k`) equipped with Lebesgue measure `volume`,
Euclidean distance `dist` (`α = k`), and Lipschitz continuous densities `f, g` (`β = 1`),
yielding a uniform dimension-dependent constant `C_dim > 0` (independent of
`(Ω, P, X₁..Y₃, f, g)`) such that `‖f - g‖_{L^2}^2 ≤ C_dim Δ_K(∞)^{1 / (k + 1)}`. -/
theorem lp_lipschitz_kolmogorov_rate.{u} (k : ℕ) (hk : 1 ≤ k) (L_f L_g : ℝ≥0) :
    ∃ C_dim > 0,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
        {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → EuclideanSpace ℝ (Fin k)}
        {f g : EuclideanSpace ℝ (Fin k) → ℝ},
        HasDensityLaw P volume X₁ f → HasDensityLaw P volume X₂ f →
        HasDensityLaw P volume X₃ f → HasDensityLaw P volume Y₁ g →
        HasDensityLaw P volume Y₂ g → HasDensityLaw P volume Y₃ g →
        IndepFun X₁ X₂ P → IndepFun Y₂ Y₃ P → IndepFun X₃ Y₁ P →
        Integrable (fun x ↦ f x ^ 2) volume →
        Integrable (fun x ↦ g x ^ 2) volume →
        LipschitzWith L_f f → LipschitzWith L_g g →
        ∫ x, (f x - g x) ^ 2 ∂volume ≤
          C_dim *
            (globalKolmogorovDiscrepancy P (fun x y ↦ dist x y) X₁ X₂ X₃ Y₁ Y₂ Y₃) ^
              (1 / (k + 1 : ℝ)) := by
  let d : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ := fun x y ↦ dist x y
  have hball_eq : ∀ (x : EuclideanSpace ℝ (Fin k)) (t : ℝ), hBall d x t = Metric.ball x t :=
    fun x t ↦ by ext y; simp [hBall_def, d, Metric.mem_ball, dist_comm]
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    obtain ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact ⟨⟨EuclideanSpace.single i 0, EuclideanSpace.single i 1, fun heq ↦ by
      have h01 := congrFun (congrArg WithLp.ofLp heq) i; simp at h01⟩⟩
  let ω := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  have hAhl : IsAhlforsRegularDist volume d (k : ℝ) := by
    rw [isAhlforsRegularDist_iff]
    refine ⟨⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero⟩, Nat.cast_pos.mpr hk,
      ω, ω, 1, hω_pos, hω_pos, zero_lt_one, fun x t _ ↦ ⟨?_, fun ht ↦ ?_⟩⟩
    · rw [hball_eq]; exact Metric.isOpen_ball.measurableSet
    · have hm : volume (hBall d x t) = ENNReal.ofReal (ω * t ^ (k : ℝ)) := by
        rw [hball_eq, Measure.addHaar_ball_of_pos volume x ht.1, finrank_euclideanSpace_fin,
          Real.rpow_natCast, ENNReal.ofReal_mul hω_pos.le,
          ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne, mul_comm]
      rw [hm]; exact ⟨le_rfl, le_rfl⟩
  obtain ⟨C_dim, hC_dim_pos, hrate⟩ :=
    ahlfors_holder_kolmogorov_rate.{u, 0} continuous_dist.measurable (fun x y ↦ dist_comm x y)
      (hAhl.isVolumeRegular 0) zero_lt_one
      (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩)
      hAhl zero_lt_one (by positivity : (0 : ℝ) < (L_f : ℝ) + 1)
      (by positivity : (0 : ℝ) < (L_g : ℝ) + 1)
  refine ⟨C_dim, hC_dim_pos, ?_⟩
  intro Ω _ P X₁ X₂ X₃ Y₁ Y₂ Y₃ f g hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY23 hX3Y1
    hf2 hg2 hf_lip hg_lip
  have hf_holder : IsHHolderContinuous d f 1 ((L_f : ℝ) + 1) := fun x y ↦ by
    rw [Real.rpow_one]
    calc |f x - f y| = dist (f x) (f y) := (Real.dist_eq _ _).symm
      _ ≤ (L_f : ℝ) * dist x y := hf_lip.dist_le_mul x y
      _ ≤ ((L_f : ℝ) + 1) * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
  have hg_holder : IsHHolderContinuous d g 1 ((L_g : ℝ) + 1) := fun x y ↦ by
    rw [Real.rpow_one]
    calc |g x - g y| = dist (g x) (g y) := (Real.dist_eq _ _).symm
      _ ≤ (L_g : ℝ) * dist x y := hg_lip.dist_le_mul x y
      _ ≤ ((L_g : ℝ) + 1) * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
  exact hrate hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY23 hX3Y1
    (by simpa using hf2) (by simpa using hg2) hf_holder hg_holder

end CorollaryThreeAndRemarkFour

end Papers.arxiv_2511_04870
