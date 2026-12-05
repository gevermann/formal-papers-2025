module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P Gauthami, V M Chacko, "On a new PGDUS
   transformed model using Inverse Weibull distribution", arXiv:2504.12307 (v1),
   https://arxiv.org/abs/2504.12307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.PowerDus
public import PaperLib.Probability.Distributions.Frechet
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions and Order Statistics for the PGDUS Inverse Weibull Distribution

This module defines the three-parameter Fréchet distribution, the two-parameter Inverse Weibull
baseline distribution, the three-parameter Power Generalized DUS Inverse Weibull distribution
`PGDUS-IW(λ, θ, γ)`, its density, cumulative distribution function, survival function, hazard
rate, and order-statistic distributions, bridged to `ProbabilityTheory.frechetScaleMeasure`,
`ProbabilityTheory.pgdusTransform`, and `TauCeti.orderStatistic`.

## Main declarations

* `threeParamFrechetCDF`, `threeParamFrechetPDFReal`, `threeParamFrechetCDF_zero`,
  `threeParamFrechetPDFReal_zero`: three-parameter Fréchet CDF and PDF and their specialization
  at location `α = 0`.
* `iwCDF`, `iwPDFReal`, `iwMeasure`, `iwCDF_eq_cdf_iwMeasure`, `iwPDFReal_eq_frechetPDFReal`:
  two-parameter Inverse Weibull baseline model bridged to `ProbabilityTheory.frechetScaleMeasure`.
* `pgdusIWCDF`, `pgdusIWPDFReal`, `pgdusIWSurvivalPaper`, `pgdusIWHazardReal`, `pgdusIWMeasure`:
  definitions of the `PGDUS-IW(λ, θ, γ)` model.
* `isProbabilityMeasure_pgdusIWMeasure`, `nullSingletonClass_pgdusIWMeasure`,
  `cdf_pgdusIWMeasure_eq_pgdusIWCDF`, `pgdusIWMeasure_eq_withDensity`, `integral_pgdusIWPDFReal`,
  `survivalFun_pgdusIWMeasure_of_pos`, `survivalFun_pgdusIWMeasure_of_nonpos`,
  `hazardRate_pgdusIWMeasure_of_pos`: probability-measure, density, CDF, survival, and hazard
  identifications.
* `pgdusIWOrderStatMeasure`, `pgdusIWOrderStatCDF`, `pgdusIWOrderStatPDFReal`,
  `cdf_pgdusIWOrderStatMeasure_eq`, `hasDerivAt_cdf_pgdusIWOrderStatMeasure_of_pos`: `r`-th order
  statistic law, closed-form binomial CDF, and density derivative.

## Source correspondence

`main.tex` (`arXiv:2504.12307v1`):
* Equations `(1.5)`–`(1.6)`: `threeParamFrechetCDF`, `threeParamFrechetPDFReal`.
* Equations `(2.1)`–`(2.2)`: `iwCDF`, `iwPDFReal`, `iwMeasure`.
* Equations `(2.3)`–`(2.6)`: `pgdusIWCDF`, `pgdusIWPDFReal`, `pgdusIWSurvivalPaper`,
  `pgdusIWHazardReal`, `pgdusIWMeasure`, `cdf_pgdusIWMeasure_eq_pgdusIWCDF`,
  `pgdusIWMeasure_eq_withDensity`, `survivalFun_pgdusIWMeasure_of_pos`,
  `hazardRate_pgdusIWMeasure_of_pos`.
* Section 2.1, Equations `(2.7)`–`(2.8)`: `pgdusIWOrderStatMeasure`, `pgdusIWOrderStatCDF`,
  `pgdusIWOrderStatPDFReal`, `cdf_pgdusIWOrderStatMeasure_eq`,
  `hasDerivAt_cdf_pgdusIWOrderStatMeasure_of_pos`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2504_12307

/-! ### Three-parameter Fréchet and two-parameter Inverse Weibull baseline -/

/-- Three-parameter Fréchet (Inverse Weibull) cumulative distribution function with location `α`,
scale `θ > 0`, and shape `λ > 0` on `t > α`. -/
def threeParamFrechetCDF (α θ lam t : ℝ) : ℝ :=
  if α < t ∧ 0 < lam ∧ 0 < θ then Real.exp (-((t - α) / θ) ^ (-lam)) else 0

/-- Function-level unfolding of `threeParamFrechetCDF`. -/
theorem threeParamFrechetCDF_def (α θ lam : ℝ) :
    threeParamFrechetCDF α θ lam = fun t ↦
      if α < t ∧ 0 < lam ∧ 0 < θ then Real.exp (-((t - α) / θ) ^ (-lam)) else 0 := by
  unfold threeParamFrechetCDF; rfl

/-- Pointwise evaluation of `threeParamFrechetCDF`. -/
@[simp]
theorem threeParamFrechetCDF_apply (α θ lam t : ℝ) :
    threeParamFrechetCDF α θ lam t =
      if α < t ∧ 0 < lam ∧ 0 < θ then Real.exp (-((t - α) / θ) ^ (-lam)) else 0 := by
  unfold threeParamFrechetCDF; rfl

/-- Three-parameter Fréchet (Inverse Weibull) probability density function with location `α`,
scale `θ > 0`, and shape `λ > 0` on `t > α`. -/
def threeParamFrechetPDFReal (α θ lam t : ℝ) : ℝ :=
  if α < t ∧ 0 < lam ∧ 0 < θ then
    (lam / θ) * ((t - α) / θ) ^ (-(lam + 1)) * Real.exp (-((t - α) / θ) ^ (-lam))
  else 0

/-- Function-level unfolding of `threeParamFrechetPDFReal`. -/
theorem threeParamFrechetPDFReal_def (α θ lam : ℝ) :
    threeParamFrechetPDFReal α θ lam = fun t ↦
      if α < t ∧ 0 < lam ∧ 0 < θ then
        (lam / θ) * ((t - α) / θ) ^ (-(lam + 1)) * Real.exp (-((t - α) / θ) ^ (-lam))
      else 0 := by
  unfold threeParamFrechetPDFReal; rfl

/-- Pointwise evaluation of `threeParamFrechetPDFReal`. -/
@[simp]
theorem threeParamFrechetPDFReal_apply (α θ lam t : ℝ) :
    threeParamFrechetPDFReal α θ lam t =
      if α < t ∧ 0 < lam ∧ 0 < θ then
        (lam / θ) * ((t - α) / θ) ^ (-(lam + 1)) * Real.exp (-((t - α) / θ) ^ (-lam))
      else 0 := by
  unfold threeParamFrechetPDFReal; rfl

/-- Two-parameter Inverse Weibull cumulative distribution function with shape `lam > 0` and
scale `θ > 0`. -/
def iwCDF (lam θ t : ℝ) : ℝ :=
  if 0 < t ∧ 0 < lam ∧ 0 < θ then Real.exp (-(t / θ) ^ (-lam)) else 0

/-- Function-level unfolding of `iwCDF`. -/
theorem iwCDF_def (lam θ : ℝ) :
    iwCDF lam θ = fun t ↦
      if 0 < t ∧ 0 < lam ∧ 0 < θ then Real.exp (-(t / θ) ^ (-lam)) else 0 := by
  unfold iwCDF; rfl

/-- Pointwise evaluation of `iwCDF`. -/
@[simp]
theorem iwCDF_apply (lam θ t : ℝ) :
    iwCDF lam θ t = if 0 < t ∧ 0 < lam ∧ 0 < θ then Real.exp (-(t / θ) ^ (-lam)) else 0 := by
  unfold iwCDF; rfl

/-- Two-parameter Inverse Weibull probability density function with shape `lam > 0` and
scale `θ > 0`. -/
def iwPDFReal (lam θ t : ℝ) : ℝ :=
  if 0 < t ∧ 0 < lam ∧ 0 < θ then
    (lam / θ) * (t / θ) ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam))
  else 0

/-- Function-level unfolding of `iwPDFReal`. -/
theorem iwPDFReal_def (lam θ : ℝ) :
    iwPDFReal lam θ = fun t ↦
      if 0 < t ∧ 0 < lam ∧ 0 < θ then
        (lam / θ) * (t / θ) ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam))
      else 0 := by
  unfold iwPDFReal; rfl

/-- Pointwise evaluation of `iwPDFReal`. -/
@[simp]
theorem iwPDFReal_apply (lam θ t : ℝ) :
    iwPDFReal lam θ t =
      if 0 < t ∧ 0 < lam ∧ 0 < θ then
        (lam / θ) * (t / θ) ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam))
      else 0 := by
  unfold iwPDFReal; rfl

/-- Setting location `α = 0` in `threeParamFrechetCDF` recovers `iwCDF`. -/
theorem threeParamFrechetCDF_zero (θ lam t : ℝ) :
    threeParamFrechetCDF 0 θ lam t = iwCDF lam θ t := by
  simp [threeParamFrechetCDF, iwCDF]

/-- Setting location `α = 0` in `threeParamFrechetPDFReal` recovers `iwPDFReal`. -/
theorem threeParamFrechetPDFReal_zero (θ lam t : ℝ) :
    threeParamFrechetPDFReal 0 θ lam t = iwPDFReal lam θ t := by
  simp [threeParamFrechetPDFReal, iwPDFReal]

/-- Two-parameter Inverse Weibull probability measure on `ℝ`, identified with
`ProbabilityTheory.frechetScaleMeasure lam θ`. -/
def iwMeasure (lam θ : ℝ) : Measure ℝ :=
  frechetScaleMeasure lam θ

/-- Unfolding of `iwMeasure`. -/
theorem iwMeasure_def (lam θ : ℝ) : iwMeasure lam θ = frechetScaleMeasure lam θ := by
  unfold iwMeasure; rfl

/-- Pointwise evaluation of `iwMeasure`. -/
@[simp]
theorem iwMeasure_apply (lam θ : ℝ) : iwMeasure lam θ = frechetScaleMeasure lam θ := by
  unfold iwMeasure; rfl

/-- The two-parameter Inverse Weibull density agrees with `ProbabilityTheory.frechetPDFReal`. -/
theorem iwPDFReal_eq_frechetPDFReal (lam θ t : ℝ) :
    iwPDFReal lam θ t = frechetPDFReal lam θ t := by
  by_cases h : 0 < t ∧ 0 < lam ∧ 0 < θ
  · rcases h with ⟨ht, hlam, hθ⟩
    rw [iwPDFReal_apply, ite_eq_left ⟨ht, hlam, hθ⟩, frechetPDFReal_of_pos hlam hθ ht]
    have hexp : -(lam + 1) = -lam - 1 := by ring
    rw [hexp]
  · rw [iwPDFReal_apply, ite_eq_right h]
    by_cases ht : 0 < t
    · by_cases hlam : 0 < lam
      · have hθ : θ ≤ 0 := not_lt.mp fun hθ ↦ h ⟨ht, hlam, hθ⟩
        rw [frechetPDFReal_of_scale_nonpos hθ]
      · rw [frechetPDFReal_of_shape_nonpos (not_lt.mp hlam)]
    · rw [frechetPDFReal_of_nonpos (not_lt.mp ht)]

/-- For `0 < lam` and `0 < θ`, `iwCDF lam θ` coincides with `cdf (iwMeasure lam θ)`. -/
theorem iwCDF_eq_cdf_iwMeasure {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (t : ℝ) :
    iwCDF lam θ t = cdf (iwMeasure lam θ) t := by
  rw [iwMeasure_apply]
  by_cases ht : 0 < t
  · simp [iwCDF, ht, hlam, hθ, cdf_frechetScaleMeasure_of_pos hlam hθ ht]
  · simp [iwCDF, ht, cdf_frechetScaleMeasure_of_nonpos hlam hθ (not_lt.mp ht)]

/-! ### The `PGDUS-IW(λ, θ, γ)` distribution -/

/-- Cumulative distribution function of the `PGDUS-IW(λ, θ, γ)` distribution. -/
def pgdusIWCDF (lam θ γ t : ℝ) : ℝ :=
  if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
    ((Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) / (Real.exp 1 - 1)) ^ γ
  else 0

/-- Function-level unfolding of `pgdusIWCDF`. -/
theorem pgdusIWCDF_def (lam θ γ : ℝ) :
    pgdusIWCDF lam θ γ = fun t ↦
      if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        ((Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) / (Real.exp 1 - 1)) ^ γ
      else 0 := by
  unfold pgdusIWCDF; rfl

/-- Pointwise evaluation of `pgdusIWCDF`. -/
@[simp]
theorem pgdusIWCDF_apply (lam θ γ t : ℝ) :
    pgdusIWCDF lam θ γ t =
      if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        ((Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) / (Real.exp 1 - 1)) ^ γ
      else 0 := by
  unfold pgdusIWCDF; rfl

/-- Probability density function of the `PGDUS-IW(λ, θ, γ)` distribution. -/
def pgdusIWPDFReal (lam θ γ t : ℝ) : ℝ :=
  if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
    (γ * lam * θ ^ lam / (Real.exp 1 - 1) ^ γ) * t ^ (-(lam + 1)) *
      Real.exp (-(t / θ) ^ (-lam)) * Real.exp (Real.exp (-(t / θ) ^ (-lam))) *
      (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ - 1)
  else 0

/-- Function-level unfolding of `pgdusIWPDFReal`. -/
theorem pgdusIWPDFReal_def (lam θ γ : ℝ) :
    pgdusIWPDFReal lam θ γ = fun t ↦
      if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        (γ * lam * θ ^ lam / (Real.exp 1 - 1) ^ γ) * t ^ (-(lam + 1)) *
          Real.exp (-(t / θ) ^ (-lam)) * Real.exp (Real.exp (-(t / θ) ^ (-lam))) *
          (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ - 1)
      else 0 := by
  unfold pgdusIWPDFReal; rfl

/-- Pointwise evaluation of `pgdusIWPDFReal`. -/
@[simp]
theorem pgdusIWPDFReal_apply (lam θ γ t : ℝ) :
    pgdusIWPDFReal lam θ γ t =
      if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        (γ * lam * θ ^ lam / (Real.exp 1 - 1) ^ γ) * t ^ (-(lam + 1)) *
          Real.exp (-(t / θ) ^ (-lam)) * Real.exp (Real.exp (-(t / θ) ^ (-lam))) *
          (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ - 1)
      else 0 := by
  unfold pgdusIWPDFReal; rfl

/-- Piecewise survival expression as written in the source paper, vanishing for `t ≤ 0`. -/
def pgdusIWSurvivalPaper (lam θ γ t : ℝ) : ℝ :=
  if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
    1 - ((Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) / (Real.exp 1 - 1)) ^ γ
  else 0

/-- Function-level unfolding of `pgdusIWSurvivalPaper`. -/
theorem pgdusIWSurvivalPaper_def (lam θ γ : ℝ) :
    pgdusIWSurvivalPaper lam θ γ = fun t ↦
      if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        1 - ((Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) / (Real.exp 1 - 1)) ^ γ
      else 0 := by
  unfold pgdusIWSurvivalPaper; rfl

/-- Pointwise evaluation of `pgdusIWSurvivalPaper`. -/
@[simp]
theorem pgdusIWSurvivalPaper_apply (lam θ γ t : ℝ) :
    pgdusIWSurvivalPaper lam θ γ t =
      if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        1 - ((Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) / (Real.exp 1 - 1)) ^ γ
      else 0 := by
  unfold pgdusIWSurvivalPaper; rfl

/-- Hazard (failure-rate) function of the `PGDUS-IW(λ, θ, γ)` distribution. -/
def pgdusIWHazardReal (lam θ γ t : ℝ) : ℝ :=
  if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
    (γ * lam * θ ^ lam * t ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam)) *
      Real.exp (Real.exp (-(t / θ) ^ (-lam))) *
      (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ - 1)) /
      ((Real.exp 1 - 1) ^ γ - (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ γ)
  else 0

/-- Function-level unfolding of `pgdusIWHazardReal`. -/
theorem pgdusIWHazardReal_def (lam θ γ : ℝ) :
    pgdusIWHazardReal lam θ γ = fun t ↦
      if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        (γ * lam * θ ^ lam * t ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam)) *
          Real.exp (Real.exp (-(t / θ) ^ (-lam))) *
          (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ - 1)) /
          ((Real.exp 1 - 1) ^ γ - (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ γ)
      else 0 := by
  unfold pgdusIWHazardReal; rfl

/-- Pointwise evaluation of `pgdusIWHazardReal`. -/
@[simp]
theorem pgdusIWHazardReal_apply (lam θ γ t : ℝ) :
    pgdusIWHazardReal lam θ γ t =
      if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        (γ * lam * θ ^ lam * t ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam)) *
          Real.exp (Real.exp (-(t / θ) ^ (-lam))) *
          (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ - 1)) /
          ((Real.exp 1 - 1) ^ γ - (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ γ)
      else 0 := by
  unfold pgdusIWHazardReal; rfl

/-- Probability measure of the `PGDUS-IW(λ, θ, γ)` distribution on `ℝ`, constructed via
`ProbabilityTheory.pgdusTransform γ (frechetScaleMeasure lam θ)`. -/
def pgdusIWMeasure (lam θ γ : ℝ) : Measure ℝ :=
  if 0 < lam ∧ 0 < θ ∧ 0 < γ then pgdusTransform γ (frechetScaleMeasure lam θ) else 0

/-- Function-level unfolding of `pgdusIWMeasure`. -/
theorem pgdusIWMeasure_def (lam θ : ℝ) :
    pgdusIWMeasure lam θ = fun γ ↦
      if 0 < lam ∧ 0 < θ ∧ 0 < γ then pgdusTransform γ (frechetScaleMeasure lam θ) else 0 := by
  unfold pgdusIWMeasure; rfl

/-- Pointwise evaluation of `pgdusIWMeasure`. -/
@[simp]
theorem pgdusIWMeasure_apply (lam θ γ : ℝ) :
    pgdusIWMeasure lam θ γ =
      if 0 < lam ∧ 0 < θ ∧ 0 < γ then pgdusTransform γ (frechetScaleMeasure lam θ) else 0 := by
  unfold pgdusIWMeasure; rfl

/-- For positive parameters `lam, θ, γ > 0`, `pgdusIWMeasure lam θ γ` is a probability measure. -/
theorem isProbabilityMeasure_pgdusIWMeasure {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    IsProbabilityMeasure (pgdusIWMeasure lam θ γ) := by
  rw [pgdusIWMeasure_apply, ite_eq_left ⟨hlam, hθ, hγ⟩]
  let _ : IsProbabilityMeasure (frechetScaleMeasure lam θ) :=
    isProbabilityMeasure_frechetScaleMeasure hlam hθ
  exact isProbabilityMeasure_pgdusTransform hγ _

/-- For positive parameters `lam, θ, γ > 0`, `pgdusIWMeasure lam θ γ` is atomless. -/
theorem nullSingletonClass_pgdusIWMeasure {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    NullSingletonClass (pgdusIWMeasure lam θ γ) := by
  rw [pgdusIWMeasure_apply, ite_eq_left ⟨hlam, hθ, hγ⟩]
  let _ : IsProbabilityMeasure (frechetScaleMeasure lam θ) :=
    isProbabilityMeasure_frechetScaleMeasure hlam hθ
  exact nullSingletonClass_pgdusTransform hγ _

/-- For `lam, θ, γ > 0`, the CDF of `pgdusIWMeasure lam θ γ` equals `pgdusIWCDF lam θ γ`. -/
theorem cdf_pgdusIWMeasure_eq_pgdusIWCDF {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (t : ℝ) :
    cdf (pgdusIWMeasure lam θ γ) t = pgdusIWCDF lam θ γ t := by
  rw [pgdusIWMeasure_apply, ite_eq_left ⟨hlam, hθ, hγ⟩, cdf_pgdusTransform hγ]
  by_cases ht : 0 < t
  · rw [cdf_frechetScaleMeasure_of_pos hlam hθ ht, pgdusDistortion_of_pos hγ, dusDistortion_apply]
    simp [pgdusIWCDF, ht, hlam, hθ, hγ]
  · rw [cdf_frechetScaleMeasure_of_nonpos hlam hθ (not_lt.mp ht), pgdusDistortion_zero]
    simp [pgdusIWCDF, ht]

/-- Algebraic identity equating `pgdusIWPDFReal` with `ProbabilityTheory.pgdusDensity` applied to
the Fréchet baseline CDF and PDF. -/
theorem pgdusIWPDFReal_eq_pgdusDensity {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (t : ℝ) :
    pgdusIWPDFReal lam θ γ t =
      pgdusDensity γ (cdf (frechetScaleMeasure lam θ)) (frechetPDFReal lam θ) t := by
  by_cases ht : 0 < t
  · have hpref : (lam / θ) * (t / θ) ^ (-lam - 1) = lam * θ ^ lam * t ^ (-(lam + 1)) := by
      rw [Real.div_rpow ht.le hθ.le]
      have hexp : -lam - 1 = -(lam + 1) := by ring
      rw [hexp, Real.rpow_neg hθ.le, Real.rpow_add hθ, Real.rpow_one]
      field_simp [hθ.ne']
    rw [pgdusIWPDFReal_apply, ite_eq_left ⟨ht, hlam, hθ, hγ⟩, pgdusDensity_apply, ite_eq_left hγ,
      cdf_frechetScaleMeasure_of_pos hlam hθ ht, frechetPDFReal_of_pos hlam hθ ht, hpref]
    ring
  · rw [pgdusIWPDFReal_apply, ite_eq_right (fun h ↦ ht h.1), pgdusDensity_apply,
      frechetPDFReal_of_nonpos (not_lt.mp ht) lam θ]
    split_ifs
    ring

/-- `pgdusIWPDFReal lam θ γ` is nonnegative everywhere. -/
theorem pgdusIWPDFReal_nonneg (lam θ γ t : ℝ) : 0 ≤ pgdusIWPDFReal lam θ γ t := by
  simp only [pgdusIWPDFReal]
  split_ifs with h
  · rcases h with ⟨ht, hlam, hθ, hγ⟩
    have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
    have hinner : 0 ≤ Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (Real.exp_pos _).le)
    positivity
  · exact le_rfl

/-- Measurability of `pgdusIWPDFReal lam θ γ`. -/
theorem measurable_pgdusIWPDFReal (lam θ γ : ℝ) : Measurable (pgdusIWPDFReal lam θ γ) := by
  unfold pgdusIWPDFReal
  refine Measurable.ite ?_ ?_ measurable_const
  · by_cases hp : 0 < lam ∧ 0 < θ ∧ 0 < γ
    · have heq : {t : ℝ | 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ} = Set.Ioi 0 := by
        ext t; simp [hp]
      rw [heq]; exact measurableSet_Ioi
    · have heq : {t : ℝ | 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ} = ∅ := by
        ext t; simp [hp]
      rw [heq]; exact MeasurableSet.empty
  · fun_prop

/-- For `lam, θ, γ > 0`, `pgdusIWMeasure lam θ γ` has Lebesgue density `pgdusIWPDFReal lam θ γ`. -/
theorem pgdusIWMeasure_eq_withDensity {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    pgdusIWMeasure lam θ γ =
      volume.withDensity (fun t ↦ ENNReal.ofReal (pgdusIWPDFReal lam θ γ t)) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure lam θ) :=
    isProbabilityMeasure_frechetScaleMeasure hlam hθ
  have hfrechet : frechetScaleMeasure lam θ =
      volume.withDensity (fun t ↦ ENNReal.ofReal (frechetPDFReal lam θ t)) := by
    rw [frechetScaleMeasure_def]
    congr 1 with t
    exact frechetPDF_eq_ofReal lam θ t
  rw [pgdusIWMeasure_apply, ite_eq_left ⟨hlam, hθ, hγ⟩,
    pgdusTransform_eq_withDensity hγ (frechetScaleMeasure lam θ)
      (measurable_frechetPDFReal lam θ).aemeasurable
      (ae_of_all _ (frechetPDFReal_nonneg lam θ)) hfrechet]
  congr 1 with t
  rw [pgdusIWPDFReal_eq_pgdusDensity hlam hθ hγ t]

/-- `pgdusIWPDFReal lam θ γ` is Lebesgue integrable for `lam, θ, γ > 0`. -/
theorem integrable_pgdusIWPDFReal {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    Integrable (pgdusIWPDFReal lam θ γ) volume := by
  let _ : IsProbabilityMeasure (pgdusIWMeasure lam θ γ) :=
    isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  have hwd := pgdusIWMeasure_eq_withDensity hlam hθ hγ
  have hfin : (volume.withDensity
      (fun t ↦ ENNReal.ofReal (pgdusIWPDFReal lam θ γ t))) Set.univ < ⊤ := by
    rw [← hwd]
    exact measure_lt_top _ _
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hfin
  have hnn : 0 ≤ᵐ[volume] pgdusIWPDFReal lam θ γ := ae_of_all _ (pgdusIWPDFReal_nonneg lam θ γ)
  exact ⟨(measurable_pgdusIWPDFReal lam θ γ).aestronglyMeasurable,
    by simpa [hasFiniteIntegral_iff_ofReal hnn] using hfin⟩

/-- The `PGDUS-IW(λ, θ, γ)` density integrates to `1` over `ℝ`. -/
theorem integral_pgdusIWPDFReal {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    ∫ t, pgdusIWPDFReal lam θ γ t = 1 := by
  let _ : IsProbabilityMeasure (pgdusIWMeasure lam θ γ) :=
    isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  have hwd := pgdusIWMeasure_eq_withDensity hlam hθ hγ
  have h1 : (volume.withDensity
      (fun t ↦ ENNReal.ofReal (pgdusIWPDFReal lam θ γ t))) Set.univ = 1 := by
    rw [← hwd]
    exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_pgdusIWPDFReal hlam hθ hγ)
      (ae_of_all _ (pgdusIWPDFReal_nonneg lam θ γ))] at h1
  exact (ENNReal.ofReal_eq_one).mp h1

/-- On `0 < t`, the survival function of `pgdusIWMeasure lam θ γ` matches `pgdusIWSurvivalPaper`. -/
theorem survivalFun_pgdusIWMeasure_of_pos {lam θ γ t : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (ht : 0 < t) :
    survivalFun (pgdusIWMeasure lam θ γ) t = pgdusIWSurvivalPaper lam θ γ t := by
  rw [survivalFun_def, cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ t]
  simp [pgdusIWCDF, pgdusIWSurvivalPaper, ht, hlam, hθ, hγ]

/-- For `t ≤ 0`, the survival function of `pgdusIWMeasure lam θ γ` equals `1`. -/
theorem survivalFun_pgdusIWMeasure_of_nonpos {lam θ γ t : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (ht : t ≤ 0) :
    survivalFun (pgdusIWMeasure lam θ γ) t = 1 := by
  rw [survivalFun_def, cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ t]
  simp [pgdusIWCDF, not_lt.mpr ht]

/-- Derivative of `cdf (pgdusIWMeasure lam θ γ)` at `t > 0` equals `pgdusIWPDFReal lam θ γ t`. -/
theorem hasDerivAt_cdf_pgdusIWMeasure_of_pos {lam θ γ t : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (ht : 0 < t) :
    HasDerivAt (cdf (pgdusIWMeasure lam θ γ)) (pgdusIWPDFReal lam θ γ t) t := by
  have hfrechet_deriv :
      HasDerivAt (cdf (frechetScaleMeasure lam θ)) (frechetPDFReal lam θ t) t := by
    have hraw : HasDerivAt (fun z : ℝ ↦ Real.exp (-(z / θ) ^ (-lam)))
        (frechetPDFReal lam θ t) t := by
      have hpow := ((hasDerivAt_id t).div_const θ).rpow_const (p := -lam)
        (Or.inl (div_pos ht hθ).ne')
      rw [frechetPDFReal_of_pos hlam hθ ht]
      refine hpow.neg.exp.congr_deriv ?_
      simp only [Pi.neg_apply, id_eq]
      ring
    refine hraw.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with z hz
    exact cdf_frechetScaleMeasure_of_pos hlam hθ hz
  have hF0 : 0 < cdf (frechetScaleMeasure lam θ) t := by
    rw [cdf_frechetScaleMeasure_of_pos hlam hθ ht]
    exact Real.exp_pos _
  rw [pgdusIWMeasure_apply, ite_eq_left ⟨hlam, hθ, hγ⟩, pgdusIWPDFReal_eq_pgdusDensity hlam hθ hγ t]
  exact hasDerivAt_cdf_pgdusTransform hγ _ hfrechet_deriv hF0

/-- On `0 < t`, the hazard rate of `pgdusIWMeasure lam θ γ` matches `pgdusIWHazardReal`. -/
theorem hazardRate_pgdusIWMeasure_of_pos {lam θ γ t : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (ht : 0 < t) :
    hazardRate (pgdusIWMeasure lam θ γ) t = pgdusIWHazardReal lam θ γ t := by
  have hF0 : 0 < cdf (frechetScaleMeasure lam θ) t := by
    rw [cdf_frechetScaleMeasure_of_pos hlam hθ ht]
    exact Real.exp_pos _
  have hF1 : cdf (frechetScaleMeasure lam θ) t < 1 := by
    rw [cdf_frechetScaleMeasure_of_pos hlam hθ ht]
    rw [Real.exp_lt_one_iff, Left.neg_neg_iff]
    exact Real.rpow_pos_of_pos (div_pos ht hθ) _
  have hfrechet_deriv :
      HasDerivAt (cdf (frechetScaleMeasure lam θ)) (frechetPDFReal lam θ t) t := by
    have hraw : HasDerivAt (fun z : ℝ ↦ Real.exp (-(z / θ) ^ (-lam)))
        (frechetPDFReal lam θ t) t := by
      have hpow := ((hasDerivAt_id t).div_const θ).rpow_const (p := -lam)
        (Or.inl (div_pos ht hθ).ne')
      rw [frechetPDFReal_of_pos hlam hθ ht]
      refine hpow.neg.exp.congr_deriv ?_
      simp only [Pi.neg_apply, id_eq]
      ring
    refine hraw.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with z hz
    exact cdf_frechetScaleMeasure_of_pos hlam hθ hz
  rw [pgdusIWMeasure_apply, ite_eq_left ⟨hlam, hθ, hγ⟩,
    hazardRate_pgdusTransform hγ _ hfrechet_deriv hF0 hF1,
    ← pgdusIWPDFReal_eq_pgdusDensity hlam hθ hγ t,
    pgdusDistortion_of_pos hγ, dusDistortion_apply,
    cdf_frechetScaleMeasure_of_pos hlam hθ ht]
  have he1 : Real.exp 1 - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)).ne'
  have he1_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hinner : 0 ≤ Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (Real.exp_pos _).le)
  rw [Real.div_rpow hinner he1_pos.le]
  simp only [pgdusIWPDFReal_apply, pgdusIWHazardReal_apply, ht, hlam, hθ, hγ, and_self, ↓reduceIte]
  field_simp [he1, (Real.rpow_pos_of_pos he1_pos γ).ne']

/-! ### Order statistics of `PGDUS-IW(λ, θ, γ)` -/

/-- Distribution of the `r`-th order statistic (`r : Fin n`, corresponding to `r + 1`-st smallest)
from an i.i.d. sample of size `n` drawn from `PGDUS-IW(λ, θ, γ)`. -/
def pgdusIWOrderStatMeasure (n : ℕ) (r : Fin n) (lam θ γ : ℝ) : Measure ℝ :=
  (MeasureTheory.Measure.pi fun _ : Fin n ↦ pgdusIWMeasure lam θ γ).map (TauCeti.orderStatistic r)

/-- Unfolding of `pgdusIWOrderStatMeasure`. -/
theorem pgdusIWOrderStatMeasure_def (n : ℕ) (r : Fin n) (lam θ γ : ℝ) :
    pgdusIWOrderStatMeasure n r lam θ γ =
      (MeasureTheory.Measure.pi fun _ : Fin n ↦ pgdusIWMeasure lam θ γ).map
        (TauCeti.orderStatistic r) := by
  unfold pgdusIWOrderStatMeasure; rfl

/-- Pointwise evaluation of `pgdusIWOrderStatMeasure`. -/
@[simp]
theorem pgdusIWOrderStatMeasure_apply (n : ℕ) (r : Fin n) (lam θ γ : ℝ) :
    pgdusIWOrderStatMeasure n r lam θ γ =
      (MeasureTheory.Measure.pi fun _ : Fin n ↦ pgdusIWMeasure lam θ γ).map
        (TauCeti.orderStatistic r) := by
  unfold pgdusIWOrderStatMeasure; rfl

/-- Closed-form CDF of the `(r + 1)`-st order statistic of an i.i.d. `PGDUS-IW(λ, θ, γ)` sample
of size `n`. -/
def pgdusIWOrderStatCDF (n : ℕ) (r : Fin n) (lam θ γ t : ℝ) : ℝ :=
  if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
    ((Real.exp 1 - 1) ^ ((n : ℝ) * γ))⁻¹ *
      ∑ k ∈ Finset.Icc ((r : ℕ) + 1) n,
        (n.choose k : ℝ) *
          (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ * (k : ℝ)) *
          ((Real.exp 1 - 1) ^ γ - (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ γ) ^ (n - k)
  else 0

/-- Function-level unfolding of `pgdusIWOrderStatCDF`. -/
theorem pgdusIWOrderStatCDF_def (n : ℕ) (r : Fin n) (lam θ γ : ℝ) :
    pgdusIWOrderStatCDF n r lam θ γ = fun t ↦
      if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        ((Real.exp 1 - 1) ^ ((n : ℝ) * γ))⁻¹ *
          ∑ k ∈ Finset.Icc ((r : ℕ) + 1) n,
            (n.choose k : ℝ) *
              (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ * (k : ℝ)) *
              ((Real.exp 1 - 1) ^ γ - (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ γ) ^ (n - k)
      else 0 := by
  unfold pgdusIWOrderStatCDF; rfl

/-- Pointwise evaluation of `pgdusIWOrderStatCDF`. -/
@[simp]
theorem pgdusIWOrderStatCDF_apply (n : ℕ) (r : Fin n) (lam θ γ t : ℝ) :
    pgdusIWOrderStatCDF n r lam θ γ t =
      if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        ((Real.exp 1 - 1) ^ ((n : ℝ) * γ))⁻¹ *
          ∑ k ∈ Finset.Icc ((r : ℕ) + 1) n,
            (n.choose k : ℝ) *
              (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ * (k : ℝ)) *
              ((Real.exp 1 - 1) ^ γ - (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ γ) ^ (n - k)
      else 0 := by
  unfold pgdusIWOrderStatCDF; rfl

/-- Closed-form probability density function of the `(r + 1)`-st order statistic of an i.i.d.
`PGDUS-IW(λ, θ, γ)` sample of size `n`. -/
def pgdusIWOrderStatPDFReal (n : ℕ) (r : Fin n) (lam θ γ t : ℝ) : ℝ :=
  if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
    ((n.factorial : ℝ) / ((r : ℕ).factorial * (n - 1 - (r : ℕ)).factorial)) *
      (γ * lam * θ ^ lam / (Real.exp 1 - 1) ^ ((n : ℝ) * γ)) *
      t ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam)) * Real.exp (Real.exp (-(t / θ) ^ (-lam))) *
      (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ * ((r : ℕ) + 1 : ℝ) - 1) *
      ((Real.exp 1 - 1) ^ γ - (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ γ) ^
        (n - 1 - (r : ℕ))
  else 0

/-- Function-level unfolding of `pgdusIWOrderStatPDFReal`. -/
theorem pgdusIWOrderStatPDFReal_def (n : ℕ) (r : Fin n) (lam θ γ : ℝ) :
    pgdusIWOrderStatPDFReal n r lam θ γ = fun t ↦
      if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        ((n.factorial : ℝ) / ((r : ℕ).factorial * (n - 1 - (r : ℕ)).factorial)) *
          (γ * lam * θ ^ lam / (Real.exp 1 - 1) ^ ((n : ℝ) * γ)) *
          t ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam)) *
          Real.exp (Real.exp (-(t / θ) ^ (-lam))) *
          (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ * ((r : ℕ) + 1 : ℝ) - 1) *
          ((Real.exp 1 - 1) ^ γ - (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ γ) ^
            (n - 1 - (r : ℕ))
      else 0 := by
  unfold pgdusIWOrderStatPDFReal; rfl

/-- Pointwise evaluation of `pgdusIWOrderStatPDFReal`. -/
@[simp]
theorem pgdusIWOrderStatPDFReal_apply (n : ℕ) (r : Fin n) (lam θ γ t : ℝ) :
    pgdusIWOrderStatPDFReal n r lam θ γ t =
      if 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        ((n.factorial : ℝ) / ((r : ℕ).factorial * (n - 1 - (r : ℕ)).factorial)) *
          (γ * lam * θ ^ lam / (Real.exp 1 - 1) ^ ((n : ℝ) * γ)) *
          t ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam)) *
          Real.exp (Real.exp (-(t / θ) ^ (-lam))) *
          (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ * ((r : ℕ) + 1 : ℝ) - 1) *
          ((Real.exp 1 - 1) ^ γ - (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ γ) ^
            (n - 1 - (r : ℕ))
      else 0 := by
  unfold pgdusIWOrderStatPDFReal; rfl

/-- Exact CDF identity for the `(r + 1)`-st order statistic of an i.i.d. `PGDUS-IW(λ, θ, γ)`
sample of size `n`. -/
theorem cdf_pgdusIWOrderStatMeasure_eq (n : ℕ) (r : Fin n) {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (t : ℝ) :
    cdf (pgdusIWOrderStatMeasure n r lam θ γ) t = pgdusIWOrderStatCDF n r lam θ γ t := by
  let _ : IsProbabilityMeasure (pgdusIWMeasure lam θ γ) :=
    isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  rw [pgdusIWOrderStatMeasure_apply, TauCeti.Probability.cdf_map_orderStatistic_pi,
    cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ t]
  by_cases ht : 0 < t
  · simp only [pgdusIWCDF_apply, pgdusIWOrderStatCDF_apply, ht, hlam, hθ, hγ, and_self, ↓reduceIte]
    set A : ℝ := Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1
    set E : ℝ := Real.exp 1 - 1
    have hE_pos : 0 < E := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
    have hA_nonneg : 0 ≤ A := sub_nonneg.mpr (Real.one_le_exp (Real.exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hpow1 : ((A / E) ^ γ) ^ k = A ^ (γ * (k : ℝ)) / E ^ (γ * (k : ℝ)) := by
      rw [Real.div_rpow hA_nonneg hE_pos.le, div_pow, ← Real.rpow_natCast (A ^ γ),
        ← Real.rpow_natCast (E ^ γ), ← Real.rpow_mul hA_nonneg, ← Real.rpow_mul hE_pos.le]
    have hpow2 : (1 - (A / E) ^ γ) ^ (n - k) =
        (E ^ γ - A ^ γ) ^ (n - k) / E ^ (γ * ((n - k : ℕ) : ℝ)) := by
      rw [Real.div_rpow hA_nonneg hE_pos.le, one_sub_div (Real.rpow_pos_of_pos hE_pos γ).ne',
        div_pow, ← Real.rpow_natCast (E ^ γ), ← Real.rpow_mul hE_pos.le]
    have hE_prod : E ^ (γ * (k : ℝ)) * E ^ (γ * ((n - k : ℕ) : ℝ)) = E ^ ((n : ℝ) * γ) := by
      rw [← Real.rpow_add hE_pos]
      congr 1
      rw [Nat.cast_sub hkn]
      ring
    rw [hpow1, hpow2]
    calc
      (n.choose k : ℝ) * (A ^ (γ * (k : ℝ)) / E ^ (γ * (k : ℝ))) *
          ((E ^ γ - A ^ γ) ^ (n - k) / E ^ (γ * ((n - k : ℕ) : ℝ)))
        = ((n.choose k : ℝ) * A ^ (γ * (k : ℝ)) * (E ^ γ - A ^ γ) ^ (n - k)) /
            (E ^ (γ * (k : ℝ)) * E ^ (γ * ((n - k : ℕ) : ℝ))) := by ring
      _ = ((n.choose k : ℝ) * A ^ (γ * (k : ℝ)) * (E ^ γ - A ^ γ) ^ (n - k)) /
            E ^ ((n : ℝ) * γ) := by rw [hE_prod]
      _ = (E ^ ((n : ℝ) * γ))⁻¹ *
            ((n.choose k : ℝ) * A ^ (γ * (k : ℝ)) * (E ^ γ - A ^ γ) ^ (n - k)) := by ring
  · have hnonempty : ∀ k ∈ Finset.Icc ((r : ℕ) + 1) n, 1 ≤ k := fun k hk ↦
      Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Icc.mp hk).1)
    simp only [pgdusIWCDF_apply, pgdusIWOrderStatCDF_apply, ht, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (hnonempty k hk)
    simp [zero_pow hk0]

private lemma sum_Icc_choose_deriv (n r : ℕ) (hr : r < n) (p : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ ∑ k ∈ Finset.Icc (r + 1) n, (n.choose k : ℝ) * u ^ k * (1 - u) ^ (n - k))
      (((n.factorial : ℝ) / ((r.factorial : ℝ) * ((n - 1 - r).factorial : ℝ))) *
        p ^ r * (1 - p) ^ (n - 1 - r)) p := by
  have hterm : ∀ k ∈ Finset.Icc (r + 1) n,
      HasDerivAt (fun u : ℝ ↦ (n.choose k : ℝ) * u ^ k * (1 - u) ^ (n - k))
        ((n.choose k : ℝ) * ((k : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k) -
          ((n - k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (n - k - 1))) p := by
    intro k hk
    have hu : HasDerivAt (fun u : ℝ ↦ u ^ k) ((k : ℝ) * p ^ (k - 1)) p := by
      simpa using (hasDerivAt_pow k p)
    have h1u : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (n - k))
        (((n - k : ℕ) : ℝ) * (1 - p) ^ (n - k - 1) * (-1)) p := by
      simpa using ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).fun_pow (n - k)
    have hprod := (hu.const_mul (n.choose k : ℝ)).mul h1u
    refine hprod.congr_deriv ?_
    ring
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  have hsplit : ∑ k ∈ Finset.Icc (r + 1) n,
      (n.choose k : ℝ) * ((k : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k) -
        ((n - k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (n - k - 1)) =
      (∑ k ∈ Finset.Icc (r + 1) n,
        (n.choose k : ℝ) * (k : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k)) -
      (∑ k ∈ Finset.Icc (r + 1) n,
        (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (n - k - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]
  have hid1 : ∀ k ∈ Finset.Icc (r + 1) n,
      (n.choose k : ℝ) * (k : ℝ) = (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hn1 : 1 ≤ n := by omega
    have h1k : 1 ≤ k := by omega
    have hnat : n.choose k * k = n * (n - 1).choose (k - 1) := by
      have hf1 := Nat.choose_mul_factorial_mul_factorial hkn
      have hf2 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hkn 1)
      have hsub_eq : n - 1 - (k - 1) = n - k := by omega
      rw [hsub_eq] at hf2
      have hkf : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
      have hnf : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
      have hden_pos : 0 < (k - 1).factorial * (n - k).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hden_pos
      calc
        n.choose k * k * ((k - 1).factorial * (n - k).factorial)
          = n.choose k * (k * (k - 1).factorial) * (n - k).factorial := by ring
        _ = n.choose k * k.factorial * (n - k).factorial := by rw [hkf]
        _ = n.factorial := hf1
        _ = n * (n - 1).factorial := hnf.symm
        _ = n * ((n - 1).choose (k - 1) * (k - 1).factorial * (n - k).factorial) := by rw [hf2]
        _ = n * (n - 1).choose (k - 1) * ((k - 1).factorial * (n - k).factorial) := by ring
    exact_mod_cast hnat
  have hid2 : ∀ k ∈ Finset.Icc (r + 1) n,
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hn1 : 1 ≤ n := by omega
    by_cases hkm : k ≤ n - 1
    · have hnat : n.choose k * (n - k) = n * (n - 1).choose k := by
        have hf1 := Nat.choose_mul_factorial_mul_factorial hkn
        have hf2 := Nat.choose_mul_factorial_mul_factorial hkm
        have hnk1 : 1 ≤ n - k := by omega
        have hnkf : (n - k) * (n - 1 - k).factorial = (n - k).factorial := by
          have hsub : n - k - 1 = n - 1 - k := by omega
          have h := Nat.mul_factorial_pred (by omega : n - k ≠ 0)
          rw [hsub] at h
          exact h
        have hnf : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
        have hden_pos : 0 < k.factorial * (n - 1 - k).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_right hden_pos
        calc
          n.choose k * (n - k) * (k.factorial * (n - 1 - k).factorial)
            = n.choose k * k.factorial * ((n - k) * (n - 1 - k).factorial) := by ring
          _ = n.choose k * k.factorial * (n - k).factorial := by rw [hnkf]
          _ = n.factorial := hf1
          _ = n * (n - 1).factorial := hnf.symm
          _ = n * ((n - 1).choose k * k.factorial * (n - 1 - k).factorial) := by rw [hf2]
          _ = n * (n - 1).choose k * (k.factorial * (n - 1 - k).factorial) := by ring
      exact_mod_cast hnat
    · have hkeq : k = n := by omega
      rw [hkeq]
      have hgt : n - 1 < n := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  have hs1 : ∑ k ∈ Finset.Icc (r + 1) n,
      (n.choose k : ℝ) * (k : ℝ) * p ^ (k - 1) * (1 - p) ^ (n - k) =
      ∑ j ∈ Finset.Icc r (n - 1),
        (n : ℝ) * ((n - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n - 1 - j) := by
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk
      have h1 := (Finset.mem_Icc.mp hk).1
      omega
    · intro j _
      omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      rw [hid1 k hk]
      have hsub : n - k = n - 1 - (k - 1) := by omega
      rw [hsub]
  have hs2 : ∑ k ∈ Finset.Icc (r + 1) n,
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (n - k - 1) =
      ∑ j ∈ Finset.Icc (r + 1) (n - 1),
        (n : ℝ) * ((n - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n - 1 - j) := by
    have hsubset : Finset.Icc (r + 1) (n - 1) ⊆ Finset.Icc (r + 1) n :=
      Finset.Icc_subset_Icc_right (Nat.sub_le n 1)
    rw [← Finset.sum_subset hsubset]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hid2 k (hsubset hk)]
      have hsub : n - k - 1 = n - 1 - k := by omega
      rw [hsub]
    · intro k hk hnot
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      have hkn : k = n := by
        have : ¬ k ≤ n - 1 := fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨h1, hle⟩)
        omega
      subst hkn
      simp
  rw [hs1, hs2]
  have hinsert : Finset.Icc r (n - 1) = insert r (Finset.Icc (r + 1) (n - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hinsert, Finset.sum_insert (by simp), add_sub_cancel_right]
  have hchoose_fact : (n : ℝ) * ((n - 1).choose r : ℝ) =
      (n.factorial : ℝ) / ((r.factorial : ℝ) * ((n - 1 - r).factorial : ℝ)) := by
    have hr1 : r ≤ n - 1 := by omega
    have hmul := Nat.choose_mul_factorial_mul_factorial hr1
    have hfact_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      cases n with
      | zero => omega
      | succ m =>
        rw [Nat.factorial_succ]
        push_cast
        rfl
    have hpos1 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hpos2 : ((n - 1 - r).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmul_r : ((n - 1).choose r : ℝ) * (r.factorial : ℝ) * ((n - 1 - r).factorial : ℝ) =
        ((n - 1).factorial : ℝ) := by exact_mod_cast hmul
    rw [hfact_n]
    field_simp [hpos1, hpos2]
    linear_combination (n : ℝ) * hmul_r
  rw [hchoose_fact]

/-- Derivative of `cdf (pgdusIWOrderStatMeasure n r lam θ γ)` at `t > 0` equals
`pgdusIWOrderStatPDFReal n r lam θ γ t`. -/
theorem hasDerivAt_cdf_pgdusIWOrderStatMeasure_of_pos (n : ℕ) (r : Fin n) {lam θ γ t : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (ht : 0 < t) :
    HasDerivAt (cdf (pgdusIWOrderStatMeasure n r lam θ γ))
      (pgdusIWOrderStatPDFReal n r lam θ γ t) t := by
  let _ : IsProbabilityMeasure (pgdusIWMeasure lam θ γ) :=
    isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  have hcdf_eq : (cdf (pgdusIWOrderStatMeasure n r lam θ γ) : ℝ → ℝ) =
      fun z ↦ ∑ k ∈ Finset.Icc ((r : ℕ) + 1) n,
        (n.choose k : ℝ) * cdf (pgdusIWMeasure lam θ γ) z ^ k *
          (1 - cdf (pgdusIWMeasure lam θ γ) z) ^ (n - k) := by
    funext z
    rw [pgdusIWOrderStatMeasure_apply, TauCeti.Probability.cdf_map_orderStatistic_pi]
  rw [hcdf_eq]
  have hcomp := (sum_Icc_choose_deriv n r r.2 (cdf (pgdusIWMeasure lam θ γ) t)).comp t
    (hasDerivAt_cdf_pgdusIWMeasure_of_pos hlam hθ hγ ht)
  refine hcomp.congr_deriv ?_
  rw [cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ t]
  simp only [pgdusIWCDF_apply, pgdusIWPDFReal_apply, ht, hlam, hθ, hγ, and_self, ↓reduceIte]
  rw [pgdusIWOrderStatPDFReal_apply, ite_eq_left ⟨ht, hlam, hθ, hγ⟩]
  set A : ℝ := Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1
  set E : ℝ := Real.exp 1 - 1
  have hE_pos : 0 < E := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hA_nonneg : 0 ≤ A := sub_nonneg.mpr (Real.one_le_exp (Real.exp_pos _).le)
  have hA_pos : 0 < A := by
    rw [sub_pos, Real.one_lt_exp_iff]
    exact Real.exp_pos _
  have hpow_r : ((A / E) ^ γ) ^ (r : ℕ) = A ^ (γ * (r : ℝ)) / E ^ (γ * (r : ℝ)) := by
    rw [Real.div_rpow hA_nonneg hE_pos.le, div_pow, ← Real.rpow_natCast (A ^ γ),
      ← Real.rpow_natCast (E ^ γ), ← Real.rpow_mul hA_nonneg, ← Real.rpow_mul hE_pos.le]
  have hpow_nr : (1 - (A / E) ^ γ) ^ (n - 1 - (r : ℕ)) =
      (E ^ γ - A ^ γ) ^ (n - 1 - (r : ℕ)) / E ^ (γ * ((n - 1 - (r : ℕ) : ℕ) : ℝ)) := by
    rw [Real.div_rpow hA_nonneg hE_pos.le, one_sub_div (Real.rpow_pos_of_pos hE_pos γ).ne',
      div_pow, ← Real.rpow_natCast (E ^ γ), ← Real.rpow_mul hE_pos.le]
  have hA_merge : A ^ (γ * (r : ℝ)) * A ^ (γ - 1) = A ^ (γ * ((r : ℕ) + 1 : ℝ) - 1) := by
    rw [← Real.rpow_add hA_pos]
    congr 1
    ring
  have hE_merge : E ^ (γ * (r : ℝ)) * E ^ (γ * ((n - 1 - (r : ℕ) : ℕ) : ℝ)) * E ^ γ =
      E ^ ((n : ℝ) * γ) := by
    rw [← Real.rpow_add hE_pos, ← Real.rpow_add hE_pos]
    congr 1
    have hrn : (r : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt r.2
    rw [Nat.cast_sub hrn, Nat.cast_sub (Nat.one_le_of_lt r.2), Nat.cast_one]
    ring
  rw [hpow_r, hpow_nr]
  calc
    ((n.factorial : ℝ) / ((r : ℕ).factorial * (n - 1 - (r : ℕ)).factorial)) *
        (A ^ (γ * (r : ℝ)) / E ^ (γ * (r : ℝ))) *
        ((E ^ γ - A ^ γ) ^ (n - 1 - (r : ℕ)) / E ^ (γ * ((n - 1 - (r : ℕ) : ℕ) : ℝ))) *
        ((γ * lam * θ ^ lam / E ^ γ) * t ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam)) *
          Real.exp (Real.exp (-(t / θ) ^ (-lam))) * A ^ (γ - 1))
      = ((n.factorial : ℝ) / ((r : ℕ).factorial * (n - 1 - (r : ℕ)).factorial)) *
          (γ * lam * θ ^ lam) * t ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam)) *
          Real.exp (Real.exp (-(t / θ) ^ (-lam))) * (A ^ (γ * (r : ℝ)) * A ^ (γ - 1)) *
          (E ^ γ - A ^ γ) ^ (n - 1 - (r : ℕ)) /
          (E ^ (γ * (r : ℝ)) * E ^ (γ * ((n - 1 - (r : ℕ) : ℕ) : ℝ)) * E ^ γ) := by ring
    _ = ((n.factorial : ℝ) / ((r : ℕ).factorial * (n - 1 - (r : ℕ)).factorial)) *
          (γ * lam * θ ^ lam / E ^ ((n : ℝ) * γ)) *
          t ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam)) *
          Real.exp (Real.exp (-(t / θ) ^ (-lam))) * A ^ (γ * ((r : ℕ) + 1 : ℝ) - 1) *
          (E ^ γ - A ^ γ) ^ (n - 1 - (r : ℕ)) := by
        rw [hA_merge, hE_merge]
        ring

end Papers.arxiv_2504_12307
