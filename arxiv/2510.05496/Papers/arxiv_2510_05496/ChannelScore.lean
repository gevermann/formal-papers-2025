module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, "Mutual Information Estimation
via Score-to-Fisher Bridge for Nonlinear Gaussian Noise Channels", arXiv:2510.05496 (v3),
https://arxiv.org/abs/2510.05496. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Entropy.HeatFlow

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# AWGN Channel Marginal Density, Output Measure, Score Vector Field, and Tweedie's Identity

Formalization of the additive white Gaussian noise (AWGN) channel model, output marginal density,
output probability measure, score vector field, scalar Fisher information, posterior mean
estimator, regularity properties, and Tweedie's identity on `EuclideanSpace ℝ (Fin n)`:

1. **AWGN noise and output densities**: centered isotropic Gaussian noise density `awgnNoisePDF`
   with moments, entropy `(n/2) log(2πet)`, and Fisher information `n / t`; density convolution
   `awgnOutputPDF`; and measure-convolved marginal density `awgnMarginalPDF` for arbitrary Borel
   input probability measures `μ_X`.
2. **Score vector field, Fisher information, posterior mean, Tweedie's identity, and output law**:
   `densityScoreVec`, `awgnScoreVec`, `awgnFisherInfo`, and `awgnPosteriorMean` (supported by
   `integrable_isotropicGaussianPDF_smul_id`); global
   Gaussian-polynomial envelopes giving unconditional differentiation under the integral sign;
   **Tweedie's identity** `E[X | Y_t = y] = y + t • s_{Y_t}(y)`; continuity/measurability helpers;
   and the induced output probability measure `awgnOutputMeasure`.

## Main declarations

- `Papers.«arxiv-2510.05496».awgnNoisePDF`, `Papers.«arxiv-2510.05496».awgnNoisePDF_eq_mul_exp`,
  `Papers.«arxiv-2510.05496».isProbabilityDensity_awgnNoisePDF`,
  `Papers.«arxiv-2510.05496».densitySecondMoment_awgnNoisePDF`,
  `Papers.«arxiv-2510.05496».shannonDiffEntropy_awgnNoisePDF`,
  `Papers.«arxiv-2510.05496».fisherInfo_awgnNoisePDF`.
- `Papers.«arxiv-2510.05496».awgnOutputPDF`,
  `Papers.«arxiv-2510.05496».isProbabilityDensity_awgnOutputPDF`,
  `Papers.«arxiv-2510.05496».densitySecondMoment_awgnOutputPDF`,
  `Papers.«arxiv-2510.05496».awgnMarginalPDF`, `Papers.«arxiv-2510.05496».awgnMarginalPDF_pos`,
  `Papers.«arxiv-2510.05496».awgnMarginalPDF_le`,
  `Papers.«arxiv-2510.05496».isProbabilityDensity_awgnMarginalPDF`,
  `Papers.«arxiv-2510.05496».awgnMarginalPDF_withDensity_eq_awgnOutputPDF`.
- `Papers.«arxiv-2510.05496».densityScoreVec`, `Papers.«arxiv-2510.05496».awgnScoreVec`,
  `Papers.«arxiv-2510.05496».awgnFisherInfo`,
  `Papers.«arxiv-2510.05496».awgnFisherInfo_eq_integral_norm_awgnScoreVec_sq`,
  `Papers.«arxiv-2510.05496».awgnPosteriorMean`,
  `Papers.«arxiv-2510.05496».integrable_isotropicGaussianPDF_smul_id`,
  `Papers.«arxiv-2510.05496».hasFDerivAt_awgnMarginalPDF`,
  `Papers.«arxiv-2510.05496».awgnScoreVec_eq`,
  `Papers.«arxiv-2510.05496».awgnPosteriorMean_eq_add_smul_awgnScoreVec`.
- `Papers.«arxiv-2510.05496».continuous_awgnMarginalPDF`,
  `Papers.«arxiv-2510.05496».continuous_awgnScoreVec`,
  `Papers.«arxiv-2510.05496».measurable_awgnScoreVec`,
  `Papers.«arxiv-2510.05496».continuous_awgnPosteriorMean`,
  `Papers.«arxiv-2510.05496».awgnOutputMeasure`,
  `Papers.«arxiv-2510.05496».isProbabilityMeasure_awgnOutputMeasure`,
  `Papers.«arxiv-2510.05496».integral_awgnOutputMeasure`,
  `Papers.«arxiv-2510.05496».integrable_awgnOutputMeasure_iff`.

## Source correspondence

- Section I, Equation (1) and Section II-C, Equation (6) (`\label{eq:awgn-channel}`):
  `awgnNoisePDF`, `awgnOutputPDF`, `awgnMarginalPDF`, `awgnOutputMeasure`,
  `shannonDiffEntropy_awgnNoisePDF`, `fisherInfo_awgnNoisePDF`.
- Section II-A, Equation (5) and Section II-C, Equations (7)–(9) (`\label{eq:score-function}`):
  `densityScoreVec`, `awgnScoreVec`, `awgnFisherInfo`,
  `awgnFisherInfo_eq_integral_norm_awgnScoreVec_sq`, `awgnPosteriorMean`,
  `awgnScoreVec_eq`, `awgnPosteriorMean_eq_add_smul_awgnScoreVec` (Tweedie's identity).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_05496

open Filter InformationTheory InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. AWGN Channel Noise and Smoothed Output Density on `EuclideanSpace ℝ (Fin n)` -/

section AWGNChannelDensity

/-- Centered isotropic Gaussian noise density `M_t(z) = (2πt)^(-n/2) exp(-‖z‖² / (2t))` on
`EuclideanSpace ℝ (Fin n)` with variance parameter `t`, guarded to `0` for `t ≤ 0`. -/
def awgnNoisePDF (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  isotropicGaussianPDF t z

theorem awgnNoisePDF_def (n : ℕ) (t : ℝ) : awgnNoisePDF n t = isotropicGaussianPDF t := by rfl

@[simp, grind =]
theorem awgnNoisePDF_apply (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    awgnNoisePDF n t z = isotropicGaussianPDF t z := by rfl

/-- Explicit exponential formula for `awgnNoisePDF n t z` when `t > 0`. -/
theorem awgnNoisePDF_eq_mul_exp {n : ℕ} {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    awgnNoisePDF n t z = (2 * π * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t)) := by
  rw [awgnNoisePDF_apply, isotropicGaussianPDF_apply ht, finrank_euclideanSpace_fin]

theorem awgnNoisePDF_of_nonpos {n : ℕ} {t : ℝ} (ht : t ≤ 0) (z : EuclideanSpace ℝ (Fin n)) :
    awgnNoisePDF n t z = 0 := isotropicGaussianPDF_of_nonpos ht z

theorem awgnNoisePDF_pos {n : ℕ} {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    0 < awgnNoisePDF n t z := isotropicGaussianPDF_pos ht z

theorem awgnNoisePDF_nonneg (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ awgnNoisePDF n t z := isotropicGaussianPDF_nonneg t z

/-- Pointwise upper bound `isotropicGaussianPDF t z ≤ (2πt)^(-dim E / 2)` for `t > 0`. -/
theorem isotropicGaussianPDF_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 < t) (z : E) :
    isotropicGaussianPDF t z ≤ (2 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  rw [isotropicGaussianPDF_apply ht]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

/-- Pointwise upper bound `awgnNoisePDF n t z ≤ (2πt)^(-n/2)` for `t > 0`. -/
theorem awgnNoisePDF_le {n : ℕ} {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin n)) :
    awgnNoisePDF n t z ≤ (2 * π * t) ^ (-(n : ℝ) / 2) := by
  simpa [awgnNoisePDF_apply, finrank_euclideanSpace_fin] using isotropicGaussianPDF_le ht z

/-- For `t > 0`, `awgnNoisePDF n t` is a Lebesgue probability density on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isProbabilityDensity_awgnNoisePDF {n : ℕ} {t : ℝ} (ht : 0 < t) :
    IsProbabilityDensity (awgnNoisePDF n t) := isProbabilityDensity_isotropicGaussianPDF ht

/-- For `t > 0`, `awgnNoisePDF n t` has finite second moment on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasFiniteSecondMoment_awgnNoisePDF {n : ℕ} {t : ℝ} (ht : 0 < t) :
    HasFiniteSecondMoment (awgnNoisePDF n t) := hasFiniteSecondMoment_isotropicGaussianPDF ht

/-- The AWGN noise density has zero first moment. -/
theorem densityFirstMoment_awgnNoisePDF (n : ℕ) (t : ℝ) :
    densityFirstMoment (awgnNoisePDF n t) = 0 := densityFirstMoment_isotropicGaussianPDF t

/-- The AWGN noise density `awgnNoisePDF n t` has second moment `n * t` for `t > 0`. -/
theorem densitySecondMoment_awgnNoisePDF {n : ℕ} {t : ℝ} (ht : 0 < t) :
    densitySecondMoment (awgnNoisePDF n t) = (n : ℝ) * t := by
  rw [awgnNoisePDF_def, densitySecondMoment_isotropicGaussianPDF ht, finrank_euclideanSpace_fin]

/-- Closed-form Shannon differential entropy `h(Z_t) = (n / 2) log(2πet)` of the AWGN noise
density for `t > 0`. -/
theorem shannonDiffEntropy_awgnNoisePDF {n : ℕ} {t : ℝ} (ht : 0 < t) :
    shannonDiffEntropy (awgnNoisePDF n t) =
      (n : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * t) := by
  rw [awgnNoisePDF_def, shannonDiffEntropy_isotropicGaussianPDF ht, finrank_euclideanSpace_fin]

/-- Closed-form Fisher information `J(Z_t) = n / t` of the AWGN noise density for `t > 0`. -/
theorem fisherInfo_awgnNoisePDF {n : ℕ} {t : ℝ} (ht : 0 < t) :
    densityFisherInfo (awgnNoisePDF n t) = (n : ℝ) / t := by
  rw [awgnNoisePDF_def, fisherInfo_isotropicGaussianPDF ht, finrank_euclideanSpace_fin]

/-- Closed-form quotient Fisher information `I_quot(Z_t) = n / t` of the AWGN noise density for
`t > 0`. -/
theorem fisherInfoQuot_awgnNoisePDF {n : ℕ} {t : ℝ} (ht : 0 < t) :
    fisherInfoQuot (awgnNoisePDF n t) = (n : ℝ) / t := by
  rw [awgnNoisePDF_def, fisherInfoQuot_isotropicGaussianPDF ht, finrank_euclideanSpace_fin]

/-- Smoothed AWGN channel output density `p_{Y_t}(y) = (p_X ⋆ M_t)(y)` for an input Lebesgue
density `p_X : EuclideanSpace ℝ (Fin n) → ℝ` and noise variance `t`. -/
def awgnOutputPDF {n : ℕ} (pX : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  densityConv pX (isotropicGaussianPDF t) y

theorem awgnOutputPDF_def {n : ℕ} (pX : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    awgnOutputPDF pX t = densityConv pX (isotropicGaussianPDF t) := by rfl

@[simp, grind =]
theorem awgnOutputPDF_apply {n : ℕ} (pX : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    awgnOutputPDF pX t y = ∫ x, pX x * isotropicGaussianPDF t (y - x) := by rfl

theorem awgnOutputPDF_nonneg {n : ℕ} {pX : EuclideanSpace ℝ (Fin n) → ℝ}
    (hpX : ∀ x, 0 ≤ pX x) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ awgnOutputPDF pX t y :=
  densityConv_nonneg hpX (isotropicGaussianPDF_nonneg t) y

theorem integrable_awgnOutputPDF {n : ℕ} {pX : EuclideanSpace ℝ (Fin n) → ℝ}
    (hpX : Integrable pX volume) (t : ℝ) :
    Integrable (awgnOutputPDF pX t) volume :=
  integrable_densityConv hpX (integrable_isotropicGaussianPDF t)

theorem integral_awgnOutputPDF {n : ℕ} {pX : EuclideanSpace ℝ (Fin n) → ℝ}
    (hpX : Integrable pX volume) {t : ℝ} (ht : 0 < t) :
    ∫ y, awgnOutputPDF pX t y = ∫ x, pX x := by
  rw [awgnOutputPDF_def, integral_densityConv hpX (integrable_isotropicGaussianPDF t),
    integral_isotropicGaussianPDF ht, mul_one]

/-- If `p_X` is a Lebesgue probability density and `t > 0`, then `awgnOutputPDF p_X t` is a
Lebesgue probability density. -/
theorem isProbabilityDensity_awgnOutputPDF {n : ℕ} {pX : EuclideanSpace ℝ (Fin n) → ℝ}
    (hpX : IsProbabilityDensity pX) {t : ℝ} (ht : 0 < t) :
    IsProbabilityDensity (awgnOutputPDF pX t) :=
  isProbabilityDensity_densityConv hpX (isProbabilityDensity_isotropicGaussianPDF ht)

/-- If `p_X` has finite second moment and `t > 0`, then `awgnOutputPDF p_X t` has finite second
moment. -/
theorem hasFiniteSecondMoment_awgnOutputPDF {n : ℕ} {pX : EuclideanSpace ℝ (Fin n) → ℝ}
    (hpX : HasFiniteSecondMoment pX) {t : ℝ} (ht : 0 < t) :
    HasFiniteSecondMoment (awgnOutputPDF pX t) :=
  hasFiniteSecondMoment_densityConv hpX (hasFiniteSecondMoment_isotropicGaussianPDF ht)

/-- First-moment preservation under AWGN smoothing: `E[Y_t] = E[X]` for `t > 0`. -/
theorem densityFirstMoment_awgnOutputPDF {n : ℕ} {pX : EuclideanSpace ℝ (Fin n) → ℝ}
    (hpX : HasFiniteSecondMoment pX) {t : ℝ} (ht : 0 < t) :
    densityFirstMoment (awgnOutputPDF pX t) = densityFirstMoment pX := by
  rw [awgnOutputPDF_def,
    densityFirstMoment_densityConv hpX (hasFiniteSecondMoment_isotropicGaussianPDF ht),
    densityFirstMoment_isotropicGaussianPDF, add_zero]

/-- Second-moment growth under AWGN smoothing: `E[‖Y_t‖²] = E[‖X‖²] + n * t` for `t > 0`. -/
theorem densitySecondMoment_awgnOutputPDF {n : ℕ} {pX : EuclideanSpace ℝ (Fin n) → ℝ}
    (hpX : HasFiniteSecondMoment pX) {t : ℝ} (ht : 0 < t) :
    densitySecondMoment (awgnOutputPDF pX t) = densitySecondMoment pX + (n : ℝ) * t := by
  rw [awgnOutputPDF_def,
    (densitySecondMoment_densityConv hpX (hasFiniteSecondMoment_isotropicGaussianPDF ht)).2,
    densityFirstMoment_isotropicGaussianPDF, inner_zero_right, mul_zero, add_zero,
    densitySecondMoment_isotropicGaussianPDF ht, finrank_euclideanSpace_fin]

/-- Measure-convolved AWGN marginal density `p_{Y_t}(y) = ∫ x, M_t(y - x) ∂μ_X` for any Borel
input measure `μ_X` on `EuclideanSpace ℝ (Fin n)` (supporting arbitrary deterministic nonlinear
front-ends `W = f(X)` via the pushforward law `μ_W = μ_X.map f`). -/
def awgnMarginalPDF {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, isotropicGaussianPDF t (y - x) ∂μX

theorem awgnMarginalPDF_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnMarginalPDF μX t = fun y ↦ ∫ x, isotropicGaussianPDF t (y - x) ∂μX := by rfl

@[simp, grind =]
theorem awgnMarginalPDF_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    awgnMarginalPDF μX t y = ∫ x, isotropicGaussianPDF t (y - x) ∂μX := by rfl

theorem awgnMarginalPDF_of_nonpos {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    {t : ℝ} (ht : t ≤ 0) (y : EuclideanSpace ℝ (Fin n)) :
    awgnMarginalPDF μX t y = 0 := by
  simp [isotropicGaussianPDF_of_nonpos ht]

theorem awgnMarginalPDF_nonneg {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ awgnMarginalPDF μX t y :=
  integral_nonneg fun x ↦ isotropicGaussianPDF_nonneg t (y - x)

/-- For any finite Borel measure `μ_X`, `x ↦ isotropicGaussianPDF t (y - x)` is integrable. -/
theorem integrable_isotropicGaussianPDF_sub {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μX] (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ isotropicGaussianPDF t (y - x)) μX := by
  by_cases ht : 0 < t
  · refine Integrable.of_bound
      (((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
      ((2 * π * t) ^ (-(n : ℝ) / 2)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg t (y - x))]
    simpa [finrank_euclideanSpace_fin] using isotropicGaussianPDF_le ht (y - x)
  · have hzero : (fun x : EuclideanSpace ℝ (Fin n) ↦ isotropicGaussianPDF t (y - x)) =
        fun _ ↦ 0 := funext fun x ↦ isotropicGaussianPDF_of_nonpos (le_of_not_gt ht) (y - x)
    rw [hzero]
    exact integrable_zero _ _ _

/-- Pointwise upper bound `awgnMarginalPDF μX t y ≤ (2πt)^(-n/2)` for any probability measure
`μ_X` and `t > 0`. -/
theorem awgnMarginalPDF_le {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    awgnMarginalPDF μX t y ≤ (2 * π * t) ^ (-(n : ℝ) / 2) := by
  rw [awgnMarginalPDF_apply]
  calc ∫ x, isotropicGaussianPDF t (y - x) ∂μX
      ≤ ∫ _ : EuclideanSpace ℝ (Fin n), (2 * π * t) ^ (-(n : ℝ) / 2) ∂μX := by
        refine integral_mono (integrable_isotropicGaussianPDF_sub μX t y) (integrable_const _)
          fun x ↦ ?_
        simpa [finrank_euclideanSpace_fin] using isotropicGaussianPDF_le ht (y - x)
    _ = (2 * π * t) ^ (-(n : ℝ) / 2) := by
        rw [integral_const, probReal_univ, one_smul]

/-- For every Borel probability measure `μ_X` and `t > 0`, `awgnMarginalPDF μX t y` is strictly
positive at every `y ∈ ℝ^n`. -/
theorem awgnMarginalPDF_pos {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    0 < awgnMarginalPDF μX t y := by
  refine (awgnMarginalPDF_nonneg μX t y).lt_of_ne' fun h0 ↦ ?_
  have hae : (fun x ↦ isotropicGaussianPDF t (y - x)) =ᵐ[μX] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ isotropicGaussianPDF_nonneg t (y - x))
      (integrable_isotropicGaussianPDF_sub μX t y)).mp h0
  obtain ⟨x, hx⟩ := hae.exists
  exact (isotropicGaussianPDF_pos ht (y - x)).ne' hx

private lemma integrable_prod_isotropicGaussianPDF_sub {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      isotropicGaussianPDF t (p.1 - p.2)) (volume.prod μX) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      isotropicGaussianPDF t (p.1 - p.2)) :=
    (contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp (continuous_fst.sub continuous_snd)
  refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · exact (integrable_isotropicGaussianPDF t).comp_sub_right x
  · have hnorm : (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∫ y : EuclideanSpace ℝ (Fin n), ‖isotropicGaussianPDF t (y - x)‖) = fun _ ↦ 1 := by
      funext x
      simp_rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg t _)]
      rw [integral_sub_right_eq_self (isotropicGaussianPDF t) x,
        integral_isotropicGaussianPDF ht]
    rw [hnorm]
    exact integrable_const 1

/-- For any Borel probability measure `μ_X`, `awgnMarginalPDF μX t` is Lebesgue-integrable on
`EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_awgnMarginalPDF {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (t : ℝ) :
    Integrable (awgnMarginalPDF μX t) volume := by
  by_cases ht : 0 < t
  · exact (integrable_prod_isotropicGaussianPDF_sub μX ht).integral_prod_left
  · have h0 : awgnMarginalPDF μX t = fun _ ↦ 0 :=
      funext fun y ↦ awgnMarginalPDF_of_nonpos μX (le_of_not_gt ht) y
    rw [h0]
    exact integrable_zero _ _ _

/-- For any Borel probability measure `μ_X` and `t > 0`, `∫ y, awgnMarginalPDF μX t y = 1`. -/
theorem integral_awgnMarginalPDF_eq_one {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    ∫ y, awgnMarginalPDF μX t y = 1 := by
  have hprod := integrable_prod_isotropicGaussianPDF_sub μX ht
  simp_rw [awgnMarginalPDF_apply]
  rw [integral_integral_swap hprod]
  have hslice (x : EuclideanSpace ℝ (Fin n)) :
      ∫ y : EuclideanSpace ℝ (Fin n), isotropicGaussianPDF t (y - x) = 1 := by
    rw [integral_sub_right_eq_self (isotropicGaussianPDF t) x,
      integral_isotropicGaussianPDF ht]
  simp_rw [hslice, integral_const, probReal_univ, one_smul]

/-- For every Borel probability measure `μ_X` and `t > 0`, `awgnMarginalPDF μX t` is a Lebesgue
probability density on `EuclideanSpace ℝ (Fin n)`. -/
theorem isProbabilityDensity_awgnMarginalPDF {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    IsProbabilityDensity (awgnMarginalPDF μX t) :=
  ⟨awgnMarginalPDF_nonneg μX t, integrable_awgnMarginalPDF μX t,
    integral_awgnMarginalPDF_eq_one μX ht⟩

/-- When `μ_X = volume.withDensity (ENNReal.ofReal ∘ p_X)` for a Lebesgue probability density
`p_X`, the measure-convolved marginal density `awgnMarginalPDF μ_X t` coincides pointwise with
`awgnOutputPDF p_X t`. -/
theorem awgnMarginalPDF_withDensity_eq_awgnOutputPDF {n : ℕ}
    {pX : EuclideanSpace ℝ (Fin n) → ℝ} (hpX : IsProbabilityDensity pX) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    awgnMarginalPDF (volume.withDensity fun x ↦ ENNReal.ofReal (pX x)) t y =
      awgnOutputPDF pX t y := by
  rw [awgnMarginalPDF_apply, awgnOutputPDF_apply,
    integral_withDensity_eq_integral_toReal_smul₀ hpX.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hpX.nonneg x), smul_eq_mul]

end AWGNChannelDensity

/-! ### 2. Score Vector Field, Fisher Information, Posterior Mean, and Tweedie's Identity -/

section TweedieIdentity

/-- Euclidean score vector field `s_p(y) = ∇_y log p(y)` of a density
`p : EuclideanSpace ℝ (Fin n) → ℝ`, obtained from the Fréchet derivative of `log ∘ p` via the
Riesz representation isometry `InnerProductSpace.toDual`. -/
def densityScoreVec {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (fun u ↦ Real.log (p u)) y)

theorem densityScoreVec_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    densityScoreVec p = fun y ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fun u ↦ Real.log (p u)) y) := by rfl

@[simp, grind =]
theorem densityScoreVec_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    densityScoreVec p y =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fun u ↦ Real.log (p u)) y) := by rfl

/-- Inner product with `densityScoreVec p y` recovers directional evaluation of `D(log ∘ p)(y)`. -/
theorem inner_densityScoreVec_eq_fderiv_log {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (y v : EuclideanSpace ℝ (Fin n)) :
    ⟪densityScoreVec p y, v⟫ = fderiv ℝ (fun u ↦ Real.log (p u)) y v :=
  InnerProductSpace.toDual_symm_apply

/-- The Euclidean norm of `densityScoreVec p y` equals the operator norm of `D(log ∘ p)(y)`. -/
theorem norm_densityScoreVec_eq_norm_fderiv_log {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖densityScoreVec p y‖ = ‖fderiv ℝ (fun u ↦ Real.log (p u)) y‖ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _

/-- Integrating `p(y) ‖s_p(y)‖²` reproduces `densityFisherInfo p`. -/
theorem integral_mul_norm_densityScoreVec_sq_eq_densityFisherInfo {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y, p y * ‖densityScoreVec p y‖ ^ 2 = densityFisherInfo p := by
  simp_rw [norm_densityScoreVec_eq_norm_fderiv_log, densityFisherInfo_def]

/-- Closed-form score vector field of the isotropic Gaussian density:
`s_{M_t}(y) = -t⁻¹ • y` for `t > 0`. -/
theorem densityScoreVec_isotropicGaussianPDF {n : ℕ} {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin n)) :
    densityScoreVec (isotropicGaussianPDF t) y = -(t⁻¹) • y := by
  rw [densityScoreVec_apply, fderiv_log_isotropicGaussianPDF ht y, map_smul]
  congr 1
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply y

/-- Score vector field `s_{Y_t}(y) = ∇_y log p_{Y_t}(y)` of the AWGN channel output marginal
density `awgnMarginalPDF μX t`. -/
def awgnScoreVec {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  densityScoreVec (awgnMarginalPDF μX t) y

theorem awgnScoreVec_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnScoreVec μX t = densityScoreVec (awgnMarginalPDF μX t) := by rfl

@[simp, grind =]
theorem awgnScoreVec_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    awgnScoreVec μX t y = densityScoreVec (awgnMarginalPDF μX t) y := by rfl

/-- Scalar Fisher information `J(Y_t) = E_{y ∼ p_{Y_t}}[‖s_{Y_t}(y)‖²]` of the AWGN channel
output at noise variance `t`. -/
def awgnFisherInfo {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) : ℝ :=
  densityFisherInfo (awgnMarginalPDF μX t)

theorem awgnFisherInfo_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnFisherInfo μX t = densityFisherInfo (awgnMarginalPDF μX t) := by rfl

@[simp, grind =]
theorem awgnFisherInfo_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnFisherInfo μX t = densityFisherInfo (awgnMarginalPDF μX t) := by rfl

theorem awgnFisherInfo_nonneg {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    0 ≤ awgnFisherInfo μX t :=
  fisherInfo_nonneg (awgnMarginalPDF_nonneg μX t)

/-- Score-norm representation of the AWGN output Fisher information:
`∫ y, p_{Y_t}(y) * ‖s_{Y_t}(y)‖² = J(Y_t)`. -/
theorem awgnFisherInfo_eq_integral_norm_awgnScoreVec_sq {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    ∫ y, awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2 = awgnFisherInfo μX t :=
  integral_mul_norm_densityScoreVec_sq_eq_densityFisherInfo (awgnMarginalPDF μX t)

/-- Posterior mean estimator `E[X | Y_t = y] = p_{Y_t}(y)⁻¹ • ∫ x, M_t(y - x) • x ∂μ_X` for the
AWGN channel output at noise variance `t`. -/
def awgnPosteriorMean {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (awgnMarginalPDF μX t y)⁻¹ • ∫ x, isotropicGaussianPDF t (y - x) • x ∂μX

theorem awgnPosteriorMean_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnPosteriorMean μX t = fun y ↦
      (awgnMarginalPDF μX t y)⁻¹ • ∫ x, isotropicGaussianPDF t (y - x) • x ∂μX := by rfl

@[simp, grind =]
theorem awgnPosteriorMean_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    awgnPosteriorMean μX t y =
      (awgnMarginalPDF μX t y)⁻¹ • ∫ x, isotropicGaussianPDF t (y - x) • x ∂μX := by rfl

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc u * Real.exp (-u)
      ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma mul_exp_neg_div_two_mul_le {t r : ℝ} (ht : 0 < t) :
    r * Real.exp (-r ^ 2 / (2 * t)) ≤ t + 1 := by
  set u : ℝ := r ^ 2 / (2 * t)
  have hu : 0 ≤ u := div_nonneg (sq_nonneg r) (by positivity)
  have hru : r ≤ t + u := by
    have hdiv : 2 * t * r ≤ 2 * t * (t + u) := by
      dsimp only [u]
      have h2t : 2 * t ≠ 0 := by positivity
      have halg : 2 * t * (t + r ^ 2 / (2 * t)) = 2 * t ^ 2 + r ^ 2 := by
        field_simp [h2t]
      rw [halg]
      nlinarith [sq_nonneg (r - t)]
    exact le_of_mul_le_mul_left hdiv (by positivity : 0 < 2 * t)
  have hexp_le : Real.exp (-u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hneg : -r ^ 2 / (2 * t) = -u := by dsimp only [u]; ring
  rw [hneg]
  calc r * Real.exp (-u)
      ≤ (t + u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hru (Real.exp_pos (-u)).le
    _ = t * Real.exp (-u) + u * Real.exp (-u) := add_mul t u (Real.exp (-u))
    _ ≤ t * 1 + 1 := add_le_add (mul_le_mul_of_nonneg_left hexp_le ht.le) (mul_exp_neg_le_one u)
    _ = t + 1 := by ring

private lemma sq_mul_exp_neg_div_two_mul_le {t r : ℝ} (ht : 0 < t) :
    r ^ 2 * Real.exp (-r ^ 2 / (2 * t)) ≤ 2 * t := by
  set u : ℝ := r ^ 2 / (2 * t)
  have hr2 : r ^ 2 = 2 * t * u := by
    dsimp only [u]; field_simp [ht.ne']
  have hneg : -r ^ 2 / (2 * t) = -u := by dsimp only [u]; ring
  rw [hneg, hr2, mul_assoc]
  calc 2 * t * (u * Real.exp (-u))
      ≤ 2 * t * 1 := mul_le_mul_of_nonneg_left (mul_exp_neg_le_one u) (by positivity)
    _ = 2 * t := mul_one _

/-- Uniform linear-Gaussian envelope bound on `EuclideanSpace ℝ (Fin n)` for `t > 0`:
`‖z‖ * isotropicGaussianPDF t z ≤ (2πt)^(-n/2) * (t + 1)`. -/
theorem norm_mul_isotropicGaussianPDF_le {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ * isotropicGaussianPDF t z ≤
      (2 * π * t) ^ (-(n : ℝ) / 2) * (t + 1) := by
  rw [isotropicGaussianPDF_apply ht, finrank_euclideanSpace_fin, ← mul_assoc,
    mul_comm ‖z‖ ((2 * π * t) ^ (-(n : ℝ) / 2)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_exp_neg_div_two_mul_le ht) (by positivity)

/-- Uniform quadratic-Gaussian envelope bound on `EuclideanSpace ℝ (Fin n)` for `t > 0`:
`‖z‖² * isotropicGaussianPDF t z ≤ (2πt)^(-n/2) * (2 * t)`. -/
theorem norm_sq_mul_isotropicGaussianPDF_le {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ^ 2 * isotropicGaussianPDF t z ≤
      (2 * π * t) ^ (-(n : ℝ) / 2) * (2 * t) := by
  rw [isotropicGaussianPDF_apply ht, finrank_euclideanSpace_fin, ← mul_assoc,
    mul_comm (‖z‖ ^ 2) ((2 * π * t) ^ (-(n : ℝ) / 2)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (sq_mul_exp_neg_div_two_mul_le ht) (by positivity)

/-- For any finite Borel measure `μ_X`, `x ↦ isotropicGaussianPDF t (y - x) • (x - c)` is
Bochner-integrable on `EuclideanSpace ℝ (Fin n)` (with no moment assumptions on `μ_X`). -/
theorem integrable_isotropicGaussianPDF_smul_sub {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μX] (t : ℝ)
    (y c : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ isotropicGaussianPDF t (y - x) • (x - c)) μX := by
  by_cases ht : 0 < t
  · have hsplit : (fun x ↦ isotropicGaussianPDF t (y - x) • (x - c)) =
        fun x ↦ isotropicGaussianPDF t (y - x) • (x - y) +
          isotropicGaussianPDF t (y - x) • (y - c) :=
      funext fun x ↦ by rw [← smul_add, sub_add_sub_cancel]
    rw [hsplit]
    refine Integrable.add ?_ ((integrable_isotropicGaussianPDF_sub μX t y).smul_const (y - c))
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        isotropicGaussianPDF t (y - x) • (x - y)) :=
      ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
        (continuous_const.sub continuous_id)).smul (continuous_id.sub continuous_const)
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((2 * π * t) ^ (-(n : ℝ) / 2) * (t + 1)) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (isotropicGaussianPDF_nonneg t (y - x)),
      norm_sub_rev x y, mul_comm]
    exact norm_mul_isotropicGaussianPDF_le ht (y - x)
  · have h0 : (fun x : EuclideanSpace ℝ (Fin n) ↦ isotropicGaussianPDF t (y - x) • (x - c)) =
        fun _ ↦ 0 :=
      funext fun x ↦ by rw [isotropicGaussianPDF_of_nonpos (le_of_not_gt ht), zero_smul]
    rw [h0]
    exact integrable_zero _ _ _

/-- For any finite Borel measure `μ_X`, `x ↦ isotropicGaussianPDF t (y - x) • x` is
Bochner-integrable on `EuclideanSpace ℝ (Fin n)` (with no moment assumptions on `μ_X`). -/
theorem integrable_isotropicGaussianPDF_smul_id {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μX] (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ isotropicGaussianPDF t (y - x) • x) μX := by
  simpa using integrable_isotropicGaussianPDF_smul_sub μX t y 0

/-- Posterior mean displacement identity:
`E[X | Y_t = y] - y = p_{Y_t}(y)⁻¹ • ∫ x, M_t(y - x) • (x - y) ∂μ_X`
for every Borel probability measure `μ_X` and `t > 0`. -/
theorem awgnPosteriorMean_sub_self {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    awgnPosteriorMean μX t y - y =
      (awgnMarginalPDF μX t y)⁻¹ • ∫ x, isotropicGaussianPDF t (y - x) • (x - y) ∂μX := by
  have hpos : (awgnMarginalPDF μX t y) ≠ 0 := (awgnMarginalPDF_pos μX ht y).ne'
  have hsplit : (fun x : EuclideanSpace ℝ (Fin n) ↦ isotropicGaussianPDF t (y - x) • x) =
      fun x ↦ isotropicGaussianPDF t (y - x) • (x - y) + isotropicGaussianPDF t (y - x) • y :=
    funext fun x ↦ by rw [← smul_add, sub_add_cancel]
  rw [awgnPosteriorMean_apply, hsplit,
    integral_add (integrable_isotropicGaussianPDF_smul_sub μX t y y)
      ((integrable_isotropicGaussianPDF_sub μX t y).smul_const y),
    integral_smul_const, ← awgnMarginalPDF_apply, smul_add, inv_smul_smul₀ hpos,
    add_sub_cancel_right]

/-- Pointwise Fréchet derivative of the shifted Gaussian kernel `y ↦ M_t(y - x)` for `t > 0`:
`D_y M_t(y - x) = t⁻¹ • M_t(y - x) • innerSL ℝ (x - y)`. -/
theorem hasFDerivAt_isotropicGaussianPDF_sub {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ isotropicGaussianPDF t (u - x))
      (t⁻¹ • isotropicGaussianPDF t (y - x) • innerSL ℝ (x - y)) y := by
  set c : ℝ := (2 * π * t) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2)
  have hfun : (fun u : EuclideanSpace ℝ (Fin n) ↦ isotropicGaussianPDF t (u - x)) =
      fun u ↦ c * Real.exp (-(2 * t)⁻¹ * ‖u - x‖ ^ 2) :=
    funext fun u ↦ by
      rw [isotropicGaussianPDF_apply ht]
      congr 2
      ring
  have hsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ u - x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
    (hasFDerivAt_id y).sub_const x
  have hnorm : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖u - x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (y - x)) y := by
    have h1 := (hasStrictFDerivAt_norm_sq (y - x)).hasFDerivAt.comp y hsub
    rw [ContinuousLinearMap.comp_id,
      show (2 : ℕ) • innerSL ℝ (y - x) = (2 : ℝ) • innerSL ℝ (y - x) from
        (Nat.cast_smul_eq_nsmul ℝ 2 _).symm] at h1
    exact h1
  have hexp := ((hnorm.const_mul (-(2 * t)⁻¹)).exp).const_mul c
  rw [hfun]
  refine hexp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, isotropicGaussianPDF_apply ht]
  have hinner : ⟪y - x, v⟫ = -⟪x - y, v⟫ := by
    rw [← neg_sub x y, inner_neg_left]
  rw [hinner]
  dsimp only [c]
  field_simp [ht.ne']

/-- Integrability of the score-kernel Fréchet derivative under any finite Borel measure `μ_X` for
`t > 0`. -/
theorem integrable_fderiv_isotropicGaussianPDF_sub {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μX] {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      t⁻¹ • isotropicGaussianPDF t (y - x) • innerSL ℝ (x - y)) μX := by
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      isotropicGaussianPDF t (y - x) • innerSL ℝ (x - y)) :=
    ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
      (continuous_const.sub continuous_id)).smul
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp
        (continuous_id.sub continuous_const))
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      t⁻¹ • isotropicGaussianPDF t (y - x) • innerSL ℝ (x - y)) :=
    h1.const_smul t⁻¹
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (t⁻¹ * ((2 * π * t) ^ (-(n : ℝ) / 2) * (t + 1))) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    Real.norm_of_nonneg (isotropicGaussianPDF_nonneg t (y - x)), innerSL_apply_norm,
    norm_sub_rev x y, mul_comm (isotropicGaussianPDF t (y - x)) ‖y - x‖]
  exact mul_le_mul_of_nonneg_left (norm_mul_isotropicGaussianPDF_le ht (y - x))
    (inv_nonneg.mpr ht.le)

/-- Differentiation under the integral sign for the AWGN marginal density `awgnMarginalPDF μX t`
under any Borel probability measure `μ_X` and `t > 0`. -/
theorem hasFDerivAt_awgnMarginalPDF {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (awgnMarginalPDF μX t)
      (∫ x, t⁻¹ • isotropicGaussianPDF t (y - x) • innerSL ℝ (x - y) ∂μX) y := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u x ↦ isotropicGaussianPDF t (u - x))
    (F' := fun u x ↦ t⁻¹ • isotropicGaussianPDF t (u - x) • innerSL ℝ (x - u))
    (s := Set.univ)
    (bound := fun _ ↦ t⁻¹ * ((2 * π * t) ^ (-(n : ℝ) / 2) * (t + 1)))
    Filter.univ_mem ?_ (integrable_isotropicGaussianPDF_sub μX t y)
    (integrable_fderiv_isotropicGaussianPDF_sub μX ht y).aestronglyMeasurable ?_
    (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun u ↦
      (integrable_isotropicGaussianPDF_sub μX t u).aestronglyMeasurable
  · refine ae_of_all _ fun x u _ ↦ ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      Real.norm_of_nonneg (isotropicGaussianPDF_nonneg t (u - x)), innerSL_apply_norm,
      norm_sub_rev x u, mul_comm (isotropicGaussianPDF t (u - x)) ‖u - x‖]
    exact mul_le_mul_of_nonneg_left (norm_mul_isotropicGaussianPDF_le ht (u - x))
      (inv_nonneg.mpr ht.le)
  · exact ae_of_all _ fun x u _ ↦ hasFDerivAt_isotropicGaussianPDF_sub ht x u

/-- Fréchet derivative of `awgnMarginalPDF μX t` for `[IsProbabilityMeasure μX]` and `t > 0`. -/
theorem fderiv_awgnMarginalPDF {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (awgnMarginalPDF μX t) y =
      ∫ x, t⁻¹ • isotropicGaussianPDF t (y - x) • innerSL ℝ (x - y) ∂μX :=
  (hasFDerivAt_awgnMarginalPDF μX ht y).fderiv

/-- Explicit integral formula for the AWGN score vector field (`t > 0`):
`s_{Y_t}(y) = t⁻¹ • (E[X | Y_t = y] - y)`. -/
theorem awgnScoreVec_eq {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    awgnScoreVec μX t y = t⁻¹ • (awgnPosteriorMean μX t y - y) := by
  have hpos := awgnMarginalPDF_pos μX ht y
  have hfd := hasFDerivAt_awgnMarginalPDF μX ht y
  have hlog : fderiv ℝ (fun u ↦ Real.log (awgnMarginalPDF μX t u)) y =
      (awgnMarginalPDF μX t y)⁻¹ •
        ∫ x, t⁻¹ • isotropicGaussianPDF t (y - x) • innerSL ℝ (x - y) ∂μX :=
    (hfd.log hpos.ne').fderiv
  set φ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  have hφ_int : φ (∫ x, t⁻¹ • isotropicGaussianPDF t (y - x) • innerSL ℝ (x - y) ∂μX) =
      t⁻¹ • ∫ x, isotropicGaussianPDF t (y - x) • (x - y) ∂μX := by
    have hcomp :
        ∫ x, φ (t⁻¹ • isotropicGaussianPDF t (y - x) • innerSL ℝ (x - y)) ∂μX =
          φ (∫ x, t⁻¹ • isotropicGaussianPDF t (y - x) • innerSL ℝ (x - y) ∂μX) :=
      (φ.toContinuousLinearEquiv.toContinuousLinearMap).integral_comp_comm
        (integrable_fderiv_isotropicGaussianPDF_sub μX ht y)
    have hpt : (fun x : EuclideanSpace ℝ (Fin n) ↦
        φ (t⁻¹ • isotropicGaussianPDF t (y - x) • innerSL ℝ (x - y))) =
        fun x ↦ t⁻¹ • (isotropicGaussianPDF t (y - x) • (x - y)) :=
      funext fun x ↦ by
        rw [map_smul, map_smul]
        congr 2
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply (x - y)
    rw [← hcomp, hpt, integral_smul]
  rw [awgnScoreVec_apply, densityScoreVec_apply, hlog, map_smul, hφ_int,
    awgnPosteriorMean_sub_self μX ht y, smul_comm]

/-- **Tweedie's identity** for the AWGN channel on `EuclideanSpace ℝ (Fin n)`:
for every Borel probability measure `μ_X`, `t > 0`, and `y ∈ ℝ^n`,
`E[X | Y_t = y] = y + t • s_{Y_t}(y)`. -/
theorem awgnPosteriorMean_eq_add_smul_awgnScoreVec {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    awgnPosteriorMean μX t y = y + t • awgnScoreVec μX t y := by
  rw [awgnScoreVec_eq μX ht y, smul_inv_smul₀ ht.ne', add_sub_cancel]

/-- Continuity of the AWGN marginal density `awgnMarginalPDF μX t` for every Borel probability
measure `μ_X` and every `t : ℝ`. -/
theorem continuous_awgnMarginalPDF {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] (t : ℝ) :
    Continuous (awgnMarginalPDF μX t) := by
  by_cases ht : 0 < t
  · exact continuous_iff_continuousAt.mpr fun y ↦ (hasFDerivAt_awgnMarginalPDF μX ht y).continuousAt
  · have h0 : awgnMarginalPDF μX t = fun _ ↦ 0 :=
      funext fun y ↦ awgnMarginalPDF_of_nonpos μX (le_of_not_gt ht) y
    rw [h0]
    exact continuous_const

/-- Continuity of the AWGN score vector field `awgnScoreVec μX t` for every Borel probability
measure `μ_X` and `t > 0`. -/
theorem continuous_awgnScoreVec {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    Continuous (awgnScoreVec μX t) := by
  have hcont_int : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∫ x, isotropicGaussianPDF t (y - x) • (x - y) ∂μX) := by
    refine continuous_of_dominated
      (bound := fun _ ↦ (2 * π * t) ^ (-(n : ℝ) / 2) * (t + 1))
      (fun y ↦ (integrable_isotropicGaussianPDF_smul_sub μX t y y).aestronglyMeasurable)
      (fun y ↦ ae_of_all _ fun x ↦ ?_) (integrable_const _) (ae_of_all _ fun x ↦ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (isotropicGaussianPDF_nonneg t (y - x)),
        norm_sub_rev x y, mul_comm]
      exact norm_mul_isotropicGaussianPDF_le ht (y - x)
    · exact ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
        (continuous_id.sub continuous_const)).smul (continuous_const.sub continuous_id)
  have hfun : awgnScoreVec μX t = fun y ↦
      t⁻¹ • ((awgnMarginalPDF μX t y)⁻¹ • ∫ x, isotropicGaussianPDF t (y - x) • (x - y) ∂μX) :=
    funext fun y ↦ by rw [awgnScoreVec_eq μX ht y, awgnPosteriorMean_sub_self μX ht y]
  rw [hfun]
  exact (((continuous_awgnMarginalPDF μX t).inv₀
    fun y ↦ (awgnMarginalPDF_pos μX ht y).ne').smul hcont_int).const_smul t⁻¹

/-- Measurability of the AWGN score vector field `awgnScoreVec μX t` for `t > 0`. -/
theorem measurable_awgnScoreVec {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    Measurable (awgnScoreVec μX t) :=
  (continuous_awgnScoreVec μX ht).measurable

/-- Continuity of the AWGN posterior mean estimator `awgnPosteriorMean μX t` for every Borel
probability measure `μ_X` and `t > 0`. -/
theorem continuous_awgnPosteriorMean {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    Continuous (awgnPosteriorMean μX t) := by
  have hfun : awgnPosteriorMean μX t = fun y ↦ y + t • awgnScoreVec μX t y :=
    funext fun y ↦ awgnPosteriorMean_eq_add_smul_awgnScoreVec μX ht y
  rw [hfun]
  exact continuous_id.add ((continuous_awgnScoreVec μX ht).const_smul t)

/-- The AWGN channel output law `μ_{Y_t}` on `EuclideanSpace ℝ (Fin n)`, defined as Lebesgue
measure weighted by the marginal density `awgnMarginalPDF μX t`. -/
def awgnOutputMeasure {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity fun y ↦ ENNReal.ofReal (awgnMarginalPDF μX t y)

theorem awgnOutputMeasure_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnOutputMeasure μX t =
      volume.withDensity fun y ↦ ENNReal.ofReal (awgnMarginalPDF μX t y) := by rfl

/-- For every Borel probability measure `μ_X` and `t > 0`, `awgnOutputMeasure μX t` is a
probability measure on `EuclideanSpace ℝ (Fin n)`. -/
theorem isProbabilityMeasure_awgnOutputMeasure {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (awgnOutputMeasure μX t) := by
  refine ⟨?_⟩
  rw [awgnOutputMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_awgnMarginalPDF μX t)
      (ae_of_all _ (awgnMarginalPDF_nonneg μX t)),
    integral_awgnMarginalPDF_eq_one μX ht, ENNReal.ofReal_one]

/-- Integration against `awgnOutputMeasure μX t` equals Lebesgue integration weighted by
`awgnMarginalPDF μX t`. -/
theorem integral_awgnOutputMeasure {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] (t : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → E) :
    ∫ y, g y ∂(awgnOutputMeasure μX t) = ∫ y, awgnMarginalPDF μX t y • g y := by
  rw [awgnOutputMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      ((continuous_awgnMarginalPDF μX t).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (awgnMarginalPDF_nonneg μX t y)]

/-- Integrability of a real-valued function under `awgnOutputMeasure μX t` is equivalent to
Lebesgue integrability of its product with `awgnMarginalPDF μX t`. -/
theorem integrable_awgnOutputMeasure_iff {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] (t : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    Integrable g (awgnOutputMeasure μX t) ↔
      Integrable (fun y ↦ g y * awgnMarginalPDF μX t y) volume := by
  rw [awgnOutputMeasure_def,
    integrable_withDensity_iff ((continuous_awgnMarginalPDF μX t).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (awgnMarginalPDF_nonneg μX t _)]

end TweedieIdentity

end Papers.arxiv_2510_05496
