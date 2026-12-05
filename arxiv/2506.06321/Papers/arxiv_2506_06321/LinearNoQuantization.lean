module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anju Anand, Emrah Akyol, "On the Interplay
   of Privacy, Persuasion and Quantization", arXiv:2506.06321 (v1),
   https://arxiv.org/abs/2506.06321. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06321.Formulation
public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Probability.ConditionalExpectation

/-!
# Optimal Linear Signaling Without Rate Constraints

This module formalizes the unquantized linear strategic communication analysis of Anju Anand and
Emrah Akyol, *"On the Interplay of Privacy, Persuasion and Quantization"* (`arXiv:2506.06321v1`),
under standard Lean axioms. Asymptotics and monotonicity are developed in `LinearAnalysis`.

## Main declarations

* **Linear signaling & moments**: `linearDecoder`, `linearEavesdropper`, `varianceMsg`,
  `covXMsg`, `covThetaMsg`, `covSumMsg`, and Gaussian second-moment identities.
* **MMSE best responses**: `optimalKappa`, `optimalNu`, Gaussian residual independence,
  conditional expectations `𝔼[X | Y]` / `𝔼[θ | Y]`, global `L²` optimality over measurable
  estimators, and `ProbabilityTheory.mmseGiven` bridges.
* **Optimal linear encoder, equilibrium & Appendix A errata**: `objectiveJ`, `alphaQuadratic`,
  `optimalAlpha`, `objectiveJ_optimalAlpha_le`, Section II-A/B positivity and Stackelberg
  equilibrium bridges, `optimalAlphaRational` (`ρ = -r` repair), and Appendix A errata witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2506_06321

/-! ### Linear Decoder, Linear Eavesdropper, and Message Moment Polynomials -/

section LinearSignalingMoments

/-- Scalar linear decoder mapping `φ(y) = κ y` parameterized by the gain `κ ∈ ℝ`. -/
def linearDecoder (κ y : ℝ) : ℝ := κ * y

theorem linearDecoder_def (κ y : ℝ) : linearDecoder κ y = κ * y := by rfl

@[simp, grind =]
theorem linearDecoder_apply (κ y : ℝ) : linearDecoder κ y = κ * y := by rfl

theorem linearDecoder_zero (y : ℝ) : linearDecoder 0 y = 0 := by simp

theorem linearDecoder_one (y : ℝ) : linearDecoder 1 y = y := by simp

/-- Scalar linear eavesdropper mapping `γ(y) = ν y` parameterized by the gain `ν ∈ ℝ`. -/
def linearEavesdropper (ν y : ℝ) : ℝ := ν * y

theorem linearEavesdropper_def (ν y : ℝ) : linearEavesdropper ν y = ν * y := by rfl

@[simp, grind =]
theorem linearEavesdropper_apply (ν y : ℝ) : linearEavesdropper ν y = ν * y := by rfl

theorem linearEavesdropper_zero (y : ℝ) : linearEavesdropper 0 y = 0 := by simp

/-- Second moment `v(α) = 𝔼[(X + α θ)²] = σ_X² + 2 α ρ σ_X σ_θ + α² σ_θ²` of `Y = X + α θ`. -/
def varianceMsg (σ_X σ_θ ρ α : ℝ) : ℝ := σ_X ^ 2 + 2 * α * ρ * σ_X * σ_θ + α ^ 2 * σ_θ ^ 2

theorem varianceMsg_def (σ_X σ_θ ρ α : ℝ) :
    varianceMsg σ_X σ_θ ρ α = σ_X ^ 2 + 2 * α * ρ * σ_X * σ_θ + α ^ 2 * σ_θ ^ 2 := by rfl

/-- Cross-covariance polynomial `c_x(α) = 𝔼[X (X + α θ)] = σ_X² + α ρ σ_X σ_θ`. -/
def covXMsg (σ_X σ_θ ρ α : ℝ) : ℝ := σ_X ^ 2 + α * ρ * σ_X * σ_θ

theorem covXMsg_def (σ_X σ_θ ρ α : ℝ) :
    covXMsg σ_X σ_θ ρ α = σ_X ^ 2 + α * ρ * σ_X * σ_θ := by rfl

/-- Cross-covariance polynomial `c_s(α) = 𝔼[θ (X + α θ)] = ρ σ_X σ_θ + α σ_θ²`. -/
def covThetaMsg (σ_X σ_θ ρ α : ℝ) : ℝ := ρ * σ_X * σ_θ + α * σ_θ ^ 2

theorem covThetaMsg_def (σ_X σ_θ ρ α : ℝ) :
    covThetaMsg σ_X σ_θ ρ α = ρ * σ_X * σ_θ + α * σ_θ ^ 2 := by rfl

/-- Cross-covariance polynomial `c_{x+θ}(α) = 𝔼[(X + θ)(X + α θ)]` between `X + θ` and `Y`. -/
def covSumMsg (σ_X σ_θ ρ α : ℝ) : ℝ :=
  σ_X ^ 2 + ρ * σ_X * σ_θ + α * (ρ * σ_X * σ_θ + σ_θ ^ 2)

theorem covSumMsg_def (σ_X σ_θ ρ α : ℝ) :
    covSumMsg σ_X σ_θ ρ α = σ_X ^ 2 + ρ * σ_X * σ_θ + α * (ρ * σ_X * σ_θ + σ_θ ^ 2) := by rfl

/-- Additivity of the target-message cross-covariance: `c_{x+θ}(α) = c_x(α) + c_s(α)`. -/
theorem covSumMsg_eq_add (σ_X σ_θ ρ α : ℝ) :
    covSumMsg σ_X σ_θ ρ α = covXMsg σ_X σ_θ ρ α + covThetaMsg σ_X σ_θ ρ α := by
  unfold covSumMsg covXMsg covThetaMsg; ring

/-- Decomposition of the message variance: `c_x(α) + α c_s(α) = v(α)`. -/
theorem covXMsg_add_mul_covThetaMsg (σ_X σ_θ ρ α : ℝ) :
    covXMsg σ_X σ_θ ρ α + α * covThetaMsg σ_X σ_θ ρ α = varianceMsg σ_X σ_θ ρ α := by
  unfold covXMsg covThetaMsg varianceMsg; ring

/-- First completion-of-squares identity: `v(α) = (σ_X + α ρ σ_θ)² + (1 - ρ²) α² σ_θ²`. -/
theorem varianceMsg_eq_sq_add (σ_X σ_θ ρ α : ℝ) :
    varianceMsg σ_X σ_θ ρ α = (σ_X + α * ρ * σ_θ) ^ 2 + (1 - ρ ^ 2) * α ^ 2 * σ_θ ^ 2 := by
  unfold varianceMsg; ring

/-- Second completion-of-squares identity: `v(α) = (1 - ρ²) σ_X² + (ρ σ_X + α σ_θ)²`. -/
theorem varianceMsg_eq_one_sub_sq_add_sq (σ_X σ_θ ρ α : ℝ) :
    varianceMsg σ_X σ_θ ρ α = (1 - ρ ^ 2) * σ_X ^ 2 + (ρ * σ_X + α * σ_θ) ^ 2 := by
  unfold varianceMsg; ring

/-- Scale factorization when `σ_θ = σ_X r`: `v(α) = σ_X² (1 + 2 ρ r α + r² α²)`. -/
theorem varianceMsg_scale (σ_X r ρ α : ℝ) :
    varianceMsg σ_X (σ_X * r) ρ α = σ_X ^ 2 * (1 + 2 * ρ * r * α + r ^ 2 * α ^ 2) := by
  unfold varianceMsg; ring

/-- For `ρ ∈ [-1, 1]`, the message second moment `v(α)` is non-negative. -/
theorem varianceMsg_nonneg {σ_X σ_θ ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (α : ℝ) :
    0 ≤ varianceMsg σ_X σ_θ ρ α := by
  rw [varianceMsg_eq_sq_add]; have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  positivity

/-- For `σ_X > 0` and `ρ ∈ (-1, 1)`, the message second moment `v(α)` is strictly positive. -/
theorem varianceMsg_pos {σ_X σ_θ ρ : ℝ} (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) :
    0 < varianceMsg σ_X σ_θ ρ α := by
  rw [varianceMsg_eq_one_sub_sq_add_sq]; have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  exact add_pos_of_pos_of_nonneg (mul_pos h1 (sq_pos_of_pos hσ)) (sq_nonneg _)

/-- For `σ_X > 0` and `ρ ∈ (-1, 1)`, the message second moment `v(α)` is nonzero. -/
theorem varianceMsg_ne_zero {σ_X σ_θ ρ : ℝ} (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (α : ℝ) : varianceMsg σ_X σ_θ ρ α ≠ 0 := ne_of_gt (varianceMsg_pos hσ hρ₁ hρ₂ α)

/-- For `ρ ∈ (-1, 1)`, `1 + 2 ρ r α + r² α²` is strictly positive. -/
theorem one_add_two_mul_rho_mul_r_pos {r ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) :
    0 < 1 + 2 * ρ * r * α + r ^ 2 * α ^ 2 := by
  rw [show 1 + 2 * ρ * r * α + r ^ 2 * α ^ 2 = (1 - ρ ^ 2) + (ρ + r * α) ^ 2 by ring]
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  exact add_pos_of_pos_of_nonneg h1 (sq_nonneg _)

@[simp] theorem varianceMsg_rho_zero (σ_X σ_θ α : ℝ) :
    varianceMsg σ_X σ_θ 0 α = σ_X ^ 2 + α ^ 2 * σ_θ ^ 2 := by unfold varianceMsg; ring

@[simp] theorem covXMsg_rho_zero (σ_X σ_θ α : ℝ) :
    covXMsg σ_X σ_θ 0 α = σ_X ^ 2 := by unfold covXMsg; ring

@[simp] theorem covThetaMsg_rho_zero (σ_X σ_θ α : ℝ) :
    covThetaMsg σ_X σ_θ 0 α = α * σ_θ ^ 2 := by unfold covThetaMsg; ring

@[simp] theorem covSumMsg_rho_zero (σ_X σ_θ α : ℝ) :
    covSumMsg σ_X σ_θ 0 α = σ_X ^ 2 + α * σ_θ ^ 2 := by unfold covSumMsg; ring

/-- The linearly encoded message `Y = X + α θ` lies in `L²`. -/
theorem memLp_transmittedMessage_linearEncoder_two (σ_X r ρ α : ℝ) :
    MemLp (transmittedMessage (linearEncoder α) sourceX sourceTheta) 2
      (centeredBivariateGaussianMeasure σ_X r ρ) := by
  rw [show transmittedMessage (linearEncoder α) sourceX sourceTheta =
      fun ω ↦ sourceX ω + α * sourceTheta ω by ext ω; simp]
  exact (memLp_sourceX_two σ_X r ρ).add ((memLp_sourceTheta_two σ_X r ρ).const_mul α)

/-- The linearly encoded message `Y = X + α θ` has zero mean. -/
theorem integral_transmittedMessage_linearEncoder (σ_X r ρ α : ℝ) :
    ∫ ω, transmittedMessage (linearEncoder α) sourceX sourceTheta ω
      ∂(centeredBivariateGaussianMeasure σ_X r ρ) = 0 := by
  rw [show (fun ω ↦ transmittedMessage (linearEncoder α) sourceX sourceTheta ω) =
      fun ω ↦ sourceX ω + α * sourceTheta ω by ext ω; simp,
    integral_add (integrable_sourceX σ_X r ρ) ((integrable_sourceTheta σ_X r ρ).const_mul α),
    integral_const_mul, integral_sourceX, integral_sourceTheta]; ring

private lemma integral_quad_sourceX_sourceTheta {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (a b c : ℝ) :
    ∫ ω, ((a * (sourceX ω) ^ 2 + b * (sourceX ω * sourceTheta ω)) + c * (sourceTheta ω) ^ 2)
      ∂(centeredBivariateGaussianMeasure σ_X r ρ) =
      a * σ_X ^ 2 + b * (σ_X ^ 2 * (ρ * r)) + c * (σ_X ^ 2 * r ^ 2) := by
  have hX := memLp_sourceX_two σ_X r ρ; have hθ := memLp_sourceTheta_two σ_X r ρ
  have h1 : Integrable (fun ω ↦ a * (sourceX ω) ^ 2) _ := hX.integrable_sq.const_mul a
  have h2 : Integrable (fun ω ↦ b * (sourceX ω * sourceTheta ω)) _ :=
    (hX.integrable_mul hθ).const_mul b
  have h12 : Integrable (fun ω ↦ a * (sourceX ω) ^ 2 + b * (sourceX ω * sourceTheta ω)) _ :=
    h1.add h2
  rw [integral_add h12 (hθ.integrable_sq.const_mul c), integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sq_sourceX hρ₁ hρ₂,
    integral_mul_sourceX_sourceTheta hρ₁ hρ₂, integral_sq_sourceTheta hρ₁ hρ₂]

/-- The second moment `𝔼[Y²]` of `Y = X + α θ` equals `varianceMsg σ_X (σ_X * r) ρ α`. -/
theorem integral_sq_transmittedMessage_linearEncoder {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (α : ℝ) :
    ∫ ω, (transmittedMessage (linearEncoder α) sourceX sourceTheta ω) ^ 2
      ∂(centeredBivariateGaussianMeasure σ_X r ρ) = varianceMsg σ_X (σ_X * r) ρ α := by
  rw [show (fun ω ↦ (transmittedMessage (linearEncoder α) sourceX sourceTheta ω) ^ 2) = fun ω ↦
      (1 * (sourceX ω) ^ 2 + (2 * α) * (sourceX ω * sourceTheta ω)) + α ^ 2 * (sourceTheta ω) ^ 2
      by ext ω; simp; ring, integral_quad_sourceX_sourceTheta hρ₁ hρ₂, varianceMsg_def]; ring

/-- The cross moment `𝔼[X Y]` between `sourceX` and `Y` equals `covXMsg σ_X (σ_X * r) ρ α`. -/
theorem integral_sourceX_mul_transmittedMessage_linearEncoder {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (α : ℝ) :
    ∫ ω, sourceX ω * transmittedMessage (linearEncoder α) sourceX sourceTheta ω
      ∂(centeredBivariateGaussianMeasure σ_X r ρ) = covXMsg σ_X (σ_X * r) ρ α := by
  rw [show (fun ω ↦ sourceX ω * transmittedMessage (linearEncoder α) sourceX sourceTheta ω) =
      fun ω ↦ (1 * (sourceX ω) ^ 2 + α * (sourceX ω * sourceTheta ω)) + 0 * (sourceTheta ω) ^ 2
      by ext ω; simp; ring, integral_quad_sourceX_sourceTheta hρ₁ hρ₂, covXMsg_def]; ring

/-- The cross moment `𝔼[θ Y]` between `sourceTheta` and `Y` equals `covThetaMsg`. -/
theorem integral_sourceTheta_mul_transmittedMessage_linearEncoder {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (α : ℝ) :
    ∫ ω, sourceTheta ω * transmittedMessage (linearEncoder α) sourceX sourceTheta ω
      ∂(centeredBivariateGaussianMeasure σ_X r ρ) = covThetaMsg σ_X (σ_X * r) ρ α := by
  rw [show (fun ω ↦ sourceTheta ω * transmittedMessage (linearEncoder α) sourceX sourceTheta ω) =
      fun ω ↦ (0 * (sourceX ω) ^ 2 + 1 * (sourceX ω * sourceTheta ω)) + α * (sourceTheta ω) ^ 2
      by ext ω; simp; ring, integral_quad_sourceX_sourceTheta hρ₁ hρ₂, covThetaMsg_def]; ring

/-- The cross moment `𝔼[(X + θ) Y]` between `X + θ` and `Y` equals `covSumMsg`. -/
theorem integral_add_mul_transmittedMessage_linearEncoder {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (α : ℝ) :
    ∫ ω, (sourceX ω + sourceTheta ω) * transmittedMessage (linearEncoder α) sourceX sourceTheta ω
      ∂(centeredBivariateGaussianMeasure σ_X r ρ) = covSumMsg σ_X (σ_X * r) ρ α := by
  rw [show (fun ω ↦ (sourceX ω + sourceTheta ω) * transmittedMessage (linearEncoder α) sourceX
      sourceTheta ω) = fun ω ↦ (1 * (sourceX ω) ^ 2 + (1 + α) * (sourceX ω * sourceTheta ω)) +
      α * (sourceTheta ω) ^ 2 by ext ω; simp; ring,
    integral_quad_sourceX_sourceTheta hρ₁ hρ₂, covSumMsg_def]; ring

/-- Covariance between `sourceTheta` and `Y = X + α θ` equals `covThetaMsg`. -/
theorem covariance_sourceTheta_transmittedMessage_linearEncoder {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (α : ℝ) :
    cov[sourceTheta, transmittedMessage (linearEncoder α) sourceX sourceTheta;
      centeredBivariateGaussianMeasure σ_X r ρ] = covThetaMsg σ_X (σ_X * r) ρ α := by
  have hc := covariance_eq_sub (memLp_sourceTheta_two σ_X r ρ)
    (memLp_transmittedMessage_linearEncoder_two σ_X r ρ α)
  rw [integral_sourceTheta, integral_transmittedMessage_linearEncoder, mul_zero, sub_zero] at hc
  exact hc.trans (integral_sourceTheta_mul_transmittedMessage_linearEncoder hρ₁ hρ₂ α)

end LinearSignalingMoments

/-! ### Linear MMSE Best Responses and Unrestricted Measurable Optimality -/

section LinearMMSEBestResponses

/-- Optimal linear decoder MMSE gain `κ*(α) = 𝔼[X Y] / 𝔼[Y²] = c_x(α) / v(α)`. -/
noncomputable def optimalKappa (σ_X σ_θ ρ α : ℝ) : ℝ :=
  covXMsg σ_X σ_θ ρ α / varianceMsg σ_X σ_θ ρ α

theorem optimalKappa_def (σ_X σ_θ ρ α : ℝ) :
    optimalKappa σ_X σ_θ ρ α = covXMsg σ_X σ_θ ρ α / varianceMsg σ_X σ_θ ρ α := by rfl

/-- Optimal linear eavesdropper MMSE gain `ν*(α) = 𝔼[θ Y] / 𝔼[Y²] = c_s(α) / v(α)`. -/
noncomputable def optimalNu (σ_X σ_θ ρ α : ℝ) : ℝ :=
  covThetaMsg σ_X σ_θ ρ α / varianceMsg σ_X σ_θ ρ α

theorem optimalNu_def (σ_X σ_θ ρ α : ℝ) :
    optimalNu σ_X σ_θ ρ α = covThetaMsg σ_X σ_θ ρ α / varianceMsg σ_X σ_θ ρ α := by rfl

/-- Linear partition-of-unity relation `κ*(α) + α ν*(α) = 1` whenever `v(α) ≠ 0`. -/
theorem optimalKappa_add_mul_optimalNu {σ_X σ_θ ρ α : ℝ} (hv : varianceMsg σ_X σ_θ ρ α ≠ 0) :
    optimalKappa σ_X σ_θ ρ α + α * optimalNu σ_X σ_θ ρ α = 1 := by
  unfold optimalKappa optimalNu
  rw [← mul_div_assoc, ← add_div, covXMsg_add_mul_covThetaMsg, div_self hv]

/-- Closed-form decoder distortion `𝔼[(X - κ(X + α θ))²] = σ_X² - 2 κ c_x(α) + κ² v(α)`. -/
def linearDecoderDistortionGain (σ_X σ_θ ρ α κ : ℝ) : ℝ :=
  σ_X ^ 2 - 2 * κ * covXMsg σ_X σ_θ ρ α + κ ^ 2 * varianceMsg σ_X σ_θ ρ α

theorem linearDecoderDistortionGain_def (σ_X σ_θ ρ α κ : ℝ) :
    linearDecoderDistortionGain σ_X σ_θ ρ α κ =
      σ_X ^ 2 - 2 * κ * covXMsg σ_X σ_θ ρ α + κ ^ 2 * varianceMsg σ_X σ_θ ρ α := by rfl

/-- Expanded polynomial form `(1 - κ)² σ_X² - 2 κ (1 - κ) α ρ σ_X σ_θ + κ² α² σ_θ²`. -/
theorem linearDecoderDistortionGain_eq_expanded (σ_X σ_θ ρ α κ : ℝ) :
    linearDecoderDistortionGain σ_X σ_θ ρ α κ = (1 - κ) ^ 2 * σ_X ^ 2 -
      2 * κ * (1 - κ) * α * ρ * σ_X * σ_θ + κ ^ 2 * α ^ 2 * σ_θ ^ 2 := by
  unfold linearDecoderDistortionGain covXMsg varianceMsg; ring

/-- For `ρ = 0`, the decoder distortion simplifies to `(1 - κ)² σ_X² + κ² α² σ_θ²`. -/
theorem linearDecoderDistortionGain_rho_zero (σ_X σ_θ α κ : ℝ) :
    linearDecoderDistortionGain σ_X σ_θ 0 α κ =
      (1 - κ) ^ 2 * σ_X ^ 2 + κ ^ 2 * α ^ 2 * σ_θ ^ 2 := by
  rw [linearDecoderDistortionGain_eq_expanded]; ring

/-- Closed-form eavesdropper distortion `𝔼[(θ - ν(X + α θ))²] = σ_θ² - 2 ν c_s(α) + ν² v(α)`. -/
def linearEavesdropperDistortionGain (σ_X σ_θ ρ α ν : ℝ) : ℝ :=
  σ_θ ^ 2 - 2 * ν * covThetaMsg σ_X σ_θ ρ α + ν ^ 2 * varianceMsg σ_X σ_θ ρ α

theorem linearEavesdropperDistortionGain_def (σ_X σ_θ ρ α ν : ℝ) :
    linearEavesdropperDistortionGain σ_X σ_θ ρ α ν =
      σ_θ ^ 2 - 2 * ν * covThetaMsg σ_X σ_θ ρ α + ν ^ 2 * varianceMsg σ_X σ_θ ρ α := by rfl

/-- Closed-form encoder persuasion MSE `𝔼[(X + θ - κ(X + α θ))²]` for gain `κ ∈ ℝ`. -/
def linearEncoderMSEGain (σ_X σ_θ ρ α κ : ℝ) : ℝ :=
  σ_X ^ 2 + 2 * ρ * σ_X * σ_θ + σ_θ ^ 2 -
    2 * κ * covSumMsg σ_X σ_θ ρ α + κ ^ 2 * varianceMsg σ_X σ_θ ρ α

theorem linearEncoderMSEGain_def (σ_X σ_θ ρ α κ : ℝ) :
    linearEncoderMSEGain σ_X σ_θ ρ α κ = σ_X ^ 2 + 2 * ρ * σ_X * σ_θ + σ_θ ^ 2 -
      2 * κ * covSumMsg σ_X σ_θ ρ α + κ ^ 2 * varianceMsg σ_X σ_θ ρ α := by rfl

/-- Under `centeredBivariateGaussianMeasure σ_X r ρ`, `decoderDistortion` of `linearEncoder α`
and `linearDecoder κ` equals `linearDecoderDistortionGain σ_X (σ_X * r) ρ α κ`. -/
theorem decoderDistortion_centeredBivariateGaussian_linear {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (α κ : ℝ) :
    decoderDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceX
      (decoderAction (linearEncoder α) (linearDecoder κ) sourceX sourceTheta) =
      linearDecoderDistortionGain σ_X (σ_X * r) ρ α κ := by
  rw [decoderDistortion_def, show (fun ω ↦ (sourceX ω - decoderAction (linearEncoder α)
      (linearDecoder κ) sourceX sourceTheta ω) ^ 2) = fun ω ↦ ((1 - κ) ^ 2 * (sourceX ω) ^ 2 +
      (-2 * κ * (1 - κ) * α) * (sourceX ω * sourceTheta ω)) + (κ ^ 2 * α ^ 2) * (sourceTheta ω) ^
      2 by ext ω; simp; ring, integral_quad_sourceX_sourceTheta hρ₁ hρ₂,
    linearDecoderDistortionGain_eq_expanded]; ring

/-- Under `centeredBivariateGaussianMeasure σ_X r ρ`, `eavesdropperDistortion` of
`linearEncoder α` and `linearEavesdropper ν` equals `linearEavesdropperDistortionGain`. -/
theorem eavesdropperDistortion_centeredBivariateGaussian_linear {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (α ν : ℝ) :
    eavesdropperDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceTheta
      (eavesdropperEstimate (linearEncoder α) (linearEavesdropper ν) sourceX sourceTheta) =
      linearEavesdropperDistortionGain σ_X (σ_X * r) ρ α ν := by
  rw [eavesdropperDistortion_def, show (fun ω ↦ (sourceTheta ω - eavesdropperEstimate
      (linearEncoder α) (linearEavesdropper ν) sourceX sourceTheta ω) ^ 2) = fun ω ↦ (ν ^ 2 *
      (sourceX ω) ^ 2 + (-2 * ν * (1 - ν * α)) * (sourceX ω * sourceTheta ω)) + (1 - ν * α) ^ 2 *
      (sourceTheta ω) ^ 2 by ext ω; simp; ring, integral_quad_sourceX_sourceTheta hρ₁ hρ₂]
  unfold linearEavesdropperDistortionGain covThetaMsg varianceMsg; ring

/-- Under `centeredBivariateGaussianMeasure σ_X r ρ`, `encoderMSE` of `linearEncoder α` and
`linearDecoder κ` equals `linearEncoderMSEGain σ_X (σ_X * r) ρ α κ`. -/
theorem encoderMSE_centeredBivariateGaussian_linear {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (α κ : ℝ) :
    encoderMSE (centeredBivariateGaussianMeasure σ_X r ρ) sourceX sourceTheta
      (decoderAction (linearEncoder α) (linearDecoder κ) sourceX sourceTheta) =
      linearEncoderMSEGain σ_X (σ_X * r) ρ α κ := by
  rw [encoderMSE_def, show (fun ω ↦ (sourceX ω + sourceTheta ω - decoderAction (linearEncoder α)
      (linearDecoder κ) sourceX sourceTheta ω) ^ 2) = fun ω ↦ ((1 - κ) ^ 2 * (sourceX ω) ^ 2 +
      (2 * (1 - κ) * (1 - κ * α)) * (sourceX ω * sourceTheta ω)) + (1 - κ * α) ^ 2 * (sourceTheta
      ω) ^ 2 by ext ω; simp; ring, integral_quad_sourceX_sourceTheta hρ₁ hρ₂]
  unfold linearEncoderMSEGain covSumMsg varianceMsg; ring

/-- Completion-of-squares identity showing `optimalKappa` minimizes linear decoder distortion. -/
theorem linearDecoderDistortionGain_eq_min_add {σ_X σ_θ ρ α : ℝ}
    (hv : varianceMsg σ_X σ_θ ρ α ≠ 0) (κ : ℝ) :
    linearDecoderDistortionGain σ_X σ_θ ρ α κ =
      linearDecoderDistortionGain σ_X σ_θ ρ α (optimalKappa σ_X σ_θ ρ α) +
        varianceMsg σ_X σ_θ ρ α * (κ - optimalKappa σ_X σ_θ ρ α) ^ 2 := by
  unfold linearDecoderDistortionGain optimalKappa; field_simp [hv]; ring

/-- The MMSE decoder gain `optimalKappa` minimizes `linearDecoderDistortionGain` over `κ ∈ ℝ`. -/
theorem linearDecoderDistortionGain_optimalKappa_le {σ_X σ_θ ρ α : ℝ}
    (hv : 0 < varianceMsg σ_X σ_θ ρ α) (κ : ℝ) :
    linearDecoderDistortionGain σ_X σ_θ ρ α (optimalKappa σ_X σ_θ ρ α) ≤
      linearDecoderDistortionGain σ_X σ_θ ρ α κ := by
  rw [linearDecoderDistortionGain_eq_min_add (ne_of_gt hv) κ]
  linarith [mul_nonneg (le_of_lt hv) (sq_nonneg (κ - optimalKappa σ_X σ_θ ρ α))]

/-- Uniqueness of the MMSE decoder gain `optimalKappa`. -/
theorem linearDecoderDistortionGain_eq_optimalKappa_iff {σ_X σ_θ ρ α : ℝ}
    (hv : 0 < varianceMsg σ_X σ_θ ρ α) (κ : ℝ) :
    linearDecoderDistortionGain σ_X σ_θ ρ α κ =
      linearDecoderDistortionGain σ_X σ_θ ρ α (optimalKappa σ_X σ_θ ρ α) ↔
      κ = optimalKappa σ_X σ_θ ρ α := by
  rw [linearDecoderDistortionGain_eq_min_add (ne_of_gt hv) κ, add_eq_left,
    mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]; simp [ne_of_gt hv]

/-- Completion-of-squares identity showing `optimalNu` minimizes linear eavesdropper MSE. -/
theorem linearEavesdropperDistortionGain_eq_min_add {σ_X σ_θ ρ α : ℝ}
    (hv : varianceMsg σ_X σ_θ ρ α ≠ 0) (ν : ℝ) :
    linearEavesdropperDistortionGain σ_X σ_θ ρ α ν =
      linearEavesdropperDistortionGain σ_X σ_θ ρ α (optimalNu σ_X σ_θ ρ α) +
        varianceMsg σ_X σ_θ ρ α * (ν - optimalNu σ_X σ_θ ρ α) ^ 2 := by
  unfold linearEavesdropperDistortionGain optimalNu; field_simp [hv]; ring

/-- The MMSE eavesdropper gain `optimalNu` minimizes `linearEavesdropperDistortionGain`. -/
theorem linearEavesdropperDistortionGain_optimalNu_le {σ_X σ_θ ρ α : ℝ}
    (hv : 0 < varianceMsg σ_X σ_θ ρ α) (ν : ℝ) :
    linearEavesdropperDistortionGain σ_X σ_θ ρ α (optimalNu σ_X σ_θ ρ α) ≤
      linearEavesdropperDistortionGain σ_X σ_θ ρ α ν := by
  rw [linearEavesdropperDistortionGain_eq_min_add (ne_of_gt hv) ν]
  linarith [mul_nonneg (le_of_lt hv) (sq_nonneg (ν - optimalNu σ_X σ_θ ρ α))]

/-- Uniqueness of the MMSE eavesdropper gain `optimalNu`. -/
theorem linearEavesdropperDistortionGain_eq_optimalNu_iff {σ_X σ_θ ρ α : ℝ}
    (hv : 0 < varianceMsg σ_X σ_θ ρ α) (ν : ℝ) :
    linearEavesdropperDistortionGain σ_X σ_θ ρ α ν =
      linearEavesdropperDistortionGain σ_X σ_θ ρ α (optimalNu σ_X σ_θ ρ α) ↔
      ν = optimalNu σ_X σ_θ ρ α := by
  rw [linearEavesdropperDistortionGain_eq_min_add (ne_of_gt hv) ν, add_eq_left,
    mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]; simp [ne_of_gt hv]

/-- Measure-theoretic best-response optimality of `optimalKappa` among linear decoders. -/
theorem decoderDistortion_centeredBivariateGaussian_optimalKappa_le {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α κ : ℝ) :
    decoderDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceX
      (decoderAction (linearEncoder α)
        (linearDecoder (optimalKappa σ_X (σ_X * r) ρ α)) sourceX sourceTheta) ≤
      decoderDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceX
        (decoderAction (linearEncoder α) (linearDecoder κ) sourceX sourceTheta) := by
  simp_rw [decoderDistortion_centeredBivariateGaussian_linear (le_of_lt hρ₁) (le_of_lt hρ₂)]
  exact linearDecoderDistortionGain_optimalKappa_le (varianceMsg_pos hσ hρ₁ hρ₂ α) κ

/-- Measure-theoretic best-response optimality of `optimalNu` among linear estimators. -/
theorem eavesdropperDistortion_centeredBivariateGaussian_optimalNu_le {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α ν : ℝ) :
    eavesdropperDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceTheta
      (eavesdropperEstimate (linearEncoder α)
        (linearEavesdropper (optimalNu σ_X (σ_X * r) ρ α)) sourceX sourceTheta) ≤
      eavesdropperDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceTheta
        (eavesdropperEstimate (linearEncoder α) (linearEavesdropper ν) sourceX sourceTheta) := by
  simp_rw [eavesdropperDistortion_centeredBivariateGaussian_linear (le_of_lt hρ₁) (le_of_lt hρ₂)]
  exact linearEavesdropperDistortionGain_optimalNu_le (varianceMsg_pos hσ hρ₁ hρ₂ α) ν

private lemma hasGaussianLaw_sub_mul_pair (σ_X r ρ α c : ℝ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (hg : ∀ ω, g ω = f ω) :
    HasGaussianLaw (fun ω ↦ (g ω - c * transmittedMessage (linearEncoder α) sourceX sourceTheta ω,
      transmittedMessage (linearEncoder α) sourceX sourceTheta ω))
      (centeredBivariateGaussianMeasure σ_X r ρ) := by
  let pY : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + α • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := (f - c • pY).prod pY
  rw [show (fun ω ↦ (g ω - c * transmittedMessage (linearEncoder α) sourceX sourceTheta ω,
      transmittedMessage (linearEncoder α) sourceX sourceTheta ω)) = L by
    ext ω <;> simp [L, pY, hg ω]; ring]
  exact IsGaussian.hasGaussianLaw_id.map_fun L

/-- Joint Gaussian law of the linear MMSE decoder residual `X - κ*(α) Y` and message `Y`. -/
theorem hasGaussianLaw_sub_optimalKappa_pair (σ_X r ρ α : ℝ) :
    HasGaussianLaw (fun ω ↦ (sourceX ω - optimalKappa σ_X (σ_X * r) ρ α *
      transmittedMessage (linearEncoder α) sourceX sourceTheta ω,
      transmittedMessage (linearEncoder α) sourceX sourceTheta ω))
      (centeredBivariateGaussianMeasure σ_X r ρ) :=
  hasGaussianLaw_sub_mul_pair σ_X r ρ α (optimalKappa σ_X (σ_X * r) ρ α)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) sourceX_apply

/-- Joint Gaussian law of the linear MMSE eavesdropper residual `θ - ν*(α) Y` and `Y`. -/
theorem hasGaussianLaw_sub_optimalNu_pair (σ_X r ρ α : ℝ) :
    HasGaussianLaw (fun ω ↦ (sourceTheta ω - optimalNu σ_X (σ_X * r) ρ α *
      transmittedMessage (linearEncoder α) sourceX sourceTheta ω,
      transmittedMessage (linearEncoder α) sourceX sourceTheta ω))
      (centeredBivariateGaussianMeasure σ_X r ρ) :=
  hasGaussianLaw_sub_mul_pair σ_X r ρ α (optimalNu σ_X (σ_X * r) ρ α)
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) sourceTheta_apply

private lemma covariance_sub_mul_eq_zero {σ_X r ρ α : ℝ} (hσ : 0 < σ_X) (hρ₁ : -1 < ρ)
    (hρ₂ : ρ < 1) {Z : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hZ : MemLp Z 2 (centeredBivariateGaussianMeasure σ_X r ρ)) {num : ℝ}
    (hcov : cov[Z, transmittedMessage (linearEncoder α) sourceX sourceTheta;
      centeredBivariateGaussianMeasure σ_X r ρ] = num) :
    cov[fun ω ↦ Z ω - (num / varianceMsg σ_X (σ_X * r) ρ α) *
        transmittedMessage (linearEncoder α) sourceX sourceTheta ω,
      transmittedMessage (linearEncoder α) sourceX sourceTheta;
      centeredBivariateGaussianMeasure σ_X r ρ] = 0 := by
  let μ := centeredBivariateGaussianMeasure σ_X r ρ
  let Y := transmittedMessage (linearEncoder α) sourceX sourceTheta
  have hY := memLp_transmittedMessage_linearEncoder_two σ_X r ρ α
  have hYY : cov[Y, Y; μ] = varianceMsg σ_X (σ_X * r) ρ α := by
    have hc := covariance_eq_sub hY hY; simp_rw [Pi.mul_apply, ← sq] at hc
    rw [integral_transmittedMessage_linearEncoder, zero_pow two_ne_zero, sub_zero] at hc
    exact hc.trans (integral_sq_transmittedMessage_linearEncoder (le_of_lt hρ₁) (le_of_lt hρ₂) α)
  rw [show (fun ω ↦ Z ω - (num / varianceMsg σ_X (σ_X * r) ρ α) * Y ω) =
      Z - fun ω ↦ (num / varianceMsg σ_X (σ_X * r) ρ α) * Y ω by rfl,
    covariance_sub_left hZ (hY.const_mul _) hY, covariance_const_mul_left, hcov, hYY,
    div_mul_cancel₀ _ (varianceMsg_ne_zero hσ hρ₁ hρ₂ α), sub_self]

/-- Orthogonality of the linear MMSE decoder residual `X - κ*(α) Y` to the message `Y`. -/
theorem covariance_sub_optimalKappa_transmittedMessage {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) :
    cov[fun ω ↦ sourceX ω - optimalKappa σ_X (σ_X * r) ρ α *
        transmittedMessage (linearEncoder α) sourceX sourceTheta ω,
      transmittedMessage (linearEncoder α) sourceX sourceTheta;
      centeredBivariateGaussianMeasure σ_X r ρ] = 0 := by
  refine covariance_sub_mul_eq_zero hσ hρ₁ hρ₂ (memLp_sourceX_two σ_X r ρ) ?_
  have hc := covariance_eq_sub (memLp_sourceX_two σ_X r ρ)
    (memLp_transmittedMessage_linearEncoder_two σ_X r ρ α)
  rw [integral_sourceX, integral_transmittedMessage_linearEncoder, mul_zero, sub_zero] at hc
  exact hc.trans
    (integral_sourceX_mul_transmittedMessage_linearEncoder (le_of_lt hρ₁) (le_of_lt hρ₂) α)

/-- Orthogonality of the linear MMSE eavesdropper residual `θ - ν*(α) Y` to the message `Y`. -/
theorem covariance_sub_optimalNu_transmittedMessage {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) :
    cov[fun ω ↦ sourceTheta ω - optimalNu σ_X (σ_X * r) ρ α *
        transmittedMessage (linearEncoder α) sourceX sourceTheta ω,
      transmittedMessage (linearEncoder α) sourceX sourceTheta;
      centeredBivariateGaussianMeasure σ_X r ρ] = 0 :=
  covariance_sub_mul_eq_zero hσ hρ₁ hρ₂ (memLp_sourceTheta_two σ_X r ρ)
    (covariance_sourceTheta_transmittedMessage_linearEncoder (le_of_lt hρ₁) (le_of_lt hρ₂) α)

/-- Stochastic independence of the linear MMSE residual `X - κ*(α) Y` and `Y`. -/
theorem indepFun_sub_optimalKappa_transmittedMessage {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) :
    IndepFun (fun ω ↦ sourceX ω - optimalKappa σ_X (σ_X * r) ρ α *
        transmittedMessage (linearEncoder α) sourceX sourceTheta ω)
      (transmittedMessage (linearEncoder α) sourceX sourceTheta)
      (centeredBivariateGaussianMeasure σ_X r ρ) :=
  (hasGaussianLaw_sub_optimalKappa_pair σ_X r ρ α).indepFun_of_covariance_eq_zero
    (covariance_sub_optimalKappa_transmittedMessage hσ hρ₁ hρ₂ α)

/-- Stochastic independence of the linear MMSE residual `θ - ν*(α) Y` and `Y`. -/
theorem indepFun_sub_optimalNu_transmittedMessage {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) :
    IndepFun (fun ω ↦ sourceTheta ω - optimalNu σ_X (σ_X * r) ρ α *
        transmittedMessage (linearEncoder α) sourceX sourceTheta ω)
      (transmittedMessage (linearEncoder α) sourceX sourceTheta)
      (centeredBivariateGaussianMeasure σ_X r ρ) :=
  (hasGaussianLaw_sub_optimalNu_pair σ_X r ρ α).indepFun_of_covariance_eq_zero
    (covariance_sub_optimalNu_transmittedMessage hσ hρ₁ hρ₂ α)

private lemma measurable_transmittedMessage_linearEncoder (α : ℝ) :
    Measurable (transmittedMessage (linearEncoder α) sourceX sourceTheta) := by
  rw [show transmittedMessage (linearEncoder α) sourceX sourceTheta =
      fun ω ↦ sourceX ω + α * sourceTheta ω by ext ω; simp]
  exact measurable_sourceX.add (measurable_const.mul measurable_sourceTheta)

private lemma condExp_eq_const_mul_transmittedMessage_ae {σ_X r ρ α c : ℝ}
    {Z : EuclideanSpace ℝ (Fin 2) → ℝ} (hZm : Measurable Z)
    (hZint : Integrable Z (centeredBivariateGaussianMeasure σ_X r ρ))
    (hZmean : ∫ ω, Z ω ∂(centeredBivariateGaussianMeasure σ_X r ρ) = 0)
    (hIndep : IndepFun (fun ω ↦ Z ω - c * transmittedMessage (linearEncoder α)
      sourceX sourceTheta ω) (transmittedMessage (linearEncoder α) sourceX sourceTheta)
      (centeredBivariateGaussianMeasure σ_X r ρ)) :
    (centeredBivariateGaussianMeasure σ_X r ρ)[Z | MeasurableSpace.comap
      (transmittedMessage (linearEncoder α) sourceX sourceTheta) inferInstance]
      =ᵐ[centeredBivariateGaussianMeasure σ_X r ρ]
      fun ω ↦ c * transmittedMessage (linearEncoder α) sourceX sourceTheta ω := by
  let μ := centeredBivariateGaussianMeasure σ_X r ρ
  let Y := transmittedMessage (linearEncoder α) sourceX sourceTheta
  let m := MeasurableSpace.comap Y inferInstance
  have hYm := measurable_transmittedMessage_linearEncoder α
  have hYint := (memLp_transmittedMessage_linearEncoder_two σ_X r ρ α).integrable one_le_two
  have hce_ind := condExp_indep_eq (hZm.sub (hYm.const_mul c)).comap_le hYm.comap_le
    ((comap_measurable (fun ω ↦ Z ω - c * Y ω)).stronglyMeasurable)
    ((IndepFun_iff_Indep _ _ _).mp hIndep)
  have hint_res : ∫ ω, (Z ω - c * Y ω) ∂μ = 0 := by
    rw [integral_sub hZint (hYint.const_mul c), integral_const_mul, hZmean,
      integral_transmittedMessage_linearEncoder, mul_zero, sub_zero]
  have hce_cY : μ[fun ω ↦ c * Y ω | m] = fun ω ↦ c * Y ω :=
    condExp_of_stronglyMeasurable hYm.comap_le
      (measurable_const.mul (comap_measurable Y)).stronglyMeasurable (hYint.const_mul c)
  filter_upwards [hce_ind, condExp_sub hZint (hYint.const_mul c) m] with ω h1 h2
  rw [hce_cY] at h2; exact sub_eq_zero.mp (h2.symm.trans (h1.trans hint_res))

/-- Conditional expectation `𝔼[X | Y] = κ*(α) Y` a.e. under `centeredBivariateGaussianMeasure`. -/
theorem condExp_sourceX_linearEncoder_ae {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) :
    (centeredBivariateGaussianMeasure σ_X r ρ)[sourceX | MeasurableSpace.comap
      (transmittedMessage (linearEncoder α) sourceX sourceTheta) inferInstance]
      =ᵐ[centeredBivariateGaussianMeasure σ_X r ρ] decoderAction (linearEncoder α)
        (linearDecoder (optimalKappa σ_X (σ_X * r) ρ α)) sourceX sourceTheta := by
  filter_upwards [condExp_eq_const_mul_transmittedMessage_ae measurable_sourceX
    (integrable_sourceX σ_X r ρ) (integral_sourceX σ_X r ρ)
    (indepFun_sub_optimalKappa_transmittedMessage hσ hρ₁ hρ₂ α)] with ω hω; simpa using hω

/-- Conditional expectation `𝔼[θ | Y] = ν*(α) Y` a.e. under `centeredBivariateGaussianMeasure`. -/
theorem condExp_sourceTheta_linearEncoder_ae {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) :
    (centeredBivariateGaussianMeasure σ_X r ρ)[sourceTheta | MeasurableSpace.comap
      (transmittedMessage (linearEncoder α) sourceX sourceTheta) inferInstance]
      =ᵐ[centeredBivariateGaussianMeasure σ_X r ρ] eavesdropperEstimate (linearEncoder α)
        (linearEavesdropper (optimalNu σ_X (σ_X * r) ρ α)) sourceX sourceTheta := by
  filter_upwards [condExp_eq_const_mul_transmittedMessage_ae measurable_sourceTheta
    (integrable_sourceTheta σ_X r ρ) (integral_sourceTheta σ_X r ρ)
    (indepFun_sub_optimalNu_transmittedMessage hσ hρ₁ hρ₂ α)] with ω hω; simpa using hω

private lemma integral_sub_condExp_sq_le_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z Y : Ω → ℝ} (hYm : Measurable Y) (hZ : MemLp Z 2 μ) {g ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (hψ_lp : MemLp (ψ ∘ Y) 2 μ)
    (hce : μ[Z | MeasurableSpace.comap Y inferInstance] =ᵐ[μ] g ∘ Y) :
    ∫ ω, (Z ω - (g ∘ Y) ω) ^ 2 ∂μ ≤ ∫ ω, (Z ω - (ψ ∘ Y) ω) ^ 2 ∂μ := by
  rw [integral_congr_ae (by filter_upwards [hce] with ω hω; rw [← hω])]
  exact integral_sub_condExp_sq_le hYm.comap_le hZ
    ((hψ.comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable) hψ_lp

private lemma integral_sub_sq_eq_comp_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z Y : Ω → ℝ} (hYm : Measurable Y) (hZ : MemLp Z 2 μ) {g ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (hψ_lp : MemLp (ψ ∘ Y) 2 μ)
    (hce : μ[Z | MeasurableSpace.comap Y inferInstance] =ᵐ[μ] g ∘ Y) :
    ∫ ω, (Z ω - (ψ ∘ Y) ω) ^ 2 ∂μ = ∫ ω, (Z ω - (g ∘ Y) ω) ^ 2 ∂μ ↔
      ψ ∘ Y =ᵐ[μ] g ∘ Y := by
  have hEq : ∫ ω, (Z ω - (g ∘ Y) ω) ^ 2 ∂μ =
      ∫ ω, (Z ω - μ[Z | MeasurableSpace.comap Y inferInstance] ω) ^ 2 ∂μ :=
    integral_congr_ae (by filter_upwards [hce] with ω hω; rw [← hω])
  rw [hEq, integral_sub_sq_eq_condExp_iff hYm.comap_le hZ
    ((hψ.comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable) hψ_lp]
  exact ⟨fun h ↦ h.trans hce, fun h ↦ h.trans hce.symm⟩

/-- Unrestricted `L²` optimality of `linearDecoder (optimalKappa ...)` among measurable `φ`. -/
theorem decoderDistortion_centeredBivariateGaussian_optimalKappa_le_measurable {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_lp : MemLp (decoderAction (linearEncoder α) φ sourceX sourceTheta) 2
      (centeredBivariateGaussianMeasure σ_X r ρ)) :
    decoderDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceX (decoderAction
      (linearEncoder α) (linearDecoder (optimalKappa σ_X (σ_X * r) ρ α)) sourceX sourceTheta) ≤
      decoderDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceX
        (decoderAction (linearEncoder α) φ sourceX sourceTheta) := by
  have hce := condExp_sourceX_linearEncoder_ae (r := r) hσ hρ₁ hρ₂ α
  simp only [decoderDistortion_def, decoderAction_eq_comp] at hφ_lp hce ⊢
  exact integral_sub_condExp_sq_le_comp (measurable_transmittedMessage_linearEncoder α)
    (memLp_sourceX_two σ_X r ρ) hφ_meas hφ_lp hce

/-- Almost-everywhere uniqueness of `linearDecoder (optimalKappa ...)` among measurable `φ`. -/
theorem decoderDistortion_centeredBivariateGaussian_eq_optimalKappa_iff_measurable {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_lp : MemLp (decoderAction (linearEncoder α) φ sourceX sourceTheta) 2
      (centeredBivariateGaussianMeasure σ_X r ρ)) :
    decoderDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceX
      (decoderAction (linearEncoder α) φ sourceX sourceTheta) = decoderDistortion
      (centeredBivariateGaussianMeasure σ_X r ρ) sourceX (decoderAction (linearEncoder α)
      (linearDecoder (optimalKappa σ_X (σ_X * r) ρ α)) sourceX sourceTheta) ↔ decoderAction
      (linearEncoder α) φ sourceX sourceTheta =ᵐ[centeredBivariateGaussianMeasure σ_X r ρ]
      decoderAction (linearEncoder α) (linearDecoder (optimalKappa σ_X (σ_X * r) ρ α))
      sourceX sourceTheta := by
  have hce := condExp_sourceX_linearEncoder_ae (r := r) hσ hρ₁ hρ₂ α
  simp only [decoderDistortion_def, decoderAction_eq_comp] at hφ_lp hce ⊢
  exact integral_sub_sq_eq_comp_iff (measurable_transmittedMessage_linearEncoder α)
    (memLp_sourceX_two σ_X r ρ) hφ_meas hφ_lp hce

/-- Unrestricted `L²` optimality of `linearEavesdropper (optimalNu ...)` among measurable `γ`. -/
theorem eavesdropperDistortion_centeredBivariateGaussian_optimalNu_le_measurable {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) {γ : ℝ → ℝ} (hγ_meas : Measurable γ)
    (hγ_lp : MemLp (eavesdropperEstimate (linearEncoder α) γ sourceX sourceTheta) 2
      (centeredBivariateGaussianMeasure σ_X r ρ)) :
    eavesdropperDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceTheta
      (eavesdropperEstimate (linearEncoder α) (linearEavesdropper (optimalNu σ_X (σ_X * r) ρ α))
      sourceX sourceTheta) ≤ eavesdropperDistortion (centeredBivariateGaussianMeasure σ_X r ρ)
      sourceTheta (eavesdropperEstimate (linearEncoder α) γ sourceX sourceTheta) := by
  have hce := condExp_sourceTheta_linearEncoder_ae (r := r) hσ hρ₁ hρ₂ α
  simp only [eavesdropperDistortion_def, eavesdropperEstimate_eq_comp] at hγ_lp hce ⊢
  exact integral_sub_condExp_sq_le_comp (measurable_transmittedMessage_linearEncoder α)
    (memLp_sourceTheta_two σ_X r ρ) hγ_meas hγ_lp hce

/-- Almost-everywhere uniqueness of `linearEavesdropper (optimalNu ...)` among measurable `γ`. -/
theorem eavesdropperDistortion_centeredBivariateGaussian_eq_optimalNu_iff_measurable {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) {γ : ℝ → ℝ} (hγ_meas : Measurable γ)
    (hγ_lp : MemLp (eavesdropperEstimate (linearEncoder α) γ sourceX sourceTheta) 2
      (centeredBivariateGaussianMeasure σ_X r ρ)) :
    eavesdropperDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceTheta
      (eavesdropperEstimate (linearEncoder α) γ sourceX sourceTheta) =
      eavesdropperDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceTheta
        (eavesdropperEstimate (linearEncoder α)
          (linearEavesdropper (optimalNu σ_X (σ_X * r) ρ α)) sourceX sourceTheta) ↔
      eavesdropperEstimate (linearEncoder α) γ sourceX sourceTheta
        =ᵐ[centeredBivariateGaussianMeasure σ_X r ρ]
        eavesdropperEstimate (linearEncoder α)
          (linearEavesdropper (optimalNu σ_X (σ_X * r) ρ α)) sourceX sourceTheta := by
  have hce := condExp_sourceTheta_linearEncoder_ae (r := r) hσ hρ₁ hρ₂ α
  simp only [eavesdropperDistortion_def, eavesdropperEstimate_eq_comp] at hγ_lp hce ⊢
  exact integral_sub_sq_eq_comp_iff (measurable_transmittedMessage_linearEncoder α)
    (memLp_sourceTheta_two σ_X r ρ) hγ_meas hγ_lp hce

end LinearMMSEBestResponses

/-! ### Equilibrium Distortions, Decomposition of `J(α)`, and Global Optimality -/

section OptimalLinearEncoder

/-- Equilibrium decoder distortion `D_D(α) = 𝔼[(X - κ*(α) Y)²]` at `κ*(α)`. -/
noncomputable def linearDecoderDistortion (σ_X σ_θ ρ α : ℝ) : ℝ :=
  linearDecoderDistortionGain σ_X σ_θ ρ α (optimalKappa σ_X σ_θ ρ α)

theorem linearDecoderDistortion_def (σ_X σ_θ ρ α : ℝ) : linearDecoderDistortion σ_X σ_θ ρ α =
    linearDecoderDistortionGain σ_X σ_θ ρ α (optimalKappa σ_X σ_θ ρ α) := by rfl

/-- Equilibrium eavesdropper distortion `D_θ(α) = 𝔼[(θ - ν*(α) Y)²]` at `ν*(α)`. -/
noncomputable def linearEavesdropperDistortion (σ_X σ_θ ρ α : ℝ) : ℝ :=
  linearEavesdropperDistortionGain σ_X σ_θ ρ α (optimalNu σ_X σ_θ ρ α)

theorem linearEavesdropperDistortion_def (σ_X σ_θ ρ α : ℝ) :
    linearEavesdropperDistortion σ_X σ_θ ρ α =
      linearEavesdropperDistortionGain σ_X σ_θ ρ α (optimalNu σ_X σ_θ ρ α) := by rfl

/-- Equilibrium encoder persuasion MSE `D_E(α) = 𝔼[(X + θ - κ*(α) Y)²]` at `κ*(α)`. -/
noncomputable def linearEncoderMSE (σ_X σ_θ ρ α : ℝ) : ℝ :=
  linearEncoderMSEGain σ_X σ_θ ρ α (optimalKappa σ_X σ_θ ρ α)

theorem linearEncoderMSE_def (σ_X σ_θ ρ α : ℝ) : linearEncoderMSE σ_X σ_θ ρ α =
    linearEncoderMSEGain σ_X σ_θ ρ α (optimalKappa σ_X σ_θ ρ α) := by rfl

/-- Encoder Lagrangian objective `J(α) = D_E(α) - λ D_θ(α)` at `κ*(α)` and `ν*(α)`. -/
noncomputable def objectiveJ (σ_X σ_θ ρ lam α : ℝ) : ℝ :=
  linearEncoderMSE σ_X σ_θ ρ α - lam * linearEavesdropperDistortion σ_X σ_θ ρ α

theorem objectiveJ_def (σ_X σ_θ ρ lam α : ℝ) : objectiveJ σ_X σ_θ ρ lam α =
    linearEncoderMSE σ_X σ_θ ρ α - lam * linearEavesdropperDistortion σ_X σ_θ ρ α := by rfl

/-- `decoderDistortion` at `optimalKappa` equals `linearDecoderDistortion σ_X (σ_X * r) ρ α`. -/
theorem decoderDistortion_centeredBivariateGaussian_eq_linearDecoderDistortion {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (α : ℝ) :
    decoderDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceX
      (decoderAction (linearEncoder α)
        (linearDecoder (optimalKappa σ_X (σ_X * r) ρ α)) sourceX sourceTheta) =
      linearDecoderDistortion σ_X (σ_X * r) ρ α :=
  decoderDistortion_centeredBivariateGaussian_linear hρ₁ hρ₂ α (optimalKappa σ_X (σ_X * r) ρ α)

/-- `eavesdropperDistortion` at `optimalNu` equals `linearEavesdropperDistortion`. -/
theorem eavesdropperDistortion_centeredBivariateGaussian_eq_linearEavesdropperDistortion
    {σ_X r ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (α : ℝ) :
    eavesdropperDistortion (centeredBivariateGaussianMeasure σ_X r ρ) sourceTheta
      (eavesdropperEstimate (linearEncoder α)
        (linearEavesdropper (optimalNu σ_X (σ_X * r) ρ α)) sourceX sourceTheta) =
      linearEavesdropperDistortion σ_X (σ_X * r) ρ α :=
  eavesdropperDistortion_centeredBivariateGaussian_linear hρ₁ hρ₂ α (optimalNu σ_X (σ_X * r) ρ α)

private lemma mmseGiven_finOne_eq_integral {σ_X r ρ α : ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_int : Integrable f (centeredBivariateGaussianMeasure σ_X r ρ))
    (hce : (centeredBivariateGaussianMeasure σ_X r ρ)[f | MeasurableSpace.comap
        (transmittedMessage (linearEncoder α) sourceX sourceTheta) inferInstance]
      =ᵐ[centeredBivariateGaussianMeasure σ_X r ρ] g) :
    ProbabilityTheory.mmseGiven (centeredBivariateGaussianMeasure σ_X r ρ)
      (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f ω))
      (transmittedMessage (linearEncoder α) sourceX sourceTheta) =
      ∫ ω, (f ω - g ω) ^ 2 ∂(centeredBivariateGaussianMeasure σ_X r ρ) := by
  let μ := centeredBivariateGaussianMeasure σ_X r ρ
  let m := MeasurableSpace.comap (transmittedMessage (linearEncoder α) sourceX sourceTheta)
    inferInstance
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
  have hcomm : e ∘ μ[f | m] =ᵐ[μ] μ[fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f ω) | m] := by
    simpa only [show e ∘ f = fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f ω) by ext ω i; simp [e]]
      using e.comp_condExp_comm (m := m) hf_int
  rw [ProbabilityTheory.mmseGiven_def, ProbabilityTheory.mmse_def]; norm_num
  refine integral_congr_ae ?_; filter_upwards [hcomm, hce] with ω h1 h2
  rw [show WithLp.toLp 2 (fun _ : Fin 1 ↦ f ω) - μ[fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ f ω) |
      m] ω = WithLp.toLp 2 (fun _ : Fin 1 ↦ f ω - g ω) by
    rw [← h1, Function.comp_apply, h2]; ext i; simp [e], PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- `mmseGiven` of `sourceX` given `Y = X + α θ` equals `linearDecoderDistortion`. -/
theorem mmseGiven_centeredBivariateGaussian_sourceX_linearEncoder {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) :
    ProbabilityTheory.mmseGiven (centeredBivariateGaussianMeasure σ_X r ρ)
      (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ sourceX ω))
      (transmittedMessage (linearEncoder α) sourceX sourceTheta) =
      linearDecoderDistortion σ_X (σ_X * r) ρ α := by
  rw [mmseGiven_finOne_eq_integral (integrable_sourceX σ_X r ρ)
    (condExp_sourceX_linearEncoder_ae hσ hρ₁ hρ₂ α), ← decoderDistortion_def]
  exact decoderDistortion_centeredBivariateGaussian_eq_linearDecoderDistortion
    (le_of_lt hρ₁) (le_of_lt hρ₂) α

/-- `mmseGiven` of `sourceTheta` given `Y = X + α θ` equals `linearEavesdropperDistortion`. -/
theorem mmseGiven_centeredBivariateGaussian_sourceTheta_linearEncoder {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) :
    ProbabilityTheory.mmseGiven (centeredBivariateGaussianMeasure σ_X r ρ)
      (fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ sourceTheta ω))
      (transmittedMessage (linearEncoder α) sourceX sourceTheta) =
      linearEavesdropperDistortion σ_X (σ_X * r) ρ α := by
  rw [mmseGiven_finOne_eq_integral (integrable_sourceTheta σ_X r ρ)
    (condExp_sourceTheta_linearEncoder_ae hσ hρ₁ hρ₂ α), ← eavesdropperDistortion_def]
  exact eavesdropperDistortion_centeredBivariateGaussian_eq_linearEavesdropperDistortion
    (le_of_lt hρ₁) (le_of_lt hρ₂) α

/-- `encoderMSE` at `optimalKappa` equals `linearEncoderMSE σ_X (σ_X * r) ρ α`. -/
theorem encoderMSE_centeredBivariateGaussian_eq_linearEncoderMSE {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (α : ℝ) :
    encoderMSE (centeredBivariateGaussianMeasure σ_X r ρ) sourceX sourceTheta
      (decoderAction (linearEncoder α)
        (linearDecoder (optimalKappa σ_X (σ_X * r) ρ α)) sourceX sourceTheta) =
      linearEncoderMSE σ_X (σ_X * r) ρ α :=
  encoderMSE_centeredBivariateGaussian_linear hρ₁ hρ₂ α (optimalKappa σ_X (σ_X * r) ρ α)

/-- `encoderLagrangian` at `optimalKappa` and `optimalNu` equals `objectiveJ`. -/
theorem encoderLagrangian_centeredBivariateGaussian_eq_objectiveJ {σ_X r ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (lam α : ℝ) :
    encoderLagrangian (centeredBivariateGaussianMeasure σ_X r ρ) sourceX sourceTheta
      (decoderAction (linearEncoder α)
        (linearDecoder (optimalKappa σ_X (σ_X * r) ρ α)) sourceX sourceTheta)
      (eavesdropperEstimate (linearEncoder α)
        (linearEavesdropper (optimalNu σ_X (σ_X * r) ρ α)) sourceX sourceTheta) lam =
      objectiveJ σ_X (σ_X * r) ρ lam α := by
  rw [encoderLagrangian_def, objectiveJ_def,
    encoderMSE_centeredBivariateGaussian_eq_linearEncoderMSE hρ₁ hρ₂,
    eavesdropperDistortion_centeredBivariateGaussian_eq_linearEavesdropperDistortion hρ₁ hρ₂]

/-- Closed-form rational expression `D_D(α) = (1 - ρ²) σ_X² α² σ_θ² / v(α)` when `v(α) ≠ 0`. -/
theorem linearDecoderDistortion_eq_div {σ_X σ_θ ρ α : ℝ} (hv : varianceMsg σ_X σ_θ ρ α ≠ 0) :
    linearDecoderDistortion σ_X σ_θ ρ α =
      (1 - ρ ^ 2) * σ_X ^ 2 * α ^ 2 * σ_θ ^ 2 / varianceMsg σ_X σ_θ ρ α := by
  unfold linearDecoderDistortion linearDecoderDistortionGain optimalKappa
  field_simp [hv]; unfold covXMsg varianceMsg; ring

/-- Closed-form rational expression `D_θ(α) = (1 - ρ²) σ_X² σ_θ² / v(α)` when `v(α) ≠ 0`. -/
theorem linearEavesdropperDistortion_eq_div {σ_X σ_θ ρ α : ℝ} (hv : varianceMsg σ_X σ_θ ρ α ≠ 0) :
    linearEavesdropperDistortion σ_X σ_θ ρ α =
      (1 - ρ ^ 2) * σ_X ^ 2 * σ_θ ^ 2 / varianceMsg σ_X σ_θ ρ α := by
  unfold linearEavesdropperDistortion linearEavesdropperDistortionGain optimalNu
  field_simp [hv]; unfold covThetaMsg varianceMsg; ring

/-- Numerator polynomial `P(α) = c_x(α)² - 2 c_x(α) c_{x+θ}(α) + λ c_s(α)²` in `J(α)`. -/
def polyP (σ_X σ_θ ρ lam α : ℝ) : ℝ :=
  (covXMsg σ_X σ_θ ρ α) ^ 2 - 2 * covXMsg σ_X σ_θ ρ α * covSumMsg σ_X σ_θ ρ α +
    lam * (covThetaMsg σ_X σ_θ ρ α) ^ 2

theorem polyP_def (σ_X σ_θ ρ lam α : ℝ) :
    polyP σ_X σ_θ ρ lam α = (covXMsg σ_X σ_θ ρ α) ^ 2 -
      2 * covXMsg σ_X σ_θ ρ α * covSumMsg σ_X σ_θ ρ α +
      lam * (covThetaMsg σ_X σ_θ ρ α) ^ 2 := by rfl

/-- Decomposition `J(α) = (σ_X² + (1 - λ) σ_θ² + 2 ρ σ_X σ_θ) + P(α) / v(α)` when `v(α) ≠ 0`. -/
theorem objectiveJ_eq_const_add_polyP_div {σ_X σ_θ ρ lam α : ℝ}
    (hv : varianceMsg σ_X σ_θ ρ α ≠ 0) :
    objectiveJ σ_X σ_θ ρ lam α = (σ_X ^ 2 + (1 - lam) * σ_θ ^ 2 + 2 * ρ * σ_X * σ_θ) +
      polyP σ_X σ_θ ρ lam α / varianceMsg σ_X σ_θ ρ α := by
  unfold objectiveJ linearEncoderMSE linearEncoderMSEGain linearEavesdropperDistortion
    linearEavesdropperDistortionGain optimalKappa optimalNu polyP; field_simp [hv]; ring

/-- Rayleigh representation `J(α) = σ_θ² - (1 - ρ²) σ_X² σ_θ² (λ + 2 α - α²) / v(α)`. -/
theorem objectiveJ_eq_sub_div {σ_X σ_θ ρ lam α : ℝ} (hv : varianceMsg σ_X σ_θ ρ α ≠ 0) :
    objectiveJ σ_X σ_θ ρ lam α = σ_θ ^ 2 -
      (1 - ρ ^ 2) * σ_X ^ 2 * σ_θ ^ 2 * (lam + 2 * α - α ^ 2) / varianceMsg σ_X σ_θ ρ α := by
  rw [objectiveJ_eq_const_add_polyP_div hv]; field_simp [hv]
  unfold polyP covXMsg covThetaMsg covSumMsg varianceMsg; ring

/-- Normalized Rayleigh quotient `J(α) = (σ_X r)² (1 - (1 - ρ²) (λ + 2 α - α²) / q(α))`. -/
theorem objectiveJ_eq_one_sub_rayleigh {σ_X r ρ α : ℝ} (hσ : σ_X ≠ 0)
    (hq : 1 + 2 * ρ * r * α + r ^ 2 * α ^ 2 ≠ 0) (lam : ℝ) :
    objectiveJ σ_X (σ_X * r) ρ lam α = (σ_X * r) ^ 2 *
      (1 - (1 - ρ ^ 2) * ((lam + 2 * α - α ^ 2) / (1 + 2 * ρ * r * α + r ^ 2 * α ^ 2))) := by
  have hv : varianceMsg σ_X (σ_X * r) ρ α ≠ 0 := by rw [varianceMsg_scale]; positivity
  rw [objectiveJ_eq_sub_div hv, varianceMsg_scale]; field_simp [pow_ne_zero 2 hσ, hq]

/-- Quadratic `r (ρ + r) α² + (1 + λ r²) α + (λ ρ r - 1)` for critical points of `J`. -/
def alphaQuadratic (r ρ lam α : ℝ) : ℝ :=
  r * (ρ + r) * α ^ 2 + (1 + lam * r ^ 2) * α + (lam * ρ * r - 1)

theorem alphaQuadratic_def (r ρ lam α : ℝ) : alphaQuadratic r ρ lam α =
    r * (ρ + r) * α ^ 2 + (1 + lam * r ^ 2) * α + (lam * ρ * r - 1) := by rfl

/-- Discriminant `(1 + λ r²)² - 4 r (ρ + r) (λ ρ r - 1)` of `alphaQuadratic`. -/
def alphaDiscriminant (r ρ lam : ℝ) : ℝ :=
  (1 + lam * r ^ 2) ^ 2 - 4 * r * (ρ + r) * (lam * ρ * r - 1)

theorem alphaDiscriminant_def (r ρ lam : ℝ) : alphaDiscriminant r ρ lam =
    (1 + lam * r ^ 2) ^ 2 - 4 * r * (ρ + r) * (lam * ρ * r - 1) := by rfl

@[simp] theorem alphaDiscriminant_rho_zero (r lam : ℝ) :
    alphaDiscriminant r 0 lam = (1 + lam * r ^ 2) ^ 2 + 4 * r ^ 2 := by
  unfold alphaDiscriminant; ring

/-- Sum-of-squares decomposition `Δ = (λ r² + 1 - 2 ρ (ρ + r))² + 4 (1 - ρ²) (ρ + r)²`. -/
theorem alphaDiscriminant_eq_add_sq (r ρ lam : ℝ) :
    alphaDiscriminant r ρ lam =
      (lam * r ^ 2 + 1 - 2 * ρ * (ρ + r)) ^ 2 + 4 * (1 - ρ ^ 2) * (ρ + r) ^ 2 := by
  unfold alphaDiscriminant; ring

/-- For any `ρ ∈ [-1, 1]`, `alphaDiscriminant r ρ lam` is non-negative. -/
theorem alphaDiscriminant_nonneg {r ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (lam : ℝ) :
    0 ≤ alphaDiscriminant r ρ lam := by
  rw [alphaDiscriminant_eq_add_sq]
  exact add_nonneg (sq_nonneg _) (by have h1 : 0 ≤ 1 - ρ ^ 2 := by { nlinarith }; positivity)

/-- For `ρ ∈ (-1, 1)` and `ρ + r ≠ 0`, `alphaDiscriminant r ρ lam` is strictly positive. -/
theorem alphaDiscriminant_pos {r ρ : ℝ} (lam : ℝ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hrρ : ρ + r ≠ 0) : 0 < alphaDiscriminant r ρ lam := by
  rw [alphaDiscriminant_eq_add_sq]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (by have h1 : 0 < 1 - ρ ^ 2 := by { nlinarith }; have := sq_pos_of_ne_zero hrρ; positivity)

/-- Optimal linear encoder parameter
`α* = (-(1 + λ r²) + √((1 + λ r²)² - 4 r (ρ + r) (λ ρ r - 1))) / (2 r (ρ + r))`. -/
noncomputable def optimalAlpha (r ρ lam : ℝ) : ℝ :=
  (-(1 + lam * r ^ 2) + √(alphaDiscriminant r ρ lam)) / (2 * r * (ρ + r))

theorem optimalAlpha_def (r ρ lam : ℝ) : optimalAlpha r ρ lam =
    (-(1 + lam * r ^ 2) + √(alphaDiscriminant r ρ lam)) / (2 * r * (ρ + r)) := by rfl

/-- Companion minus-branch root `α⁻ = (-(1 + λ r²) - √Δ) / (2 r (ρ + r))` of `alphaQuadratic`. -/
noncomputable def minusRootAlpha (r ρ lam : ℝ) : ℝ :=
  (-(1 + lam * r ^ 2) - √(alphaDiscriminant r ρ lam)) / (2 * r * (ρ + r))

theorem minusRootAlpha_def (r ρ lam : ℝ) : minusRootAlpha r ρ lam =
    (-(1 + lam * r ^ 2) - √(alphaDiscriminant r ρ lam)) / (2 * r * (ρ + r)) := by rfl

/-- Second-order factor at `optimalAlpha`: `2 r (ρ + r) α* + (1 + λ r²) = √Δ ≥ 0`. -/
theorem second_order_factor_optimalAlpha {r ρ lam : ℝ} (hr : r ≠ 0) (hrρ : ρ + r ≠ 0) :
    2 * r * (ρ + r) * optimalAlpha r ρ lam + (1 + lam * r ^ 2) =
      √(alphaDiscriminant r ρ lam) := by
  unfold optimalAlpha
  rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero hr) hrρ)]; ring

/-- Second-order factor at `minusRootAlpha`: `2 r (ρ + r) α⁻ + (1 + λ r²) = -√Δ ≤ 0`. -/
theorem second_order_factor_minusRootAlpha {r ρ lam : ℝ} (hr : r ≠ 0) (hrρ : ρ + r ≠ 0) :
    2 * r * (ρ + r) * minusRootAlpha r ρ lam + (1 + lam * r ^ 2) =
      -√(alphaDiscriminant r ρ lam) := by
  unfold minusRootAlpha
  rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero hr) hrρ)]; ring

/-- At `minusRootAlpha`, the second-order factor `2 r (ρ + r) α⁻ + (1 + λ r²)` is negative. -/
theorem second_order_factor_minusRootAlpha_neg {r ρ lam : ℝ} (hr : r ≠ 0)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) :
    2 * r * (ρ + r) * minusRootAlpha r ρ lam + (1 + lam * r ^ 2) < 0 := by
  rw [second_order_factor_minusRootAlpha hr hrρ]
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (alphaDiscriminant_pos lam hρ₁ hρ₂ hrρ))

/-- `optimalAlpha r ρ lam` is a root of `alphaQuadratic r ρ lam`. -/
theorem alphaQuadratic_optimalAlpha {r ρ lam : ℝ} (hr : r ≠ 0) (hrρ : ρ + r ≠ 0)
    (hΔ : 0 ≤ alphaDiscriminant r ρ lam) :
    alphaQuadratic r ρ lam (optimalAlpha r ρ lam) = 0 := by
  have hmul : 4 * r * (ρ + r) * alphaQuadratic r ρ lam (optimalAlpha r ρ lam) =
      (2 * r * (ρ + r) * optimalAlpha r ρ lam + (1 + lam * r ^ 2)) ^ 2 -
        alphaDiscriminant r ρ lam := by unfold alphaQuadratic alphaDiscriminant; ring
  rw [second_order_factor_optimalAlpha hr hrρ, Real.sq_sqrt hΔ, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hr) hrρ)

/-- `minusRootAlpha r ρ lam` is the second root of `alphaQuadratic r ρ lam`. -/
theorem alphaQuadratic_minusRootAlpha {r ρ lam : ℝ} (hr : r ≠ 0) (hrρ : ρ + r ≠ 0)
    (hΔ : 0 ≤ alphaDiscriminant r ρ lam) :
    alphaQuadratic r ρ lam (minusRootAlpha r ρ lam) = 0 := by
  have hmul : 4 * r * (ρ + r) * alphaQuadratic r ρ lam (minusRootAlpha r ρ lam) =
      (2 * r * (ρ + r) * minusRootAlpha r ρ lam + (1 + lam * r ^ 2)) ^ 2 -
        alphaDiscriminant r ρ lam := by unfold alphaQuadratic alphaDiscriminant; ring
  rw [second_order_factor_minusRootAlpha hr hrρ, neg_sq, Real.sq_sqrt hΔ, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hr) hrρ)

private lemma hasDerivAt_varianceMsg (σ_X r ρ α : ℝ) :
    HasDerivAt (varianceMsg σ_X (σ_X * r) ρ)
      (2 * ρ * σ_X * (σ_X * r) + 2 * α * (σ_X * r) ^ 2) α := by
  rw [show varianceMsg σ_X (σ_X * r) ρ = fun x ↦ σ_X ^ 2 + 2 * x * ρ * σ_X * (σ_X * r) +
      x ^ 2 * (σ_X * r) ^ 2 by ext x; rw [varianceMsg_def]]
  convert ((hasDerivAt_const α (σ_X ^ 2)).fun_add (((((hasDerivAt_id' α).const_mul 2).mul_const
    ρ).mul_const σ_X).mul_const (σ_X * r))).fun_add
    ((hasDerivAt_pow 2 α).mul_const ((σ_X * r) ^ 2)) using 1; ring

/-- Exact derivative `J'(α) = 2 σ_X⁶ r² (1 - ρ²) alphaQuadratic(r, ρ, λ, α) / v(α)²`. -/
theorem hasDerivAt_objectiveJ {σ_X r ρ : ℝ} (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (lam α : ℝ) : HasDerivAt (objectiveJ σ_X (σ_X * r) ρ lam)
      (2 * σ_X ^ 6 * r ^ 2 * (1 - ρ ^ 2) * alphaQuadratic r ρ lam α /
        (varianceMsg σ_X (σ_X * r) ρ α) ^ 2) α := by
  rw [show objectiveJ σ_X (σ_X * r) ρ lam = fun x ↦ (σ_X * r) ^ 2 - (1 - ρ ^ 2) * σ_X ^ 2 *
      (σ_X * r) ^ 2 * (lam + 2 * x - x ^ 2) / varianceMsg σ_X (σ_X * r) ρ x by
    ext x; exact objectiveJ_eq_sub_div (varianceMsg_ne_zero hσ hρ₁ hρ₂ x)]
  have hpoly := ((hasDerivAt_const α lam).fun_add ((hasDerivAt_id' α).const_mul 2)).fun_sub
    (hasDerivAt_pow 2 α)
  convert (hasDerivAt_const α ((σ_X * r) ^ 2)).fun_sub
    ((hpoly.const_mul ((1 - ρ ^ 2) * σ_X ^ 2 * (σ_X * r) ^ 2)).fun_div
      (hasDerivAt_varianceMsg σ_X r ρ α) (varianceMsg_ne_zero hσ hρ₁ hρ₂ α)) using 1
  rw [varianceMsg_def, alphaQuadratic_def]; ring

/-- Stationary point characterization: `J'(α) = 0 ↔ alphaQuadratic r ρ lam α = 0`. -/
theorem deriv_objectiveJ_eq_zero_iff {σ_X r ρ : ℝ} (hσ : 0 < σ_X) (hr : 0 < r)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (lam α : ℝ) :
    deriv (objectiveJ σ_X (σ_X * r) ρ lam) α = 0 ↔ alphaQuadratic r ρ lam α = 0 := by
  rw [(hasDerivAt_objectiveJ hσ hρ₁ hρ₂ lam α).deriv, div_eq_zero_iff, mul_eq_zero]
  have hv2 := pow_ne_zero 2 (varianceMsg_ne_zero (σ_θ := σ_X * r) hσ hρ₁ hρ₂ α)
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  simp [hv2, show 2 * σ_X ^ 6 * r ^ 2 * (1 - ρ ^ 2) ≠ 0 by positivity]

/-- Exact identity `J(α) - J(α*) = (σ_X r)² (1 - ρ²) √Δ (α - α*)² / (q(α*) q(α))`. -/
theorem objectiveJ_sub_objectiveJ_optimalAlpha {σ_X r ρ : ℝ} (hσ : 0 < σ_X) (hr : 0 < r)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) (lam α : ℝ) :
    objectiveJ σ_X (σ_X * r) ρ lam α - objectiveJ σ_X (σ_X * r) ρ lam (optimalAlpha r ρ lam) =
      (σ_X * r) ^ 2 * (1 - ρ ^ 2) * √(alphaDiscriminant r ρ lam) *
        (α - optimalAlpha r ρ lam) ^ 2 /
        ((1 + 2 * ρ * r * optimalAlpha r ρ lam + r ^ 2 * (optimalAlpha r ρ lam) ^ 2) *
          (1 + 2 * ρ * r * α + r ^ 2 * α ^ 2)) := by
  set α₀ := optimalAlpha r ρ lam
  have hq := one_add_two_mul_rho_mul_r_pos hρ₁ hρ₂ (r := r) α
  have hq₀ := one_add_two_mul_rho_mul_r_pos hρ₁ hρ₂ (r := r) α₀
  have hΔ := alphaDiscriminant_nonneg (r := r) (le_of_lt hρ₁) (le_of_lt hρ₂) lam
  have hpoly : (lam + 2 * α₀ - α₀ ^ 2) * (1 + 2 * ρ * r * α + r ^ 2 * α ^ 2) -
        (1 + 2 * ρ * r * α₀ + r ^ 2 * α₀ ^ 2) * (lam + 2 * α - α ^ 2) =
      √(alphaDiscriminant r ρ lam) * (α - α₀) ^ 2 := by
    have hq0 : alphaQuadratic r ρ lam α₀ = 0 := alphaQuadratic_optimalAlpha (ne_of_gt hr) hrρ hΔ
    have hf0 : 2 * r * (ρ + r) * α₀ + (1 + lam * r ^ 2) = √(alphaDiscriminant r ρ lam) :=
      second_order_factor_optimalAlpha (ne_of_gt hr) hrρ
    rw [alphaQuadratic_def] at hq0; linear_combination 2 * (α - α₀) * hq0 + (α - α₀) ^ 2 * hf0
  rw [objectiveJ_eq_one_sub_rayleigh (ne_of_gt hσ) (ne_of_gt hq) lam,
    objectiveJ_eq_one_sub_rayleigh (ne_of_gt hσ) (ne_of_gt hq₀) lam]
  linear_combination (σ_X * r) ^ 2 * (1 - ρ ^ 2) * (div_sub_div (lam + 2 * α₀ - α₀ ^ 2)
      (lam + 2 * α - α ^ 2) (ne_of_gt hq₀) (ne_of_gt hq)) + ((σ_X * r) ^ 2 * (1 - ρ ^ 2) /
      ((1 + 2 * ρ * r * α₀ + r ^ 2 * α₀ ^ 2) * (1 + 2 * ρ * r * α + r ^ 2 * α ^ 2))) * hpoly

/-- Global optimality of `optimalAlpha`: `J(α*) ≤ J(α)` for all `α ∈ ℝ`. -/
theorem objectiveJ_optimalAlpha_le {σ_X r ρ : ℝ} (hσ : 0 < σ_X) (hr : 0 < r)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) (lam α : ℝ) :
    objectiveJ σ_X (σ_X * r) ρ lam (optimalAlpha r ρ lam) ≤
      objectiveJ σ_X (σ_X * r) ρ lam α := by
  have hq := one_add_two_mul_rho_mul_r_pos hρ₁ hρ₂ (r := r) α
  have hq₀ := one_add_two_mul_rho_mul_r_pos hρ₁ hρ₂ (r := r) (optimalAlpha r ρ lam)
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  rw [← sub_nonneg, objectiveJ_sub_objectiveJ_optimalAlpha hσ hr hρ₁ hρ₂ hrρ lam α]; positivity

/-- Uniqueness of the optimal linear encoder parameter: `J(α) = J(α*) ↔ α = α*`. -/
theorem objectiveJ_eq_objectiveJ_optimalAlpha_iff {σ_X r ρ : ℝ} (hσ : 0 < σ_X) (hr : 0 < r)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0) (lam α : ℝ) :
    objectiveJ σ_X (σ_X * r) ρ lam α =
      objectiveJ σ_X (σ_X * r) ρ lam (optimalAlpha r ρ lam) ↔ α = optimalAlpha r ρ lam := by
  have hq := one_add_two_mul_rho_mul_r_pos hρ₁ hρ₂ (r := r) α
  have hq₀ := one_add_two_mul_rho_mul_r_pos hρ₁ hρ₂ (r := r) (optimalAlpha r ρ lam)
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsqrt := Real.sqrt_pos.mpr (alphaDiscriminant_pos lam hρ₁ hρ₂ hrρ)
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq]⟩
  have hdiff := objectiveJ_sub_objectiveJ_optimalAlpha hσ hr hρ₁ hρ₂ hrρ lam α
  rw [sub_eq_zero.mpr hEq] at hdiff
  have hnum := (div_eq_zero_iff.mp hdiff.symm).resolve_right (ne_of_gt (mul_pos hq₀ hq))
  linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum).resolve_left (by positivity))]

/-- Measure-theoretic global optimality of `optimalAlpha` for `encoderLagrangian`. -/
theorem encoderLagrangian_centeredBivariateGaussian_optimalAlpha_le {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hr : 0 < r) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hrρ : ρ + r ≠ 0)
    (lam α : ℝ) :
    encoderLagrangian (centeredBivariateGaussianMeasure σ_X r ρ) sourceX sourceTheta
      (decoderAction (linearEncoder (optimalAlpha r ρ lam))
        (linearDecoder (optimalKappa σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))) sourceX sourceTheta)
      (eavesdropperEstimate (linearEncoder (optimalAlpha r ρ lam)) (linearEavesdropper
        (optimalNu σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))) sourceX sourceTheta) lam ≤
    encoderLagrangian (centeredBivariateGaussianMeasure σ_X r ρ) sourceX sourceTheta
      (decoderAction (linearEncoder α)
        (linearDecoder (optimalKappa σ_X (σ_X * r) ρ α)) sourceX sourceTheta)
      (eavesdropperEstimate (linearEncoder α)
        (linearEavesdropper (optimalNu σ_X (σ_X * r) ρ α)) sourceX sourceTheta) lam := by
  rw [encoderLagrangian_centeredBivariateGaussian_eq_objectiveJ (le_of_lt hρ₁) (le_of_lt hρ₂),
    encoderLagrangian_centeredBivariateGaussian_eq_objectiveJ (le_of_lt hρ₁) (le_of_lt hρ₂)]
  exact objectiveJ_optimalAlpha_le hσ hr hρ₁ hρ₂ hrρ lam α

/-! ### Section II-A Positivity Specialization and Section II-B Stackelberg Equilibrium Bridge -/

/-- Under `0 ≤ ρ`, `0 < r`, and `λ ρ r < 1`, `optimalAlpha > 0`. -/
theorem optimalAlpha_pos_of_nonneg_rho {r ρ lam : ℝ} (hρ₁ : 0 ≤ ρ) (hr : 0 < r)
    (hlam : lam * ρ * r < 1) : 0 < optimalAlpha r ρ lam := by
  have hrρ : 0 < ρ + r := add_pos_of_nonneg_of_pos hρ₁ hr
  have hlt : (1 + lam * r ^ 2) ^ 2 < alphaDiscriminant r ρ lam := by
    have : 0 < 4 * r * (ρ + r) * (1 - lam * ρ * r) := mul_pos (by positivity) (sub_pos.mpr hlam)
    rw [alphaDiscriminant_def]; linarith
  have hsqrt : 1 + lam * r ^ 2 < √(alphaDiscriminant r ρ lam) := lt_of_le_of_lt (le_abs_self _)
    ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hlt)
  rw [optimalAlpha_def]; exact div_pos (by linarith) (by positivity)

/-- `linearDecoder (optimalKappa ... α)` is a decoder best response to `linearEncoder α`. -/
theorem isDecoderBestResponse_linearDecoder_optimalKappa {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) :
    IsDecoderBestResponse (centeredBivariateGaussianMeasure σ_X r ρ) sourceX sourceTheta
      (linearEncoder α) (Set.range linearDecoder)
      (linearDecoder (optimalKappa σ_X (σ_X * r) ρ α)) := by
  rw [isDecoderBestResponse_iff]; refine ⟨⟨_, rfl⟩, fun _ ⟨κ', h⟩ ↦ ?_⟩
  subst h; exact decoderDistortion_centeredBivariateGaussian_optimalKappa_le hσ hρ₁ hρ₂ α κ'

/-- `linearEavesdropper (optimalNu ... α)` is an eavesdropper best response to
`linearEncoder α`. -/
theorem isEavesdropperBestResponse_linearEavesdropper_optimalNu {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (α : ℝ) :
    IsEavesdropperBestResponse (centeredBivariateGaussianMeasure σ_X r ρ) sourceX sourceTheta
      (linearEncoder α) (Set.range linearEavesdropper)
      (linearEavesdropper (optimalNu σ_X (σ_X * r) ρ α)) := by
  rw [isEavesdropperBestResponse_iff]; refine ⟨⟨_, rfl⟩, fun _ ⟨ν', h⟩ ↦ ?_⟩
  subst h; exact eavesdropperDistortion_centeredBivariateGaussian_optimalNu_le hσ hρ₁ hρ₂ α ν'

/-- Section II-B Stackelberg equilibrium bridge over linear encoders, decoders, and
eavesdroppers at privacy threshold `C = D_θ(α*)`. -/
theorem isStackelbergEquilibrium_linear_optimalAlpha {σ_X r ρ lam : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 < σ_X) (hr : 0 < r) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hrρ : ρ + r ≠ 0) :
    IsStackelbergEquilibrium (centeredBivariateGaussianMeasure σ_X r ρ) sourceX sourceTheta
      (Set.range linearEncoder) (Set.range linearDecoder) (Set.range linearEavesdropper)
      (linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))
      (linearEncoder (optimalAlpha r ρ lam))
      (linearDecoder (optimalKappa σ_X (σ_X * r) ρ (optimalAlpha r ρ lam)))
      (linearEavesdropper (optimalNu σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))) := by
  let α := optimalAlpha r ρ lam
  have hEeq := eavesdropperDistortion_centeredBivariateGaussian_eq_linearEavesdropperDistortion
    (σ_X := σ_X) (r := r) (le_of_lt hρ₁) (le_of_lt hρ₂) α
  refine isStackelbergEquilibrium_of_min_encoderLagrangian hlam ⟨α, rfl⟩
    (isDecoderBestResponse_linearDecoder_optimalKappa hσ hρ₁ hρ₂ α)
    (isEavesdropperBestResponse_linearEavesdropper_optimalNu hσ hρ₁ hρ₂ α)
    (by rw [satisfiesPrivacyConstraint_iff, hEeq]) (by rw [hEeq, sub_self, mul_zero]) ?_
  rintro _ ⟨α', rfl⟩ φ' γ' hD' hE'
  rw [isDecoderBestResponse_iff] at hD'; rw [isEavesdropperBestResponse_iff] at hE'
  rcases hD' with ⟨⟨κ', rfl⟩, hDmin⟩; rcases hE' with ⟨⟨ν', rfl⟩, hEmin⟩
  have hv' := varianceMsg_pos (σ_θ := σ_X * r) hσ hρ₁ hρ₂ α'
  have hκ := (linearDecoderDistortionGain_eq_optimalKappa_iff hv' κ').mp (le_antisymm (by
    simpa [decoderDistortion_centeredBivariateGaussian_linear (le_of_lt hρ₁) (le_of_lt hρ₂)]
      using hDmin _ ⟨_, rfl⟩) (linearDecoderDistortionGain_optimalKappa_le hv' κ'))
  have hν := (linearEavesdropperDistortionGain_eq_optimalNu_iff hv' ν').mp (le_antisymm (by
    simpa [eavesdropperDistortion_centeredBivariateGaussian_linear (le_of_lt hρ₁)
      (le_of_lt hρ₂)] using hEmin _ ⟨_, rfl⟩) (linearEavesdropperDistortionGain_optimalNu_le hv'
      ν'))
  rw [hκ, hν]
  exact encoderLagrangian_centeredBivariateGaussian_optimalAlpha_le hσ hr hρ₁ hρ₂ hrρ lam α'

/-- Bilevel optimistic-optimum formulation of `isStackelbergEquilibrium_linear_optimalAlpha`. -/
theorem isOptimisticOptimum_linear_optimalAlpha {σ_X r ρ lam : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 < σ_X) (hr : 0 < r) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hrρ : ρ + r ≠ 0) :
    (strategicCommBilevelProgram (centeredBivariateGaussianMeasure σ_X r ρ) sourceX sourceTheta
      (Set.range linearEncoder) (Set.range linearDecoder) (Set.range linearEavesdropper)
      (linearEavesdropperDistortion σ_X (σ_X * r) ρ (optimalAlpha r ρ lam))).IsOptimisticOptimum
      (linearEncoder (optimalAlpha r ρ lam), (linearDecoder (optimalKappa σ_X (σ_X * r) ρ
        (optimalAlpha r ρ lam)), linearEavesdropper (optimalNu σ_X (σ_X * r) ρ
        (optimalAlpha r ρ lam)))) :=
  (isOptimisticOptimum_strategicCommBilevelProgram_iff _ _ _ _ _ _ _ _ _ _).mpr
    (isStackelbergEquilibrium_linear_optimalAlpha hlam hσ hr hρ₁ hρ₂ hrρ)

/-! ### Appendix A Degenerate `ρ = -r` Regime, Source Discrepancies, and Exact Repairs -/

/-- When `ρ = -r`, the stationarity quadratic degenerates to `(1 + λ r²) (α - 1)`. -/
theorem alphaQuadratic_of_rho_eq_neg (r lam α : ℝ) :
    alphaQuadratic r (-r) lam α = (1 + lam * r ^ 2) * (α - 1) := by unfold alphaQuadratic; ring

/-- When `ρ = -r` and `α = 1`, `X + θ = Y` so the equilibrium encoder MSE vanishes identically. -/
theorem linearEncoderMSE_of_rho_eq_neg_one (σ_X r : ℝ) :
    linearEncoderMSE σ_X (σ_X * r) (-r) 1 = 0 := by
  by_cases hv : varianceMsg σ_X (σ_X * r) (-r) 1 = 0
  · have hσ : σ_X ^ 2 * (1 - r ^ 2) = 0 := by rw [varianceMsg_scale] at hv; linear_combination hv
    unfold linearEncoderMSE linearEncoderMSEGain optimalKappa covSumMsg
    rw [hv, div_zero]; linear_combination hσ
  · unfold linearEncoderMSE linearEncoderMSEGain optimalKappa; field_simp [hv]
    unfold covXMsg covSumMsg varianceMsg; ring

private lemma objectiveJ_sub_of_rho_eq_neg_one {σ_X r : ℝ} (hσ : 0 < σ_X) (hr₀ : 0 < r)
    (hr₁ : r < 1) (lam α : ℝ) :
    objectiveJ σ_X (σ_X * r) (-r) lam α - objectiveJ σ_X (σ_X * r) (-r) lam 1 =
      (σ_X * r) ^ 2 * (1 + lam * r ^ 2) * (α - 1) ^ 2 /
        (1 + 2 * (-r) * r * α + r ^ 2 * α ^ 2) := by
  have hq := one_add_two_mul_rho_mul_r_pos (r := r) (ρ := -r) (by linarith) (by linarith) α
  have hq1 := one_add_two_mul_rho_mul_r_pos (r := r) (ρ := -r) (by linarith) (by linarith) 1
  rw [objectiveJ_eq_one_sub_rayleigh (ne_of_gt hσ) (ne_of_gt hq) lam,
    objectiveJ_eq_one_sub_rayleigh (ne_of_gt hσ) (ne_of_gt hq1) lam,
    show 1 + 2 * (-r) * r * 1 + r ^ 2 * 1 ^ 2 = 1 - r ^ 2 by ring,
    show 1 - (-r) ^ 2 = 1 - r ^ 2 by ring, mul_div_cancel₀ _ (by nlinarith : 1 - r ^ 2 ≠ 0),
    eq_div_iff (ne_of_gt hq)]
  linear_combination -(σ_X * r) ^ 2 * (1 - r ^ 2) *
    div_mul_cancel₀ (lam + 2 * α - α ^ 2) (ne_of_gt hq)

/-- When `ρ = -r` with `0 < σ_X`, `0 < r < 1`, and `0 ≤ λ`, `α = 1` globally minimizes `J`. -/
theorem objectiveJ_of_rho_eq_neg_one_le {σ_X r : ℝ} (hσ : 0 < σ_X) (hr₀ : 0 < r) (hr₁ : r < 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ) :
    objectiveJ σ_X (σ_X * r) (-r) lam 1 ≤ objectiveJ σ_X (σ_X * r) (-r) lam α := by
  have hq := one_add_two_mul_rho_mul_r_pos (r := r) (ρ := -r) (by linarith) (by linarith) α
  rw [← sub_nonneg, objectiveJ_sub_of_rho_eq_neg_one hσ hr₀ hr₁ lam α]; positivity

/-- Uniqueness of `α = 1` as global minimizer in the `ρ = -r` regime. -/
theorem objectiveJ_eq_of_rho_eq_neg_one_iff {σ_X r : ℝ} (hσ : 0 < σ_X) (hr₀ : 0 < r)
    (hr₁ : r < 1) {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ) :
    objectiveJ σ_X (σ_X * r) (-r) lam α = objectiveJ σ_X (σ_X * r) (-r) lam 1 ↔ α = 1 := by
  have hq := one_add_two_mul_rho_mul_r_pos (r := r) (ρ := -r) (by linarith) (by linarith) α
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq]⟩
  have hdiff := objectiveJ_sub_of_rho_eq_neg_one hσ hr₀ hr₁ lam α
  rw [sub_eq_zero.mpr hEq] at hdiff
  have hnum := (div_eq_zero_iff.mp hdiff.symm).resolve_right (ne_of_gt hq)
  linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum).resolve_left (by positivity))]

/-- Appendix A (`CDC2025_arxiv.tex:588,613`) denominator-vanishing witness at `r = 1 / 2`,
`ρ = -1 / 2`, `λ = 1`: Theorem 1's denominator vanishes while `α = 1` uniquely minimizes `J`. -/
theorem erratum_thmAlpha_denom_zero_at_neg_r :
    2 * (1 / 2 : ℝ) * ((-1 / 2 : ℝ) + 1 / 2) = 0 ∧ (∀ α : ℝ, objectiveJ 1 (1 * (1 / 2))
      (-1 / 2) 1 1 ≤ objectiveJ 1 (1 * (1 / 2)) (-1 / 2) 1 α) ∧
      objectiveJ 1 (1 * (1 / 2)) (-1 / 2) 1 1 < objectiveJ 1 (1 * (1 / 2)) (-1 / 2) 1 0 := by
  have hle (α : ℝ) : objectiveJ 1 (1 * (1 / 2)) (-1 / 2) 1 1 ≤
      objectiveJ 1 (1 * (1 / 2)) (-1 / 2) 1 α := by
    simpa only [neg_div] using objectiveJ_of_rho_eq_neg_one_le (σ_X := 1) (r := 1 / 2)
      zero_lt_one (by norm_num) (by norm_num) (lam := 1) zero_le_one α
  refine ⟨by norm_num, hle, lt_of_le_of_ne (hle 0) fun hEq ↦ ?_⟩
  have h01 := (objectiveJ_eq_of_rho_eq_neg_one_iff (σ_X := 1) (r := 1 / 2) zero_lt_one
    (by norm_num) (by norm_num) (lam := 1) zero_le_one 0).mp
    (by simpa only [neg_div] using hEq.symm)
  norm_num at h01

/-- Rationalized optimal linear encoder parameter
`α*(r, ρ, λ) = 2 (1 - λ ρ r) / ((1 + λ r²) + √Δ)`, removing the singularity at `ρ + r = 0`. -/
noncomputable def optimalAlphaRational (r ρ lam : ℝ) : ℝ :=
  2 * (1 - lam * ρ * r) / ((1 + lam * r ^ 2) + √(alphaDiscriminant r ρ lam))

theorem optimalAlphaRational_def (r ρ lam : ℝ) : optimalAlphaRational r ρ lam =
    2 * (1 - lam * ρ * r) / ((1 + lam * r ^ 2) + √(alphaDiscriminant r ρ lam)) := by rfl

/-- Wherever `r ≠ 0`, `ρ + r ≠ 0`, `ρ ∈ [-1, 1]`, and `0 < 1 + λ r²`, `optimalAlphaRational`
coincides with `optimalAlpha`. -/
theorem optimalAlphaRational_eq_optimalAlpha {r ρ lam : ℝ} (hr : r ≠ 0) (hrρ : ρ + r ≠ 0)
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (hA : 0 < 1 + lam * r ^ 2) :
    optimalAlphaRational r ρ lam = optimalAlpha r ρ lam := by
  unfold optimalAlphaRational optimalAlpha
  rw [div_eq_div_iff (by positivity) (mul_ne_zero (mul_ne_zero two_ne_zero hr) hrρ),
    show (-(1 + lam * r ^ 2) + √(alphaDiscriminant r ρ lam)) * ((1 + lam * r ^ 2) +
      √(alphaDiscriminant r ρ lam)) = (√(alphaDiscriminant r ρ lam)) ^ 2 -
      (1 + lam * r ^ 2) ^ 2 by ring, Real.sq_sqrt (alphaDiscriminant_nonneg hρ₁ hρ₂ lam),
    alphaDiscriminant_def]; ring

/-- At `ρ = -r` (with `0 < 1 + λ r²`), `optimalAlphaRational` evaluates cleanly to `1`. -/
theorem optimalAlphaRational_of_rho_eq_neg {r lam : ℝ} (hA : 0 < 1 + lam * r ^ 2) :
    optimalAlphaRational r (-r) lam = 1 := by
  unfold optimalAlphaRational alphaDiscriminant
  rw [show (1 + lam * r ^ 2) ^ 2 - 4 * r * (-r + r) * (lam * (-r) * r - 1) =
      (1 + lam * r ^ 2) ^ 2 by ring, Real.sqrt_sq (le_of_lt hA)]
  field_simp [show (1 + lam * r ^ 2) + (1 + lam * r ^ 2) ≠ 0 by linarith]; ring

/-- Uniform global optimality of `optimalAlphaRational` across `0 < σ_X`, `0 < r`, `ρ ∈ (-1, 1)`,
and `0 ≤ λ`, including the `ρ = -r` degeneracy. -/
theorem objectiveJ_optimalAlphaRational_le {σ_X r ρ : ℝ} (hσ : 0 < σ_X) (hr : 0 < r)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ) :
    objectiveJ σ_X (σ_X * r) ρ lam (optimalAlphaRational r ρ lam) ≤
      objectiveJ σ_X (σ_X * r) ρ lam α := by
  have hA : 0 < 1 + lam * r ^ 2 := by positivity
  by_cases hrρ : ρ + r = 0
  · rw [show ρ = -r by linarith, optimalAlphaRational_of_rho_eq_neg hA]
    exact objectiveJ_of_rho_eq_neg_one_le hσ hr (by linarith) hlam α
  · rw [optimalAlphaRational_eq_optimalAlpha (ne_of_gt hr) hrρ (le_of_lt hρ₁) (le_of_lt hρ₂) hA]
    exact objectiveJ_optimalAlpha_le hσ hr hρ₁ hρ₂ hrρ lam α

/-- Critical-point second derivative of `objectiveJ` when `alphaQuadratic r ρ lam α₀ = 0`. -/
theorem hasDerivAt_deriv_objectiveJ_of_alphaQuadratic_eq_zero {σ_X r ρ : ℝ}
    (hσ : 0 < σ_X) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) {lam α₀ : ℝ}
    (hcrit : alphaQuadratic r ρ lam α₀ = 0) :
    HasDerivAt (deriv (objectiveJ σ_X (σ_X * r) ρ lam))
      (2 * σ_X ^ 6 * r ^ 2 * (1 - ρ ^ 2) * (2 * r * (ρ + r) * α₀ + (1 + lam * r ^ 2)) /
        (varianceMsg σ_X (σ_X * r) ρ α₀) ^ 2) α₀ := by
  rw [show deriv (objectiveJ σ_X (σ_X * r) ρ lam) = fun x ↦ 2 * σ_X ^ 6 * r ^ 2 * (1 - ρ ^ 2) *
      alphaQuadratic r ρ lam x / (varianceMsg σ_X (σ_X * r) ρ x) ^ 2 by
    ext x; exact (hasDerivAt_objectiveJ hσ hρ₁ hρ₂ lam x).deriv]
  have hquad : HasDerivAt (alphaQuadratic r ρ lam)
      (2 * r * (ρ + r) * α₀ + (1 + lam * r ^ 2)) α₀ := by
    rw [show alphaQuadratic r ρ lam = fun x ↦ r * (ρ + r) * x ^ 2 + (1 + lam * r ^ 2) * x +
        (lam * ρ * r - 1) by ext x; rw [alphaQuadratic_def]]
    convert (((hasDerivAt_pow 2 α₀).const_mul (r * (ρ + r))).fun_add
      ((hasDerivAt_id' α₀).const_mul (1 + lam * r ^ 2))).add_const (lam * ρ * r - 1) using 1
    ring
  have hne := pow_ne_zero 2 (varianceMsg_ne_zero (σ_θ := σ_X * r) hσ hρ₁ hρ₂ α₀)
  convert (hquad.const_mul (2 * σ_X ^ 6 * r ^ 2 * (1 - ρ ^ 2))).fun_div
    ((hasDerivAt_varianceMsg σ_X r ρ α₀).fun_pow 2) hne using 1
  rw [hcrit, mul_zero, zero_mul, sub_zero, sq ((varianceMsg σ_X (σ_X * r) ρ α₀) ^ 2),
    mul_div_mul_right _ _ hne]

/-- Appendix A (`CDC2025_arxiv.tex:595`) second-derivative counterexample at
`σ_X = 1, r = 1, ρ = 0, λ = 1, α = 0`: true second derivative is `4`, not `2`. -/
theorem erratum_appendixA_secondDeriv_counterexample :
    deriv (deriv (fun α : ℝ ↦ polyP 1 1 0 1 α / varianceMsg 1 1 0 α)) 0 = 4 ∧
      2 * (1 : ℝ) * ((0 : ℝ) + 1) * 0 + (1 + 1 * 1 ^ 2) = 2 ∧ (4 : ℝ) ≠ 2 := by
  have hfn : (fun α : ℝ ↦ polyP 1 1 0 1 α / varianceMsg 1 1 0 α) =
      fun α ↦ (α ^ 2 - 2 * α - 1) / (1 + α ^ 2) := by
    ext α; unfold polyP varianceMsg covXMsg covSumMsg covThetaMsg; ring
  have hderiv1 : deriv (fun α : ℝ ↦ polyP 1 1 0 1 α / varianceMsg 1 1 0 α) =
      fun α ↦ (2 * α ^ 2 + 4 * α - 2) / (1 + α ^ 2) ^ 2 := by
    rw [hfn]; ext α
    have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 2 * x - 1) (2 * α - 2) α := by
      convert (((hasDerivAt_pow 2 α).fun_sub ((hasDerivAt_id' α).const_mul 2)).sub_const
        (1 : ℝ)) using 1; ring
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * α) α := by
      convert ((hasDerivAt_const α (1 : ℝ)).fun_add (hasDerivAt_pow 2 α)) using 1; ring
    rw [(hnum.fun_div hden (by positivity : 1 + α ^ 2 ≠ 0)).deriv]; ring
  refine ⟨?_, by norm_num, by norm_num⟩; rw [hderiv1]
  have hn2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 + 4 * x - 2) 4 0 := by
    convert ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul 4)).sub_const (2 : ℝ)) using 1; norm_num
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 2) 0 0 := by
    have hb : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) 0 (0 : ℝ) := by
      convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_pow 2 (0 : ℝ))) using 1
      norm_num
    convert (hb.fun_pow 2) using 1; norm_num
  rw [(hn2.fun_div hd2 (by norm_num)).deriv]; norm_num

/-- Appendix A (`CDC2025_arxiv.tex:598-600`) sign-reversal counterexample at `r = 1 / 4`,
`ρ = -1 / 2`, `λ = 1`, `α = 0`: `α < -(1 + λ r²) / (2 r (ρ + r))` yet second-order factor > 0. -/
theorem erratum_appendixA_line600_sign_reversal :
    (0 : ℝ) < -(1 + 1 * (1 / 4 : ℝ) ^ 2) / (2 * (1 / 4) * ((-1 / 2) + 1 / 4)) ∧
      0 < 2 * (1 / 4 : ℝ) * ((-1 / 2 : ℝ) + 1 / 4) * 0 + (1 + 1 * (1 / 4 : ℝ) ^ 2) := by
  constructor <;> norm_num

end OptimalLinearEncoder

end Papers.arxiv_2506_06321
