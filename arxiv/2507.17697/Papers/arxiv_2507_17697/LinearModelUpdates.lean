module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2507_17697.AuxFoundations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Variational Laplace Update Equations and Fisher Information for the Linear Model

Formalizes the linear transform model with unknown log-variance from Janis Keck, *Frequentist
Asymptotics of Variational Laplace* (`arXiv:2507.17697`):
$p(y_i \mid \theta, \lambda) = \mathcal{N}(y_i; a\theta, e^\lambda)$,
$p(\theta) = \mathcal{N}(\theta; m_\theta, s_\theta^2)$,
$p(\lambda) = \mathcal{N}(\lambda; m_\lambda, s_\lambda^2)$.

## Main declarations

* `linearLogJoint`, `linearLogJoint_eq_log_gaussianPDFReal`, `linearHessTheta`,
  `linearHessLambda`, `neg_inv_linearHessTheta`, `neg_inv_linearHessLambda`: log-joint density,
  Gaussian log-density identity, second derivatives, and variance updates.
* `linearEnergyTheta`, `linearEnergyLambda`, `linearUpdateMuTheta`, `linearUpdateSigmaTheta`,
  `linearUpdateMuLambda`, `linearUpdateSigmaLambda`, `linearVLUpdate`,
  `linearUpdateMuTheta_isUniqueGlobalMax`, `linearUpdateMuLambda_isUniqueGlobalMax`: variational
  energies, closed-form updates, Gauss--Seidel operator $F_n$, and unique global maximizers.
* `IsLinearVLFixedPoint`, `exists_isLinearVLFixedPoint`: fixed-point equations, a priori bounds,
  first-order stationarity, and universal fixed-point existence via 1D IVT.
* `linearFisherInfo`, `linearFisherInfoInv`, `linearScore`, `linearLogLikHess`,
  `integral_linearScore_gaussianReal`, `covMatrix_map_linearScore_gaussianReal`,
  `neg_integral_linearLogLikHess_gaussianReal`: Fisher information matrix, score vector, score
  covariance identity, and expected negative Hessian identity.

## Source correspondence

* `thesis.tex` (`arXiv:2507.17697`):
  - `sec:linear`, Eq. `updatelinear`: `linearVLUpdate`, `linearUpdate{Mu,Sigma}{Theta,Lambda}`.
  - `sec:linearupdates`, Eqs. `Itheta`, `Ilambda`: `linearLogJoint`, `linearHess{Theta,Lambda}`,
    `linearEnergy{Theta,Lambda}`, `linearUpdateMu{Theta,Lambda}_isUniqueGlobalMax`.
  - `sec:resultlinear` & Appendix A.2.2: `IsLinearVLFixedPoint`, `exists_isLinearVLFixedPoint`.
  - `sec:freqcriteria` & Appendix A.2.2: `linearFisherInfo`, `linearScore`, `linearLogLikHess`,
    `covMatrix_map_linearScore_gaussianReal`, `neg_integral_linearLogLikHess_gaussianReal`.

## Formalization Notes

None (minor display typos in `updatelinear`, `Ilambda`, and the off-diagonal Hessian entry are
handled transparently with `μ_θ*`, `μ_λ`, and `-a (y - a θ) / exp λ`, which has expectation `0`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2507_17697

/-! ### 1. Log-Joint Density, Partial Derivatives, Hessians, and Variance Updates -/

section LogJointAndHessians

private lemma log_gaussianPDFReal_of_pos (μ : ℝ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) (x : ℝ) :
    Real.log (gaussianPDFReal μ v x) =
      -2⁻¹ * Real.log (2 * Real.pi * (v : ℝ)) - 2⁻¹ * (x - μ) ^ 2 / (v : ℝ) := by
  have h2pv : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  rw [gaussianPDFReal,
    Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr h2pv)) (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt h2pv.le, Real.log_exp]; ring

/-- Log-density of `N(μ, exp lam)` evaluated at `y`. -/
theorem log_gaussianPDFReal_exp (μ lam y : ℝ) :
    Real.log (gaussianPDFReal μ (Real.exp lam).toNNReal y) =
      -2⁻¹ * Real.log (2 * Real.pi) - 2⁻¹ * lam - 2⁻¹ * (y - μ) ^ 2 / Real.exp lam := by
  have hexp : 0 < Real.exp lam := Real.exp_pos lam
  have hcoe : ((Real.exp lam).toNNReal : ℝ) = Real.exp lam := Real.coe_toNNReal _ hexp.le
  rw [log_gaussianPDFReal_of_pos μ (hcoe.symm ▸ hexp) y, hcoe,
    Real.log_mul (by positivity) hexp.ne', Real.log_exp]; ring

/-- Log-joint density of the linear Gaussian model up to `(θ, lam)`-independent constants. -/
noncomputable def linearLogJoint (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (θ lam : ℝ) : ℝ :=
  -(2 : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) / Real.exp lam - (n : ℝ) / 2 * lam
    - (2 : ℝ)⁻¹ * (θ - m_θ) ^ 2 / s_θ ^ 2 - (2 : ℝ)⁻¹ * (lam - m_lam) ^ 2 / s_lam ^ 2

/-- Definitional unfolding of `linearLogJoint`. -/
theorem linearLogJoint_def (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ) (θ lam : ℝ) :
    linearLogJoint a m_θ s_θ m_lam s_lam n y θ lam =
      -(2 : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) / Real.exp lam - (n : ℝ) / 2 * lam
        - (2 : ℝ)⁻¹ * (θ - m_θ) ^ 2 / s_θ ^ 2 - (2 : ℝ)⁻¹ * (lam - m_lam) ^ 2 / s_lam ^ 2 := by
  rfl

/-- Exact correspondence between the Gaussian log-densities and `linearLogJoint`. -/
theorem linearLogJoint_eq_log_gaussianPDFReal (a m_θ : ℝ) {s_θ : ℝ} (hs_θ : s_θ ≠ 0)
    (m_lam : ℝ) {s_lam : ℝ} (hs_lam : s_lam ≠ 0) (n : ℕ) (y : ℕ → ℝ) (θ lam : ℝ) :
    (∑ i ∈ Finset.range n, Real.log (gaussianPDFReal (a * θ) (Real.exp lam).toNNReal (y i)))
      + Real.log (gaussianPDFReal m_θ (s_θ ^ 2).toNNReal θ)
      + Real.log (gaussianPDFReal m_lam (s_lam ^ 2).toNNReal lam) =
      linearLogJoint a m_θ s_θ m_lam s_lam n y θ lam
        - ((n : ℝ) / 2 * Real.log (2 * Real.pi) + 2⁻¹ * Real.log (2 * Real.pi * s_θ ^ 2)
          + 2⁻¹ * Real.log (2 * Real.pi * s_lam ^ 2)) := by
  have hcθ : ((s_θ ^ 2).toNNReal : ℝ) = s_θ ^ 2 := Real.coe_toNNReal _ (sq_nonneg s_θ)
  have hcl : ((s_lam ^ 2).toNNReal : ℝ) = s_lam ^ 2 := Real.coe_toNNReal _ (sq_nonneg s_lam)
  simp_rw [log_gaussianPDFReal_exp]
  rw [log_gaussianPDFReal_of_pos m_θ (hcθ.symm ▸ sq_pos_of_ne_zero hs_θ) θ,
    log_gaussianPDFReal_of_pos m_lam (hcl.symm ▸ sq_pos_of_ne_zero hs_lam) lam, hcθ, hcl,
    linearLogJoint_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, ← Finset.mul_sum]; ring

/-- Second partial derivative of `linearLogJoint` with respect to `θ`. -/
noncomputable def linearHessTheta (a s_θ : ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  -(a ^ 2 * (n : ℝ) / Real.exp lam + 1 / s_θ ^ 2)

/-- Definitional unfolding of `linearHessTheta`. -/
theorem linearHessTheta_def (a s_θ : ℝ) (n : ℕ) (lam : ℝ) :
    linearHessTheta a s_θ n lam = -(a ^ 2 * (n : ℝ) / Real.exp lam + 1 / s_θ ^ 2) := by rfl

/-- Second partial derivative of `linearLogJoint` with respect to `λ`. -/
noncomputable def linearHessLambda (a s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ) (θ lam : ℝ) : ℝ :=
  -(2 : ℝ)⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) / Real.exp lam + 2 / s_lam ^ 2)

/-- Definitional unfolding of `linearHessLambda`. -/
theorem linearHessLambda_def (a s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ) (θ lam : ℝ) :
    linearHessLambda a s_lam n y θ lam =
      -(2 : ℝ)⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) / Real.exp lam + 2 / s_lam ^ 2) := by
  rfl

private lemma hasDerivAt_const_sub_mul (c a x : ℝ) : HasDerivAt (fun t ↦ c - a * t) (-a) x := by
  simpa using ((hasDerivAt_id' x).const_mul a).const_sub c

private lemma hasDerivAt_sum_sq_sub (a : ℝ) (n : ℕ) (y : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (fun t ↦ ∑ i ∈ Finset.range n, (y i - a * t) ^ 2)
      (∑ i ∈ Finset.range n, -(2 * a * (y i - a * θ))) θ :=
  HasDerivAt.fun_sum fun i _ ↦ by convert (hasDerivAt_const_sub_mul (y i) a θ).pow 2 using 1; ring

private lemma hasDerivAt_half_sq_div (m s x : ℝ) :
    HasDerivAt (fun t ↦ (2 : ℝ)⁻¹ * (t - m) ^ 2 / s ^ 2) ((x - m) / s ^ 2) x := by
  have h1 : HasDerivAt (fun t ↦ (t - m) ^ 2) (2 * (x - m)) x := by
    convert ((hasDerivAt_id' x).sub_const m).pow 2 using 1; ring
  convert (h1.const_mul (2 : ℝ)⁻¹).div_const (s ^ 2) using 1; ring

private lemma hasDerivAt_const_div_exp (c lam : ℝ) :
    HasDerivAt (fun l ↦ c / Real.exp l) (-c / Real.exp lam) lam := by
  have h : (fun l ↦ c / Real.exp l) = fun l ↦ c * Real.exp (-l) :=
    funext fun l ↦ by rw [Real.exp_neg, div_eq_mul_inv]
  rw [h]; convert ((hasDerivAt_id' lam).neg.exp).const_mul c using 1
  simp only [Pi.neg_apply, Real.exp_neg, div_eq_mul_inv]; ring

/-- First partial derivative of `linearLogJoint` with respect to `θ`. -/
theorem hasDerivAt_linearLogJoint_theta (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (θ lam : ℝ) :
    HasDerivAt (fun t ↦ linearLogJoint a m_θ s_θ m_lam s_lam n y t lam)
      ((∑ i ∈ Finset.range n, a * (y i - a * θ)) / Real.exp lam + (m_θ - θ) / s_θ ^ 2) θ := by
  simp_rw [linearLogJoint_def]
  have h1 := ((hasDerivAt_sum_sq_sub a n y θ).const_mul (-(2 : ℝ)⁻¹)).div_const (Real.exp lam)
  convert ((h1.sub_const ((n : ℝ) / 2 * lam)).sub (hasDerivAt_half_sq_div m_θ s_θ θ)).sub_const
    ((2 : ℝ)⁻¹ * (lam - m_lam) ^ 2 / s_lam ^ 2) using 1
  simp only [show ∀ i, -(2 * a * (y i - a * θ)) = (-2) * (a * (y i - a * θ)) from fun _ ↦ by ring,
    ← Finset.mul_sum]; ring

/-- Second partial derivative of `linearLogJoint` in `θ`, equal to `linearHessTheta`. -/
theorem hasDerivAt_linearLogJoint_theta_deriv (a m_θ s_θ : ℝ) (n : ℕ) (y : ℕ → ℝ) (θ lam : ℝ) :
    HasDerivAt
      (fun t ↦ (∑ i ∈ Finset.range n, a * (y i - a * t)) / Real.exp lam + (m_θ - t) / s_θ ^ 2)
      (linearHessTheta a s_θ n lam) θ := by
  have hsum : HasDerivAt (fun t ↦ ∑ i ∈ Finset.range n, a * (y i - a * t))
      (∑ _i ∈ Finset.range n, -(a ^ 2)) θ :=
    HasDerivAt.fun_sum fun i _ ↦ by
      convert (hasDerivAt_const_sub_mul (y i) a θ).const_mul a using 1; ring
  have hprior : HasDerivAt (fun t ↦ (m_θ - t) / s_θ ^ 2) (-(1 / s_θ ^ 2)) θ := by
    convert ((hasDerivAt_id' θ).const_sub m_θ).div_const (s_θ ^ 2) using 1; ring
  convert (hsum.div_const (Real.exp lam)).add hprior using 1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, linearHessTheta_def]; ring

/-- First partial derivative of `linearLogJoint` with respect to `λ`. -/
theorem hasDerivAt_linearLogJoint_lambda (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (θ lam : ℝ) :
    HasDerivAt (fun l ↦ linearLogJoint a m_θ s_θ m_lam s_lam n y θ l)
      (2⁻¹ * (∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) / Real.exp lam
        - (n : ℝ) / 2 - (lam - m_lam) / s_lam ^ 2) lam := by
  simp_rw [linearLogJoint_def]
  have h1 := hasDerivAt_const_div_exp (-(2 : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) lam
  have h2 : HasDerivAt (fun l ↦ (n : ℝ) / 2 * l) ((n : ℝ) / 2) lam := by
    simpa using (hasDerivAt_id' lam).const_mul ((n : ℝ) / 2)
  convert ((h1.sub h2).sub_const ((2 : ℝ)⁻¹ * (θ - m_θ) ^ 2 / s_θ ^ 2)).sub
    (hasDerivAt_half_sq_div m_lam s_lam lam) using 1; ring

/-- Second partial derivative of `linearLogJoint` in `λ`, equal to `linearHessLambda`. -/
theorem hasDerivAt_linearLogJoint_lambda_deriv (a m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (θ lam : ℝ) :
    HasDerivAt
      (fun l ↦ 2⁻¹ * (∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) / Real.exp l
        - (n : ℝ) / 2 - (l - m_lam) / s_lam ^ 2)
      (linearHessLambda a s_lam n y θ lam) lam := by
  have h1 := hasDerivAt_const_div_exp (2⁻¹ * ∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) lam
  have h3 : HasDerivAt (fun l ↦ (l - m_lam) / s_lam ^ 2) (1 / s_lam ^ 2) lam := by
    simpa using ((hasDerivAt_id' lam).sub_const m_lam).div_const (s_lam ^ 2)
  convert (h1.sub_const ((n : ℝ) / 2)).sub h3 using 1; rw [linearHessLambda_def]; ring

/-- `linearHessTheta` is strictly negative whenever `s_θ ≠ 0`. -/
theorem linearHessTheta_neg (a : ℝ) {s_θ : ℝ} (hs_θ : s_θ ≠ 0) (n : ℕ) (lam : ℝ) :
    linearHessTheta a s_θ n lam < 0 := by
  rw [linearHessTheta_def]
  have : 0 ≤ a ^ 2 * (n : ℝ) / Real.exp lam := by positivity
  have : 0 < 1 / s_θ ^ 2 := by positivity
  linarith

/-- `linearHessLambda` is strictly negative whenever `s_lam ≠ 0`. -/
theorem linearHessLambda_neg (a : ℝ) {s_lam : ℝ} (hs_lam : s_lam ≠ 0) (n : ℕ) (y : ℕ → ℝ)
    (θ lam : ℝ) : linearHessLambda a s_lam n y θ lam < 0 := by
  rw [linearHessLambda_def]
  have hS : 0 ≤ ∑ i ∈ Finset.range n, (y i - a * θ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have : 0 ≤ (∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) / Real.exp lam := by positivity
  have : 0 < 2 / s_lam ^ 2 := by positivity
  linarith

/-- Closed-form variance update `- (H_L^θ)⁻¹` for `θ`. -/
theorem neg_inv_linearHessTheta (a : ℝ) {s_θ : ℝ} (hs_θ : s_θ ≠ 0) (n : ℕ) (lam : ℝ) :
    -(linearHessTheta a s_θ n lam)⁻¹ =
      Real.exp lam * s_θ ^ 2 / (a ^ 2 * (n : ℝ) * s_θ ^ 2 + Real.exp lam) := by
  rw [linearHessTheta_def]
  have hden : a ^ 2 * (n : ℝ) * s_θ ^ 2 + Real.exp lam ≠ 0 := by positivity
  field_simp [(Real.exp_pos lam).ne', pow_ne_zero 2 hs_θ, hden]

/-- Closed-form variance update `- (H_L^λ)⁻¹` for `λ`. -/
theorem neg_inv_linearHessLambda (a : ℝ) {s_lam : ℝ} (hs_lam : s_lam ≠ 0) (n : ℕ) (y : ℕ → ℝ)
    (θ lam : ℝ) :
    -(linearHessLambda a s_lam n y θ lam)⁻¹ =
      2 * Real.exp lam * s_lam ^ 2 /
        ((∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) * s_lam ^ 2 + 2 * Real.exp lam) := by
  rw [linearHessLambda_def]
  have hS : 0 ≤ ∑ i ∈ Finset.range n, (y i - a * θ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden : (∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) * s_lam ^ 2 + 2 * Real.exp lam ≠ 0 := by
    have : 0 ≤ (∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) * s_lam ^ 2 := by positivity
    linarith [Real.exp_pos lam]
  field_simp [(Real.exp_pos lam).ne', pow_ne_zero 2 hs_lam, hden]

end LogJointAndHessians

/-! ### 2. Variational Energies, Closed-Form Updates, and Unique Global Maximizers -/

section VariationalEnergiesAndUpdates

/-- Variational Laplace energy `I_θ(μ_θ) = L_y(μ_θ, μ_lam) + (1/2) H_L^λ(μ_θ, μ_lam) σ_lam`. -/
noncomputable def linearEnergyTheta (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_lam σ_lam μ_θ : ℝ) : ℝ :=
  linearLogJoint a m_θ s_θ m_lam s_lam n y μ_θ μ_lam
    + 2⁻¹ * linearHessLambda a s_lam n y μ_θ μ_lam * σ_lam

/-- Definitional unfolding of `linearEnergyTheta`. -/
theorem linearEnergyTheta_def (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_lam σ_lam μ_θ : ℝ) :
    linearEnergyTheta a m_θ s_θ m_lam s_lam n y μ_lam σ_lam μ_θ =
      linearLogJoint a m_θ s_θ m_lam s_lam n y μ_θ μ_lam
        + 2⁻¹ * linearHessLambda a s_lam n y μ_θ μ_lam * σ_lam := by rfl

/-- Variational Laplace energy `I_λ(μ_lam) = L_y(μ_θ, μ_lam) + (1/2) H_L^θ(μ_θ, μ_lam) σ_θ`. -/
noncomputable def linearEnergyLambda (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_θ σ_θ μ_lam : ℝ) : ℝ :=
  linearLogJoint a m_θ s_θ m_lam s_lam n y μ_θ μ_lam + 2⁻¹ * linearHessTheta a s_θ n μ_lam * σ_θ

/-- Definitional unfolding of `linearEnergyLambda`. -/
theorem linearEnergyLambda_def (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_θ σ_θ μ_lam : ℝ) :
    linearEnergyLambda a m_θ s_θ m_lam s_lam n y μ_θ σ_θ μ_lam =
      linearLogJoint a m_θ s_θ m_lam s_lam n y μ_θ μ_lam
        + 2⁻¹ * linearHessTheta a s_θ n μ_lam * σ_θ := by rfl

/-- Closed-form Variational Laplace mean update `μ_θ*` for `θ`. -/
noncomputable def linearUpdateMuTheta (a m_θ s_θ : ℝ) (n : ℕ) (y : ℕ → ℝ) (μ_lam σ_lam : ℝ) : ℝ :=
  (a * (1 + σ_lam / 2) * ((∑ i ∈ Finset.range n, y i) / (n : ℝ))
      + Real.exp μ_lam * m_θ / ((n : ℝ) * s_θ ^ 2)) /
    (a ^ 2 * (1 + σ_lam / 2) + Real.exp μ_lam / ((n : ℝ) * s_θ ^ 2))

/-- Definitional unfolding of `linearUpdateMuTheta`. -/
theorem linearUpdateMuTheta_def (a m_θ s_θ : ℝ) (n : ℕ) (y : ℕ → ℝ) (μ_lam σ_lam : ℝ) :
    linearUpdateMuTheta a m_θ s_θ n y μ_lam σ_lam =
      (a * (1 + σ_lam / 2) * ((∑ i ∈ Finset.range n, y i) / (n : ℝ))
          + Real.exp μ_lam * m_θ / ((n : ℝ) * s_θ ^ 2)) /
        (a ^ 2 * (1 + σ_lam / 2) + Real.exp μ_lam / ((n : ℝ) * s_θ ^ 2)) := by rfl

/-- Closed-form Variational Laplace variance update `σ_θ*` for `θ`. -/
noncomputable def linearUpdateSigmaTheta (a s_θ : ℝ) (n : ℕ) (μ_lam : ℝ) : ℝ :=
  Real.exp μ_lam * s_θ ^ 2 / (a ^ 2 * (n : ℝ) * s_θ ^ 2 + Real.exp μ_lam)

/-- Definitional unfolding of `linearUpdateSigmaTheta`. -/
theorem linearUpdateSigmaTheta_def (a s_θ : ℝ) (n : ℕ) (μ_lam : ℝ) :
    linearUpdateSigmaTheta a s_θ n μ_lam =
      Real.exp μ_lam * s_θ ^ 2 / (a ^ 2 * (n : ℝ) * s_θ ^ 2 + Real.exp μ_lam) := by rfl

/-- Closed-form Variational Laplace mean update `μ_λ*` for `λ` via the principal Lambert `W`. -/
noncomputable def linearUpdateMuLambda (a m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_θ_star σ_θ_star : ℝ) : ℝ :=
  Real.lambertW ((n : ℝ) * (s_lam ^ 2 / 2)
      * ((∑ i ∈ Finset.range n, (y i - a * μ_θ_star) ^ 2) / (n : ℝ) + a ^ 2 * σ_θ_star)
      * Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam))
    - ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)

/-- Definitional unfolding of `linearUpdateMuLambda`. -/
theorem linearUpdateMuLambda_def (a m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_θ_star σ_θ_star : ℝ) :
    linearUpdateMuLambda a m_lam s_lam n y μ_θ_star σ_θ_star =
      Real.lambertW ((n : ℝ) * (s_lam ^ 2 / 2)
          * ((∑ i ∈ Finset.range n, (y i - a * μ_θ_star) ^ 2) / (n : ℝ) + a ^ 2 * σ_θ_star)
          * Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam))
        - ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) := by rfl

/-- Closed-form Variational Laplace variance update `σ_λ*` for `λ`. -/
noncomputable def linearUpdateSigmaLambda (a s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_θ_star μ_lam_star : ℝ) : ℝ :=
  2 * Real.exp μ_lam_star * s_lam ^ 2 /
    ((∑ i ∈ Finset.range n, (y i - a * μ_θ_star) ^ 2) * s_lam ^ 2 + 2 * Real.exp μ_lam_star)

/-- Definitional unfolding of `linearUpdateSigmaLambda`. -/
theorem linearUpdateSigmaLambda_def (a s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_θ_star μ_lam_star : ℝ) :
    linearUpdateSigmaLambda a s_lam n y μ_θ_star μ_lam_star =
      2 * Real.exp μ_lam_star * s_lam ^ 2 /
        ((∑ i ∈ Finset.range n, (y i - a * μ_θ_star) ^ 2) * s_lam ^ 2
          + 2 * Real.exp μ_lam_star) := by rfl

/-- One Gauss--Seidel Variational Laplace iteration `F_n : ℝ⁴ → ℝ⁴` for the linear model. -/
noncomputable def linearVLUpdate (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let μ_θ' := linearUpdateMuTheta a m_θ s_θ n y x.2.2.1 x.2.2.2
  let σ_θ' := linearUpdateSigmaTheta a s_θ n x.2.2.1
  let μ_lam' := linearUpdateMuLambda a m_lam s_lam n y μ_θ' σ_θ'
  (μ_θ', σ_θ', μ_lam', linearUpdateSigmaLambda a s_lam n y μ_θ' μ_lam')

/-- Definitional unfolding of `linearVLUpdate`. -/
theorem linearVLUpdate_def (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    linearVLUpdate a m_θ s_θ m_lam s_lam n y x =
      let μ_θ' := linearUpdateMuTheta a m_θ s_θ n y x.2.2.1 x.2.2.2
      let σ_θ' := linearUpdateSigmaTheta a s_θ n x.2.2.1
      let μ_lam' := linearUpdateMuLambda a m_lam s_lam n y μ_θ' σ_θ'
      (μ_θ', σ_θ', μ_lam', linearUpdateSigmaLambda a s_lam n y μ_θ' μ_lam') := by rfl

/-- `linearUpdateSigmaTheta` equals `- (linearHessTheta)⁻¹` whenever `s_θ ≠ 0`. -/
theorem linearUpdateSigmaTheta_eq_neg_inv_hess (a : ℝ) {s_θ : ℝ} (hs_θ : s_θ ≠ 0)
    (n : ℕ) (μ_lam : ℝ) :
    linearUpdateSigmaTheta a s_θ n μ_lam = -(linearHessTheta a s_θ n μ_lam)⁻¹ := by
  rw [linearUpdateSigmaTheta_def, neg_inv_linearHessTheta a hs_θ n μ_lam]

/-- `linearUpdateSigmaLambda` equals `- (linearHessLambda)⁻¹` whenever `s_lam ≠ 0`. -/
theorem linearUpdateSigmaLambda_eq_neg_inv_hess (a : ℝ) {s_lam : ℝ} (hs_lam : s_lam ≠ 0)
    (n : ℕ) (y : ℕ → ℝ) (μ_θ μ_lam : ℝ) :
    linearUpdateSigmaLambda a s_lam n y μ_θ μ_lam =
      -(linearHessLambda a s_lam n y μ_θ μ_lam)⁻¹ := by
  rw [linearUpdateSigmaLambda_def, neg_inv_linearHessLambda a hs_lam n y μ_θ μ_lam]

/-- Derivative of `I_θ` with respect to `μ_θ`. -/
theorem hasDerivAt_linearEnergyTheta (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_lam σ_lam μ_θ : ℝ) :
    HasDerivAt (linearEnergyTheta a m_θ s_θ m_lam s_lam n y μ_lam σ_lam)
      ((1 + σ_lam / 2) * (∑ i ∈ Finset.range n, a * (y i - a * μ_θ) / Real.exp μ_lam)
        + (m_θ - μ_θ) / s_θ ^ 2) μ_θ := by
  have hfun : linearEnergyTheta a m_θ s_θ m_lam s_lam n y μ_lam σ_lam = fun t ↦
      linearLogJoint a m_θ s_θ m_lam s_lam n y t μ_lam
        + 2⁻¹ * (-(2 : ℝ)⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * t) ^ 2) / Real.exp μ_lam
          + 2 / s_lam ^ 2)) * σ_lam :=
    funext fun t ↦ by rw [linearEnergyTheta_def, linearHessLambda_def]
  rw [hfun]
  have h2 := ((((hasDerivAt_sum_sq_sub a n y μ_θ).div_const (Real.exp μ_lam)).add_const
    (2 / s_lam ^ 2)).const_mul (-(2 : ℝ)⁻¹)).const_mul (2 : ℝ)⁻¹ |>.mul_const σ_lam
  convert (hasDerivAt_linearLogJoint_theta a m_θ s_θ m_lam s_lam n y μ_θ μ_lam).add h2 using 1
  simp only [← Finset.sum_div,
    show ∀ i, -(2 * a * (y i - a * μ_θ)) = (-2) * (a * (y i - a * μ_θ)) from fun _ ↦ by ring,
    ← Finset.mul_sum]; ring

private lemma strict_global_max_of_strictAnti_deriv {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hanti : StrictAnti f') (hzero : f' x₀ = 0) :
    ∀ x, x ≠ x₀ → f x < f x₀ := by
  intro x hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
    have : 0 < (f x₀ - f x) / (x₀ - x) := hslope ▸ hzero ▸ hanti hc.2
    have := div_mul_cancel₀ (f x₀ - f x) (sub_pos.mpr hlt).ne'; nlinarith [sub_pos.mpr hlt]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
    have : (f x - f x₀) / (x - x₀) < 0 := hslope ▸ hzero ▸ hanti hc.1
    have := div_mul_cancel₀ (f x - f x₀) (sub_pos.mpr hgt).ne'; nlinarith [sub_pos.mpr hgt]

private lemma sum_a_sub_div_exp (a μ_lam μ_θ : ℝ) (n : ℕ) (y : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, a * (y i - a * μ_θ) / Real.exp μ_lam =
      (a * ∑ i ∈ Finset.range n, y i - a ^ 2 * (n : ℝ) * μ_θ) / Real.exp μ_lam := by
  rw [← Finset.sum_div]; congr 1
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]; ring

/-- First-order stationarity characterization of `linearUpdateMuTheta`. -/
theorem linearUpdateMuTheta_deriv_eq_zero_iff (a m_θ : ℝ) {s_θ : ℝ} (hs_θ : 0 < s_θ)
    (m_lam s_lam : ℝ) {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) (μ_lam : ℝ) {σ_lam : ℝ}
    (hσ_lam : 0 ≤ σ_lam) (μ_θ : ℝ) :
    deriv (linearEnergyTheta a m_θ s_θ m_lam s_lam n y μ_lam σ_lam) μ_θ = 0 ↔
      μ_θ = linearUpdateMuTheta a m_θ s_θ n y μ_lam σ_lam := by
  rw [(hasDerivAt_linearEnergyTheta a m_θ s_θ m_lam s_lam n y μ_lam σ_lam μ_θ).deriv,
    linearUpdateMuTheta_def, sum_a_sub_div_exp]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : 0 < a ^ 2 * (1 + σ_lam / 2) + Real.exp μ_lam / ((n : ℝ) * s_θ ^ 2) := by
    have : 0 ≤ a ^ 2 * (1 + σ_lam / 2) := by positivity
    have : 0 < Real.exp μ_lam / ((n : ℝ) * s_θ ^ 2) := by positivity
    linarith
  have hid : ((1 + σ_lam / 2) *
        ((a * ∑ i ∈ Finset.range n, y i - a ^ 2 * (n : ℝ) * μ_θ) / Real.exp μ_lam)
        + (m_θ - μ_θ) / s_θ ^ 2) * (Real.exp μ_lam / (n : ℝ)) =
      (a * (1 + σ_lam / 2) * ((∑ i ∈ Finset.range n, y i) / (n : ℝ))
        + Real.exp μ_lam * m_θ / ((n : ℝ) * s_θ ^ 2))
      - μ_θ * (a ^ 2 * (1 + σ_lam / 2) + Real.exp μ_lam / ((n : ℝ) * s_θ ^ 2)) := by
    field_simp [(Real.exp_pos μ_lam).ne', hn_pos.ne', hs_θ.ne']; ring
  constructor
  · intro h; rw [eq_div_iff hden.ne']; rw [h, zero_mul] at hid; linarith
  · intro h; subst h; rw [div_mul_cancel₀ _ hden.ne', sub_self] at hid
    exact (mul_eq_zero.mp hid).resolve_right (by positivity)

/-- Strict unique global maximality of `linearUpdateMuTheta` for `I_θ`. -/
theorem linearUpdateMuTheta_isUniqueGlobalMax (a m_θ : ℝ) {s_θ : ℝ} (hs_θ : 0 < s_θ)
    (m_lam s_lam : ℝ) {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) (μ_lam : ℝ) {σ_lam : ℝ}
    (hσ_lam : 0 ≤ σ_lam) :
    ∀ μ_θ, μ_θ ≠ linearUpdateMuTheta a m_θ s_θ n y μ_lam σ_lam →
      linearEnergyTheta a m_θ s_θ m_lam s_lam n y μ_lam σ_lam μ_θ <
        linearEnergyTheta a m_θ s_θ m_lam s_lam n y μ_lam σ_lam
          (linearUpdateMuTheta a m_θ s_θ n y μ_lam σ_lam) := by
  let f' : ℝ → ℝ := fun t ↦
    (1 + σ_lam / 2) * (∑ i ∈ Finset.range n, a * (y i - a * t) / Real.exp μ_lam)
      + (m_θ - t) / s_θ ^ 2
  have hderiv := hasDerivAt_linearEnergyTheta a m_θ s_θ m_lam s_lam n y μ_lam σ_lam
  have hanti : StrictAnti f' := fun u v huv ↦ by
    have hc : 0 < (1 + σ_lam / 2) * (a ^ 2 * (n : ℝ) / Real.exp μ_lam) + 1 / s_θ ^ 2 := by
      have : 0 ≤ (1 + σ_lam / 2) * (a ^ 2 * (n : ℝ) / Real.exp μ_lam) := by positivity
      have : 0 < 1 / s_θ ^ 2 := by positivity
      linarith
    have : f' u - f' v =
        ((1 + σ_lam / 2) * (a ^ 2 * (n : ℝ) / Real.exp μ_lam) + 1 / s_θ ^ 2) * (v - u) := by
      simp only [f', sum_a_sub_div_exp]; field_simp [(Real.exp_pos μ_lam).ne', hs_θ.ne']; ring
    linarith [mul_pos hc (sub_pos.mpr huv)]
  have hzero : f' (linearUpdateMuTheta a m_θ s_θ n y μ_lam σ_lam) = 0 := by
    dsimp only [f']; rw [← (hderiv _).deriv]
    exact (linearUpdateMuTheta_deriv_eq_zero_iff a m_θ hs_θ m_lam s_lam hn y μ_lam hσ_lam _).mpr rfl
  exact strict_global_max_of_strictAnti_deriv hderiv hanti hzero

/-- Non-strict global maximality of `linearUpdateMuTheta` for `I_θ`. -/
theorem linearEnergyTheta_le_update (a m_θ : ℝ) {s_θ : ℝ} (hs_θ : 0 < s_θ)
    (m_lam s_lam : ℝ) {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) (μ_lam : ℝ) {σ_lam : ℝ}
    (hσ_lam : 0 ≤ σ_lam) (μ_θ : ℝ) :
    linearEnergyTheta a m_θ s_θ m_lam s_lam n y μ_lam σ_lam μ_θ ≤
      linearEnergyTheta a m_θ s_θ m_lam s_lam n y μ_lam σ_lam
        (linearUpdateMuTheta a m_θ s_θ n y μ_lam σ_lam) := by
  by_cases h : μ_θ = linearUpdateMuTheta a m_θ s_θ n y μ_lam σ_lam
  · rw [h]
  · exact (linearUpdateMuTheta_isUniqueGlobalMax a m_θ hs_θ m_lam s_lam hn y μ_lam hσ_lam _ h).le

/-- Derivative of `I_λ` with respect to `μ_lam`. -/
theorem hasDerivAt_linearEnergyLambda (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_θ σ_θ μ_lam : ℝ) :
    HasDerivAt (linearEnergyLambda a m_θ s_θ m_lam s_lam n y μ_θ σ_θ)
      (2⁻¹ * (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) / Real.exp μ_lam
        + 2⁻¹ * (a ^ 2 * (n : ℝ) / Real.exp μ_lam) * σ_θ
        - (μ_lam - m_lam) / s_lam ^ 2 - (n : ℝ) / 2) μ_lam := by
  have hfun : linearEnergyLambda a m_θ s_θ m_lam s_lam n y μ_θ σ_θ = fun l ↦
      linearLogJoint a m_θ s_θ m_lam s_lam n y μ_θ l
        + 2⁻¹ * (-(a ^ 2 * (n : ℝ) / Real.exp l + 1 / s_θ ^ 2)) * σ_θ :=
    funext fun l ↦ by rw [linearEnergyLambda_def, linearHessTheta_def]
  rw [hfun]
  have h2 := ((((hasDerivAt_const_div_exp (a ^ 2 * (n : ℝ)) μ_lam).add_const (1 / s_θ ^ 2)).neg
    |>.const_mul (2 : ℝ)⁻¹).mul_const σ_θ)
  convert (hasDerivAt_linearLogJoint_lambda a m_θ s_θ m_lam s_lam n y μ_θ μ_lam).add h2 using 1
  ring

/-- Second derivative of `I_λ` with respect to `μ_lam`. -/
theorem hasDerivAt_linearEnergyLambda_deriv (a m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_θ σ_θ μ_lam : ℝ) :
    HasDerivAt
      (fun l ↦ 2⁻¹ * (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) / Real.exp l
        + 2⁻¹ * (a ^ 2 * (n : ℝ) / Real.exp l) * σ_θ - (l - m_lam) / s_lam ^ 2 - (n : ℝ) / 2)
      (-2⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) + a ^ 2 * (n : ℝ) * σ_θ)
          / Real.exp μ_lam - 1 / s_lam ^ 2) μ_lam := by
  have h1 := hasDerivAt_const_div_exp (2⁻¹ * ∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) μ_lam
  have h2 := ((hasDerivAt_const_div_exp (a ^ 2 * (n : ℝ)) μ_lam).const_mul (2 : ℝ)⁻¹).mul_const σ_θ
  have h3 : HasDerivAt (fun l ↦ (l - m_lam) / s_lam ^ 2) (1 / s_lam ^ 2) μ_lam := by
    simpa using ((hasDerivAt_id' μ_lam).sub_const m_lam).div_const (s_lam ^ 2)
  convert ((h1.add h2).sub h3).sub_const ((n : ℝ) / 2) using 1; ring

/-- First-order stationarity characterization of `linearUpdateMuLambda` via Lambert's `W`. -/
theorem linearUpdateMuLambda_deriv_eq_zero_iff (a m_θ s_θ m_lam : ℝ) {s_lam : ℝ}
    (hs_lam : 0 < s_lam) {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) (μ_θ : ℝ) {σ_θ : ℝ}
    (hσ_θ : 0 ≤ σ_θ) (μ_lam : ℝ) :
    deriv (linearEnergyLambda a m_θ s_θ m_lam s_lam n y μ_θ σ_θ) μ_lam = 0 ↔
      μ_lam = linearUpdateMuLambda a m_lam s_lam n y μ_θ σ_θ := by
  rw [(hasDerivAt_linearEnergyLambda a m_θ s_θ m_lam s_lam n y μ_θ σ_θ μ_lam).deriv,
    linearUpdateMuLambda_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set S : ℝ := ∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2
  set g : ℝ := 2⁻¹ * S / Real.exp μ_lam + 2⁻¹ * (a ^ 2 * (n : ℝ) / Real.exp μ_lam) * σ_θ
    - (μ_lam - m_lam) / s_lam ^ 2 - (n : ℝ) / 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : g * (2 * Real.exp μ_lam) = (S + a ^ 2 * (n : ℝ) * σ_θ)
      - Real.exp μ_lam * ((2 / s_lam ^ 2) * μ_lam + ((n : ℝ) - 2 * m_lam / s_lam ^ 2)) := by
    dsimp only [g]; field_simp [(Real.exp_pos μ_lam).ne', hs_lam.ne']; ring
  have hstep : g = 0 ↔
      Real.exp μ_lam * ((2 / s_lam ^ 2) * μ_lam + ((n : ℝ) - 2 * m_lam / s_lam ^ 2)) =
        S + a ^ 2 * (n : ℝ) * σ_θ := by
    refine ⟨fun h ↦ by rw [h, zero_mul] at hid; linarith, fun h ↦ ?_⟩
    exact (mul_eq_zero.mp (by linarith : g * (2 * Real.exp μ_lam) = 0)).resolve_right
      (by positivity)
  rw [show _ = (0 : ℝ) ↔ _ from hstep,
    exp_mul_linear_eq_iff_lambertW (by positivity) (by positivity)]
  have hca : ((n : ℝ) - 2 * m_lam / s_lam ^ 2) / (2 / s_lam ^ 2) =
      (n : ℝ) * (s_lam ^ 2 / 2) - m_lam := by field_simp [hs_lam.ne']
  rw [hca, show (S + a ^ 2 * (n : ℝ) * σ_θ) * Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)
      / (2 / s_lam ^ 2) = (n : ℝ) * (s_lam ^ 2 / 2) * (S / (n : ℝ) + a ^ 2 * σ_θ)
      * Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) by field_simp [hs_lam.ne', hn_pos.ne']]

/-- Strict unique global maximality of `linearUpdateMuLambda` for `I_λ`. -/
theorem linearUpdateMuLambda_isUniqueGlobalMax (a m_θ s_θ m_lam : ℝ) {s_lam : ℝ}
    (hs_lam : 0 < s_lam) {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) (μ_θ : ℝ) {σ_θ : ℝ} (hσ_θ : 0 ≤ σ_θ) :
    ∀ μ_lam, μ_lam ≠ linearUpdateMuLambda a m_lam s_lam n y μ_θ σ_θ →
      linearEnergyLambda a m_θ s_θ m_lam s_lam n y μ_θ σ_θ μ_lam <
        linearEnergyLambda a m_θ s_θ m_lam s_lam n y μ_θ σ_θ
          (linearUpdateMuLambda a m_lam s_lam n y μ_θ σ_θ) := by
  let f' : ℝ → ℝ := fun l ↦
    2⁻¹ * (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) / Real.exp l
      + 2⁻¹ * (a ^ 2 * (n : ℝ) / Real.exp l) * σ_θ - (l - m_lam) / s_lam ^ 2 - (n : ℝ) / 2
  have hderiv := hasDerivAt_linearEnergyLambda a m_θ s_θ m_lam s_lam n y μ_θ σ_θ
  have hanti : StrictAnti f' := strictAnti_of_deriv_neg fun l ↦ by
    rw [(hasDerivAt_linearEnergyLambda_deriv a m_lam s_lam n y μ_θ σ_θ l).deriv]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have : 0 ≤ 2⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) + a ^ 2 * (n : ℝ) * σ_θ)
        / Real.exp l := by positivity
    have : 0 < 1 / s_lam ^ 2 := by positivity
    have : -2⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) + a ^ 2 * (n : ℝ) * σ_θ)
        / Real.exp l = -(2⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2)
          + a ^ 2 * (n : ℝ) * σ_θ) / Real.exp l) := by ring
    linarith
  have hzero : f' (linearUpdateMuLambda a m_lam s_lam n y μ_θ σ_θ) = 0 := by
    dsimp only [f']; rw [← (hderiv _).deriv]
    exact (linearUpdateMuLambda_deriv_eq_zero_iff a m_θ s_θ m_lam hs_lam hn y μ_θ hσ_θ _).mpr rfl
  exact strict_global_max_of_strictAnti_deriv hderiv hanti hzero

/-- Non-strict global maximality of `linearUpdateMuLambda` for `I_λ`. -/
theorem linearEnergyLambda_le_update (a m_θ s_θ m_lam : ℝ) {s_lam : ℝ} (hs_lam : 0 < s_lam)
    {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) (μ_θ : ℝ) {σ_θ : ℝ} (hσ_θ : 0 ≤ σ_θ) (μ_lam : ℝ) :
    linearEnergyLambda a m_θ s_θ m_lam s_lam n y μ_θ σ_θ μ_lam ≤
      linearEnergyLambda a m_θ s_θ m_lam s_lam n y μ_θ σ_θ
        (linearUpdateMuLambda a m_lam s_lam n y μ_θ σ_θ) := by
  by_cases h : μ_lam = linearUpdateMuLambda a m_lam s_lam n y μ_θ σ_θ
  · rw [h]
  · exact (linearUpdateMuLambda_isUniqueGlobalMax a m_θ s_θ m_lam hs_lam hn y μ_θ hσ_θ _ h).le

end VariationalEnergiesAndUpdates

/-! ### 3. Fixed-Point Characterization, A Priori Bounds, and Universal Existence -/

section FixedPoints

/-- Predicate expressing that `x` is a fixed point of `linearVLUpdate`. -/
def IsLinearVLFixedPoint (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) : Prop := linearVLUpdate a m_θ s_θ m_lam s_lam n y x = x

/-- Definitional unfolding of `IsLinearVLFixedPoint`. -/
theorem isLinearVLFixedPoint_def (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y x =
      (linearVLUpdate a m_θ s_θ m_lam s_lam n y x = x) := by rfl

/-- Componentwise characterization of a Variational Laplace fixed point. -/
@[simp]
theorem isLinearVLFixedPoint_iff (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_θ σ_θ μ_lam σ_lam : ℝ) :
    IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam) ↔
      μ_θ = linearUpdateMuTheta a m_θ s_θ n y μ_lam σ_lam ∧
      σ_θ = linearUpdateSigmaTheta a s_θ n μ_lam ∧
      μ_lam = linearUpdateMuLambda a m_lam s_lam n y μ_θ σ_θ ∧
      σ_lam = linearUpdateSigmaLambda a s_lam n y μ_θ μ_lam := by
  rw [isLinearVLFixedPoint_def, linearVLUpdate_def]; simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; rw [h3, h1] at h4; rw [h1, h2] at h3
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩; have h1' := h1.symm; have h2' := h2.symm
    have h3' : linearUpdateMuLambda a m_lam s_lam n y
        (linearUpdateMuTheta a m_θ s_θ n y μ_lam σ_lam)
        (linearUpdateSigmaTheta a s_θ n μ_lam) = μ_lam := by rw [h1', h2']; exact h3.symm
    exact ⟨h1', h2', h3', by rw [h3', h1']; exact h4.symm⟩

/-- Strict positivity of `linearUpdateSigmaTheta` whenever `s_θ ≠ 0`. -/
theorem linearUpdateSigmaTheta_pos (a : ℝ) {s_θ : ℝ} (hs_θ : s_θ ≠ 0) (n : ℕ) (μ_lam : ℝ) :
    0 < linearUpdateSigmaTheta a s_θ n μ_lam := by rw [linearUpdateSigmaTheta_def]; positivity

/-- Upper bound `linearUpdateSigmaTheta ≤ s_θ ^ 2`. -/
theorem linearUpdateSigmaTheta_le (a s_θ : ℝ) (n : ℕ) (μ_lam : ℝ) :
    linearUpdateSigmaTheta a s_θ n μ_lam ≤ s_θ ^ 2 := by
  rw [linearUpdateSigmaTheta_def, div_le_iff₀ (by positivity)]
  have : 0 ≤ a ^ 2 * (n : ℝ) * s_θ ^ 4 := by positivity
  nlinarith

/-- Strict positivity of `linearUpdateSigmaLambda` whenever `s_lam ≠ 0`. -/
theorem linearUpdateSigmaLambda_pos (a : ℝ) {s_lam : ℝ} (hs_lam : s_lam ≠ 0) (n : ℕ) (y : ℕ → ℝ)
    (μ_θ μ_lam : ℝ) : 0 < linearUpdateSigmaLambda a s_lam n y μ_θ μ_lam := by
  rw [linearUpdateSigmaLambda_def]
  have hS : 0 ≤ ∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden : 0 < (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) * s_lam ^ 2 + 2 * Real.exp μ_lam := by
    have : 0 ≤ (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) * s_lam ^ 2 := by positivity
    linarith [Real.exp_pos μ_lam]
  exact div_pos (by positivity) hden

/-- Upper bound `linearUpdateSigmaLambda ≤ s_lam ^ 2`. -/
theorem linearUpdateSigmaLambda_le (a s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ) (μ_θ μ_lam : ℝ) :
    linearUpdateSigmaLambda a s_lam n y μ_θ μ_lam ≤ s_lam ^ 2 := by
  rw [linearUpdateSigmaLambda_def]
  have hS : 0 ≤ ∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden : 0 < (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) * s_lam ^ 2 + 2 * Real.exp μ_lam := by
    have : 0 ≤ (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) * s_lam ^ 2 := by positivity
    linarith [Real.exp_pos μ_lam]
  rw [div_le_iff₀ hden]; have : 0 ≤ (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) * s_lam ^ 4 := by
    positivity
  nlinarith

private lemma abs_weighted_avg_le {A B x z : ℝ} (hA : 0 < A) (hB : 0 < B) :
    |(A * x + B * z) / (A + B)| ≤ |x| + |z| := by
  have hAB : 0 < A + B := add_pos hA hB
  rw [abs_div, abs_of_pos hAB, div_le_iff₀ hAB]
  calc |A * x + B * z| ≤ |A * x| + |B * z| := abs_add_le _ _
    _ = A * |x| + B * |z| := by rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_pos hB]
    _ ≤ (|x| + |z|) * (A + B) := by nlinarith [abs_nonneg x, abs_nonneg z]

/-- Uniform bound on `|linearUpdateMuTheta|` independent of `μ_lam` and `σ_lam ≥ 0`. -/
theorem abs_linearUpdateMuTheta_le {a : ℝ} (ha : a ≠ 0) (m_θ : ℝ) {s_θ : ℝ} (hs_θ : 0 < s_θ)
    {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) (μ_lam : ℝ) {σ_lam : ℝ} (hσ_lam : 0 ≤ σ_lam) :
    |linearUpdateMuTheta a m_θ s_θ n y μ_lam σ_lam| ≤
      |(∑ i ∈ Finset.range n, y i) / (n : ℝ) / a| + |m_θ| := by
  rw [linearUpdateMuTheta_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set A : ℝ := a ^ 2 * (1 + σ_lam / 2); set B : ℝ := Real.exp μ_lam / ((n : ℝ) * s_θ ^ 2)
  set ybar : ℝ := (∑ i ∈ Finset.range n, y i) / (n : ℝ)
  rw [show (a * (1 + σ_lam / 2) * ybar + Real.exp μ_lam * m_θ / ((n : ℝ) * s_θ ^ 2)) / (A + B) =
      (A * (ybar / a) + B * m_θ) / (A + B) by
    dsimp only [A, B]; field_simp [ha, hn_pos.ne', hs_θ.ne']]
  exact abs_weighted_avg_le (by positivity) (by positivity)

section FixedPointProps

variable {a m_θ s_θ m_lam s_lam : ℝ} {n : ℕ} {y : ℕ → ℝ} {μ_θ σ_θ μ_lam σ_lam : ℝ}

/-- Positivity `0 < σ_θ` at any fixed point when `s_θ ≠ 0`. -/
theorem IsLinearVLFixedPoint.sigmaTheta_pos (hs_θ : s_θ ≠ 0)
    (hx : IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam)) : 0 < σ_θ :=
  ((isLinearVLFixedPoint_iff ..).mp hx).2.1 ▸ linearUpdateSigmaTheta_pos a hs_θ n μ_lam

/-- Upper bound `σ_θ ≤ s_θ ^ 2` at any fixed point. -/
theorem IsLinearVLFixedPoint.sigmaTheta_le
    (hx : IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam)) :
    σ_θ ≤ s_θ ^ 2 :=
  ((isLinearVLFixedPoint_iff ..).mp hx).2.1 ▸ linearUpdateSigmaTheta_le a s_θ n μ_lam

/-- Positivity `0 < σ_lam` at any fixed point when `s_lam ≠ 0`. -/
theorem IsLinearVLFixedPoint.sigmaLambda_pos (hs_lam : s_lam ≠ 0)
    (hx : IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam)) : 0 < σ_lam :=
  ((isLinearVLFixedPoint_iff ..).mp hx).2.2.2 ▸ linearUpdateSigmaLambda_pos a hs_lam n y μ_θ μ_lam

/-- Upper bound `σ_lam ≤ s_lam ^ 2` at any fixed point. -/
theorem IsLinearVLFixedPoint.sigmaLambda_le
    (hx : IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam)) :
    σ_lam ≤ s_lam ^ 2 :=
  ((isLinearVLFixedPoint_iff ..).mp hx).2.2.2 ▸ linearUpdateSigmaLambda_le a s_lam n y μ_θ μ_lam

/-- Mean bound `|μ_θ| ≤ |(∑ y_i) / n / a| + |m_θ|` at any fixed point. -/
theorem IsLinearVLFixedPoint.abs_muTheta_le (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : s_lam ≠ 0)
    (hn : 1 ≤ n) (hx : IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam)) :
    |μ_θ| ≤ |(∑ i ∈ Finset.range n, y i) / (n : ℝ) / a| + |m_θ| :=
  ((isLinearVLFixedPoint_iff ..).mp hx).1 ▸
    abs_linearUpdateMuTheta_le ha m_θ hs_θ hn y μ_lam (hx.sigmaLambda_pos hs_lam).le

/-- First-order stationarity of `I_θ` at any fixed point. -/
theorem IsLinearVLFixedPoint.deriv_linearEnergyTheta_eq_zero (hs_θ : 0 < s_θ) (hs_lam : s_lam ≠ 0)
    (hn : 1 ≤ n) (hx : IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam)) :
    deriv (linearEnergyTheta a m_θ s_θ m_lam s_lam n y μ_lam σ_lam) μ_θ = 0 :=
  (linearUpdateMuTheta_deriv_eq_zero_iff a m_θ hs_θ m_lam s_lam hn y μ_lam
    (hx.sigmaLambda_pos hs_lam).le μ_θ).mpr ((isLinearVLFixedPoint_iff ..).mp hx).1

/-- First-order stationarity of `I_λ` at any fixed point. -/
theorem IsLinearVLFixedPoint.deriv_linearEnergyLambda_eq_zero (hs_θ : s_θ ≠ 0) (hs_lam : 0 < s_lam)
    (hn : 1 ≤ n) (hx : IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam)) :
    deriv (linearEnergyLambda a m_θ s_θ m_lam s_lam n y μ_θ σ_θ) μ_lam = 0 :=
  (linearUpdateMuLambda_deriv_eq_zero_iff a m_θ s_θ m_lam hs_lam hn y μ_θ
    (hx.sigmaTheta_pos hs_θ).le μ_lam).mpr ((isLinearVLFixedPoint_iff ..).mp hx).2.2.1

/-- Explicit first-order stationarity equation in `θ` at any fixed point. -/
theorem IsLinearVLFixedPoint.stationarity_theta (hs_θ : 0 < s_θ) (hs_lam : s_lam ≠ 0) (hn : 1 ≤ n)
    (hx : IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam)) :
    (1 + σ_lam / 2) * (∑ i ∈ Finset.range n, a * (y i - a * μ_θ) / Real.exp μ_lam)
      + (m_θ - μ_θ) / s_θ ^ 2 = 0 := by
  rw [← (hasDerivAt_linearEnergyTheta a m_θ s_θ m_lam s_lam n y μ_lam σ_lam μ_θ).deriv]
  exact hx.deriv_linearEnergyTheta_eq_zero hs_θ hs_lam hn

/-- Explicit first-order stationarity equation in `λ` at any fixed point. -/
theorem IsLinearVLFixedPoint.stationarity_lambda (hs_θ : s_θ ≠ 0) (hs_lam : 0 < s_lam) (hn : 1 ≤ n)
    (hx : IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam)) :
    2⁻¹ * (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) / Real.exp μ_lam
      + 2⁻¹ * (a ^ 2 * (n : ℝ) / Real.exp μ_lam) * σ_θ
      - (μ_lam - m_lam) / s_lam ^ 2 - (n : ℝ) / 2 = 0 := by
  rw [← (hasDerivAt_linearEnergyLambda a m_θ s_θ m_lam s_lam n y μ_θ σ_θ μ_lam).deriv]
  exact hx.deriv_linearEnergyLambda_eq_zero hs_θ hs_lam hn

end FixedPointProps

private lemma quad_root_props {u S s_lam : ℝ} (hu : 0 < u) (hS : 0 ≤ S) (hs : 0 < s_lam) :
    let b := S * s_lam ^ 2 - u * (2 + s_lam ^ 2)
    let xv := (-b + Real.sqrt (b ^ 2 + 8 * u * S * s_lam ^ 2)) / 4
    u < xv ∧ xv ≤ u * (1 + s_lam ^ 2 / 2) ∧ 2 * xv ^ 2 + b * xv - u * S * s_lam ^ 2 = 0 := by
  intro b xv; set d : ℝ := b ^ 2 + 8 * u * S * s_lam ^ 2
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by positivity)
  have hsr : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  refine ⟨?_, ?_, ?_⟩
  · have : d - (4 * u + b) ^ 2 = 8 * u ^ 2 * s_lam ^ 2 := by dsimp only [d, b]; ring
    have : 0 < 8 * u ^ 2 * s_lam ^ 2 := by positivity
    have : 4 * u + b < Real.sqrt d := by by_cases hsign : 0 ≤ 4 * u + b <;> nlinarith
    dsimp only [xv]; linarith
  · set R : ℝ := S * s_lam ^ 2 + u * (2 + s_lam ^ 2)
    have : 0 ≤ R := by positivity
    have : R ^ 2 - d = 4 * u * S * s_lam ^ 4 := by dsimp only [R, d, b]; ring
    have : 0 ≤ 4 * u * S * s_lam ^ 4 := by positivity
    have : Real.sqrt d ≤ R := by nlinarith
    have : R - b = 2 * u * (2 + s_lam ^ 2) := by dsimp only [R, b]; ring
    dsimp only [xv]; linarith
  · dsimp only [xv]
    rw [show 2 * ((-b + Real.sqrt d) / 4) ^ 2 + b * ((-b + Real.sqrt d) / 4) - u * S * s_lam ^ 2 =
      (Real.sqrt d ^ 2 - b ^ 2) / 8 - u * S * s_lam ^ 2 by ring, hsq]; dsimp only [d]; ring

/-- **Universal fixed-point existence for `linearVLUpdate`**: for every `a ≠ 0`, `s_θ > 0`,
`s_lam > 0`, `m_θ, m_lam ∈ ℝ`, `n ≥ 1`, and every `y : ℕ → ℝ`, `linearVLUpdate` has a fixed point.
-/
theorem exists_isLinearVLFixedPoint {a : ℝ} (ha : a ≠ 0) (m_θ : ℝ) {s_θ : ℝ} (hs_θ : 0 < s_θ)
    (m_lam : ℝ) {s_lam : ℝ} (hs_lam : 0 < s_lam) {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) :
    ∃ x : ℝ × ℝ × ℝ × ℝ, IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set ybar : ℝ := (∑ i ∈ Finset.range n, y i) / (n : ℝ)
  set c_shift : ℝ := (n : ℝ) * (s_lam ^ 2 / 2) - m_lam
  let μθ : ℝ → ℝ := fun u ↦
    (a * ybar + u * m_θ / ((n : ℝ) * s_θ ^ 2)) / (a ^ 2 + u / ((n : ℝ) * s_θ ^ 2))
  let S : ℝ → ℝ := fun u ↦ ∑ i ∈ Finset.range n, (y i - a * μθ u) ^ 2
  let b : ℝ → ℝ := fun u ↦ S u * s_lam ^ 2 - u * (2 + s_lam ^ 2)
  let xv : ℝ → ℝ := fun u ↦ (-b u + Real.sqrt (b u ^ 2 + 8 * u * S u * s_lam ^ 2)) / 4
  let μL : ℝ → ℝ := fun u ↦ Real.log (xv u)
  let σθ : ℝ → ℝ := fun u ↦ linearUpdateSigmaTheta a s_θ n (μL u)
  let σL : ℝ → ℝ := fun u ↦ linearUpdateSigmaLambda a s_lam n y (μθ u) (μL u)
  let arg : ℝ → ℝ := fun u ↦
    (n : ℝ) * (s_lam ^ 2 / 2) * (S u / (n : ℝ) + a ^ 2 * σθ u) * Real.exp c_shift
  let Φ : ℝ → ℝ := fun u ↦ μL u - linearUpdateMuLambda a m_lam s_lam n y (μθ u) (σθ u)
  have hS_nn (u : ℝ) : 0 ≤ S u := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprops {u : ℝ} (hu : 0 < u) := quad_root_props hu (hS_nn u) hs_lam
  have harg_nn (u : ℝ) : 0 ≤ arg u := by
    have := hS_nn u; have := (linearUpdateSigmaTheta_pos a hs_θ.ne' n (μL u)).le
    dsimp only [arg]; positivity
  have hcont_Φ : ContinuousOn Φ (Set.Ioi 0) := by
    have hμθ : ContinuousOn μθ (Set.Ioi 0) :=
      ContinuousOn.div
        (continuousOn_const.add ((continuousOn_id.mul continuousOn_const).div_const _))
        (continuousOn_const.add (continuousOn_id.div_const _)) fun u hu ↦
          (by have : 0 < u := hu; positivity : 0 < a ^ 2 + u / ((n : ℝ) * s_θ ^ 2)).ne'
    have hS : ContinuousOn S (Set.Ioi 0) := continuousOn_finsetSum _ fun _ _ ↦
      (continuousOn_const.sub (continuousOn_const.mul hμθ)).pow 2
    have hb : ContinuousOn b (Set.Ioi 0) :=
      (hS.mul continuousOn_const).sub (continuousOn_id.mul continuousOn_const)
    have hxv : ContinuousOn xv (Set.Ioi 0) :=
      (hb.neg.add ((hb.pow 2).add
        (((continuousOn_const.mul continuousOn_id).mul hS).mul
          continuousOn_const)).sqrt).div_const 4
    have hμL : ContinuousOn μL (Set.Ioi 0) := hxv.log fun u hu ↦ (hu.trans (hprops hu).1).ne'
    have hσθ : ContinuousOn σθ (Set.Ioi 0) := by
      have hexp := Real.continuous_exp.comp_continuousOn hμL
      rw [show σθ = fun u ↦ Real.exp (μL u) * s_θ ^ 2
        / (a ^ 2 * (n : ℝ) * s_θ ^ 2 + Real.exp (μL u)) from
        funext fun u ↦ linearUpdateSigmaTheta_def a s_θ n (μL u)]
      exact ContinuousOn.div (hexp.mul continuousOn_const) (continuousOn_const.add hexp)
        fun u _ ↦ (by positivity : 0 < a ^ 2 * (n : ℝ) * s_θ ^ 2 + Real.exp (μL u)).ne'
    have harg : ContinuousOn arg (Set.Ioi 0) :=
      (continuousOn_const.mul ((hS.div_const _).add (continuousOn_const.mul hσθ))).mul
        continuousOn_const
    rw [show Φ = fun u ↦ μL u - (Real.lambertW (arg u) - c_shift) from
      funext fun u ↦ by dsimp only [Φ, arg, c_shift]; rw [linearUpdateMuLambda_def]]
    exact hμL.sub ((Real.continuousOn_lambertW.comp harg fun u _ ↦
      by change -Real.exp (-1) ≤ arg u; linarith [Real.exp_pos (-1 : ℝ), harg_nn u]).sub
      continuousOn_const)
  set u_lo : ℝ := Real.exp (-c_shift) / (1 + s_lam ^ 2 / 2)
  have hu_lo_pos : 0 < u_lo := by positivity
  have hΦ_lo : Φ u_lo ≤ 0 := by
    have h1 : xv u_lo ≤ Real.exp (-c_shift) := by
      have : u_lo * (1 + s_lam ^ 2 / 2) = Real.exp (-c_shift) := div_mul_cancel₀ _ (by positivity)
      have : xv u_lo ≤ u_lo * (1 + s_lam ^ 2 / 2) := (hprops hu_lo_pos).2.1; linarith
    have hlog : μL u_lo ≤ -c_shift :=
      (Real.log_le_log (hu_lo_pos.trans (hprops hu_lo_pos).1) h1).trans_eq (Real.log_exp _)
    have hW := Real.lambertW_nonneg (harg_nn u_lo)
    dsimp only [Φ]; rw [linearUpdateMuLambda_def]
    change μL u_lo - (Real.lambertW (arg u_lo) - c_shift) ≤ 0; linarith
  set B_θ : ℝ := |ybar / a| + |m_θ|
  set S_max : ℝ := ∑ i ∈ Finset.range n, (|y i| + |a| * B_θ) ^ 2
  set A_max : ℝ :=
    (n : ℝ) * (s_lam ^ 2 / 2) * (S_max / (n : ℝ) + a ^ 2 * s_θ ^ 2) * Real.exp c_shift
  set u_hi : ℝ := max u_lo (Real.exp (A_max - c_shift))
  have hu_le : u_lo ≤ u_hi := le_max_left _ _
  have hu_hi_pos : 0 < u_hi := hu_lo_pos.trans_le hu_le
  have hΦ_hi : 0 ≤ Φ u_hi := by
    have hμθ_bd : |μθ u_hi| ≤ B_θ := by
      rw [show μθ u_hi = (a ^ 2 * (ybar / a) + (u_hi / ((n : ℝ) * s_θ ^ 2)) * m_θ) /
          (a ^ 2 + u_hi / ((n : ℝ) * s_θ ^ 2)) by
        dsimp only [μθ]; field_simp [ha, hn_pos.ne', hs_θ.ne']]
      exact abs_weighted_avg_le (sq_pos_of_ne_zero ha) (by positivity)
    have hS_le : S u_hi ≤ S_max := Finset.sum_le_sum fun i _ ↦ by
      have habs : |y i - a * μθ u_hi| ≤ |y i| + |a| * B_θ :=
        (abs_sub _ _).trans (by rw [abs_mul]; gcongr)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have harg_le : arg u_hi ≤ A_max := by
      have hσ := linearUpdateSigmaTheta_le a s_θ n (μL u_hi)
      dsimp only [arg, A_max]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_right hS_le hn_pos.le)
          (mul_le_mul_of_nonneg_left hσ (sq_nonneg a))) (by positivity)) (Real.exp_pos _).le
    have hW := (Real.lambertW_le_self (harg_nn u_hi)).trans harg_le
    have hlog : A_max - c_shift ≤ μL u_hi := (Real.log_exp _).symm.trans_le <|
      (Real.log_le_log (Real.exp_pos _) (le_max_right _ _)).trans
        (Real.log_le_log hu_hi_pos (hprops hu_hi_pos).1.le)
    dsimp only [Φ]; rw [linearUpdateMuLambda_def]
    change 0 ≤ μL u_hi - (Real.lambertW (arg u_hi) - c_shift); linarith
  have hsub : Set.Icc u_lo u_hi ⊆ Set.Ioi 0 := fun u hu ↦ hu_lo_pos.trans_le hu.1
  obtain ⟨u, hu_mem, hΦ_zero⟩ := intermediate_value_Icc hu_le (hcont_Φ.mono hsub) ⟨hΦ_lo, hΦ_hi⟩
  have hu_pos : 0 < u := hsub hu_mem
  refine ⟨(μθ u, σθ u, μL u, σL u), (isLinearVLFixedPoint_iff ..).mpr ⟨?_, rfl, ?_, rfl⟩⟩
  · have hxv_pos : 0 < xv u := hu_pos.trans (hprops hu_pos).1
    have hexp_eq : Real.exp (μL u) = xv u := Real.exp_log hxv_pos
    have h1σ : 0 < 1 + σL u / 2 := by
      linarith [linearUpdateSigmaLambda_pos a hs_lam.ne' n y (μθ u) (μL u)]
    have h2σ : (2 + σL u : ℝ) ≠ 0 := by linarith
    have hden_σ : 0 < S u * s_lam ^ 2 + 2 * xv u := by have := hS_nn u; positivity
    have hrel : xv u = u * (1 + σL u / 2) := by
      have hσ_val : σL u = 2 * xv u * s_lam ^ 2 / (S u * s_lam ^ 2 + 2 * xv u) := by
        dsimp only [σL, S]; rw [linearUpdateSigmaLambda_def, hexp_eq]
      rw [hσ_val]
      have hq : 2 * xv u ^ 2 + (S u * s_lam ^ 2 - u * (2 + s_lam ^ 2)) * xv u
          - u * S u * s_lam ^ 2 = 0 := (hprops hu_pos).2.2
      have hden_σ' : s_lam ^ 2 * S u + xv u * 2 ≠ 0 := by linarith
      field_simp [hden_σ.ne', hden_σ']; linarith
    rw [linearUpdateMuTheta_def, hexp_eq, hrel]
    have hden_μ : 0 < a ^ 2 + u / ((n : ℝ) * s_θ ^ 2) := by positivity
    dsimp only [μθ, ybar]; field_simp [h1σ.ne', h2σ, hn_pos.ne', hs_θ.ne', hden_μ.ne']
  · exact sub_eq_zero.mp hΦ_zero

end FixedPoints

/-! ### 4. Fisher Information Matrix, Score Vector, and Expected Negative Hessian -/

section FisherInformation

/-- Fisher information matrix `I(θ₀, λ₀) = diag(a² / exp λ₀, 1 / 2)` of the linear model. -/
noncomputable def linearFisherInfo (a lam₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![a ^ 2 / Real.exp lam₀, (2 : ℝ)⁻¹]

/-- Definitional unfolding of `linearFisherInfo`. -/
theorem linearFisherInfo_def (a lam₀ : ℝ) :
    linearFisherInfo a lam₀ = Matrix.diagonal ![a ^ 2 / Real.exp lam₀, (2 : ℝ)⁻¹] := by rfl

/-- Inverse Fisher information matrix `I(θ₀, λ₀)⁻¹ = diag(exp λ₀ / a², 2)` of the linear model. -/
noncomputable def linearFisherInfoInv (a lam₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![Real.exp lam₀ / a ^ 2, 2]

/-- Definitional unfolding of `linearFisherInfoInv`. -/
theorem linearFisherInfoInv_def (a lam₀ : ℝ) :
    linearFisherInfoInv a lam₀ = Matrix.diagonal ![Real.exp lam₀ / a ^ 2, 2] := by rfl

/-- `linearFisherInfo a lam₀` is symmetric positive definite whenever `a ≠ 0`. -/
theorem posDef_linearFisherInfo {a : ℝ} (ha : a ≠ 0) (lam₀ : ℝ) :
    (linearFisherInfo a lam₀).PosDef := by
  rw [linearFisherInfo_def, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · change 0 < a ^ 2 / Real.exp lam₀; positivity
  · change 0 < (2 : ℝ)⁻¹; positivity

/-- Exact matrix inverse `(linearFisherInfo a lam₀)⁻¹ = linearFisherInfoInv a lam₀` for `a ≠ 0`. -/
theorem inv_linearFisherInfo {a : ℝ} (ha : a ≠ 0) (lam₀ : ℝ) :
    (linearFisherInfo a lam₀)⁻¹ = linearFisherInfoInv a lam₀ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [linearFisherInfo_def, linearFisherInfoInv_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp
  field_simp [ha, (Real.exp_pos lam₀).ne']

/-- Single-sample score vector `∇_{(θ, λ)} log p(y | θ, λ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def linearScore (a θ lam y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a * (y - a * θ) / Real.exp lam, 2⁻¹ * ((y - a * θ) ^ 2 / Real.exp lam - 1)]

/-- Definitional unfolding of `linearScore`. -/
theorem linearScore_def (a θ lam y : ℝ) :
    linearScore a θ lam y = WithLp.toLp 2
      ![a * (y - a * θ) / Real.exp lam, 2⁻¹ * ((y - a * θ) ^ 2 / Real.exp lam - 1)] := by rfl

/-- First coordinate (`θ`-score) of `linearScore`. -/
@[simp]
theorem linearScore_apply_zero (a θ lam y : ℝ) :
    linearScore a θ lam y 0 = a * (y - a * θ) / Real.exp lam := by rfl

/-- Second coordinate (`λ`-score) of `linearScore`. -/
@[simp]
theorem linearScore_apply_one (a θ lam y : ℝ) :
    linearScore a θ lam y 1 = 2⁻¹ * ((y - a * θ) ^ 2 / Real.exp lam - 1) := by rfl

/-- Single-sample log-likelihood Hessian matrix `∇²_{(θ, λ)} log p(y | θ, λ)`. -/
noncomputable def linearLogLikHess (a θ lam y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(a ^ 2 / Real.exp lam)
    | 0, 1 => -(a * (y - a * θ) / Real.exp lam)
    | 1, 0 => -(a * (y - a * θ) / Real.exp lam)
    | 1, 1 => -(2⁻¹ * (y - a * θ) ^ 2 / Real.exp lam)

/-- Definitional unfolding of `linearLogLikHess`. -/
theorem linearLogLikHess_def (a θ lam y : ℝ) :
    linearLogLikHess a θ lam y = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(a ^ 2 / Real.exp lam)
      | 0, 1 => -(a * (y - a * θ) / Real.exp lam)
      | 1, 0 => -(a * (y - a * θ) / Real.exp lam)
      | 1, 1 => -(2⁻¹ * (y - a * θ) ^ 2 / Real.exp lam) := by rfl

section ScoreDerivs

variable (a θ lam y : ℝ)

/-- Partial derivative of the single-sample log-likelihood with respect to `θ`. -/
theorem hasDerivAt_log_gaussianPDFReal_theta :
    HasDerivAt (fun t ↦ Real.log (gaussianPDFReal (a * t) (Real.exp lam).toNNReal y))
      (linearScore a θ lam y 0) θ := by
  simp_rw [log_gaussianPDFReal_exp]
  have h2 := (((hasDerivAt_const_sub_mul y a θ).pow 2).const_mul (2 : ℝ)⁻¹).div_const (Real.exp lam)
  convert (hasDerivAt_const θ (-2⁻¹ * Real.log (2 * Real.pi) - 2⁻¹ * lam)).sub h2 using 1
  simp only [linearScore_apply_zero]; ring

/-- Partial derivative of the single-sample log-likelihood with respect to `λ`. -/
theorem hasDerivAt_log_gaussianPDFReal_lambda :
    HasDerivAt (fun l ↦ Real.log (gaussianPDFReal (a * θ) (Real.exp l).toNNReal y))
      (linearScore a θ lam y 1) lam := by
  simp_rw [log_gaussianPDFReal_exp]
  have h1 : HasDerivAt (fun l ↦ 2⁻¹ * l) (2 : ℝ)⁻¹ lam := by
    simpa using (hasDerivAt_id' lam).const_mul (2 : ℝ)⁻¹
  convert ((hasDerivAt_const lam (-2⁻¹ * Real.log (2 * Real.pi))).sub h1).sub
    (hasDerivAt_const_div_exp (2⁻¹ * (y - a * θ) ^ 2) lam) using 1
  simp only [linearScore_apply_one]; ring

/-- Partial derivative of the `θ`-score in `θ` equals the `(0, 0)` Hessian entry. -/
theorem hasDerivAt_linearScore_zero_theta :
    HasDerivAt (fun t ↦ linearScore a t lam y 0) (linearLogLikHess a θ lam y 0 0) θ := by
  simp_rw [linearScore_apply_zero]
  convert ((hasDerivAt_const_sub_mul y a θ).const_mul a).div_const (Real.exp lam) using 1
  rw [linearLogLikHess_def]; simp only [Matrix.of_apply]; ring

/-- Partial derivative of the `θ`-score in `λ` equals the `(0, 1)` Hessian entry. -/
theorem hasDerivAt_linearScore_zero_lambda :
    HasDerivAt (fun l ↦ linearScore a θ l y 0) (linearLogLikHess a θ lam y 0 1) lam := by
  simp_rw [linearScore_apply_zero]
  convert hasDerivAt_const_div_exp (a * (y - a * θ)) lam using 1
  rw [linearLogLikHess_def]; simp only [Matrix.of_apply]; ring

/-- Partial derivative of the `λ`-score in `θ` equals the `(1, 0)` Hessian entry. -/
theorem hasDerivAt_linearScore_one_theta :
    HasDerivAt (fun t ↦ linearScore a t lam y 1) (linearLogLikHess a θ lam y 1 0) θ := by
  simp_rw [linearScore_apply_one]
  convert ((((hasDerivAt_const_sub_mul y a θ).pow 2).div_const (Real.exp lam)).sub_const
    1).const_mul (2 : ℝ)⁻¹ using 1
  rw [linearLogLikHess_def]; simp only [Matrix.of_apply]; ring

/-- Partial derivative of the `λ`-score in `λ` equals the `(1, 1)` Hessian entry. -/
theorem hasDerivAt_linearScore_one_lambda :
    HasDerivAt (fun l ↦ linearScore a θ l y 1) (linearLogLikHess a θ lam y 1 1) lam := by
  simp_rw [linearScore_apply_one]
  convert ((hasDerivAt_const_div_exp ((y - a * θ) ^ 2) lam).sub_const 1).const_mul (2 : ℝ)⁻¹ using 1
  rw [linearLogLikHess_def]; simp only [Matrix.of_apply]; ring

end ScoreDerivs

private lemma continuous_linearScore (a θ lam : ℝ) : Continuous (linearScore a θ lam) := by
  rw [show linearScore a θ lam = fun y ↦ WithLp.toLp 2
      ![a * (y - a * θ) / Real.exp lam, 2⁻¹ * ((y - a * θ) ^ 2 / Real.exp lam - 1)] from
    funext (linearScore_def a θ lam)]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (continuous_const.mul (continuous_id.sub continuous_const)).div_const _
  · exact continuous_const.mul
      ((((continuous_id.sub continuous_const).pow 2).div_const _).sub continuous_const)

private lemma integrable_sub_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun y : ℝ ↦ (y - m) ^ k) (gaussianReal m v) := by
  have h := TauCeti.integrable_pow_gaussianReal 0 v k
  have hmap : (gaussianReal m v).map (fun y ↦ y - m) = gaussianReal 0 v := by
    simpa using gaussianReal_map_sub_const (μ := m) (v := v) m
  rw [← hmap] at h
  exact (integrable_map_measure h.aestronglyMeasurable
    (continuous_id.sub continuous_const).aemeasurable).mp h

private lemma integral_sub_pow_one_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ y, (y - m) ∂gaussianReal m v = 0 := by
  simpa [centralMoment, integral_id_gaussianReal] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal m v 0

private lemma integral_sub_pow_two_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ y, (y - m) ^ 2 ∂gaussianReal m v = (v : ℝ) := by
  simpa [Nat.doubleFactorial] using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m v 1

private lemma integral_sub_pow_three_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ y, (y - m) ^ 3 ∂gaussianReal m v = 0 := by
  simpa [centralMoment, integral_id_gaussianReal] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal m v 1

section ScoreMoments

variable (a θ₀ lam₀ : ℝ)

/-- Square-integrability of `linearScore` under the true Gaussian data distribution. -/
theorem memLp_two_linearScore :
    MemLp (linearScore a θ₀ lam₀) 2 (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) := by
  set v₀ : ℝ≥0 := (Real.exp lam₀).toNNReal
  rw [memLp_two_iff_integrable_sq_norm (continuous_linearScore a θ₀ lam₀).aestronglyMeasurable]
  have hnorm (y : ℝ) : ‖linearScore a θ₀ lam₀ y‖ ^ 2 =
      (a ^ 2 / Real.exp lam₀ ^ 2) * (y - a * θ₀) ^ 2
        + (4⁻¹ / Real.exp lam₀ ^ 2) * (y - a * θ₀) ^ 4
        - (2⁻¹ / Real.exp lam₀) * (y - a * θ₀) ^ 2 + 4⁻¹ := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, linearScore_apply_zero, linearScore_apply_one]; ring
  simp_rw [hnorm]
  have h2 := integrable_sub_pow_gaussianReal (a * θ₀) v₀ 2
  have h4 := integrable_sub_pow_gaussianReal (a * θ₀) v₀ 4
  exact (((h2.const_mul _).add (h4.const_mul _)).sub (h2.const_mul _)).add (integrable_const _)

/-- Mean-zero property of the linear-model score under the true data distribution. -/
theorem integral_linearScore_gaussianReal :
    ∫ y, linearScore a θ₀ lam₀ y ∂gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal = 0 := by
  set v₀ : ℝ≥0 := (Real.exp lam₀).toNNReal
  have hcoe : (v₀ : ℝ) = Real.exp lam₀ := Real.coe_toNNReal _ (Real.exp_pos lam₀).le
  have hint : Integrable (linearScore a θ₀ lam₀) (gaussianReal (a * θ₀) v₀) :=
    (memLp_two_linearScore a θ₀ lam₀).integrable one_le_two
  ext i
  rw [eval_integral_piLp (fun j ↦ by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hint) i]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, linearScore_apply_zero,
    linearScore_apply_one, PiLp.zero_apply]
  · rw [show (fun y ↦ a * (y - a * θ₀) / Real.exp lam₀) =
        fun y ↦ (a / Real.exp lam₀) * (y - a * θ₀) from funext fun _ ↦ by ring,
      integral_const_mul, integral_sub_pow_one_gaussianReal, mul_zero]
  · have h2 := integrable_sub_pow_gaussianReal (a * θ₀) v₀ 2
    rw [integral_const_mul, integral_sub (h2.div_const _) (integrable_const 1), integral_div,
      integral_sub_pow_two_gaussianReal, hcoe, integral_const, probReal_univ, one_smul,
      div_self (Real.exp_pos lam₀).ne', sub_self, mul_zero]

/-- **Score covariance identity**: the covariance matrix of `linearScore` under
`N(a θ₀, exp λ₀)` equals `linearFisherInfo a lam₀`. -/
theorem covMatrix_map_linearScore_gaussianReal :
    TauCeti.covMatrix
        ((gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal).map (linearScore a θ₀ lam₀)) =
      linearFisherInfo a lam₀ := by
  set v₀ : ℝ≥0 := (Real.exp lam₀).toNNReal
  set P : Measure ℝ := gaussianReal (a * θ₀) v₀
  set s : ℝ → EuclideanSpace ℝ (Fin 2) := linearScore a θ₀ lam₀
  have hcoe : (v₀ : ℝ) = Real.exp lam₀ := Real.coe_toNNReal _ (Real.exp_pos lam₀).le
  have hs_meas : AEMeasurable s P := (continuous_linearScore a θ₀ lam₀).aemeasurable
  have hmean_coord (i : Fin 2) : ∫ z, z i ∂(P.map s) = 0 := by
    have hpm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) (P.map s) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable
    rw [integral_map hs_meas hpm]
    have hint : Integrable s P := (memLp_two_linearScore a θ₀ lam₀).integrable one_le_two
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
      (integral_linearScore_gaussianReal a θ₀ lam₀)
    rwa [eval_integral_piLp (fun j ↦ by
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hint) i, PiLp.zero_apply] at h0
  have hcov (i j : Fin 2) : TauCeti.covMatrix (P.map s) i j = ∫ y, s y i * s y j ∂P := by
    rw [TauCeti.covMatrix_apply, covariance, hmean_coord i, hmean_coord j]; simp only [sub_zero]
    exact integral_map hs_meas ((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))).aestronglyMeasurable)
  have hexp : Real.exp lam₀ ≠ 0 := (Real.exp_pos lam₀).ne'
  have h1 : Integrable (fun y ↦ y - a * θ₀) P := by
    simpa using integrable_sub_pow_gaussianReal (a * θ₀) v₀ 1
  have h2 := integrable_sub_pow_gaussianReal (a * θ₀) v₀ 2
  have h3 := integrable_sub_pow_gaussianReal (a * θ₀) v₀ 3
  have h4 := integrable_sub_pow_gaussianReal (a * θ₀) v₀ 4
  have hoff : ∫ y, s y 0 * s y 1 ∂P = 0 := by
    rw [show (fun y ↦ s y 0 * s y 1) = fun y ↦ (a / (2 * Real.exp lam₀ ^ 2)) * (y - a * θ₀) ^ 3
          - (a / (2 * Real.exp lam₀)) * (y - a * θ₀) from
        funext fun _ ↦ by simp only [s, linearScore_apply_zero, linearScore_apply_one]; ring,
      integral_sub (h3.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul,
      integral_sub_pow_three_gaussianReal, integral_sub_pow_one_gaussianReal]; ring
  ext i j; rw [hcov i j, linearFisherInfo_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.diagonal_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero]
  · rw [show (fun y ↦ s y 0 * s y 0) = fun y ↦ (a ^ 2 / Real.exp lam₀ ^ 2) * (y - a * θ₀) ^ 2 from
        funext fun _ ↦ by simp only [s, linearScore_apply_zero]; ring,
      integral_const_mul, integral_sub_pow_two_gaussianReal, hcoe]
    change a ^ 2 / Real.exp lam₀ ^ 2 * Real.exp lam₀ = a ^ 2 / Real.exp lam₀; field_simp [hexp]
  · exact hoff
  · simpa only [mul_comm] using hoff
  · have h42 : Integrable (fun y ↦ (4⁻¹ / Real.exp lam₀ ^ 2) * (y - a * θ₀) ^ 4
        - (2⁻¹ / Real.exp lam₀) * (y - a * θ₀) ^ 2) P := (h4.const_mul _).sub (h2.const_mul _)
    rw [show (fun y ↦ s y 1 * s y 1) = fun y ↦ ((4⁻¹ / Real.exp lam₀ ^ 2) * (y - a * θ₀) ^ 4
          - (2⁻¹ / Real.exp lam₀) * (y - a * θ₀) ^ 2) + 4⁻¹ from
        funext fun _ ↦ by simp only [s, linearScore_apply_one]; ring,
      integral_add h42 (integrable_const _), integral_sub (h4.const_mul _) (h2.const_mul _),
      integral_const_mul, integral_const_mul,
      TauCeti.Probability.integral_sub_pow_four_gaussianReal, integral_sub_pow_two_gaussianReal,
      hcoe, integral_const, probReal_univ, one_smul]
    change 4⁻¹ / Real.exp lam₀ ^ 2 * (3 * Real.exp lam₀ ^ 2)
      - 2⁻¹ / Real.exp lam₀ * Real.exp lam₀ + 4⁻¹ = 2⁻¹
    field_simp [hexp]; ring

/-- **Expected negative Hessian identity**: the entrywise negative expectation of
`linearLogLikHess` under `N(a θ₀, exp λ₀)` equals `linearFisherInfo a lam₀`. -/
theorem neg_integral_linearLogLikHess_gaussianReal :
    Matrix.of (fun i j ↦ -(∫ y, linearLogLikHess a θ₀ lam₀ y i j
        ∂gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal)) =
      linearFisherInfo a lam₀ := by
  set v₀ : ℝ≥0 := (Real.exp lam₀).toNNReal
  have hcoe : (v₀ : ℝ) = Real.exp lam₀ := Real.coe_toNNReal _ (Real.exp_pos lam₀).le
  have hexp : Real.exp lam₀ ≠ 0 := (Real.exp_pos lam₀).ne'
  have hoff : -(∫ y, -(a * (y - a * θ₀) / Real.exp lam₀) ∂gaussianReal (a * θ₀) v₀) = 0 := by
    rw [show (fun y ↦ -(a * (y - a * θ₀) / Real.exp lam₀)) =
        fun y ↦ -(a / Real.exp lam₀) * (y - a * θ₀) from funext fun _ ↦ by ring,
      integral_const_mul, integral_sub_pow_one_gaussianReal, mul_zero, neg_zero]
  ext i j; rw [Matrix.of_apply, linearFisherInfo_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, linearLogLikHess_def, Matrix.of_apply,
      Matrix.diagonal_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
  · rw [integral_const, probReal_univ, one_smul, neg_neg]; rfl
  · exact hoff
  · exact hoff
  · rw [show (fun y ↦ -(2⁻¹ * (y - a * θ₀) ^ 2 / Real.exp lam₀)) =
        fun y ↦ -(2⁻¹ / Real.exp lam₀) * (y - a * θ₀) ^ 2 from funext fun _ ↦ by ring,
      integral_const_mul, integral_sub_pow_two_gaussianReal, hcoe]
    change -(-(2⁻¹ / Real.exp lam₀) * Real.exp lam₀) = 2⁻¹; field_simp [hexp]

end ScoreMoments

end FisherInformation

end Papers.arxiv_2507_17697
