module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Baptista, Panagiota Birmpa, Markos
   A. Katsoulakis, Luc Rey-Bellet, Benjamin J. Zhang, "Proximal optimal transport divergences",
   arXiv:2505.12097, https://arxiv.org/abs/2505.12097. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2505_12097.Applications
public import Papers.arxiv_2505_12097.Defs

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Proximal Optimal Transport Divergences: Explicit Gaussian Formulas

This module formalizes Appendix F of *Proximal optimal transport divergences* (`arXiv:2505.12097`),
deriving exact closed-form expressions for the proximal 2-Wasserstein KL divergence between
one-dimensional Gaussians and between multivariate Gaussians with commuting covariance matrices,
together with uniqueness of the optimal intermediate Gaussian distribution.

## Main declarations

- `gaussianProxMean`, `gaussianProxStd`, `gaussianProxVar`, `gaussianProxVal`:
  Closed-form parameters and value for the 1D proximal 2-Wasserstein KL divergence.
- `gaussianProxStd_pos`, `gaussianProxVar_ne_zero`, `gaussianProxStd_stationarity`,
  `gaussianProxStd_stationarity_sq`: Positivity and stationarity identities for the optimal
  intermediate standard deviation.
- `proxWassersteinKLDiv_gaussianReal`, `proxWassersteinKLDiv_gaussianReal_attained`,
  `proxWassersteinKLDiv_gaussianReal_unique_minimizer`: Theorem F.1 (explicit 1D Gaussian formula,
  attainment by the optimal Gaussian, and uniqueness of the minimizer).
- `exists_orthonormalBasis_eigenvectors_of_commute`, `multivariateGaussian_diagonal_eq_map_pi`:
  Simultaneous orthogonal diagonalization of commuting symmetric matrices and identification of
  diagonal multivariate Gaussians with products of 1D Gaussians.
- `commutingGaussianProxMean`, `commutingGaussianProxCovSqrt`, `commutingGaussianProxCov`,
  `commutingGaussianProxCovSqrt_posDef`, `proxWassersteinKLDiv_commuting_multivariateGaussian`,
  `proxWassersteinKLDiv_commuting_multivariateGaussian_unique`: Repaired Theorem F.2 for
  multivariate Gaussians with commuting covariances.
- `printedGaussianProxCovSqrt`, `counterexample_commuting_gaussian_printed_formula`:
  Counterexample showing that the printed inverse exponent inside the inner square root of
  Theorem F.2 in `arXiv:2505.12097` fails even in dimension `1` for `P = Q = N(0, 1)`.

## Source correspondence

- `journal.tex` (`arXiv:2505.12097`), Appendix F:
  - Theorem F.1 (`\label{thm:1dgaussian}`, `\eqref{eq:meanR}`–`\eqref{eq:d2r}`,
    `\eqref{eq:stationarity1}`, `\eqref{eq:stationarity2}`): `gaussianProxMean`, `gaussianProxStd`,
    `gaussianProxVar`, `gaussianProxVal`, `gaussianProxStd_stationarity`,
    `gaussianProxStd_stationarity_sq`, `proxWassersteinKLDiv_gaussianReal`,
    `proxWassersteinKLDiv_gaussianReal_attained`,
    `proxWassersteinKLDiv_gaussianReal_unique_minimizer`.
  - Theorem F.2 (`\label{thm:commuting.gaussian}`): `commutingGaussianProxMean`,
    `commutingGaussianProxCovSqrt`, `commutingGaussianProxCov`,
    `commutingGaussianProxCovSqrt_posDef`, `proxWassersteinKLDiv_commuting_multivariateGaussian`,
    `proxWassersteinKLDiv_commuting_multivariateGaussian_unique`.

## Formalization notes

In `arXiv:2505.12097` (`journal.tex`, Theorem F.2), the printed matrix formula for `Σ_R^{1/2}`
contains an extraneous inverse exponent on `(I + (ε/2) Σ_2^{-1})` inside the inner square root
(formalized as `printedGaussianProxCovSqrt` and refuted by
`counterexample_commuting_gaussian_printed_formula`). Removing that inner inverse yields the
correct formula `commutingGaussianProxCovSqrt` consistent with Theorem F.1. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_12097

open scoped ENNReal NNReal ProbabilityTheory Matrix MatrixOrder
open MeasureTheory InformationTheory ProbabilityTheory

section Gaussian1DDefs

/-- Explicit mean `m_R` of the optimal intermediate 1D Gaussian in Theorem F.1. -/
noncomputable def gaussianProxMean (m₁ m₂ σ₂ : ℝ) (ε : ℝ≥0) : ℝ :=
  (m₁ + ((ε : ℝ) / (2 * σ₂ ^ 2)) * m₂) / (1 + (ε : ℝ) / (2 * σ₂ ^ 2))

theorem gaussianProxMean_def (m₁ m₂ σ₂ : ℝ) (ε : ℝ≥0) :
    gaussianProxMean m₁ m₂ σ₂ ε =
      (m₁ + ((ε : ℝ) / (2 * σ₂ ^ 2)) * m₂) / (1 + (ε : ℝ) / (2 * σ₂ ^ 2)) := by
  rfl

/-- Explicit standard deviation `σ_R` of the optimal intermediate 1D Gaussian in Theorem F.1. -/
noncomputable def gaussianProxStd (σ₁ σ₂ : ℝ) (ε : ℝ≥0) : ℝ :=
  (σ₁ + Real.sqrt (σ₁ ^ 2 + 2 * (ε : ℝ) * (1 + (ε : ℝ) / (2 * σ₂ ^ 2)))) /
    (2 * (1 + (ε : ℝ) / (2 * σ₂ ^ 2)))

theorem gaussianProxStd_def (σ₁ σ₂ : ℝ) (ε : ℝ≥0) :
    gaussianProxStd σ₁ σ₂ ε =
      (σ₁ + Real.sqrt (σ₁ ^ 2 + 2 * (ε : ℝ) * (1 + (ε : ℝ) / (2 * σ₂ ^ 2)))) /
        (2 * (1 + (ε : ℝ) / (2 * σ₂ ^ 2))) := by
  rfl

/-- Explicit variance `v_R = σ_R^2` of the optimal intermediate 1D Gaussian in Theorem F.1. -/
noncomputable def gaussianProxVar (σ₁ σ₂ : ℝ) (ε : ℝ≥0) : ℝ≥0 :=
  ⟨(gaussianProxStd σ₁ σ₂ ε) ^ 2, sq_nonneg _⟩

theorem gaussianProxVar_def (σ₁ σ₂ : ℝ) (ε : ℝ≥0) :
    gaussianProxVar σ₁ σ₂ ε = ⟨(gaussianProxStd σ₁ σ₂ ε) ^ 2, sq_nonneg _⟩ := by
  rfl

/-- Closed-form value of the 1D Gaussian proximal 2-Wasserstein KL divergence in Theorem F.1. -/
noncomputable def gaussianProxVal (m₁ m₂ σ₁ σ₂ : ℝ) (ε : ℝ≥0) : ℝ :=
  (((ε : ℝ) / (2 * σ₂ ^ 2)) / (1 + (ε : ℝ) / (2 * σ₂ ^ 2))) * (m₁ - m₂) ^ 2 +
    σ₁ * (σ₁ - gaussianProxStd σ₁ σ₂ ε) +
    (ε : ℝ) * Real.log (σ₂ / gaussianProxStd σ₁ σ₂ ε)

theorem gaussianProxVal_def (m₁ m₂ σ₁ σ₂ : ℝ) (ε : ℝ≥0) :
    gaussianProxVal m₁ m₂ σ₁ σ₂ ε =
      (((ε : ℝ) / (2 * σ₂ ^ 2)) / (1 + (ε : ℝ) / (2 * σ₂ ^ 2))) * (m₁ - m₂) ^ 2 +
        σ₁ * (σ₁ - gaussianProxStd σ₁ σ₂ ε) +
        (ε : ℝ) * Real.log (σ₂ / gaussianProxStd σ₁ σ₂ ε) := by
  rfl

/-- Positivity of the optimal intermediate standard deviation `σ_R`. -/
theorem gaussianProxStd_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂)
    {ε : ℝ≥0} (hε : 0 < ε) : 0 < gaussianProxStd σ₁ σ₂ ε := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  rw [gaussianProxStd_def]
  have hden : 0 < 1 + (ε : ℝ) / (2 * σ₂ ^ 2) := by positivity
  have hsqrt : 0 < Real.sqrt (σ₁ ^ 2 + 2 * (ε : ℝ) * (1 + (ε : ℝ) / (2 * σ₂ ^ 2))) :=
    Real.sqrt_pos.2 (by positivity)
  exact div_pos (by linarith) (by linarith)

/-- Nonvanishing of the optimal intermediate variance `v_R = σ_R^2`. -/
theorem gaussianProxVar_ne_zero {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂)
    {ε : ℝ≥0} (hε : 0 < ε) : gaussianProxVar σ₁ σ₂ ε ≠ 0 := by
  have hpos := gaussianProxStd_pos hσ₁ hσ₂ hε
  intro h
  exact (sq_pos_of_pos hpos).ne' (congrArg NNReal.toReal h)

/-- First-order stationarity equation `\eqref{eq:stationarity1}` for `σ_R`. -/
theorem gaussianProxStd_stationarity {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂)
    {ε : ℝ≥0} (hε : 0 < ε) :
    2 * (gaussianProxStd σ₁ σ₂ ε - σ₁) - (ε : ℝ) / gaussianProxStd σ₁ σ₂ ε +
      (ε : ℝ) * gaussianProxStd σ₁ σ₂ ε / σ₂ ^ 2 = 0 := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hσR : 0 < gaussianProxStd σ₁ σ₂ ε := gaussianProxStd_pos hσ₁ hσ₂ hε
  set c : ℝ := 1 + (ε : ℝ) / (2 * σ₂ ^ 2)
  have hc : 0 < c := by positivity
  have hrad : 0 ≤ σ₁ ^ 2 + 2 * (ε : ℝ) * c := by positivity
  have hdef : 2 * c * gaussianProxStd σ₁ σ₂ ε - σ₁ = Real.sqrt (σ₁ ^ 2 + 2 * (ε : ℝ) * c) := by
    rw [gaussianProxStd_def]
    change 2 * c * ((σ₁ + Real.sqrt (σ₁ ^ 2 + 2 * (ε : ℝ) * c)) / (2 * c)) - σ₁ = _
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  have hquad : (2 * c * gaussianProxStd σ₁ σ₂ ε - σ₁) ^ 2 = σ₁ ^ 2 + 2 * (ε : ℝ) * c := by
    rw [hdef, Real.sq_sqrt hrad]
  have hquad' : 2 * c * gaussianProxStd σ₁ σ₂ ε ^ 2 - 2 * σ₁ * gaussianProxStd σ₁ σ₂ ε -
      (ε : ℝ) = 0 := by
    nlinarith [hc]
  have hσ₂2 : σ₂ ^ 2 ≠ 0 := (sq_pos_of_pos hσ₂).ne'
  have hc' : c * (2 * σ₂ ^ 2) = 2 * σ₂ ^ 2 + (ε : ℝ) := by
    simp only [c]
    field_simp [hσ₂2]
  field_simp [hσR.ne', hσ₂2]
  nlinarith [hquad', hc']

/-- Quadratic form `\eqref{eq:stationarity2}` of the stationarity condition for `σ_R`. -/
theorem gaussianProxStd_stationarity_sq {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂)
    {ε : ℝ≥0} (hε : 0 < ε) :
    (ε : ℝ) / 2 * (gaussianProxStd σ₁ σ₂ ε ^ 2 / σ₂ ^ 2 - 1) =
      σ₁ * gaussianProxStd σ₁ σ₂ ε - gaussianProxStd σ₁ σ₂ ε ^ 2 := by
  have hstat := gaussianProxStd_stationarity hσ₁ hσ₂ hε
  have hσR : 0 < gaussianProxStd σ₁ σ₂ ε := gaussianProxStd_pos hσ₁ hσ₂ hε
  have hσ₂2 : σ₂ ^ 2 ≠ 0 := (sq_pos_of_pos hσ₂).ne'
  field_simp [hσR.ne', hσ₂2] at hstat ⊢
  linarith

end Gaussian1DDefs

section Gaussian1DTheorem

private theorem edist_real_rpow_two (x y : ℝ) :
    edist x y ^ (2 : ℝ) = ENNReal.ofReal ((x - y) ^ 2) := by
  rw [edist_dist, Real.dist_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem gaussianProxVal_eq_primal_decomp (m₁ m₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) {ε : ℝ≥0} (hε : 0 < ε) :
    gaussianProxVal m₁ m₂ σ₁ σ₂ ε =
      (m₁ - gaussianProxMean m₁ m₂ σ₂ ε) ^ 2 + (σ₁ - gaussianProxStd σ₁ σ₂ ε) ^ 2 +
        (ε : ℝ) * (2⁻¹ * (Real.log (σ₂ ^ 2 / gaussianProxStd σ₁ σ₂ ε ^ 2) +
          (gaussianProxStd σ₁ σ₂ ε ^ 2 + (gaussianProxMean m₁ m₂ σ₂ ε - m₂) ^ 2) /
            σ₂ ^ 2 - 1)) := by
  set mR := gaussianProxMean m₁ m₂ σ₂ ε
  set σR := gaussianProxStd σ₁ σ₂ ε
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hstat := gaussianProxStd_stationarity_sq hσ₁ hσ₂ hε
  have hlog : 2⁻¹ * Real.log (σ₂ ^ 2 / σR ^ 2) = Real.log (σ₂ / σR) := by
    rw [← div_pow, Real.log_pow]
    push_cast
    ring
  set t : ℝ := (ε : ℝ) / (2 * σ₂ ^ 2)
  have ht : 0 < 1 + t := by positivity
  have hmR : mR = (m₁ + t * m₂) / (1 + t) := gaussianProxMean_def m₁ m₂ σ₂ ε
  have hmean :
      (m₁ - mR) ^ 2 + t * (mR - m₂) ^ 2 = (t / (1 + t)) * (m₁ - m₂) ^ 2 := by
    rw [hmR]
    field_simp [ht.ne']
    ring
  rw [gaussianProxVal_def]
  change (t / (1 + t)) * (m₁ - m₂) ^ 2 + σ₁ * (σ₁ - σR) + (ε : ℝ) * Real.log (σ₂ / σR) = _
  rw [← hmean, ← hlog]
  have ht' : (ε : ℝ) * (2⁻¹ * ((mR - m₂) ^ 2 / σ₂ ^ 2)) = t * (mR - m₂) ^ 2 := by
    simp only [t]
    ring
  have hvar : (σ₁ - σR) ^ 2 + (ε : ℝ) * (2⁻¹ * (σR ^ 2 / σ₂ ^ 2 - 1)) = σ₁ * (σ₁ - σR) := by
    have : (ε : ℝ) * (2⁻¹ * (σR ^ 2 / σ₂ ^ 2 - 1)) =
        (ε : ℝ) / 2 * (σR ^ 2 / σ₂ ^ 2 - 1) := by ring
    rw [this, hstat]
    ring
  rw [← hvar, ← ht']
  ring

private theorem klDiv_gaussianReal_term_nonneg (m₁ m₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    0 ≤ 2⁻¹ * (Real.log (σ₂ ^ 2 / σ₁ ^ 2) + (σ₁ ^ 2 + (m₁ - m₂) ^ 2) / σ₂ ^ 2 - 1) := by
  have hv₁ : (⟨σ₁ ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := fun h ↦
    (sq_pos_of_pos hσ₁).ne' (congrArg NNReal.toReal h)
  have hv₂ : (⟨σ₂ ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := fun h ↦
    (sq_pos_of_pos hσ₂).ne' (congrArg NNReal.toReal h)
  have hkl := InformationTheory.toReal_klDiv_gaussianReal m₁ m₂ hv₁ hv₂
  change _ = 2⁻¹ * (Real.log (σ₂ ^ 2 / σ₁ ^ 2) + (σ₁ ^ 2 + (m₁ - m₂) ^ 2) / σ₂ ^ 2 - 1) at hkl
  rw [← hkl]
  exact ENNReal.toReal_nonneg

private theorem gaussianProxVal_nonneg (m₁ m₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) {ε : ℝ≥0} (hε : 0 < ε) :
    0 ≤ gaussianProxVal m₁ m₂ σ₁ σ₂ ε := by
  rw [gaussianProxVal_eq_primal_decomp m₁ m₂ hσ₁ hσ₂ hε]
  have hkl := klDiv_gaussianReal_term_nonneg (gaussianProxMean m₁ m₂ σ₂ ε) m₂
    (gaussianProxStd_pos hσ₁ hσ₂ hε) hσ₂
  positivity

private theorem klDiv_gaussianReal_sq (m₁ m₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    klDiv (gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩) (gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩) =
      ENNReal.ofReal (2⁻¹ * (Real.log (σ₂ ^ 2 / σ₁ ^ 2) +
        (σ₁ ^ 2 + (m₁ - m₂) ^ 2) / σ₂ ^ 2 - 1)) := by
  have hv₁ : (⟨σ₁ ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := fun h ↦
    (sq_pos_of_pos hσ₁).ne' (congrArg NNReal.toReal h)
  have hv₂ : (⟨σ₂ ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := fun h ↦
    (sq_pos_of_pos hσ₂).ne' (congrArg NNReal.toReal h)
  exact InformationTheory.klDiv_gaussianReal m₁ m₂ hv₁ hv₂

private theorem exists_gaussianReal_coupling_cost (m₁ m₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) :
    ∃ π : Measure (ℝ × ℝ),
      TauCeti.IsCoupling π (gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩)
        (gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩) ∧
      ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π =
        ENNReal.ofReal ((m₁ - m₂) ^ 2 + (σ₁ - σ₂) ^ 2) := by
  set v₁ : ℝ≥0 := ⟨σ₁ ^ 2, sq_nonneg _⟩
  set v₂ : ℝ≥0 := ⟨σ₂ ^ 2, sq_nonneg _⟩
  set P := gaussianReal m₁ v₁
  set R := gaussianReal m₂ v₂
  rcases hσ₁.eq_or_lt with rfl | hσ₁_pos
  · refine ⟨P.prod R, ⟨Measure.fst_prod, Measure.snd_prod⟩, ?_⟩
    have hv₁0 : v₁ = 0 := NNReal.eq (by change (0 : ℝ) ^ 2 = 0; norm_num)
    have hPdir : P = Measure.dirac m₁ := by simp [P, hv₁0]
    rw [hPdir, MeasureTheory.lintegral_prod _ (by fun_prop), lintegral_dirac]
    simp_rw [edist_real_rpow_two]
    have hR2 : MemLp id 2 R := memLp_id_gaussianReal' 2 (by norm_num)
    have hint : Integrable (fun y : ℝ ↦ (y - m₁) ^ 2) R :=
      InformationTheory.integrable_sub_sq_of_memLp_two hR2 m₁
    have hswap : (fun y : ℝ ↦ ENNReal.ofReal ((m₁ - y) ^ 2)) =
        fun y : ℝ ↦ ENNReal.ofReal ((y - m₁) ^ 2) := by
      ext y; congr 1; ring
    rw [hswap, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦
      sq_nonneg _), InformationTheory.integral_sub_sq_eq_variance_add_sq hR2 m₁,
      variance_id_gaussianReal, integral_id_gaussianReal]
    congr 1; change σ₂ ^ 2 + (m₂ - m₁) ^ 2 = _; ring
  · set T : ℝ → ℝ := fun x ↦ (m₂ - (σ₂ / σ₁) * m₁) + (σ₂ / σ₁) * x
    have hT_meas : Measurable T := by fun_prop
    have hmap : P.map T = R := by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      congr 1
      · ring
      · apply NNReal.eq
        change (σ₂ / σ₁) ^ 2 * σ₁ ^ 2 = σ₂ ^ 2
        field_simp [hσ₁_pos.ne']
    refine ⟨TauCeti.graphPlan T P, ?_, ?_⟩
    · simpa [hmap] using TauCeti.isCoupling_graphPlan_map (T := T) (μ := P) hT_meas.aemeasurable
    · rw [TauCeti.lintegral_graphPlan hT_meas.aemeasurable (by fun_prop)]
      simp_rw [edist_real_rpow_two]
      have hP2 : MemLp id 2 P := memLp_id_gaussianReal' 2 (by norm_num)
      set f₁ : ℝ → ℝ := fun x ↦ (1 - σ₂ / σ₁) ^ 2 * (x - m₁) ^ 2
      set f₂ : ℝ → ℝ := fun x ↦ 2 * (1 - σ₂ / σ₁) * (m₁ - m₂) * (x - m₁)
      set c₀ : ℝ := (m₁ - m₂) ^ 2
      have hsq : ∀ x : ℝ, (x - T x) ^ 2 = f₁ x + (f₂ x + c₀) := fun x ↦ by
        simp only [T, f₁, f₂, c₀]; ring
      have hint1 : Integrable f₁ P :=
        (InformationTheory.integrable_sub_sq_of_memLp_two hP2 m₁).const_mul _
      have hint2 : Integrable f₂ P :=
        ((hP2.integrable one_le_two).sub (integrable_const m₁)).const_mul _
      have hint23 : Integrable (fun x ↦ f₂ x + c₀) P := hint2.add (integrable_const c₀)
      have hint : Integrable (fun x : ℝ ↦ (x - T x) ^ 2) P := by
        simp_rw [hsq]; exact hint1.add hint23
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦
        sq_nonneg _)]
      congr 1
      simp_rw [hsq]
      rw [integral_add hint1 hint23, integral_add hint2 (integrable_const c₀)]
      simp only [f₁, f₂, c₀]
      have hPid : Integrable (fun x : ℝ ↦ x) P := hP2.integrable one_le_two
      rw [integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
        InformationTheory.integral_sub_sq_eq_variance_add_sq hP2 m₁,
        integral_sub hPid (integrable_const m₁),
        integral_const, probReal_univ, one_smul,
        variance_id_gaussianReal, integral_id_gaussianReal]
      change (1 - σ₂ / σ₁) ^ 2 * (σ₁ ^ 2 + (m₁ - m₁) ^ 2) +
        (2 * (1 - σ₂ / σ₁) * (m₁ - m₂) * (m₁ - m₁) + (m₁ - m₂) ^ 2) = _
      field_simp [hσ₁_pos.ne']; ring

private theorem gaussian1D_upper_bound (m₁ m₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) {ε : ℝ≥0} (hε : 0 < ε) :
    TauCeti.wassersteinEDist 2 (gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩)
        (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε)) ^ (2 : ℝ) +
      (ε : ℝ≥0∞) * klDiv (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε))
        (gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩) ≤
      ENNReal.ofReal (gaussianProxVal m₁ m₂ σ₁ σ₂ ε) := by
  have hσR := gaussianProxStd_pos hσ₁ hσ₂ hε
  obtain ⟨π, hπ, hπcost⟩ := exists_gaussianReal_coupling_cost m₁ (gaussianProxMean m₁ m₂ σ₂ ε)
    hσ₁ hσR
  have hW : TauCeti.wassersteinEDist 2 (gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩)
      (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε)) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((m₁ - gaussianProxMean m₁ m₂ σ₂ ε) ^ 2 +
        (σ₁ - gaussianProxStd σ₁ σ₂ ε) ^ 2) := by
    have h2 : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rw [← hπcost, ← h2]
    exact TauCeti.wassersteinEDist_rpow_le_lintegral (p := 2) continuous_edist.measurable
      (by norm_num) (by norm_num) hπ
  have hKL : klDiv (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε))
      (gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩) =
      ENNReal.ofReal (2⁻¹ * (Real.log (σ₂ ^ 2 / gaussianProxStd σ₁ σ₂ ε ^ 2) +
        (gaussianProxStd σ₁ σ₂ ε ^ 2 + (gaussianProxMean m₁ m₂ σ₂ ε - m₂) ^ 2) /
          σ₂ ^ 2 - 1)) := by
    rw [gaussianProxVar_def]
    exact klDiv_gaussianReal_sq (gaussianProxMean m₁ m₂ σ₂ ε) m₂ hσR hσ₂
  have hKL_nonneg := klDiv_gaussianReal_term_nonneg (gaussianProxMean m₁ m₂ σ₂ ε) m₂ hσR hσ₂
  calc TauCeti.wassersteinEDist 2 (gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩)
          (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε)) ^ (2 : ℝ) +
        (ε : ℝ≥0∞) * klDiv (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε))
          (gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩)
      ≤ ENNReal.ofReal ((m₁ - gaussianProxMean m₁ m₂ σ₂ ε) ^ 2 +
          (σ₁ - gaussianProxStd σ₁ σ₂ ε) ^ 2) +
        (ε : ℝ≥0∞) * ENNReal.ofReal (2⁻¹ * (Real.log (σ₂ ^ 2 / gaussianProxStd σ₁ σ₂ ε ^ 2) +
          (gaussianProxStd σ₁ σ₂ ε ^ 2 + (gaussianProxMean m₁ m₂ σ₂ ε - m₂) ^ 2) /
            σ₂ ^ 2 - 1)) := by
        rw [hKL]; gcongr
    _ = ENNReal.ofReal (gaussianProxVal m₁ m₂ σ₁ σ₂ ε) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg ε),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          gaussianProxVal_eq_primal_decomp m₁ m₂ hσ₁ hσ₂ hε]

private theorem memLp_two_of_coupling_finite {P R : Measure ℝ}
    (hP : MemLp id 2 P) {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π P R)
    (hfin : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π < ∞) : MemLp id 2 R := by
  change eLpNorm id 2 R < ∞
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num) (by norm_num)
    measurable_id.aestronglyMeasurable]
  have hPfin : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂P < ∞ := by
    simpa using (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num)
      (by norm_num) measurable_id.aestronglyMeasurable).1 hP.eLpNorm_lt_top
  have hsnd : ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂R = ∫⁻ z, ‖z.2‖ₑ ^ (2 : ℝ) ∂π := by
    rw [← hπ.snd_eq]; exact lintegral_map (by fun_prop) measurable_snd
  have hfst : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂P = ∫⁻ z, ‖z.1‖ₑ ^ (2 : ℝ) ∂π := by
    rw [← hπ.fst_eq]; exact lintegral_map (by fun_prop) measurable_fst
  have hpt : ∀ z : ℝ × ℝ,
      ‖z.2‖ₑ ^ (2 : ℝ) ≤ 2 * edist z.1 z.2 ^ (2 : ℝ) + 2 * ‖z.1‖ₑ ^ (2 : ℝ) := by
    intro ⟨x, y⟩
    have hnorm : ∀ t : ℝ, ‖t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (t ^ 2) := fun t ↦ by
      rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hnorm y, hnorm x, edist_real_rpow_two,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (2 * x - y)])
  change ∫⁻ y, ‖y‖ₑ ^ (2 : ℝ) ∂R < ∞
  rw [hsnd]
  calc ∫⁻ z, ‖z.2‖ₑ ^ (2 : ℝ) ∂π
      ≤ ∫⁻ z, (2 * edist z.1 z.2 ^ (2 : ℝ) + 2 * ‖z.1‖ₑ ^ (2 : ℝ)) ∂π := lintegral_mono hpt
    _ = 2 * (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π) + 2 * (∫⁻ z, ‖z.1‖ₑ ^ (2 : ℝ) ∂π) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]
    _ < ∞ := by
        rw [← hfst]
        exact ENNReal.add_lt_top.2
          ⟨ENNReal.mul_lt_top (by norm_num) hfin, ENNReal.mul_lt_top (by norm_num) hPfin⟩

private theorem gaussian1D_lower_bound (m₁ m₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) {ε : ℝ≥0} (hε : 0 < ε)
    (R : Measure ℝ) [IsProbabilityMeasure R] :
    ENNReal.ofReal (gaussianProxVal m₁ m₂ σ₁ σ₂ ε) +
      (ε : ℝ≥0∞) * klDiv R
        (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε)) ≤
      TauCeti.wassersteinEDist 2 (gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩) R ^ (2 : ℝ) +
        (ε : ℝ≥0∞) * klDiv R (gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩) := by
  set v₁ : ℝ≥0 := ⟨σ₁ ^ 2, sq_nonneg _⟩
  set v₂ : ℝ≥0 := ⟨σ₂ ^ 2, sq_nonneg _⟩
  set mR := gaussianProxMean m₁ m₂ σ₂ ε
  set σR := gaussianProxStd σ₁ σ₂ ε
  set vR := gaussianProxVar σ₁ σ₂ ε
  set P := gaussianReal m₁ v₁
  set Q := gaussianReal m₂ v₂
  set Rstar := gaussianReal mR vR
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hε_ne0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hσR : 0 < σR := gaussianProxStd_pos hσ₁ hσ₂ hε
  have hvR : vR ≠ 0 := gaussianProxVar_ne_zero hσ₁ hσ₂ hε
  have hv₂ : v₂ ≠ 0 := fun h ↦ (sq_pos_of_pos hσ₂).ne' (congrArg NNReal.toReal h)
  by_cases hW : TauCeti.wassersteinEDist 2 P R ^ (2 : ℝ) = ∞
  · simp [hW]
  by_cases hKL : klDiv R Q = ∞
  · rw [hKL, ENNReal.mul_top hε_ne0, add_top]; exact le_top
  obtain ⟨hRQ, hllrRQ⟩ := (InformationTheory.klDiv_ne_top_iff (μ := R) (ν := Q)).1 hKL
  have hRvol : R ≪ volume := hRQ.trans (gaussianReal_absolutelyContinuous m₂ hv₂)
  have hRRstar : R ≪ Rstar :=
    hRQ.trans (InformationTheory.gaussianReal_absolutelyContinuous_gaussianReal m₂ mR hv₂ hvR)
  have hW_eq : TauCeti.wassersteinEDist 2 P R ^ (2 : ℝ) =
      TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) P R := by
    simpa using TauCeti.wassersteinEDist_rpow_eq_transportCost (p := 2)
      continuous_edist.measurable (by norm_num) (by norm_num) P R
  have hP2 : MemLp id 2 P := memLp_id_gaussianReal' 2 (by norm_num)
  have hTC_lt : TauCeti.transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) P R < ∞ :=
    hW_eq ▸ lt_top_iff_ne_top.2 hW
  obtain ⟨π₀, hπ₀, hπ₀_lt⟩ := TauCeti.transportCost_lt_iff.1 hTC_lt
  have hR2 : MemLp id 2 R := memLp_two_of_coupling_finite hP2 hπ₀ hπ₀_lt
  set ψ : ℝ → ℝ := fun y ↦ (ε : ℝ) * ((y - mR) ^ 2 / (2 * σR ^ 2) - (y - m₂) ^ 2 / (2 * σ₂ ^ 2))
  have hψ_int : Integrable ψ R :=
    (((InformationTheory.integrable_sub_sq_of_memLp_two hR2 mR).div_const _).sub
      ((InformationTheory.integrable_sub_sq_of_memLp_two hR2 m₂).div_const _)).const_mul _
  have hllr_ae_R : llr Rstar Q =ᵐ[R] fun y ↦ Real.log (σ₂ / σR) - ψ y / (ε : ℝ) := by
    refine hRvol.ae_eq ?_
    filter_upwards [InformationTheory.llr_gaussianReal_ae_volume mR m₂ hvR hv₂] with y hy
    rw [hy]
    have hv₂r : (v₂ : ℝ) = σ₂ ^ 2 := rfl
    have hvRr : (vR : ℝ) = σR ^ 2 := rfl
    rw [hv₂r, hvRr]
    have hlog : 2⁻¹ * Real.log (σ₂ ^ 2 / σR ^ 2) = Real.log (σ₂ / σR) := by
      rw [← div_pow, Real.log_pow]; push_cast; ring
    rw [hlog]; simp only [ψ]
    field_simp [hεr.ne']; ring
  have hllrRstarQ_int : Integrable (llr Rstar Q) R :=
    (integrable_congr hllr_ae_R).2 ((integrable_const _).sub (hψ_int.div_const _))
  have hchain : llr R Rstar + llr Rstar Q =ᵐ[R] llr R Q := TauCeti.llr_add_llr hRRstar hRQ
  have hllrRRstar_int : Integrable (llr R Rstar) R :=
    (integrable_add_iff_integrable_left' hllrRstarQ_int).1 ((integrable_congr hchain).2 hllrRQ)
  have hKL_Rstar_eq : klDiv R Rstar = ENNReal.ofReal (∫ y, llr R Rstar y ∂R) := by
    rw [klDiv_of_ac_of_integrable hRRstar hllrRRstar_int, probReal_univ, probReal_univ]; simp
  have hKL_Q_eq : klDiv R Q = ENNReal.ofReal (∫ y, llr R Q y ∂R) := by
    rw [klDiv_of_ac_of_integrable hRQ hllrRQ, probReal_univ, probReal_univ]; simp
  have hKL_Rstar_nonneg : 0 ≤ ∫ y, llr R Rstar y ∂R := by
    simpa [probReal_univ] using integral_llr_add_sub_measure_univ_nonneg hRRstar hllrRRstar_int
  have hKL_Q_nonneg : 0 ≤ ∫ y, llr R Q y ∂R := by
    simpa [probReal_univ] using integral_llr_add_sub_measure_univ_nonneg hRQ hllrRQ
  have hKL_id : (ε : ℝ) * (∫ y, llr R Q y ∂R) =
      (ε : ℝ) * (∫ y, llr R Rstar y ∂R) + (ε : ℝ) * Real.log (σ₂ / σR) - ∫ y, ψ y ∂R := by
    have hsum : ∫ y, llr R Q y ∂R = (∫ y, llr R Rstar y ∂R) + ∫ y, llr Rstar Q y ∂R := by
      rw [← integral_congr_ae hchain, Pi.add_def, integral_add hllrRRstar_int hllrRstarQ_int]
    have hint2 : ∫ y, llr Rstar Q y ∂R = Real.log (σ₂ / σR) - (∫ y, ψ y ∂R) / (ε : ℝ) := by
      rw [integral_congr_ae hllr_ae_R, integral_sub (integrable_const _) (hψ_int.div_const _),
        integral_const, probReal_univ, one_smul, integral_div]
    rw [hsum, hint2]; field_simp [hεr.ne']; ring
  set t : ℝ := (ε : ℝ) / (2 * σ₂ ^ 2)
  have ht : 0 < 1 + t := by positivity
  have hmR_eq : mR = (m₁ + t * m₂) / (1 + t) := gaussianProxMean_def m₁ m₂ σ₂ ε
  have hmean_stat : mR - m₁ = -t * (mR - m₂) := by rw [hmR_eq]; field_simp [ht.ne']; ring
  have hmean_val : (mR - m₁) ^ 2 + t * (mR - m₂) ^ 2 = (t / (1 + t)) * (m₁ - m₂) ^ 2 := by
    rw [hmR_eq]; field_simp [ht.ne']; ring
  have hstat := gaussianProxStd_stationarity_sq hσ₁ hσ₂ hε
  have hψ_expand : ∀ y : ℝ, ψ y =
      (1 - σ₁ / σR) * (y - mR) ^ 2 + 2 * (mR - m₁) * (y - mR) - t * (mR - m₂) ^ 2 := by
    intro y
    have hcoeff : (ε : ℝ) * (1 / (2 * σR ^ 2) - 1 / (2 * σ₂ ^ 2)) = 1 - σ₁ / σR := by
      have hσ₂2 : σ₂ ^ 2 ≠ 0 := (sq_pos_of_pos hσ₂).ne'
      field_simp [hσR.ne', hσ₂2] at hstat ⊢; linarith
    have hψ' : ψ y = (ε : ℝ) * (1 / (2 * σR ^ 2) - 1 / (2 * σ₂ ^ 2)) * (y - mR) ^ 2 -
        2 * t * (mR - m₂) * (y - mR) - t * (mR - m₂) ^ 2 := by
      simp only [ψ, t]
      have : (y - m₂) ^ 2 = (y - mR) ^ 2 + 2 * (mR - m₂) * (y - mR) + (mR - m₂) ^ 2 := by ring
      rw [this]; ring
    have hlin : -2 * t * (mR - m₂) * (y - mR) = 2 * (mR - m₁) * (y - mR) := by
      rw [hmean_stat]; ring
    rw [hψ', hcoeff]; linarith
  set φ : ℝ → ℝ := if σ₁ = 0 then fun _ ↦ (mR - m₁) ^ 2 + t * (mR - m₂) ^ 2
    else fun x ↦ (1 - σR / σ₁) * (x - m₁) ^ 2 +
      (-2 * (mR - m₁) * (x - m₁) + ((mR - m₁) ^ 2 + t * (mR - m₂) ^ 2))
  have hφ_int : Integrable φ P := by
    by_cases h0 : σ₁ = 0
    · simp only [φ, h0, ↓reduceIte]; exact integrable_const _
    · simp only [φ, h0, ↓reduceIte]
      have h1 := (InformationTheory.integrable_sub_sq_of_memLp_two hP2 m₁).const_mul (1 - σR / σ₁)
      have h2 := ((hP2.integrable one_le_two).sub (integrable_const m₁)).const_mul (-2 * (mR - m₁))
      exact h1.add (h2.add (integrable_const _))
  have hφ_integral : ∫ x, φ x ∂P = (t / (1 + t)) * (m₁ - m₂) ^ 2 + σ₁ * (σ₁ - σR) := by
    by_cases h0 : σ₁ = 0
    · simp only [φ, h0, ↓reduceIte, integral_const, probReal_univ, one_smul, zero_mul, add_zero]
      exact hmean_val
    · simp only [φ, h0, ↓reduceIte]
      set g₁ : ℝ → ℝ := fun x ↦ (1 - σR / σ₁) * (x - m₁) ^ 2
      set g₂ : ℝ → ℝ := fun x ↦ -2 * (mR - m₁) * (x - m₁)
      set c₁ : ℝ := (mR - m₁) ^ 2 + t * (mR - m₂) ^ 2
      have h1 : Integrable g₁ P :=
        (InformationTheory.integrable_sub_sq_of_memLp_two hP2 m₁).const_mul _
      have h2 : Integrable g₂ P :=
        ((hP2.integrable one_le_two).sub (integrable_const m₁)).const_mul _
      have h23 : Integrable (fun x ↦ g₂ x + c₁) P := h2.add (integrable_const c₁)
      change ∫ x, (g₁ x + (g₂ x + c₁)) ∂P = _
      rw [integral_add h1 h23, integral_add h2 (integrable_const c₁)]
      simp only [g₁, g₂, c₁]
      have hPid : Integrable (fun x : ℝ ↦ x) P := hP2.integrable one_le_two
      rw [integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
        InformationTheory.integral_sub_sq_eq_variance_add_sq hP2 m₁,
        integral_sub hPid (integrable_const m₁),
        integral_const, probReal_univ, one_smul, variance_id_gaussianReal, integral_id_gaussianReal]
      change (1 - σR / σ₁) * (σ₁ ^ 2 + (m₁ - m₁) ^ 2) +
        (-2 * (mR - m₁) * (m₁ - m₁) + c₁) = _
      rw [hmean_val]; field_simp [h0]; ring
  have hφ_ae_ineq : ∀ (π : Measure (ℝ × ℝ)), TauCeti.IsCoupling π P R →
      ∀ᵐ z ∂π, φ z.1 + ψ z.2 ≤ (z.1 - z.2) ^ 2 := by
    intro π hπ
    by_cases h0 : σ₁ = 0
    · have hv₁0 : v₁ = 0 := NNReal.eq (by change σ₁ ^ 2 = 0; simp [h0])
      have hPdir : P = Measure.dirac m₁ := by simp [P, hv₁0]
      have hfst_ae : ∀ᵐ x ∂(π.map Prod.fst), x = m₁ := by
        change ∀ᵐ x ∂π.fst, x = m₁
        rw [hπ.fst_eq, hPdir]
        exact (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).2 rfl
      have hae : ∀ᵐ z ∂π, z.1 = m₁ := ae_of_ae_map measurable_fst.aemeasurable hfst_ae
      filter_upwards [hae] with ⟨x, y⟩ hx
      dsimp only at hx; rw [hx]
      simp only [φ, h0, ↓reduceIte]; rw [hψ_expand y]; simp only [h0, zero_div, sub_zero]
      linarith [sq_nonneg (m₁ - y)]
    · refine Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_
      have hσ₁_pos : 0 < σ₁ := lt_of_le_of_ne hσ₁ (Ne.symm h0)
      simp only [φ, h0, ↓reduceIte]; rw [hψ_expand y]
      have hsq : 0 ≤ (σ₁ / σR) * ((y - mR) - (σR / σ₁) * (x - m₁)) ^ 2 := by positivity
      have hid : (x - y) ^ 2 -
          ((1 - σR / σ₁) * (x - m₁) ^ 2 +
            (-2 * (mR - m₁) * (x - m₁) + ((mR - m₁) ^ 2 + t * (mR - m₂) ^ 2))) -
          ((1 - σ₁ / σR) * (y - mR) ^ 2 + 2 * (mR - m₁) * (y - mR) - t * (mR - m₂) ^ 2) =
          (σ₁ / σR) * ((y - mR) - (σR / σ₁) * (x - m₁)) ^ 2 := by
        field_simp [hσ₁_pos.ne', hσR.ne']; ring
      linarith
  rw [hW_eq, TauCeti.transportCost_def, ENNReal.iInf_add]
  refine le_iInf fun π ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hπ ↦ ?_
  by_cases hπ_top : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π = ∞
  · rw [hπ_top, top_add]; exact le_top
  have hcost_int : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) π := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    simp_rw [← edist_real_rpow_two]
    exact lt_top_iff_ne_top.2 hπ_top
  have hcost_eq : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π =
      ENNReal.ofReal (∫ z, (z.1 - z.2) ^ 2 ∂π) := by
    simp_rw [edist_real_rpow_two]
    exact (ofReal_integral_eq_lintegral_ofReal hcost_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  have hφ_comp : Integrable (fun z : ℝ × ℝ ↦ φ z.1) π :=
    (hπ.fst_eq.symm ▸ hφ_int).comp_measurable measurable_fst
  have hψ_comp : Integrable (fun z : ℝ × ℝ ↦ ψ z.2) π :=
    (hπ.snd_eq.symm ▸ hψ_int).comp_measurable measurable_snd
  have htrans_le : (∫ x, φ x ∂P) + (∫ y, ψ y ∂R) ≤ ∫ z, (z.1 - z.2) ^ 2 ∂π := by
    have h1 : ∫ z, φ z.1 ∂π = ∫ x, φ x ∂P := by
      rw [← hπ.fst_eq]; exact (integral_map measurable_fst.aemeasurable
        (hπ.fst_eq.symm ▸ hφ_int).aestronglyMeasurable).symm
    have h2 : ∫ z, ψ z.2 ∂π = ∫ y, ψ y ∂R := by
      rw [← hπ.snd_eq]; exact (integral_map measurable_snd.aemeasurable
        (hπ.snd_eq.symm ▸ hψ_int).aestronglyMeasurable).symm
    rw [← h1, ← h2, ← integral_add hφ_comp hψ_comp]
    exact integral_mono_ae (hφ_comp.add hψ_comp) hcost_int (hφ_ae_ineq π hπ)
  have hreal_le : gaussianProxVal m₁ m₂ σ₁ σ₂ ε + (ε : ℝ) * (∫ y, llr R Rstar y ∂R) ≤
      (∫ z, (z.1 - z.2) ^ 2 ∂π) + (ε : ℝ) * (∫ y, llr R Q y ∂R) := by
    have hval : gaussianProxVal m₁ m₂ σ₁ σ₂ ε = (∫ x, φ x ∂P) + (ε : ℝ) * Real.log (σ₂ / σR) := by
      rw [hφ_integral, gaussianProxVal_def]
    linarith [hKL_id, htrans_le, hval]
  rw [hKL_Rstar_eq, hKL_Q_eq, hcost_eq, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg ε), ← ENNReal.ofReal_mul (NNReal.coe_nonneg ε),
    ← ENNReal.ofReal_add (gaussianProxVal_nonneg m₁ m₂ hσ₁ hσ₂ hε) (by positivity),
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Theorem F.1 (`arXiv:2505.12097`)**: Explicit closed-form value of the proximal
2-Wasserstein KL divergence between 1D Gaussians `N(m₁, σ₁²)` and `N(m₂, σ₂²)`. -/
theorem proxWassersteinKLDiv_gaussianReal (m₁ m₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) {ε : ℝ≥0} (hε : 0 < ε) :
    proxWassersteinKLDiv 2 ε (gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩)
        (gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩) =
      ENNReal.ofReal (gaussianProxVal m₁ m₂ σ₁ σ₂ ε) := by
  refine le_antisymm ?_ ?_
  · calc proxWassersteinKLDiv 2 ε (gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩)
            (gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩)
        ≤ TauCeti.wassersteinEDist 2 (gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩)
              (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε)) ^ (2 : ℝ) +
            (ε : ℝ≥0∞) * klDiv
              (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε))
              (gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩) := by
          simpa [proxWassersteinKLDiv_def, proxWassersteinDiv_def] using
            proxOTDiv_le_of_isProbabilityMeasure
              (T := fun μ ν : Measure ℝ ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ≥0∞).toReal)
              (D := klDiv) (ε := ε)
              (P := gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩)
              (Q := gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩)
              (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε))
      _ ≤ ENNReal.ofReal (gaussianProxVal m₁ m₂ σ₁ σ₂ ε) :=
          gaussian1D_upper_bound m₁ m₂ hσ₁ hσ₂ hε
  · rw [proxWassersteinKLDiv_def, proxWassersteinDiv_def, le_proxOTDiv_iff]
    intro R
    exact le_self_add.trans (gaussian1D_lower_bound m₁ m₂ hσ₁ hσ₂ hε (R : Measure ℝ))

/-- **Theorem F.1 (attainment)**: The optimal intermediate Gaussian
`R* = N(gaussianProxMean m₁ m₂ σ₂ ε, gaussianProxVar σ₁ σ₂ ε)` attains the 1D proximal
2-Wasserstein KL divergence. -/
theorem proxWassersteinKLDiv_gaussianReal_attained (m₁ m₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) {ε : ℝ≥0} (hε : 0 < ε) :
    TauCeti.wassersteinEDist 2 (gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩)
        (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε)) ^ (2 : ℝ) +
      (ε : ℝ≥0∞) * klDiv
        (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε))
        (gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩) =
      ENNReal.ofReal (gaussianProxVal m₁ m₂ σ₁ σ₂ ε) := by
  refine le_antisymm (gaussian1D_upper_bound m₁ m₂ hσ₁ hσ₂ hε) ?_
  rw [← proxWassersteinKLDiv_gaussianReal m₁ m₂ hσ₁ hσ₂ hε]
  simpa [proxWassersteinKLDiv_def, proxWassersteinDiv_def] using
    proxOTDiv_le_of_isProbabilityMeasure
      (T := fun μ ν : Measure ℝ ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ≥0∞).toReal)
      (D := klDiv) (ε := ε)
      (P := gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩)
      (Q := gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩)
      (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε))

/-- **Theorem F.1 (uniqueness)**: The intermediate Gaussian `R*` is the unique probability measure
attaining `proxWassersteinKLDiv 2 ε (gaussianReal m₁ σ₁²) (gaussianReal m₂ σ₂²)`. -/
theorem proxWassersteinKLDiv_gaussianReal_unique_minimizer (m₁ m₂ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) {ε : ℝ≥0} (hε : 0 < ε)
    (R : Measure ℝ) [IsProbabilityMeasure R] :
    TauCeti.wassersteinEDist 2 (gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩) R ^ (2 : ℝ) +
      (ε : ℝ≥0∞) * klDiv R (gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩) =
        proxWassersteinKLDiv 2 ε (gaussianReal m₁ ⟨σ₁ ^ 2, sq_nonneg _⟩)
          (gaussianReal m₂ ⟨σ₂ ^ 2, sq_nonneg _⟩) ↔
      R = gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε) := by
  rw [proxWassersteinKLDiv_gaussianReal m₁ m₂ hσ₁ hσ₂ hε]
  constructor
  · intro h
    have hlb := gaussian1D_lower_bound m₁ m₂ hσ₁ hσ₂ hε R
    rw [h] at hlb
    have hzero : (ε : ℝ≥0∞) * klDiv R
        (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε)) = 0 := by
      have hle : ENNReal.ofReal (gaussianProxVal m₁ m₂ σ₁ σ₂ ε) +
          (ε : ℝ≥0∞) * klDiv R
            (gaussianReal (gaussianProxMean m₁ m₂ σ₂ ε) (gaussianProxVar σ₁ σ₂ ε)) ≤
          ENNReal.ofReal (gaussianProxVal m₁ m₂ σ₁ σ₂ ε) + 0 := by
        simpa using hlb
      exact le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 hle) zero_le
    have hε_ne0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
    exact (klDiv_eq_zero_iff).1 ((mul_eq_zero.1 hzero).resolve_left hε_ne0)
  · rintro rfl
    exact proxWassersteinKLDiv_gaussianReal_attained m₁ m₂ hσ₁ hσ₂ hε

end Gaussian1DTheorem

section SimultaneousDiagonalization

/-- **Simultaneous orthogonal diagonalization** of two commuting real symmetric matrices: there
exists an orthonormal basis of `EuclideanSpace ℝ (Fin d)` consisting of common eigenvectors. -/
theorem exists_orthonormalBasis_eigenvectors_of_commute {d : ℕ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.IsHermitian) (hS₂ : S₂.IsHermitian) (hcomm : Commute S₁ S₂) :
    ∃ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (μ₁ μ₂ : Fin d → ℝ),
      (∀ i, S₁.toEuclideanLin (b i) = μ₁ i • b i) ∧
      (∀ i, S₂.toEuclideanLin (b i) = μ₂ i • b i) := by
  let T₁ := S₁.toEuclideanLin
  let T₂ := S₂.toEuclideanLin
  have hT₁ : T₁.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hS₁
  have hT₂ : T₂.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hS₂
  have hTcomm : Commute T₁ T₂ := by
    change S₁.toEuclideanLin ∘ₗ S₂.toEuclideanLin = S₂.toEuclideanLin ∘ₗ S₁.toEuclideanLin
    rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same]
    exact congrArg _ hcomm
  let ι := Module.End.Eigenvalues T₁ × Module.End.Eigenvalues T₂
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : DecidableEq ι := Classical.decEq ι
  let V : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ Module.End.eigenspace T₁ p.1.1 ⊓ Module.End.eigenspace T₂ p.2.1
  have horth : OrthogonalFamily ℝ (fun p : ι ↦ V p) (fun p : ι ↦ (V p).subtypeₗᵢ) := by
    refine OrthogonalFamily.of_pairwise fun p q hpq v hv w hw ↦ ?_
    have hpq' : ((p.2.1, p.1.1) : ℝ × ℝ) ≠ (q.2.1, q.1.1) := fun h ↦ hpq <|
      Prod.ext (Subtype.ext (congrArg Prod.snd h)) (Subtype.ext (congrArg Prod.fst h))
    exact (LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hT₁ hT₂).pairwise
      hpq' hv w hw
  have hsup : ⨆ p : ι, V p = ⊤ := by
    rw [eq_top_iff, ← LinearMap.IsSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
      hT₁ hT₂ hTcomm]
    refine iSup_le fun α ↦ iSup_le fun β ↦ ?_
    by_cases hbot : Module.End.eigenspace T₁ α ⊓ Module.End.eigenspace T₂ β = ⊥
    · rw [hbot]; exact bot_le
    · have hα : Module.End.HasEigenvalue T₁ α :=
        Module.End.hasEigenvalue_iff.2 fun h ↦ hbot (by rw [h, bot_inf_eq])
      have hβ : Module.End.HasEigenvalue T₂ β :=
        Module.End.hasEigenvalue_iff.2 fun h ↦ hbot (by rw [h, inf_bot_eq])
      exact le_iSup V (⟨α, hα⟩, ⟨β, hβ⟩)
  have hint : DirectSum.IsInternal V :=
    horth.isInternal_iff.2 (by rw [hsup, Submodule.top_orthogonal_eq_bot])
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let b := hint.subordinateOrthonormalBasis hdim horth
  let idx := fun i : Fin d ↦ hint.subordinateOrthonormalBasisIndex hdim i horth
  refine ⟨b, fun i ↦ (idx i).1.1, fun i ↦ (idx i).2.1, ?_, ?_⟩
  · intro i
    exact Module.End.mem_eigenspace_iff.1
      (hint.subordinateOrthonormalBasis_subordinate hdim i horth).1
  · intro i
    exact Module.End.mem_eigenspace_iff.1
      (hint.subordinateOrthonormalBasis_subordinate hdim i horth).2

/-- A diagonal multivariate Gaussian on `EuclideanSpace ℝ (Fin d)` is the pushforward along
`WithLp.toLp 2` of the product of its 1D Gaussian coordinates. -/
theorem multivariateGaussian_diagonal_eq_map_pi {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ≥0) :
    multivariateGaussian m (Matrix.diagonal (fun i ↦ (v i : ℝ))) =
      (Measure.pi fun i ↦ gaussianReal (m i) (v i)).map (WithLp.toLp 2) := by
  let L : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (v i : ℝ))
  have hcov : L * (1 : Matrix (Fin d) (Fin d) ℝ) * Lᵀ =
      Matrix.diagonal (fun i ↦ (v i : ℝ)) := by
    simp only [L, Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (NNReal.coe_nonneg (v i))
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one L m
  rw [map_zero, zero_add, hcov] at haff
  rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin d)),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hpi : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
      (fun (x : Fin d → ℝ) i ↦ m i + Real.sqrt (v i : ℝ) * x i) =
      Measure.pi fun i ↦ gaussianReal (m i) (v i) := by
    have hmap := Measure.pi_map_pi
      (μ := fun _ : Fin d ↦ gaussianReal 0 1)
      (f := fun (i : Fin d) (t : ℝ) ↦ m i + Real.sqrt (v i : ℝ) * t)
      (fun _ ↦ by fun_prop)
    rw [hmap]
    refine congrArg Measure.pi (funext fun i ↦ ?_)
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    exact congrArg (gaussianReal (m i)) (NNReal.eq <| by
      change Real.sqrt (v i : ℝ) ^ 2 = (v i : ℝ)
      exact Real.sq_sqrt (NNReal.coe_nonneg (v i)))
  rw [← hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext x i
  simp [L, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, add_comm]

end SimultaneousDiagonalization

section CommutingMultivariateGaussian

/-- Optimal intermediate mean `m_R` for multivariate Gaussians in Theorem F.2. -/
noncomputable def commutingGaussianProxMean {d : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ≥0) :
    EuclideanSpace ℝ (Fin d) :=
  (1 + ((ε : ℝ) / 2) • S₂⁻¹)⁻¹.toEuclideanLin
    (m₁ + (((ε : ℝ) / 2) • S₂⁻¹).toEuclideanLin m₂)

theorem commutingGaussianProxMean_def {d : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ≥0) :
    commutingGaussianProxMean m₁ m₂ S₂ ε =
      (1 + ((ε : ℝ) / 2) • S₂⁻¹)⁻¹.toEuclideanLin
        (m₁ + (((ε : ℝ) / 2) • S₂⁻¹).toEuclideanLin m₂) := by
  rfl

/-- Repaired optimal intermediate covariance square root `Σ_R^{1/2}` in Theorem F.2
(removing the erroneous inner inverse exponent printed in `arXiv:2505.12097`). -/
noncomputable def commutingGaussianProxCovSqrt {d : ℕ}
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ≥0) : Matrix (Fin d) (Fin d) ℝ :=
  (1 + ((ε : ℝ) / 2) • S₂⁻¹)⁻¹ *
    ((2 : ℝ)⁻¹ • (CFC.sqrt S₁ + CFC.sqrt (S₁ + (2 * (ε : ℝ)) • (1 + ((ε : ℝ) / 2) • S₂⁻¹))))

theorem commutingGaussianProxCovSqrt_def {d : ℕ}
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ≥0) :
    commutingGaussianProxCovSqrt S₁ S₂ ε =
      (1 + ((ε : ℝ) / 2) • S₂⁻¹)⁻¹ *
        ((2 : ℝ)⁻¹ •
          (CFC.sqrt S₁ + CFC.sqrt (S₁ + (2 * (ε : ℝ)) • (1 + ((ε : ℝ) / 2) • S₂⁻¹)))) := by
  rfl

/-- Optimal intermediate covariance `Σ_R = Σ_R^{1/2} Σ_R^{1/2}` in Theorem F.2. -/
noncomputable def commutingGaussianProxCov {d : ℕ}
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ≥0) : Matrix (Fin d) (Fin d) ℝ :=
  commutingGaussianProxCovSqrt S₁ S₂ ε * commutingGaussianProxCovSqrt S₁ S₂ ε

theorem commutingGaussianProxCov_def {d : ℕ}
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ≥0) :
    commutingGaussianProxCov S₁ S₂ ε =
      commutingGaussianProxCovSqrt S₁ S₂ ε * commutingGaussianProxCovSqrt S₁ S₂ ε := by
  rfl

private theorem inner_toEuclideanLin_eq_dotProduct {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    @inner ℝ _ _ x (M.toEuclideanLin x) = star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct, mul_comm]

private theorem toEuclideanLin_inv_eigenvector {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {μ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : M.toEuclideanLin x = μ • x) (hx0 : x ≠ 0) :
    0 < μ ∧ M⁻¹.toEuclideanLin x = μ⁻¹ • x := by
  have hinner : 0 < @inner ℝ _ _ x (M.toEuclideanLin x) := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact (Matrix.posDef_iff_dotProduct_mulVec.1 hM).2 (by simpa using hx0)
  rw [hx, inner_smul_right] at hinner
  have hμ : 0 < μ := pos_of_mul_pos_left hinner (real_inner_self_pos.2 hx0).le
  refine ⟨hμ, ?_⟩
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM.det_pos.ne')
  have h1 : M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
    change (M⁻¹.toEuclideanLin ∘ₗ M.toEuclideanLin) x = x
    rw [← Matrix.toLpLin_mul_same, hmul, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hx, map_smul] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ μ⁻¹ • v) h1
  simpa [smul_smul, inv_mul_cancel₀ hμ.ne'] using h2

private theorem eigenvalue_nonneg_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {μ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : M.toEuclideanLin x = μ • x) (hx0 : x ≠ 0) : 0 ≤ μ := by
  have hinner : 0 ≤ @inner ℝ _ _ x (M.toEuclideanLin x) := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact hM.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  rw [hx, inner_smul_right] at hinner
  exact nonneg_of_mul_nonneg_left hinner (real_inner_self_pos.2 hx0)

private theorem toEuclideanLin_cfc_sqrt_eigenvector {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {μ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : M.toEuclideanLin x = μ • x) :
    (CFC.sqrt M).toEuclideanLin x = Real.sqrt μ • x := by
  rw [CFC.sqrt_eq_real_sqrt M (Matrix.nonneg_iff_posSemidef.2 hM),
    cfcₙ_eq_cfc (f := Real.sqrt) (a := M)]
  exact hM.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.sqrt hx

private theorem matrix_of_orthonormalBasis_eigenvectors {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {M : Matrix (Fin d) (Fin d) ℝ} {μ : Fin d → ℝ}
    (hM : ∀ i, M.toEuclideanLin (b i) = μ i • b i) :
    let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ b j i
    Uᵀ * M * U = Matrix.diagonal μ ∧ Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      (∀ v, Uᵀ.toEuclideanLin v = b.repr v) := by
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ b j i
  have hUT_repr : ∀ v : EuclideanSpace ℝ (Fin d), Uᵀ.toEuclideanLin v = b.repr v := by
    intro v; ext j
    simp [U, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
  have hU_symm : ∀ w : EuclideanSpace ℝ (Fin d), U.toEuclideanLin w = b.repr.symm w := by
    intro w; rw [← b.sum_repr_symm w]; ext i
    simp [U, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hUTU : Uᵀ * U = 1 := by
    rw [← Matrix.toEuclideanLin.injective.eq_iff]; ext w j
    have h1 : (Uᵀ * U).toEuclideanLin w = Uᵀ.toEuclideanLin (U.toEuclideanLin w) := by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [h1, hU_symm, hUT_repr, LinearIsometryEquiv.apply_symm_apply,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.1 hUTU
  have hdiag : Uᵀ * M * U = Matrix.diagonal μ := by
    rw [← Matrix.toEuclideanLin.injective.eq_iff]
    apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
    intro j
    have h1 : (Uᵀ * M * U).toEuclideanLin (EuclideanSpace.basisFun (Fin d) ℝ j) =
        Uᵀ.toEuclideanLin (M.toEuclideanLin (U.toEuclideanLin
          (EuclideanSpace.basisFun (Fin d) ℝ j))) := by
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply, LinearMap.comp_apply]
    have hbj : U.toEuclideanLin (EuclideanSpace.basisFun (Fin d) ℝ j) = b j := by
      rw [hU_symm]; simp
    change (Uᵀ * M * U).toEuclideanLin (EuclideanSpace.basisFun (Fin d) ℝ j) =
      (Matrix.diagonal μ).toEuclideanLin (EuclideanSpace.basisFun (Fin d) ℝ j)
    rw [h1, hbj, hM j, map_smul, hUT_repr, b.repr_self]
    ext k
    simp [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  exact ⟨hdiag, hUTU, hUUT, hUT_repr⟩

private theorem posDef_of_orthonormalBasis_eigenvectors {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {M : Matrix (Fin d) (Fin d) ℝ} {μ : Fin d → ℝ}
    (hM : ∀ i, M.toEuclideanLin (b i) = μ i • b i) (hμ : ∀ i, 0 < μ i) :
    M.PosDef := by
  obtain ⟨hdiag, _, hUUT, _⟩ := matrix_of_orthonormalBasis_eigenvectors b hM
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ b j i
  have hMeq : M = U * Matrix.diagonal μ * Uᵀ := by
    calc M = 1 * M * 1 := by simp
      _ = (U * Uᵀ) * M * (U * Uᵀ) := by rw [hUUT]
      _ = U * (Uᵀ * M * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal μ * Uᵀ := by rw [hdiag]
  rw [hMeq]
  have hinj : Function.Injective U.vecMul := by
    intro x y hxy
    have h1 := congrArg (fun v ↦ v ᵥ* Uᵀ) hxy
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hUUT, Matrix.vecMul_one, Matrix.vecMul_one]
      at h1
    exact h1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal hμ).mul_mul_conjTranspose_same hinj

private theorem commutingGaussianProxCovSqrt_eigenvectors {d : ℕ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosDef) {ε : ℝ≥0} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx0 : x ≠ 0) {μ₁ μ₂ : ℝ}
    (h₁ : S₁.toEuclideanLin x = μ₁ • x) (h₂ : S₂.toEuclideanLin x = μ₂ • x) :
    0 ≤ μ₁ ∧ 0 < μ₂ ∧
      (commutingGaussianProxCovSqrt S₁ S₂ ε).toEuclideanLin x =
        gaussianProxStd (Real.sqrt μ₁) (Real.sqrt μ₂) ε • x := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hμ₁ : 0 ≤ μ₁ := eigenvalue_nonneg_of_posSemidef hS₁ h₁ hx0
  obtain ⟨hμ₂, hS₂_inv⟩ := toEuclideanLin_inv_eigenvector hS₂ h₂ hx0
  set A : Matrix (Fin d) (Fin d) ℝ := 1 + ((ε : ℝ) / 2) • S₂⁻¹
  have hA_pd : A.PosDef := Matrix.PosDef.one.add (hS₂.inv.smul (by positivity))
  have hAx : A.toEuclideanLin x = (1 + (ε : ℝ) / (2 * μ₂)) • x := by
    simp only [A, map_add, map_smul, Matrix.toLpLin_one, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, hS₂_inv, smul_smul]
    rw [add_smul, one_smul]; congr 2; ring
  obtain ⟨hα, hA_inv⟩ := toEuclideanLin_inv_eigenvector hA_pd hAx hx0
  set B : Matrix (Fin d) (Fin d) ℝ := S₁ + (2 * (ε : ℝ)) • A
  have hB_psd : B.PosSemidef := hS₁.add (hA_pd.posSemidef.smul (by positivity))
  have hBx : B.toEuclideanLin x = (μ₁ + 2 * (ε : ℝ) * (1 + (ε : ℝ) / (2 * μ₂))) • x := by
    simp only [B, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h₁, hAx,
      smul_smul, ← add_smul]
  refine ⟨hμ₁, hμ₂, ?_⟩
  rw [commutingGaussianProxCovSqrt_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    toEuclideanLin_cfc_sqrt_eigenvector hS₁ h₁,
    toEuclideanLin_cfc_sqrt_eigenvector hB_psd hBx,
    ← add_smul, smul_smul, map_smul, hA_inv, smul_smul,
    gaussianProxStd_def, Real.sq_sqrt hμ₁, Real.sq_sqrt hμ₂.le]
  congr 1; field_simp [hα.ne']

/-- The repaired optimal covariance square root `commutingGaussianProxCovSqrt` and covariance
`commutingGaussianProxCov` are positive definite, and `CFC.sqrt Σ_R = Σ_R^{1/2}`. -/
theorem commutingGaussianProxCovSqrt_posDef {d : ℕ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosDef) (hcomm : Commute S₁ S₂)
    {ε : ℝ≥0} (hε : 0 < ε) :
    (commutingGaussianProxCovSqrt S₁ S₂ ε).PosDef ∧
      (commutingGaussianProxCov S₁ S₂ ε).PosDef ∧
      CFC.sqrt (commutingGaussianProxCov S₁ S₂ ε) = commutingGaussianProxCovSqrt S₁ S₂ ε := by
  obtain ⟨b, μ₁, μ₂, h₁, h₂⟩ :=
    exists_orthonormalBasis_eigenvectors_of_commute hS₁.isHermitian hS₂.isHermitian hcomm
  have hstep : ∀ i : Fin d, 0 ≤ μ₁ i ∧ 0 < μ₂ i ∧
      (commutingGaussianProxCovSqrt S₁ S₂ ε).toEuclideanLin (b i) =
        gaussianProxStd (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε • b i := fun i ↦
    commutingGaussianProxCovSqrt_eigenvectors hS₁ hS₂ hε (b.orthonormal.ne_zero i) (h₁ i) (h₂ i)
  have hpos : ∀ i : Fin d, 0 < gaussianProxStd (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε := fun i ↦
    gaussianProxStd_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 (hstep i).2.1) hε
  have hsqrt_pd : (commutingGaussianProxCovSqrt S₁ S₂ ε).PosDef :=
    posDef_of_orthonormalBasis_eigenvectors b (fun i ↦ (hstep i).2.2) hpos
  have hcov_eig : ∀ i : Fin d, (commutingGaussianProxCov S₁ S₂ ε).toEuclideanLin (b i) =
      (gaussianProxStd (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε) ^ 2 • b i := fun i ↦ by
    rw [commutingGaussianProxCov_def, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      (hstep i).2.2, map_smul, (hstep i).2.2, smul_smul, sq]
  have hcov_pd : (commutingGaussianProxCov S₁ S₂ ε).PosDef :=
    posDef_of_orthonormalBasis_eigenvectors b hcov_eig (fun i ↦ sq_pos_of_pos (hpos i))
  have hcfc :
      CFC.sqrt (commutingGaussianProxCov S₁ S₂ ε) = commutingGaussianProxCovSqrt S₁ S₂ ε := by
    rw [commutingGaussianProxCov_def, ← sq]
    exact CFC.sqrt_sq _ (Matrix.nonneg_iff_posSemidef.2 hsqrt_pd.posSemidef)
  exact ⟨hsqrt_pd, hcov_pd, hcfc⟩

private theorem klDiv_map_measurableEquiv_aux {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h1 : (μ.map e).map e.symm = μ := by rw [Measure.map_map e.symm.measurable e.measurable]; simp
  have h2 : (ν.map e).map e.symm = ν := by rw [Measure.map_map e.symm.measurable e.measurable]; simp
  have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  have : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  calc klDiv μ ν
      = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [h1, h2]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

private theorem lintegral_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem wassersteinEDist_two_sq_pi_le_sum {d : ℕ}
    (P R : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    (π : Fin d → Measure (ℝ × ℝ)) (hπ : ∀ i, TauCeti.IsCoupling (π i) (P i) (R i)) :
    TauCeti.wassersteinEDist 2
        ((Measure.pi P).map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)))
        ((Measure.pi R).map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))) ^ (2 : ℝ) ≤
      ∑ i : Fin d, ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π i) := by
  have : ∀ i, IsProbabilityMeasure (π i) := fun i ↦ by
    constructor
    have h1 : (π i).fst Set.univ = 1 := by rw [(hπ i).fst_eq, measure_univ]
    change (π i).map Prod.fst Set.univ = 1 at h1
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h1
  let Φ : (Fin d → ℝ × ℝ) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (WithLp.toLp 2 (fun i ↦ (z i).1), WithLp.toLp 2 (fun i ↦ (z i).2))
  have hΦ : Measurable Φ := by fun_prop
  let γ := (Measure.pi π).map Φ
  have hγ : TauCeti.IsCoupling γ
      ((Measure.pi P).map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)))
      ((Measure.pi R).map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))) := by
    constructor
    · change ((Measure.pi π).map Φ).map Prod.fst = _
      rw [Measure.map_map measurable_fst hΦ]
      change (Measure.pi π).map ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ∘
        fun (z : Fin d → ℝ × ℝ) i ↦ (z i).1) = _
      rw [← Measure.map_map (WithLp.measurable_toLp 2 (Fin d → ℝ)) (by fun_prop),
        Measure.pi_map_pi (f := fun _ : Fin d ↦ Prod.fst) (fun _ ↦ measurable_fst.aemeasurable)]
      simp only [show ∀ i, (π i).map Prod.fst = P i from fun i ↦ (hπ i).fst_eq]
    · change ((Measure.pi π).map Φ).map Prod.snd = _
      rw [Measure.map_map measurable_snd hΦ]
      change (Measure.pi π).map ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ∘
        fun (z : Fin d → ℝ × ℝ) i ↦ (z i).2) = _
      rw [← Measure.map_map (WithLp.measurable_toLp 2 (Fin d → ℝ)) (by fun_prop),
        Measure.pi_map_pi (f := fun _ : Fin d ↦ Prod.snd) (fun _ ↦ measurable_snd.aemeasurable)]
      simp only [show ∀ i, (π i).map Prod.snd = R i from fun i ↦ (hπ i).snd_eq]
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral (p := 2)
    continuous_edist.measurable (by norm_num) (by norm_num) hγ
  have h2 : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  rw [h2] at hle
  refine hle.trans_eq ?_
  rw [lintegral_map (by fun_prop) hΦ]
  have hed : ∀ z : Fin d → ℝ × ℝ, edist (Φ z).1 (Φ z).2 ^ (2 : ℝ) =
      ∑ i : Fin d, edist (z i).1 (z i).2 ^ (2 : ℝ) := fun z ↦ by
    rw [PiLp.edist_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), h2, ← ENNReal.rpow_mul,
      show (1 / 2 * 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  simp_rw [hed]
  rw [lintegral_sum_aux Finset.univ (fun (i : Fin d) (z : Fin d → ℝ × ℝ) ↦
    edist (z i).1 (z i).2 ^ (2 : ℝ)) (fun _ _ ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa using (MeasureTheory.measurePreserving_eval π i).lintegral_comp
    (f := fun w : ℝ × ℝ ↦ edist w.1 w.2 ^ (2 : ℝ)) (by fun_prop)

private theorem wassersteinEDist_map_isometryEquiv_le_aux
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (T : X ≃ᵢ Y) (p : ℝ≥0∞) (μ ν : Measure X) :
    TauCeti.wassersteinEDist p (μ.map T) (ν.map T) ≤ TauCeti.wassersteinEDist p μ ν := by
  let e : X ≃ᵐ Y := T.toHomeomorph.toMeasurableEquiv
  refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
  have hπ' : TauCeti.IsCoupling (π.map (Prod.map e e)) (μ.map T) (ν.map T) :=
    hπ.map e.measurable e.measurable
  refine (TauCeti.wassersteinEDist_le hπ' p).trans ?_
  have hemb : MeasurableEmbedding (Prod.map (e : X → Y) (e : X → Y)) :=
    (e.prodCongr e).measurableEmbedding
  rw [hemb.eLpNorm_map_measure]
  have hcomp : (fun z : Y × Y ↦ edist z.1 z.2) ∘ Prod.map (e : X → Y) (e : X → Y) =
      fun z : X × X ↦ edist z.1 z.2 := by
    ext z; exact T.edist_eq z.1 z.2
  rw [hcomp]

private theorem proxWassersteinKLDiv_minimizer_unique
    {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {ε : ℝ≥0} (hε : 0 < ε)
    {P Q R₁ R₂ : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R₁] [IsProbabilityMeasure R₂]
    (hfin : proxWassersteinKLDiv p ε P Q ≠ ∞)
    (h₁ : TauCeti.wassersteinEDist p P R₁ ^ p.toReal + (ε : ℝ≥0∞) * klDiv R₁ Q =
      proxWassersteinKLDiv p ε P Q)
    (h₂ : TauCeti.wassersteinEDist p P R₂ ^ p.toReal + (ε : ℝ≥0∞) * klDiv R₂ Q =
      proxWassersteinKLDiv p ε P Q) :
    R₁ = R₂ := by
  by_contra hne
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hKL₁ : klDiv R₁ Q ≠ ∞ := fun h ↦
    hfin (by rw [h, ENNReal.mul_top hε0, add_top] at h₁; exact h₁.symm)
  have hKL₂ : klDiv R₂ Q ≠ ∞ := fun h ↦
    hfin (by rw [h, ENNReal.mul_top hε0, add_top] at h₂; exact h₂.symm)
  have hW₁ : TauCeti.wassersteinEDist p P R₁ ^ p.toReal ≠ ∞ := fun h ↦
    hfin (by rw [h, top_add] at h₁; exact h₁.symm)
  have hW₂ : TauCeti.wassersteinEDist p P R₂ ^ p.toReal ≠ ∞ := fun h ↦
    hfin (by rw [h, top_add] at h₂; exact h₂.symm)
  set a : ℝ≥0 := 2⁻¹
  have ha : (0 : ℝ≥0) < a := by norm_num [a]
  have hab : a + a = 1 := by norm_num [a]
  have hPmid : a • P + a • P = P := by
    change (a : ℝ≥0∞) • P + (a : ℝ≥0∞) • P = P
    rw [← add_smul, show (a : ℝ≥0∞) + (a : ℝ≥0∞) = 1 by exact_mod_cast hab, one_smul]
  have : IsProbabilityMeasure (a • R₁ + a • R₂) := isProbabilityMeasure_smul_add_smul R₁ R₂ hab
  have hW_conv := (wasserstein_assumptionAT (X := X) hp0 hp).convex
    ⟨P, inferInstance⟩ ⟨P, inferInstance⟩ ⟨R₁, inferInstance⟩ ⟨R₂, inferInstance⟩ a a hab
  change TauCeti.wassersteinEDist p (a • P + a • P) (a • R₁ + a • R₂) ^ p.toReal ≤
      (a : ℝ≥0∞) * TauCeti.wassersteinEDist p P R₁ ^ p.toReal +
        (a : ℝ≥0∞) * TauCeti.wassersteinEDist p P R₂ ^ p.toReal at hW_conv
  rw [hPmid] at hW_conv
  have hKL_lt := (klDiv_assumptionAD (Y := X)).strictConvex_left
    ⟨R₁, inferInstance⟩ ⟨R₂, inferInstance⟩ ⟨Q, inferInstance⟩ a a ha ha hab hKL₁ hKL₂
    (fun h ↦ hne (congrArg Subtype.val h))
  change klDiv (a • R₁ + a • R₂) Q <
      (a : ℝ≥0∞) * klDiv R₁ Q + (a : ℝ≥0∞) * klDiv R₂ Q at hKL_lt
  have hεKL_lt : (ε : ℝ≥0∞) * klDiv (a • R₁ + a • R₂) Q <
      (ε : ℝ≥0∞) * ((a : ℝ≥0∞) * klDiv R₁ Q + (a : ℝ≥0∞) * klDiv R₂ Q) := by
    rw [mul_comm (ε : ℝ≥0∞), mul_comm (ε : ℝ≥0∞)]
    exact ENNReal.mul_lt_mul_left hε0 ENNReal.coe_ne_top hKL_lt
  have hW_fin : (a : ℝ≥0∞) * TauCeti.wassersteinEDist p P R₁ ^ p.toReal +
      (a : ℝ≥0∞) * TauCeti.wassersteinEDist p P R₂ ^ p.toReal ≠ ∞ :=
    ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hW₁, ENNReal.mul_ne_top ENNReal.coe_ne_top hW₂⟩
  have htot_lt : TauCeti.wassersteinEDist p P (a • R₁ + a • R₂) ^ p.toReal +
      (ε : ℝ≥0∞) * klDiv (a • R₁ + a • R₂) Q <
      ((a : ℝ≥0∞) * TauCeti.wassersteinEDist p P R₁ ^ p.toReal +
        (a : ℝ≥0∞) * TauCeti.wassersteinEDist p P R₂ ^ p.toReal) +
      (ε : ℝ≥0∞) * ((a : ℝ≥0∞) * klDiv R₁ Q + (a : ℝ≥0∞) * klDiv R₂ Q) :=
    ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top hW_fin hW_conv) hW_conv hεKL_lt
  have hrhs : ((a : ℝ≥0∞) * TauCeti.wassersteinEDist p P R₁ ^ p.toReal +
        (a : ℝ≥0∞) * TauCeti.wassersteinEDist p P R₂ ^ p.toReal) +
      (ε : ℝ≥0∞) * ((a : ℝ≥0∞) * klDiv R₁ Q + (a : ℝ≥0∞) * klDiv R₂ Q) =
      proxWassersteinKLDiv p ε P Q := by
    have ha1 : (a : ℝ≥0∞) + (a : ℝ≥0∞) = 1 := by exact_mod_cast hab
    calc _ = (a : ℝ≥0∞) * (TauCeti.wassersteinEDist p P R₁ ^ p.toReal + (ε : ℝ≥0∞) * klDiv R₁ Q) +
          (a : ℝ≥0∞) * (TauCeti.wassersteinEDist p P R₂ ^ p.toReal + (ε : ℝ≥0∞) * klDiv R₂ Q) := by
          ring
      _ = ((a : ℝ≥0∞) + (a : ℝ≥0∞)) * proxWassersteinKLDiv p ε P Q := by rw [h₁, h₂, add_mul]
      _ = proxWassersteinKLDiv p ε P Q := by rw [ha1, one_mul]
  rw [hrhs] at htot_lt
  have hle : proxWassersteinKLDiv p ε P Q ≤
      TauCeti.wassersteinEDist p P (a • R₁ + a • R₂) ^ p.toReal +
        (ε : ℝ≥0∞) * klDiv (a • R₁ + a • R₂) Q := by
    simpa [proxWassersteinKLDiv_def, proxWassersteinDiv_def] using
      proxOTDiv_le_of_isProbabilityMeasure
        (T := fun μ ν : Measure X ↦ TauCeti.wassersteinEDist p μ ν ^ p.toReal)
        (D := klDiv) (ε := ε) (P := P) (Q := Q) (a • R₁ + a • R₂)
  exact htot_lt.not_ge hle

private theorem commuting_gaussian_attained_and_ne_top {d : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosDef) (hcomm : Commute S₁ S₂)
    {ε : ℝ≥0} (hε : 0 < ε) :
    (TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁)
        (multivariateGaussian (commutingGaussianProxMean m₁ m₂ S₂ ε)
          (commutingGaussianProxCov S₁ S₂ ε)) ^ (2 : ℝ) +
      (ε : ℝ≥0∞) * klDiv
        (multivariateGaussian (commutingGaussianProxMean m₁ m₂ S₂ ε)
          (commutingGaussianProxCov S₁ S₂ ε))
        (multivariateGaussian m₂ S₂) =
      proxWassersteinKLDiv 2 ε (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)) ∧
    proxWassersteinKLDiv 2 ε (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ≠ ∞ := by
  set mR := commutingGaussianProxMean m₁ m₂ S₂ ε
  set SR := commutingGaussianProxCov S₁ S₂ ε
  set P := multivariateGaussian m₁ S₁
  set Q := multivariateGaussian m₂ S₂
  set Rstar := multivariateGaussian mR SR
  have hSR_pd : SR.PosDef := (commutingGaussianProxCovSqrt_posDef hS₁ hS₂ hcomm hε).2.1
  obtain ⟨b, μ₁, μ₂, h₁, h₂⟩ :=
    exists_orthonormalBasis_eigenvectors_of_commute hS₁.isHermitian hS₂.isHermitian hcomm
  have hstep : ∀ i : Fin d, 0 ≤ μ₁ i ∧ 0 < μ₂ i ∧
      (commutingGaussianProxCovSqrt S₁ S₂ ε).toEuclideanLin (b i) =
        gaussianProxStd (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε • b i := fun i ↦
    commutingGaussianProxCovSqrt_eigenvectors hS₁ hS₂ hε (b.orthonormal.ne_zero i) (h₁ i) (h₂ i)
  have hSR_eig : ∀ i : Fin d, SR.toEuclideanLin (b i) =
      (gaussianProxStd (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε) ^ 2 • b i := fun i ↦ by
    rw [show SR = commutingGaussianProxCovSqrt S₁ S₂ ε * commutingGaussianProxCovSqrt S₁ S₂ ε
      from rfl, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      (hstep i).2.2, map_smul, (hstep i).2.2, smul_smul, sq]
  obtain ⟨hU1, _, _, hUT_repr⟩ := matrix_of_orthonormalBasis_eigenvectors b h₁
  obtain ⟨hU2, _, _, _⟩ := matrix_of_orthonormalBasis_eigenvectors b h₂
  obtain ⟨hUR, _, _, _⟩ := matrix_of_orthonormalBasis_eigenvectors b hSR_eig
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ b j i
  let T : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) := b.repr.toIsometryEquiv
  have hT_eq : (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun x ↦ Uᵀ.toEuclideanLin x + 0 := by
    ext x; change (b.repr x) _ = (Uᵀ.toEuclideanLin x + 0) _; rw [add_zero, hUT_repr]
  let v₁ : Fin d → ℝ≥0 := fun i ↦ ⟨(Real.sqrt (μ₁ i)) ^ 2, sq_nonneg _⟩
  let v₂ : Fin d → ℝ≥0 := fun i ↦ ⟨(Real.sqrt (μ₂ i)) ^ 2, sq_nonneg _⟩
  let vR : Fin d → ℝ≥0 := fun i ↦ gaussianProxVar (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε
  let P_i : Fin d → Measure ℝ := fun i ↦ gaussianReal (b.repr m₁ i) (v₁ i)
  let Q_i : Fin d → Measure ℝ := fun i ↦ gaussianReal (b.repr m₂ i) (v₂ i)
  let R_i : Fin d → Measure ℝ := fun i ↦
    gaussianReal (gaussianProxMean (b.repr m₁ i) (b.repr m₂ i) (Real.sqrt (μ₂ i)) ε) (vR i)
  have hmR_coord : ∀ i : Fin d, b.repr mR i =
      gaussianProxMean (b.repr m₁ i) (b.repr m₂ i) (Real.sqrt (μ₂ i)) ε := by
    intro i
    set A : Matrix (Fin d) (Fin d) ℝ := 1 + ((ε : ℝ) / 2) • S₂⁻¹
    have hA_pd : A.PosDef := Matrix.PosDef.one.add (hS₂.inv.smul (by positivity))
    obtain ⟨_, hS₂_inv⟩ := toEuclideanLin_inv_eigenvector hS₂ (h₂ i) (b.orthonormal.ne_zero i)
    have hAx : A.toEuclideanLin (b i) = (1 + (ε : ℝ) / (2 * μ₂ i)) • b i := by
      simp only [A, map_add, map_smul, Matrix.toLpLin_one, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, hS₂_inv, smul_smul]
      rw [add_smul, one_smul]; congr 2; ring
    obtain ⟨_, hA_inv⟩ := toEuclideanLin_inv_eigenvector hA_pd hAx (b.orthonormal.ne_zero i)
    have hAinv_sym : A⁻¹.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.2 hA_pd.inv.isHermitian
    have hS₂inv_sym : S₂⁻¹.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.2 hS₂.inv.isHermitian
    rw [OrthonormalBasis.repr_apply_apply]
    change @inner ℝ _ _ (b i) (commutingGaussianProxMean m₁ m₂ S₂ ε) = _
    rw [commutingGaussianProxMean_def]
    change @inner ℝ _ _ (b i)
      (A⁻¹.toEuclideanLin (m₁ + (((ε : ℝ) / 2) • S₂⁻¹).toEuclideanLin m₂)) = _
    rw [← hAinv_sym (b i), hA_inv, inner_smul_left, RCLike.conj_to_real, inner_add_right]
    have h2m : @inner ℝ _ _ (b i) ((((ε : ℝ) / 2) • S₂⁻¹).toEuclideanLin m₂) =
        ((ε : ℝ) / (2 * μ₂ i)) * b.repr m₂ i := by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right, ← hS₂inv_sym (b i), hS₂_inv,
        inner_smul_left, RCLike.conj_to_real, OrthonormalBasis.repr_apply_apply]
      ring
    rw [h2m, ← OrthonormalBasis.repr_apply_apply, gaussianProxMean_def,
      Real.sq_sqrt (hstep i).2.1.le]
    ring
  have hPmap : P.map T =
      (Measure.pi P_i).map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
    rw [hT_eq, TauCeti.Probability.map_affine_multivariateGaussian m₁ hS₁ Uᵀ 0,
      add_zero, hUT_repr, Matrix.transpose_transpose, hU1]
    have hdiag : Matrix.diagonal μ₁ = Matrix.diagonal (fun i ↦ (v₁ i : ℝ)) := by
      congr 1; ext i; change μ₁ i = Real.sqrt (μ₁ i) ^ 2; exact (Real.sq_sqrt (hstep i).1).symm
    rw [hdiag, multivariateGaussian_diagonal_eq_map_pi]
  have hQmap : Q.map T =
      (Measure.pi Q_i).map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
    rw [hT_eq, TauCeti.Probability.map_affine_multivariateGaussian m₂ hS₂.posSemidef Uᵀ 0,
      add_zero, hUT_repr, Matrix.transpose_transpose, hU2]
    have hdiag : Matrix.diagonal μ₂ = Matrix.diagonal (fun i ↦ (v₂ i : ℝ)) := by
      congr 1; ext i; change μ₂ i = Real.sqrt (μ₂ i) ^ 2; exact (Real.sq_sqrt (hstep i).2.1.le).symm
    rw [hdiag, multivariateGaussian_diagonal_eq_map_pi]
  have hRmap : Rstar.map T =
      (Measure.pi R_i).map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
    rw [hT_eq, TauCeti.Probability.map_affine_multivariateGaussian mR hSR_pd.posSemidef Uᵀ 0,
      add_zero, hUT_repr, Matrix.transpose_transpose, hUR]
    have hdiag : Matrix.diagonal (fun i ↦
          (gaussianProxStd (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε) ^ 2) =
        Matrix.diagonal (fun i ↦ (vR i : ℝ)) := by congr 1
    rw [hdiag, multivariateGaussian_diagonal_eq_map_pi]
    congr 1; congr 1; ext i; rw [hmR_coord i]
  have hprox_sum : proxWassersteinKLDiv 2 ε P Q =
      ∑ i : Fin d, ENNReal.ofReal
        (gaussianProxVal (b.repr m₁ i) (b.repr m₂ i) (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε) := by
    rw [← proxWassersteinKLDiv_map_isometryEquiv T 2 ε P Q, hPmap, hQmap,
      proxWassersteinKLDiv_two_pi_euclideanSpace]
    exact Finset.sum_congr rfl fun i _ ↦ proxWassersteinKLDiv_gaussianReal (b.repr m₁ i)
      (b.repr m₂ i) (Real.sqrt_nonneg _) (Real.sqrt_pos.2 (hstep i).2.1) hε
  have hfin : proxWassersteinKLDiv 2 ε P Q ≠ ∞ := by
    rw [hprox_sum]; exact (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  refine ⟨le_antisymm ?_ ?_, hfin⟩
  · have hW_le : TauCeti.wassersteinEDist 2 P Rstar ^ (2 : ℝ) ≤
        ∑ i : Fin d, ENNReal.ofReal
          ((b.repr m₁ i - gaussianProxMean (b.repr m₁ i) (b.repr m₂ i) (Real.sqrt (μ₂ i)) ε) ^ 2 +
            (Real.sqrt (μ₁ i) - gaussianProxStd (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε) ^ 2) := by
      have hW_iso : TauCeti.wassersteinEDist 2 P Rstar ≤
          TauCeti.wassersteinEDist 2 (P.map T) (Rstar.map T) := by
        have h1 : (P.map T).map T.symm = P := by
          rw [Measure.map_map T.symm.continuous.measurable T.continuous.measurable]
          have : (T.symm : _ → _) ∘ (T : _ → _) = id := funext T.symm_apply_apply
          rw [this, Measure.map_id]
        have h2 : (Rstar.map T).map T.symm = Rstar := by
          rw [Measure.map_map T.symm.continuous.measurable T.continuous.measurable]
          have : (T.symm : _ → _) ∘ (T : _ → _) = id := funext T.symm_apply_apply
          rw [this, Measure.map_id]
        calc TauCeti.wassersteinEDist 2 P Rstar
            = TauCeti.wassersteinEDist 2 ((P.map T).map T.symm) ((Rstar.map T).map T.symm) := by
                rw [h1, h2]
          _ ≤ TauCeti.wassersteinEDist 2 (P.map T) (Rstar.map T) :=
                wassersteinEDist_map_isometryEquiv_le_aux T.symm 2 (P.map T) (Rstar.map T)
      have hchoice : ∀ i : Fin d, ∃ π : Measure (ℝ × ℝ),
          TauCeti.IsCoupling π (P_i i) (R_i i) ∧
          ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π =
            ENNReal.ofReal ((b.repr m₁ i -
                gaussianProxMean (b.repr m₁ i) (b.repr m₂ i) (Real.sqrt (μ₂ i)) ε) ^ 2 +
              (Real.sqrt (μ₁ i) -
                gaussianProxStd (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε) ^ 2) := fun i ↦
        exists_gaussianReal_coupling_cost (b.repr m₁ i)
          (gaussianProxMean (b.repr m₁ i) (b.repr m₂ i) (Real.sqrt (μ₂ i)) ε)
          (Real.sqrt_nonneg _)
          (gaussianProxStd_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 (hstep i).2.1) hε)
      choose π hπ hπcost using hchoice
      calc TauCeti.wassersteinEDist 2 P Rstar ^ (2 : ℝ)
          ≤ TauCeti.wassersteinEDist 2 (P.map T) (Rstar.map T) ^ (2 : ℝ) := by gcongr
        _ ≤ ∑ i : Fin d, ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π i) := by
            rw [hPmap, hRmap]; exact wassersteinEDist_two_sq_pi_le_sum P_i R_i π hπ
        _ = ∑ i : Fin d, ENNReal.ofReal _ := Finset.sum_congr rfl fun i _ ↦ hπcost i
    have hvR_ne : ∀ i : Fin d, vR i ≠ 0 := fun i ↦
      gaussianProxVar_ne_zero (Real.sqrt_nonneg _) (Real.sqrt_pos.2 (hstep i).2.1) hε
    have hv₂_ne : ∀ i : Fin d, v₂ i ≠ 0 := fun i h ↦ by
      have h0 : (Real.sqrt (μ₂ i)) ^ 2 = 0 := congrArg NNReal.toReal h
      rw [Real.sq_sqrt (hstep i).2.1.le] at h0; exact (hstep i).2.1.ne' h0
    have hKL_eq : klDiv Rstar Q = ∑ i : Fin d, klDiv (R_i i) (Q_i i) := by
      rw [← klDiv_map_measurableEquiv_aux T.toHomeomorph.toMeasurableEquiv Rstar Q]
      change klDiv (Rstar.map T) (Q.map T) = _
      rw [hRmap, hQmap]
      have htoLp := klDiv_map_measurableEquiv_aux
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (Measure.pi R_i) (Measure.pi Q_i)
      simp only [MeasurableEquiv.coe_toLp] at htoLp
      rw [htoLp, InformationTheory.klDiv_pi_gaussianReal _ _ hvR_ne hv₂_ne, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
          have := InformationTheory.toReal_klDiv_gaussianReal
            (gaussianProxMean (b.repr m₁ i) (b.repr m₂ i) (Real.sqrt (μ₂ i)) ε)
            (b.repr m₂ i) (hvR_ne i) (hv₂_ne i)
          exact this ▸ ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun i _ ↦
        (InformationTheory.klDiv_gaussianReal _ _ (hvR_ne i) (hv₂_ne i)).symm
    rw [hKL_eq, hprox_sum]
    calc TauCeti.wassersteinEDist 2 P Rstar ^ (2 : ℝ) +
          (ε : ℝ≥0∞) * ∑ i : Fin d, klDiv (R_i i) (Q_i i)
        ≤ (∑ i : Fin d, ENNReal.ofReal
            ((b.repr m₁ i - gaussianProxMean (b.repr m₁ i) (b.repr m₂ i) (Real.sqrt (μ₂ i)) ε) ^ 2 +
              (Real.sqrt (μ₁ i) - gaussianProxStd (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε) ^ 2)) +
          (ε : ℝ≥0∞) * ∑ i : Fin d, klDiv (R_i i) (Q_i i) := by gcongr
      _ = ∑ i : Fin d, (ENNReal.ofReal
            ((b.repr m₁ i - gaussianProxMean (b.repr m₁ i) (b.repr m₂ i) (Real.sqrt (μ₂ i)) ε) ^ 2 +
              (Real.sqrt (μ₁ i) - gaussianProxStd (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε) ^ 2) +
            (ε : ℝ≥0∞) * klDiv (R_i i) (Q_i i)) := by rw [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i : Fin d, ENNReal.ofReal (gaussianProxVal (b.repr m₁ i) (b.repr m₂ i)
            (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hσ₁i : 0 ≤ Real.sqrt (μ₁ i) := Real.sqrt_nonneg _
          have hσ₂i : 0 < Real.sqrt (μ₂ i) := Real.sqrt_pos.2 (hstep i).2.1
          have hσRi := gaussianProxStd_pos hσ₁i hσ₂i hε
          have hkl_i : klDiv (R_i i) (Q_i i) =
              ENNReal.ofReal (2⁻¹ * (Real.log (Real.sqrt (μ₂ i) ^ 2 /
                gaussianProxStd (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε ^ 2) +
                (gaussianProxStd (Real.sqrt (μ₁ i)) (Real.sqrt (μ₂ i)) ε ^ 2 +
                  (gaussianProxMean (b.repr m₁ i) (b.repr m₂ i) (Real.sqrt (μ₂ i)) ε -
                    b.repr m₂ i) ^ 2) / Real.sqrt (μ₂ i) ^ 2 - 1)) := by
            change klDiv (gaussianReal _ (gaussianProxVar _ _ _)) (gaussianReal _ _) = _
            rw [gaussianProxVar_def]
            exact klDiv_gaussianReal_sq _ _ hσRi hσ₂i
          have hkl_nonneg := klDiv_gaussianReal_term_nonneg
            (gaussianProxMean (b.repr m₁ i) (b.repr m₂ i) (Real.sqrt (μ₂ i)) ε)
            (b.repr m₂ i) hσRi hσ₂i
          rw [hkl_i, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg ε),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            gaussianProxVal_eq_primal_decomp (b.repr m₁ i) (b.repr m₂ i) hσ₁i hσ₂i hε]
  · simpa [proxWassersteinKLDiv_def, proxWassersteinDiv_def] using
      proxOTDiv_le_of_isProbabilityMeasure
        (T := fun μ ν : Measure (EuclideanSpace ℝ (Fin d)) ↦
          TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ≥0∞).toReal)
        (D := klDiv) (ε := ε) (P := P) (Q := Q) Rstar

/-- **Theorem F.2 (`arXiv:2505.12097`, repaired formula)**: For multivariate Gaussians
`P = N(m₁, S₁)` and `Q = N(m₂, S₂)` with commuting covariances (`S₁ ≥ 0`, `S₂ > 0`), the Gaussian
`R* = N(commutingGaussianProxMean m₁ m₂ S₂ ε, commutingGaussianProxCov S₁ S₂ ε)` attains the
proximal 2-Wasserstein KL divergence. -/
theorem proxWassersteinKLDiv_commuting_multivariateGaussian {d : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosDef) (hcomm : Commute S₁ S₂)
    {ε : ℝ≥0} (hε : 0 < ε) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁)
        (multivariateGaussian (commutingGaussianProxMean m₁ m₂ S₂ ε)
          (commutingGaussianProxCov S₁ S₂ ε)) ^ (2 : ℝ) +
      (ε : ℝ≥0∞) * klDiv
        (multivariateGaussian (commutingGaussianProxMean m₁ m₂ S₂ ε)
          (commutingGaussianProxCov S₁ S₂ ε))
        (multivariateGaussian m₂ S₂) =
      proxWassersteinKLDiv 2 ε (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) :=
  (commuting_gaussian_attained_and_ne_top m₁ m₂ hS₁ hS₂ hcomm hε).1

/-- **Theorem F.2 (uniqueness)**: The optimal intermediate Gaussian `R*` is the unique probability
measure attaining `proxWassersteinKLDiv 2 ε (multivariateGaussian m₁ S₁)
(multivariateGaussian m₂ S₂)`. -/
theorem proxWassersteinKLDiv_commuting_multivariateGaussian_unique {d : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosDef) (hcomm : Commute S₁ S₂)
    {ε : ℝ≥0} (hε : 0 < ε)
    (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R] :
    TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) R ^ (2 : ℝ) +
      (ε : ℝ≥0∞) * klDiv R (multivariateGaussian m₂ S₂) =
        proxWassersteinKLDiv 2 ε (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ↔
      R = multivariateGaussian (commutingGaussianProxMean m₁ m₂ S₂ ε)
        (commutingGaussianProxCov S₁ S₂ ε) := by
  obtain ⟨hatt, hfin⟩ := commuting_gaussian_attained_and_ne_top m₁ m₂ hS₁ hS₂ hcomm hε
  constructor
  · intro hR
    have h2 : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    exact proxWassersteinKLDiv_minimizer_unique (p := 2) (by norm_num) (by norm_num) hε hfin
      (by simpa [h2] using hR) (by simpa [h2] using hatt)
  · rintro rfl; exact hatt

end CommutingMultivariateGaussian

section ErratumCounterexample

/-- The matrix formula for `Σ_R^{1/2}` as printed in `arXiv:2505.12097` (Theorem F.2), containing
an extraneous inverse on `(1 + (ε/2) S₂⁻¹)` inside the inner square root. -/
noncomputable def printedGaussianProxCovSqrt {d : ℕ}
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ≥0) : Matrix (Fin d) (Fin d) ℝ :=
  (1 + ((ε : ℝ) / 2) • S₂⁻¹)⁻¹ *
    ((2 : ℝ)⁻¹ •
      (CFC.sqrt S₁ + CFC.sqrt (S₁ + (2 * (ε : ℝ)) • (1 + ((ε : ℝ) / 2) • S₂⁻¹)⁻¹)))

theorem printedGaussianProxCovSqrt_def {d : ℕ}
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ≥0) :
    printedGaussianProxCovSqrt S₁ S₂ ε =
      (1 + ((ε : ℝ) / 2) • S₂⁻¹)⁻¹ *
        ((2 : ℝ)⁻¹ •
          (CFC.sqrt S₁ + CFC.sqrt (S₁ + (2 * (ε : ℝ)) • (1 + ((ε : ℝ) / 2) • S₂⁻¹)⁻¹))) := by
  rfl

/-- **Erratum counterexample for Theorem F.2**: on `d = 1` with `P = Q = N(0, 1)` and `ε = 2`,
the printed formula `printedGaussianProxCovSqrt 1 1 2` evaluates to `(1 + √3)/4 ≠ 1`, so the
resulting Gaussian fails to minimize `proxWassersteinKLDiv 2 2 P Q` (whose value is `0`). -/
theorem counterexample_commuting_gaussian_printed_formula :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      Commute (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ∧
      printedGaussianProxCovSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 2 0 0 =
        (1 + Real.sqrt 3) / 4 ∧
      proxWassersteinKLDiv 2 2
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (multivariateGaussian 0 1) <
        TauCeti.wassersteinEDist 2
            (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1)
            (multivariateGaussian 0
              (printedGaussianProxCovSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 2 *
                printedGaussianProxCovSqrt 1 1 2)) ^ (2 : ℝ) +
          (2 : ℝ≥0∞) * klDiv
            (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
              (printedGaussianProxCovSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 2 *
                printedGaussianProxCovSqrt 1 1 2))
            (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := by
    apply Matrix.inv_eq_right_inv; simp
  have h2inv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (2⁻¹ : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv; rw [smul_mul_smul_comm, mul_one]; norm_num
  have hA : (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      (((2 : ℝ≥0) : ℝ) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = (2 : ℝ) • 1 := by
    rw [h1inv]; ext i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  have hB : (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      (2 * ((2 : ℝ≥0) : ℝ)) • ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (3 : ℝ) • 1 := by
    rw [h2inv]; ext i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
    (CFC.sqrt_eq_one_iff (1 : Matrix (Fin 1) (Fin 1) ℝ)).2 rfl
  have hsqrt3 : CFC.sqrt ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = Real.sqrt 3 • 1 := by
    have hsq : (Real.sqrt 3 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2 = (3 : ℝ) • 1 := by
      rw [sq, smul_mul_smul_comm, mul_one, Real.mul_self_sqrt (by norm_num)]
    rw [← hsq, CFC.sqrt_sq _ (Matrix.nonneg_iff_posSemidef.2
      (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg 3)))]
  have hprinted_eq : printedGaussianProxCovSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 2 =
      ((1 + Real.sqrt 3) / 4) • 1 := by
    rw [printedGaussianProxCovSqrt_def, hA, hB, h2inv, hsqrt1, hsqrt3]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Matrix.one_apply]; ring
  set S_pr := printedGaussianProxCovSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 2 *
    printedGaussianProxCovSqrt 1 1 2
  have hSpr_eq : S_pr = (((1 + Real.sqrt 3) / 4) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp only [S_pr, hprinted_eq, smul_mul_smul_comm, mul_one, sq]
  have hSpr_psd : S_pr.PosSemidef := hSpr_eq ▸ Matrix.PosSemidef.one.smul (sq_nonneg _)
  have hSpr_ne : S_pr ≠ (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    rw [hSpr_eq] at h0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
    have hsqrt_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hR_ne : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) S_pr ≠
      multivariateGaussian 0 1 := fun h ↦ by
    have hcov := congrArg TauCeti.covMatrix h
    rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hSpr_psd,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one] at hcov
    exact hSpr_ne hcov
  have hkl_pos : 0 < klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) S_pr)
      (multivariateGaussian 0 1) :=
    pos_iff_ne_zero.2 fun h0 ↦ hR_ne ((klDiv_eq_zero_iff).1 h0)
  have hprox0 : proxWassersteinKLDiv 2 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (multivariateGaussian 0 1) = 0 := by
    have hle := proxOTDiv_le_of_isProbabilityMeasure
      (T := fun μ ν : Measure (EuclideanSpace ℝ (Fin 1)) ↦
        TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ≥0∞).toReal)
      (D := klDiv) (ε := 2)
      (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (Q := multivariateGaussian 0 1)
      (multivariateGaussian 0 1)
    rw [TauCeti.wassersteinEDist_self, ENNReal.zero_rpow_of_pos (by norm_num),
      klDiv_self, mul_zero, add_zero] at hle
    rw [proxWassersteinKLDiv_def, proxWassersteinDiv_def]
    exact le_antisymm hle zero_le
  refine ⟨Matrix.PosDef.one, Commute.refl 1, by rw [hprinted_eq]; simp, ?_⟩
  rw [hprox0]
  exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num) hkl_pos.ne') le_add_self

end ErratumCounterexample

end Papers.arxiv_2505_12097
