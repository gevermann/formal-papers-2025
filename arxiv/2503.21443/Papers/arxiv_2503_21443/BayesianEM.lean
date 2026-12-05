module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Terhag, Philipp Knechtges, Achim
   Basermann, Anja Bach, Darius Gerlach, Jens Tank, Raúl Tempone, "Sparse Bayesian Learning for
   Label Efficiency in Cardiac Real-Time MRI", arXiv:2503.21443 (v1),
   https://arxiv.org/abs/2503.21443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv-2503.21443/README.md. -/

public import Papers.arxiv_2503_21443.Model
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Analysis.Matrix.LogDet

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sparse Bayesian Learning Posterior, Marginal Likelihood, and EM Hyperparameter Updates

Formalization of Section 2.2 of Terhag, Knechtges, Basermann, Bach, Gerlach, Tank, and Tempone,
"Sparse Bayesian Learning for Label Efficiency in Cardiac Real-Time MRI" (`arXiv:2503.21443v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.21443».dataCov`, `isSymm_dataCov`, `posDef_dataCov`, `postPrecision`,
  `postCov`, `posDef_postPrecision`, `posDef_postCov`, `postCov_eq_woodbury`: SBL covariances.
* `Papers.«arxiv-2503.21443».postMean`, `postMean_eq_precision_mul`, `sblPosterior`,
  `sblMarginalLikelihood`, `det_dataCov_mul_det_postCov`, `sblLikelihood_mul_sblPrior_eq`,
  `integral_sblLikelihood_mul_sblPrior`, `logMarginalCost`,
  `logMarginalCost_eq_log_marginalLikelihood`: Bayes factorization and marginal likelihood.
* `Papers.«arxiv-2503.21443».dataCov_update_succ_eq`, `hasDerivAt_inv_dataCov_succ`,
  `hasDerivAt_log_det_dataCov_succ`, `hasDerivAt_logMarginalCost_succ`: coordinate derivatives.
* `Papers.«arxiv-2503.21443».mackayAlphaUpdate`, `emAlphaUpdate`, `mackay_denom_eq`,
  `mackay_denom_pos`, `mackayAlphaUpdate_nonneg`, `mackayAlphaUpdate_eq_self_iff_deriv_eq_zero`,
  `emAlphaUpdate_pos`, `emAlphaUpdate_eq_self_iff_deriv_eq_zero`, `sigmaSqUpdate`,
  `sigmaSqUpdate_nonneg`: hyperparameter updates and stationary points.
* `Papers.«arxiv-2503.21443».SBLPriorState`, `SBLPriorState.init`, `sblRelChange`, `sblEMStep`,
  `sblEMStep_fixedPoint_of_deriv_eq_zero`: Algorithm 1 state and step.

## Source correspondence & errata (`arXiv:2503.21443v1`, Section 2.2)

* **Real-Gaussian marginal likelihood**: Section 2.2 uses `(π^N det Σ_y)^{-L}` instead of real
  matrix-normal `(2π)^{-N L / 2} (det Σ_y)^{-L / 2}` and `exp(-(1 / 2) tr(Yᵀ Σ_y⁻¹ Y))`;
  `logMarginalCost_eq_log_marginalLikelihood` gives `L = 2 log p(Y ∣ α, σ²) + N L log(2π)`.
* **MacKay denominator & cross-term**: `\eqref{eq:cost_derivative}` and `\eqref{eq:alpha_update}`
  collapse `‖Yᵀ Σ_y⁻¹ a_m‖₂² + ‖Yᵀ Σ_y⁻¹ a_{m+M}‖₂²` into `‖Yᵀ Σ_y⁻¹ (a_m + a_{m+M})‖₂²` and
  print `1 - ...` instead of `2 - ((Σ_x)_{m,m} + (Σ_x)_{m+M,m+M}) / α_m`.
* **Residual projection**: `\eqref{eq:update_sigma}` prints `tr((I_N - A_M A_M⁺ S_y))` instead
  of `tr((I_N - A_M A_M⁺) S_y)`. -/

@[expose] public section

open scoped Matrix
open Filter Real Topology

namespace Papers.arxiv_2503_21443

private lemma posDef_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'

section PosteriorAndMarginal

/-- Data marginal covariance matrix `Σ_y = σ² I_N + A Γ Aᵀ` of size `N × N`. -/
def dataCov {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) : Matrix (Fin N) (Fin N) ℝ := (σ ^ 2) • 1 + A * priorCov α * Aᵀ

/-- Defining formula for `dataCov`. -/
theorem dataCov_def {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) : dataCov A σ α = (σ ^ 2) • 1 + A * priorCov α * Aᵀ := rfl

/-- `priorCov α` is symmetric. -/
theorem isSymm_priorCov {M : ℕ} (α : Fin (M + 1) → ℝ) : (priorCov α).IsSymm := by
  rw [priorCov_def, Matrix.IsSymm, Matrix.diagonal_transpose]

/-- `dataCov A σ α` is symmetric for all `A`, `σ`, and `α`. -/
theorem isSymm_dataCov {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) : (dataCov A σ α).IsSymm := by
  rw [dataCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_priorCov α).eq,
    Matrix.mul_assoc]

/-- When `σ ≠ 0` and every `α_m > 0`, `dataCov A σ α` is positive definite. -/
theorem posDef_dataCov {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) : (dataCov A σ α).PosDef := by
  rw [dataCov_def]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)).add_mul_posSemidef_mul_conjTranspose
      (posDef_priorCov hα).posSemidef A

/-- Posterior precision matrix `Σ_x⁻¹ = (1 / σ²) Aᵀ A + Γ⁻¹`. -/
noncomputable def postPrecision {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ :=
  (1 / σ ^ 2) • (Aᵀ * A) + (priorCov α)⁻¹

/-- Defining formula for `postPrecision`. -/
theorem postPrecision_def {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) : postPrecision A σ α = (1 / σ ^ 2) • (Aᵀ * A) + (priorCov α)⁻¹ := rfl

/-- Posterior covariance matrix `Σ_x = ((1 / σ²) Aᵀ A + Γ⁻¹)⁻¹`. -/
noncomputable def postCov {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ := (postPrecision A σ α)⁻¹

/-- Defining formula for `postCov`. -/
theorem postCov_def {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) : postCov A σ α = (postPrecision A σ α)⁻¹ := rfl

/-- When `σ ≠ 0` and every `α_m > 0`, `postPrecision A σ α` is positive definite. -/
theorem posDef_postPrecision {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) : (postPrecision A σ α).PosDef := by
  dsimp only [postPrecision]; rw [add_comm ((1 / σ ^ 2) • (Aᵀ * A))]
  have h := (posDef_priorCov hα).inv.add_div_smul_conjTranspose_mul_self
    (sq_pos_of_ne_zero hσ) zero_le_one A
  simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  convert h

/-- When `σ ≠ 0` and every `α_m > 0`, `postCov A σ α` is positive definite. -/
theorem posDef_postCov {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) : (postCov A σ α).PosDef :=
  (posDef_postPrecision A hσ hα).inv

/-- `postPrecision A σ α` is symmetric when `σ ≠ 0` and every `α_m > 0`. -/
theorem isSymm_postPrecision {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) :
    (postPrecision A σ α).IsSymm := (posDef_postPrecision A hσ hα).isHermitian.isSymm

/-- Woodbury matrix identity for the posterior covariance: `Σ_x = Γ - Γ Aᵀ Σ_y⁻¹ A Γ`. -/
theorem postCov_eq_woodbury {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) :
    postCov A σ α = priorCov α - priorCov α * Aᵀ * (dataCov A σ α)⁻¹ * A * priorCov α := by
  have hΓ := posDef_priorCov hα; have hw := hΓ.inv.woodbury_inv_add_div_smul_conjTranspose_mul_self
    (sq_pos_of_ne_zero hσ) zero_le_one A
  simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ (posDef_isUnit_det hΓ)), one_smul] at hw
  dsimp only [postCov, postPrecision, dataCov]; rw [add_comm ((1 / σ ^ 2) • (Aᵀ * A)), ← hw]

/-- Posterior mean matrix `μ_x = Γ Aᵀ Σ_y⁻¹ Y` of size `(2M + 1) × L`. -/
noncomputable def postMean {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) :
    Matrix (Fin (2 * M + 1)) (Fin L) ℝ := priorCov α * Aᵀ * (dataCov A σ α)⁻¹ * Y

/-- Defining formula for `postMean`. -/
theorem postMean_def {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) :
    postMean A σ α Y = priorCov α * Aᵀ * (dataCov A σ α)⁻¹ * Y := rfl

/-- Precision-scaled formula for the posterior mean: `μ_x = (1 / σ²) Σ_x Aᵀ Y`. -/
theorem postMean_eq_precision_mul {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (Y : Matrix (Fin N) (Fin L) ℝ) : postMean A σ α Y = (1 / σ ^ 2) • (postCov A σ α * Aᵀ * Y) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hPA : postPrecision A σ α * priorCov α * Aᵀ = (1 / σ ^ 2) • (Aᵀ * dataCov A σ α) := by
    rw [postPrecision_def, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.nonsing_inv_mul _ (posDef_isUnit_det (posDef_priorCov hα)), Matrix.one_mul,
      dataCov_def, Matrix.mul_add, smul_add]; simp only [Matrix.mul_smul, Matrix.mul_one,
      smul_smul, one_div_mul_cancel hσ2, one_smul, Matrix.mul_assoc]; exact add_comm _ _
  have hPμ : postPrecision A σ α * postMean A σ α Y = (1 / σ ^ 2) • (Aᵀ * Y) := by
    rw [postMean_def]; simp only [← Matrix.mul_assoc]; rw [hPA, Matrix.smul_mul,
      Matrix.mul_assoc Aᵀ, Matrix.mul_nonsing_inv _ (posDef_isUnit_det (posDef_dataCov A hσ hα)),
      Matrix.mul_one, Matrix.smul_mul]
  rw [← Matrix.one_mul (postMean A σ α Y), ← Matrix.nonsing_inv_mul (postPrecision A σ α)
    (posDef_isUnit_det (posDef_postPrecision A hσ hα)), ← postCov_def, Matrix.mul_assoc, hPμ,
    Matrix.mul_smul, Matrix.mul_assoc]

/-- Posterior density `p(X ∣ Y, α, σ²) = MN(μ_x, Σ_x, I_L)`. -/
noncomputable def sblPosterior {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) (X : Matrix (Fin (2 * M + 1)) (Fin L) ℝ) :
    ℝ := TauCeti.Probability.matrixNormalPDFReal (postMean A σ α Y) (postCov A σ α) 1 X

/-- Defining formula for `sblPosterior`. -/
theorem sblPosterior_def {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) (X : Matrix (Fin (2 * M + 1)) (Fin L) ℝ) :
    sblPosterior A σ α Y X =
      TauCeti.Probability.matrixNormalPDFReal (postMean A σ α Y) (postCov A σ α) 1 X := rfl

/-- Marginal likelihood density `p(Y ∣ α, σ²) = MN(0, Σ_y, I_L)`. -/
noncomputable def sblMarginalLikelihood {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) : ℝ :=
  TauCeti.Probability.matrixNormalPDFReal 0 (dataCov A σ α) 1 Y

/-- Defining formula for `sblMarginalLikelihood`. -/
theorem sblMarginalLikelihood_def {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) : sblMarginalLikelihood A σ α Y =
      TauCeti.Probability.matrixNormalPDFReal 0 (dataCov A σ α) 1 Y := rfl

/-- Determinant factorization identity: `det(Σ_y) * det(Σ_x) = (σ²)^N * det(Γ)`. -/
theorem det_dataCov_mul_det_postCov {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) :
    (dataCov A σ α).det * (postCov A σ α).det = (σ ^ 2) ^ N * (priorCov α).det := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hinv1 : ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ = (1 / σ ^ 2) • 1 :=
    Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_one_div_cancel hσ2.ne', one_smul])
  have hdetS : (dataCov A σ α).det =
      (σ ^ 2) ^ N * (priorCov α).det * (postPrecision A σ α).det := by
    dsimp only [dataCov, postPrecision]; rw [Matrix.det_add_mul_mul_eq_mul_det A Aᵀ
      (Matrix.PosDef.one.smul hσ2).isUnit
      (posDef_priorCov hα).isUnit, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      hinv1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, add_comm ((priorCov α)⁻¹)]
  rw [hdetS, postCov_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_assoc,
    mul_inv_cancel₀ (posDef_postPrecision A hσ hα).det_pos.ne', mul_one]

private lemma trace_quadratic_completion {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (X : Matrix (Fin (2 * M + 1)) (Fin L) ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) :
    ((Y - A * X)ᵀ * ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * (Y - A * X)).trace +
        (Xᵀ * (priorCov α)⁻¹ * X).trace = (Yᵀ * (dataCov A σ α)⁻¹ * Y).trace +
        ((X - postMean A σ α Y)ᵀ * (postCov A σ α)⁻¹ * (X - postMean A σ α Y)).trace := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ; set c : ℝ := 1 / σ ^ 2
  set P := postPrecision A σ α; set μ := postMean A σ α Y; set S := dataCov A σ α
  have hPdet := posDef_isUnit_det (posDef_postPrecision A hσ hα)
  have htrYAX : (Yᵀ * (A * X)).trace = (Xᵀ * Aᵀ * Y).trace := by rw [← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hPμ : P * μ = c • (Aᵀ * Y) := by dsimp only [P, μ]; rw [postMean_eq_precision_mul A hσ hα Y,
    postCov_def, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mul]
  have htrXPμ : (Xᵀ * (P * μ)).trace = c * (Xᵀ * (Aᵀ * Y)).trace := by
    rw [hPμ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have htrμPX : (μᵀ * (P * X)).trace = c * (Xᵀ * (Aᵀ * Y)).trace := by rw [← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_postPrecision A hσ hα : Pᵀ = P), Matrix.mul_assoc Xᵀ P μ, htrXPμ]
  have htrμPμ : (μᵀ * (P * μ)).trace = c * (Yᵀ * Y).trace - (Yᵀ * S⁻¹ * Y).trace := by
    have hμT : μᵀ = Yᵀ * S⁻¹ * A * priorCov α := by dsimp only [μ, S]; rw [postMean_def,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_dataCov A σ α).inv.eq, (isSymm_priorCov α).eq]; simp only [Matrix.mul_assoc]
    have hAΓA : S⁻¹ * (A * priorCov α * Aᵀ) = 1 - (σ ^ 2) • S⁻¹ := by rw [show A * priorCov α * Aᵀ =
      S - (σ ^ 2) • 1 from by dsimp only [S]; rw [dataCov_def, add_sub_cancel_left], Matrix.mul_sub,
      Matrix.nonsing_inv_mul S (posDef_isUnit_det (posDef_dataCov A hσ hα)), Matrix.mul_smul,
      Matrix.mul_one]
    calc (μᵀ * (P * μ)).trace = (c • (Yᵀ * (S⁻¹ * (A * priorCov α * Aᵀ)) * Y)).trace := by
          rw [hμT, hPμ, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
      _ = (c • (Yᵀ * (1 - (σ ^ 2) • S⁻¹) * Y)).trace := by rw [hAΓA]
      _ = c * (Yᵀ * Y).trace - (Yᵀ * S⁻¹ * Y).trace := by rw [Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, smul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          one_div_mul_cancel hσ2, one_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hPexp : (Xᵀ * (P * X)).trace = c * (Xᵀ * (Aᵀ * (A * X))).trace +
      (Xᵀ * ((priorCov α)⁻¹ * X)).trace := by
    rw [show P = c • (Aᵀ * A) + (priorCov α)⁻¹ from rfl, Matrix.add_mul, Matrix.mul_add,
      Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.mul_assoc]
  have hinv1 : ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ = c • 1 := Matrix.inv_eq_right_inv
    (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_one_div_cancel hσ2,
      one_smul])
  rw [hinv1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    show (postCov A σ α)⁻¹ = P from Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul P hPdet)]
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, htrYAX,
    Matrix.transpose_mul]; simp only [Matrix.mul_assoc] at htrμPμ ⊢
  rw [hPexp, htrXPμ, htrμPX, htrμPμ]; ring

/-- Exact Bayes factorization: `p(Y ∣ X, σ²) * p(X ∣ α) = p(Y ∣ α, σ²) * p(X ∣ Y, α, σ²)`. -/
theorem sblLikelihood_mul_sblPrior_eq {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (X : Matrix (Fin (2 * M + 1)) (Fin L) ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) :
    sblLikelihood A σ X Y * sblPrior α X =
      sblMarginalLikelihood A σ α Y * sblPosterior A σ α Y X := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ; have hUΓ := posDef_priorCov hα
  have hUS := posDef_dataCov A hσ hα; have hUP := posDef_postCov A hσ hα
  rw [sblLikelihood_def, sblPrior_def, sblMarginalLikelihood_def, sblPosterior_def,
    TauCeti.Probability.matrixNormalPDFReal_of_posDef (A * X) Y (Matrix.PosDef.one.smul hσ2)
      Matrix.PosDef.one, TauCeti.Probability.matrixNormalPDFReal_of_posDef 0 X hUΓ
      Matrix.PosDef.one, TauCeti.Probability.matrixNormalPDFReal_of_posDef 0 Y hUS
      Matrix.PosDef.one, TauCeti.Probability.matrixNormalPDFReal_of_posDef (postMean A σ α Y) X hUP
      Matrix.PosDef.one]
  simp only [inv_one, Matrix.one_mul, sub_zero, Matrix.det_one, Real.one_rpow, mul_one,
    Fintype.card_fin]
  have hdet_eq : ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)).det ^ (-(L : ℝ) / 2) *
      (priorCov α).det ^ (-(L : ℝ) / 2) = (dataCov A σ α).det ^ (-(L : ℝ) / 2) *
      (postCov A σ α).det ^ (-(L : ℝ) / 2) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Real.mul_rpow
      (pow_pos hσ2 N).le hUΓ.det_pos.le, ← Real.mul_rpow hUS.det_pos.le hUP.det_pos.le,
      det_dataCov_mul_det_postCov A hσ hα]
  have hexp_eq : Real.exp (-((Y - A * X)ᵀ * ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *
      (Y - A * X)).trace / 2) * Real.exp (-(Xᵀ * (priorCov α)⁻¹ * X).trace / 2) =
      Real.exp (-(Yᵀ * (dataCov A σ α)⁻¹ * Y).trace / 2) * Real.exp (-((X - postMean A σ α Y)ᵀ *
      (postCov A σ α)⁻¹ * (X - postMean A σ α Y)).trace / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [trace_quadratic_completion A hσ hα X Y]
  rw [mul_mul_mul_comm ((2 * Real.pi) ^ (-((N : ℝ) * L) / 2) * _),
    mul_mul_mul_comm ((2 * Real.pi) ^ _), hdet_eq, hexp_eq]; ring

/-- Marginalization of the joint likelihood and prior recovers the marginal likelihood:
`∫ X, p(Y ∣ X, σ²) * p(X ∣ α) = p(Y ∣ α, σ²)`. -/
theorem integral_sblLikelihood_mul_sblPrior {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) (Y : Matrix (Fin N) (Fin L) ℝ) :
    ∫ X, sblLikelihood A σ X Y * sblPrior α X = sblMarginalLikelihood A σ α Y := by
  simp_rw [sblLikelihood_mul_sblPrior_eq A hσ hα _ Y, MeasureTheory.integral_const_mul,
    sblPosterior_def, TauCeti.Probability.integral_matrixNormalPDFReal_eq_one _
    (posDef_postCov A hσ hα) Matrix.PosDef.one, mul_one]

/-- Log marginal likelihood objective `L(α, σ²) = -tr(Yᵀ Σ_y⁻¹ Y) - L log det(Σ_y)`. -/
noncomputable def logMarginalCost {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) : ℝ :=
  -(Yᵀ * (dataCov A σ α)⁻¹ * Y).trace - (L : ℝ) * Real.log (dataCov A σ α).det

/-- Defining formula for `logMarginalCost`. -/
theorem logMarginalCost_def {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) : logMarginalCost A σ α Y =
      -(Yᵀ * (dataCov A σ α)⁻¹ * Y).trace - (L : ℝ) * Real.log (dataCov A σ α).det := rfl

/-- Relation between `logMarginalCost` and the real-Gaussian marginal likelihood:
`L(α, σ²) = 2 log p(Y ∣ α, σ²) + N * L * log(2π)`. -/
theorem logMarginalCost_eq_log_marginalLikelihood {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) (Y : Matrix (Fin N) (Fin L) ℝ) :
    logMarginalCost A σ α Y =
      2 * Real.log (sblMarginalLikelihood A σ α Y) + (N : ℝ) * L * Real.log (2 * Real.pi) := by
  have hS := posDef_dataCov A hσ hα; rw [sblMarginalLikelihood_def,
    TauCeti.Probability.matrixNormalPDFReal_of_posDef 0 Y hS Matrix.PosDef.one]
  simp only [inv_one, Matrix.one_mul, sub_zero, Matrix.det_one, Real.one_rpow, mul_one,
    Fintype.card_fin]
  have h1 : (0 : ℝ) < (2 * Real.pi) ^ (-((N : ℝ) * L) / 2) := by positivity
  have h2 : (0 : ℝ) < (dataCov A σ α).det ^ (-(L : ℝ) / 2) := Real.rpow_pos_of_pos hS.det_pos _
  have h3 : (0 : ℝ) < Real.exp (-(Yᵀ * (dataCov A σ α)⁻¹ * Y).trace / 2) := Real.exp_pos _
  rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne', Real.log_rpow
    (by positivity), Real.log_rpow hS.det_pos, Real.log_exp, logMarginalCost_def]; ring

end PosteriorAndMarginal

section HyperparameterDerivatives

private lemma fin_two_mul_add_one_cases {M : ℕ} (j : Fin (2 * M + 1)) :
    j = 0 ∨ (∃ m : Fin M, j = cosColIdx M m) ∨ (∃ m : Fin M, j = sinColIdx M m) := by
  by_cases h0 : j.1 = 0; · exact Or.inl (Fin.ext h0)
  by_cases hM : j.1 ≤ M; · exact Or.inr (Or.inl ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩)
  have hj := j.isLt; exact Or.inr (Or.inr ⟨⟨j.1 - 1 - M, by omega⟩, Fin.ext (by simp; omega)⟩)

private lemma mul_diagonal_single_mul_transpose {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℝ)
    (j₀ : Fin K) : A * Matrix.diagonal (fun j ↦ if j = j₀ then (1 : ℝ) else 0) * Aᵀ =
      Matrix.vecMulVec (fun k ↦ A k j₀) (fun k ↦ A k j₀) := by
  ext k₁ k₂; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Updating frequency hyperparameter `α_{m+1}` to `t` shifts `dataCov` by `(t - α_{m+1})` times
the sum of rank-one outer products of the cosine and sine columns for frequency `m`. -/
theorem dataCov_update_succ_eq {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (m : Fin M) (t : ℝ) : dataCov A σ (Function.update α m.succ t) =
      dataCov A σ α + (t - α m.succ) •
        (Matrix.vecMulVec (fun k ↦ A k (cosColIdx M m)) (fun k ↦ A k (cosColIdx M m)) +
          Matrix.vecMulVec (fun k ↦ A k (sinColIdx M m)) (fun k ↦ A k (sinColIdx M m))) := by
  let cIdx := cosColIdx M m; let sIdx := sinColIdx M m
  have hvec : priorVec (Function.update α m.succ t) = fun j ↦ priorVec α j +
      (t - α m.succ) * (if j = cIdx then 1 else 0) +
      (t - α m.succ) * (if j = sIdx then 1 else 0) := by
    ext j; rcases fin_two_mul_add_one_cases j with rfl | ⟨m', rfl⟩ | ⟨m', rfl⟩
    · simp [cIdx, sIdx, (cosColIdx_ne_zero M m).symm, (sinColIdx_ne_zero M m).symm,
        (Fin.succ_ne_zero m).symm]
    · rcases eq_or_ne m m' with rfl | hm; · simp [cIdx, sIdx, cosColIdx_ne_sinColIdx]
      simp [cIdx, sIdx, (cosColIdx_injective M).ne hm.symm, cosColIdx_ne_sinColIdx,
        (Fin.succ_injective (n := M)).ne hm.symm]
    · rcases eq_or_ne m m' with rfl | hm; · simp [cIdx, sIdx, (cosColIdx_ne_sinColIdx M m m).symm]
      simp [cIdx, sIdx, (cosColIdx_ne_sinColIdx M m m').symm, (sinColIdx_injective M).ne hm.symm,
        (Fin.succ_injective (n := M)).ne hm.symm]
  have hcov : priorCov (Function.update α m.succ t) = priorCov α + (t - α m.succ) •
      (Matrix.diagonal (fun j ↦ if j = cIdx then (1 : ℝ) else 0) +
        Matrix.diagonal (fun j ↦ if j = sIdx then (1 : ℝ) else 0)) := by
    ext i j; by_cases hij : i = j; · subst hij; simp only [priorCov_def, Matrix.diagonal_apply_eq,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hvec]; ring
    simp [priorCov_def, hij]
  rw [dataCov_def, hcov, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, mul_diagonal_single_mul_transpose A cIdx,
    mul_diagonal_single_mul_transpose A sIdx, dataCov_def, add_assoc]

private lemma dataCov_update_zero_eq {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (t : ℝ) : dataCov A σ (Function.update α 0 t) =
      dataCov A σ α + (t - α 0) • Matrix.vecMulVec (fun k ↦ A k 0) (fun k ↦ A k 0) := by
  have hvec : priorVec (Function.update α 0 t) =
      fun j ↦ priorVec α j + (t - α 0) * (if j = 0 then 1 else 0) := by
    ext j; rcases fin_two_mul_add_one_cases j with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [cosColIdx_ne_zero, sinColIdx_ne_zero, Fin.succ_ne_zero]
  have hcov : priorCov (Function.update α 0 t) =
      priorCov α + (t - α 0) • Matrix.diagonal (fun j ↦ if j = 0 then (1 : ℝ) else 0) := by
    ext i j; by_cases hij : i = j <;> simp [priorCov_def, hij, hvec]
  rw [dataCov_def, hcov, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_diagonal_single_mul_transpose A 0, dataCov_def, add_assoc]

private lemma hasDerivAt_inv_add_sub_smul {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosDef) (V : Matrix (Fin N) (Fin N) ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (S + (t - t₀) • V)⁻¹) (-S⁻¹ * V * S⁻¹) t₀ := by
  have hpath_cont : Continuous (fun t : ℝ ↦ S + (t - t₀) • V) :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hdet_ne : ∀ᶠ t in 𝓝 t₀, (S + (t - t₀) • V).det ≠ 0 := (continuous_id.matrix_det.comp
    hpath_cont).continuousAt.eventually_ne (by simpa using hS.det_pos.ne')
  have h0 : ContinuousAt (fun t : ℝ ↦ (S + (t - t₀) • V)⁻¹) t₀ := (continuousAt_matrix_inv S
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hS.det_pos.ne')).comp_of_eq
    hpath_cont.continuousAt (by simp)
  have h0' : Tendsto (fun t : ℝ ↦ (S + (t - t₀) • V)⁻¹) (𝓝 t₀) (𝓝 S⁻¹) := by
    simpa only [sub_self, zero_smul, add_zero] using h0.tendsto
  refine (@hasDerivAt_iff_tendsto_slope ℝ _ (Matrix (Fin N) (Fin N) ℝ) Matrix.normedAddCommGroup
    Matrix.normedSpace (fun t : ℝ ↦ (S + (t - t₀) • V)⁻¹) (-S⁻¹ * V * S⁻¹) t₀).mpr ((by
      simpa only [neg_mul] using (((h0'.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds).mul
        tendsto_const_nhds).neg : Tendsto (fun t : ℝ ↦ -((S + (t - t₀) • V)⁻¹ * V * S⁻¹))
      (𝓝[≠] t₀) (𝓝 (-S⁻¹ * V * S⁻¹))).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hdet_ne] with t ht hdet
  have hres : (S + (t - t₀) • V)⁻¹ - S⁻¹ = (-(t - t₀)) • ((S + (t - t₀) • V)⁻¹ * V * S⁻¹) := by
    calc (S + (t - t₀) • V)⁻¹ - S⁻¹
        = (S + (t - t₀) • V)⁻¹ * (S * S⁻¹) -
            ((S + (t - t₀) • V)⁻¹ * (S + (t - t₀) • V)) * S⁻¹ := by
          rw [Matrix.mul_nonsing_inv S (posDef_isUnit_det hS), Matrix.nonsing_inv_mul
            (S + (t - t₀) • V) (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one, Matrix.one_mul]
      _ = (S + (t - t₀) • V)⁻¹ * (S - (S + (t - t₀) • V)) * S⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = (-(t - t₀)) • ((S + (t - t₀) • V)⁻¹ * V * S⁻¹) := by
          rw [show S - (S + (t - t₀) • V) = (-(t - t₀)) • V by rw [sub_add_cancel_left, neg_smul],
            Matrix.mul_smul, Matrix.smul_mul]
  rw [slope_def_module, sub_self, zero_smul, add_zero, hres, smul_smul, mul_neg,
    inv_mul_cancel₀ (sub_ne_zero.mpr ht), neg_one_smul]

/-- Coordinate derivative of `(dataCov A σ (Function.update α m.succ t))⁻¹` at `α m.succ`. -/
theorem hasDerivAt_inv_dataCov_succ {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k) (m : Fin M) :
    HasDerivAt (fun t ↦ (dataCov A σ (Function.update α m.succ t))⁻¹) (-(dataCov A σ α)⁻¹ *
        (Matrix.vecMulVec (fun k ↦ A k (cosColIdx M m)) (fun k ↦ A k (cosColIdx M m)) +
          Matrix.vecMulVec (fun k ↦ A k (sinColIdx M m)) (fun k ↦ A k (sinColIdx M m))) *
        (dataCov A σ α)⁻¹) (α m.succ) := by
  simp_rw [dataCov_update_succ_eq]; exact hasDerivAt_inv_add_sub_smul
    (posDef_dataCov A hσ hα) _ (α m.succ)

private lemma hasDerivAt_neg_trace_mul_inv {N L : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosDef) (V : Matrix (Fin N) (Fin N) ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(Yᵀ * (S + (t - t₀) • V)⁻¹ * Y).trace)
      ((Yᵀ * S⁻¹ * V * S⁻¹ * Y).trace) t₀ := by
  have hg := (by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]; fun_prop : Continuous fun M : Matrix (Fin N) (Fin N) ℝ ↦
    -(Yᵀ * M * Y).trace).continuousAt.tendsto.comp ((@hasDerivAt_iff_tendsto_slope ℝ _
    (Matrix (Fin N) (Fin N) ℝ) Matrix.normedAddCommGroup Matrix.normedSpace
    (fun t : ℝ ↦ (S + (t - t₀) • V)⁻¹) (-S⁻¹ * V * S⁻¹) t₀).mp
    (hasDerivAt_inv_add_sub_smul hS V t₀))
  rw [show -(Yᵀ * (-S⁻¹ * V * S⁻¹) * Y).trace = (Yᵀ * S⁻¹ * V * S⁻¹ * Y).trace from by
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Matrix.trace_neg, neg_neg]] at hg
  rw [hasDerivAt_iff_tendsto_slope]; refine hg.congr fun t ↦ ?_
  simp only [Function.comp_def, slope_def_field, slope_def_module, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]; ring

private lemma trace_inv_mul_vecMulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    (M * Matrix.vecMulVec u u).trace = u ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private lemma trace_quad_vecMulVec {N L : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (hS : S.IsSymm)
    (u : Fin N → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) :
    (Yᵀ * S⁻¹ * Matrix.vecMulVec u u * S⁻¹ * Y).trace =
      ∑ l : Fin L, ((Yᵀ *ᵥ (S⁻¹ *ᵥ u)) l) ^ 2 := by
  set z : Fin L → ℝ := Yᵀ *ᵥ (S⁻¹ *ᵥ u); have hz : (u ᵥ* S⁻¹) ᵥ* Y = z := by
    rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, hS.inv.eq]
  calc (Yᵀ * S⁻¹ * Matrix.vecMulVec u u * S⁻¹ * Y).trace
      = (((Yᵀ * S⁻¹) * Matrix.vecMulVec u u) * S⁻¹ * Y).trace := by simp only [Matrix.mul_assoc]
    _ = (Matrix.vecMulVec z u * S⁻¹ * Y).trace := by
        rw [Matrix.mul_vecMulVec, ← Matrix.mulVec_mulVec u Yᵀ S⁻¹]
    _ = (Matrix.vecMulVec z z).trace := by rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, hz]
    _ = ∑ l : Fin L, (z l) ^ 2 := by
        rw [Matrix.trace_vecMulVec]; exact Finset.sum_congr rfl fun l _ ↦ (sq (z l)).symm

private lemma hasDerivAt_log_det_add_sub_smul {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosDef) (V : Matrix (Fin N) (Fin N) ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (S + (t - t₀) • V).det) ((S⁻¹ * V).trace) t₀ := by
  have h := (Matrix.hasDerivAt_log_det_add_smul_at (A := S) (B := V) (t := 0)
    (by simpa using hS)).comp_of_eq t₀ ((hasDerivAt_id t₀).sub_const t₀) (sub_self t₀).symm
  simpa only [Function.comp_def, id_eq, zero_smul, add_zero, mul_one] using h

/-- Coordinate derivative of `Real.log (dataCov A σ (Function.update α m.succ t)).det` at
`α m.succ`. -/
theorem hasDerivAt_log_det_dataCov_succ {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k) (m : Fin M) :
    HasDerivAt (fun t ↦ Real.log (dataCov A σ (Function.update α m.succ t)).det)
      ((fun k ↦ A k (cosColIdx M m)) ⬝ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (cosColIdx M m))) +
        (fun k ↦ A k (sinColIdx M m)) ⬝ᵥ
          ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (sinColIdx M m)))) (α m.succ) := by
  have h := hasDerivAt_log_det_add_sub_smul (posDef_dataCov A hσ hα)
    (Matrix.vecMulVec (fun k ↦ A k (cosColIdx M m)) (fun k ↦ A k (cosColIdx M m)) +
      Matrix.vecMulVec (fun k ↦ A k (sinColIdx M m)) (fun k ↦ A k (sinColIdx M m))) (α m.succ)
  rw [Matrix.mul_add, Matrix.trace_add, trace_inv_mul_vecMulVec, trace_inv_mul_vecMulVec] at h
  simpa only [dataCov_update_succ_eq] using h

private lemma hasDerivAt_logMarginalCost_of_update {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k) (Y : Matrix (Fin N) (Fin L) ℝ)
    (idx : Fin (M + 1)) (V : Matrix (Fin N) (Fin N) ℝ)
    (hupd : ∀ t, dataCov A σ (Function.update α idx t) = dataCov A σ α + (t - α idx) • V) :
    HasDerivAt (fun t ↦ logMarginalCost A σ (Function.update α idx t) Y)
      ((Yᵀ * (dataCov A σ α)⁻¹ * V * (dataCov A σ α)⁻¹ * Y).trace -
        (L : ℝ) * ((dataCov A σ α)⁻¹ * V).trace) (α idx) := by
  simp_rw [logMarginalCost_def, hupd]; have hS := posDef_dataCov A hσ hα
  exact (hasDerivAt_neg_trace_mul_inv hS V Y (α idx)).sub
    ((hasDerivAt_log_det_add_sub_smul hS V (α idx)).const_mul (L : ℝ))

/-- Coordinate derivative of `logMarginalCost` at `α m.succ`. -/
theorem hasDerivAt_logMarginalCost_succ {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k)
    (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M) :
    HasDerivAt (fun t ↦ logMarginalCost A σ (Function.update α m.succ t) Y)
      ((∑ l : Fin L, ((Yᵀ *ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (cosColIdx M m)))) l) ^ 2) +
        (∑ l : Fin L, ((Yᵀ *ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (sinColIdx M m)))) l) ^ 2) -
        (L : ℝ) * ((fun k ↦ A k (cosColIdx M m)) ⬝ᵥ
              ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (cosColIdx M m))) +
            (fun k ↦ A k (sinColIdx M m)) ⬝ᵥ
              ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (sinColIdx M m))))) (α m.succ) := by
  simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, trace_quad_vecMulVec _
    (isSymm_dataCov A σ α) _ Y, trace_inv_mul_vecMulVec] using
    hasDerivAt_logMarginalCost_of_update A hσ hα Y m.succ
      (Matrix.vecMulVec (fun k ↦ A k (cosColIdx M m)) (fun k ↦ A k (cosColIdx M m)) +
        Matrix.vecMulVec (fun k ↦ A k (sinColIdx M m)) (fun k ↦ A k (sinColIdx M m)))
      (dataCov_update_succ_eq A σ α m)

private lemma hasDerivAt_logMarginalCost_zero {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k) (Y : Matrix (Fin N) (Fin L) ℝ) :
    HasDerivAt (fun t ↦ logMarginalCost A σ (Function.update α 0 t) Y)
      ((∑ l : Fin L, ((Yᵀ *ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k 0))) l) ^ 2) -
        (L : ℝ) * ((fun k ↦ A k 0) ⬝ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k 0)))) (α 0) := by
  have h := hasDerivAt_logMarginalCost_of_update A hσ hα Y 0
    (Matrix.vecMulVec (fun k ↦ A k 0) (fun k ↦ A k 0)) (dataCov_update_zero_eq A σ α)
  rw [trace_quad_vecMulVec _ (isSymm_dataCov A σ α) _ Y, trace_inv_mul_vecMulVec] at h; exact h

end HyperparameterDerivatives

section HyperparameterUpdates

/-- Repaired MacKay fixed-point update for frequency hyperparameter `α_{m+1}` (`m : Fin M`). -/
noncomputable def mackayAlphaUpdate {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M) : ℝ :=
  ((∑ l : Fin L, (postMean A σ α Y (cosColIdx M m) l) ^ 2) +
    (∑ l : Fin L, (postMean A σ α Y (sinColIdx M m) l) ^ 2)) / ((L : ℝ) * (2 -
    ((postCov A σ α (cosColIdx M m) (cosColIdx M m) +
      postCov A σ α (sinColIdx M m) (sinColIdx M m)) / α m.succ)))

/-- Defining formula for `mackayAlphaUpdate`. -/
theorem mackayAlphaUpdate_def {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M) :
    mackayAlphaUpdate A σ α Y m = ((∑ l : Fin L, (postMean A σ α Y (cosColIdx M m) l) ^ 2) +
      (∑ l : Fin L, (postMean A σ α Y (sinColIdx M m) l) ^ 2)) / ((L : ℝ) * (2 -
      ((postCov A σ α (cosColIdx M m) (cosColIdx M m) +
        postCov A σ α (sinColIdx M m) (sinColIdx M m)) / α m.succ))) := rfl

/-- EM M-step update for frequency hyperparameter `α_{m+1}` (`m : Fin M`). -/
noncomputable def emAlphaUpdate {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M) : ℝ :=
  ((∑ l : Fin L, (postMean A σ α Y (cosColIdx M m) l) ^ 2) +
    (∑ l : Fin L, (postMean A σ α Y (sinColIdx M m) l) ^ 2) + (L : ℝ) *
    (postCov A σ α (cosColIdx M m) (cosColIdx M m) +
      postCov A σ α (sinColIdx M m) (sinColIdx M m))) / (2 * (L : ℝ))

/-- Defining formula for `emAlphaUpdate`. -/
theorem emAlphaUpdate_def {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M) : emAlphaUpdate A σ α Y m =
      ((∑ l : Fin L, (postMean A σ α Y (cosColIdx M m) l) ^ 2) +
        (∑ l : Fin L, (postMean A σ α Y (sinColIdx M m) l) ^ 2) + (L : ℝ) *
        (postCov A σ α (cosColIdx M m) (cosColIdx M m) +
          postCov A σ α (sinColIdx M m) (sinColIdx M m))) / (2 * (L : ℝ)) := rfl

/-- MacKay fixed-point update for the DC hyperparameter `α₀`. -/
noncomputable def mackayAlphaZeroUpdate {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) : ℝ :=
  (∑ l : Fin L, (postMean A σ α Y 0 l) ^ 2) / ((L : ℝ) * (1 - postCov A σ α 0 0 / α 0))

private lemma postCov_diag_eq {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k) (j : Fin (2 * M + 1)) :
    postCov A σ α j j = priorVec α j -
      (priorVec α j) ^ 2 * ((fun k ↦ A k j) ⬝ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k j))) := by
  rw [postCov_eq_woodbury A hσ hα, Matrix.sub_apply, priorCov_def, Matrix.diagonal_apply_eq]
  congr 1; simp only [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.transpose_apply, dotProduct, Matrix.mulVec]; ring

private lemma postMean_entry_eq {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) (j : Fin (2 * M + 1)) (l : Fin L) :
    postMean A σ α Y j l = priorVec α j * (Yᵀ *ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k j))) l := by
  rw [postMean_def, priorCov_def]
  calc (Matrix.diagonal (priorVec α) * Aᵀ * (dataCov A σ α)⁻¹ * Y) j l
      = (Matrix.diagonal (priorVec α) * (Aᵀ * ((dataCov A σ α)⁻¹ * Y))) j l := by
        simp only [Matrix.mul_assoc]
    _ = priorVec α j * ((fun k ↦ A k j) ⬝ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ Y k l))) := by
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    _ = priorVec α j * (((dataCov A σ α)⁻¹ᵀ *ᵥ (fun k ↦ A k j)) ⬝ᵥ (fun k ↦ Y k l)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = priorVec α j * (Yᵀ *ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k j))) l := by
        rw [(isSymm_dataCov A σ α).inv.eq]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

private lemma sum_postMean_sq_eq {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (α : Fin (M + 1) → ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) (j : Fin (2 * M + 1)) :
    ∑ l : Fin L, (postMean A σ α Y j l) ^ 2 = (priorVec α j) ^ 2 *
      ∑ l : Fin L, ((Yᵀ *ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k j))) l) ^ 2 := by
  simp only [postMean_entry_eq, mul_pow, ← Finset.mul_sum]

/-- Algebraic identity for the MacKay denominator factor via the Woodbury posterior covariance. -/
theorem mackay_denom_eq {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k) (m : Fin M) :
    2 - (postCov A σ α (cosColIdx M m) (cosColIdx M m) +
      postCov A σ α (sinColIdx M m) (sinColIdx M m)) / α m.succ = α m.succ *
        ((fun k ↦ A k (cosColIdx M m)) ⬝ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (cosColIdx M m))) +
          (fun k ↦ A k (sinColIdx M m)) ⬝ᵥ
            ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (sinColIdx M m)))) := by
  have : α m.succ ≠ 0 := (hα m.succ).ne'; rw [postCov_diag_eq A hσ hα (cosColIdx M m),
    postCov_diag_eq A hσ hα (sinColIdx M m), priorVec_cosColIdx, priorVec_sinColIdx]
  field_simp; ring

/-- Strict positivity of the MacKay update denominator whenever `0 < L`, `σ ≠ 0`, `∀ k, 0 < α k`,
and at least one of the cosine or sine columns of `A` at frequency `m` is nonzero. -/
theorem mackay_denom_pos {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (hL : 0 < L)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k) (m : Fin M)
    (hcol : (fun k ↦ A k (cosColIdx M m)) ≠ 0 ∨ (fun k ↦ A k (sinColIdx M m)) ≠ 0) :
    0 < (L : ℝ) * (2 - ((postCov A σ α (cosColIdx M m) (cosColIdx M m) +
      postCov A σ α (sinColIdx M m) (sinColIdx M m)) / α m.succ)) := by
  rw [mackay_denom_eq A hσ hα m]; have hSinv := (posDef_dataCov A hσ hα).inv
  refine mul_pos (Nat.cast_pos.mpr hL) (mul_pos (hα m.succ) ?_)
  rcases hcol with hu | hv
  · exact add_pos_of_pos_of_nonneg
      (by simpa only [star_trivial] using hSinv.dotProduct_mulVec_pos hu)
      (by simpa only [star_trivial] using hSinv.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos
      (by simpa only [star_trivial] using hSinv.posSemidef.dotProduct_mulVec_nonneg _)
      (by simpa only [star_trivial] using hSinv.dotProduct_mulVec_pos hv)

/-- For `transferMatrix t f` with `0 < N`, at least one of the cosine or sine columns at every
frequency `m` is nonzero because `cos² θ + (-sin θ)² = 1`. -/
theorem transferMatrix_harmonic_col_ne_zero {N M : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (f : Fin M → ℝ) (m : Fin M) : (fun k ↦ transferMatrix t f k (cosColIdx M m)) ≠ 0 ∨
      (fun k ↦ transferMatrix t f k (sinColIdx M m)) ≠ 0 := by
  by_contra h; push Not at h; let k₀ : Fin N := ⟨0, hN⟩
  have hc := congr_fun h.1 k₀; have hs := congr_fun h.2 k₀
  rw [transferMatrix_apply_cosColIdx] at hc; rw [transferMatrix_apply_sinColIdx] at hs
  have hsq := Real.cos_sq_add_sin_sq (2 * Real.pi * f m * t k₀)
  rw [hc, neg_eq_zero.mp hs] at hsq; norm_num at hsq

/-- For `transferMatrix t f` (`0 < N`, `0 < L`), the MacKay denominator is strictly positive. -/
theorem mackay_denom_pos_transferMatrix {N M L : ℕ} (hN : 0 < N) (hL : 0 < L)
    (t : Fin N → ℝ) (f : Fin M → ℝ) {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ}
    (hα : ∀ k, 0 < α k) (m : Fin M) : 0 < (L : ℝ) *
      (2 - ((postCov (transferMatrix t f) σ α (cosColIdx M m) (cosColIdx M m) +
        postCov (transferMatrix t f) σ α (sinColIdx M m) (sinColIdx M m)) / α m.succ)) :=
  mackay_denom_pos (transferMatrix t f) hL hσ hα m (transferMatrix_harmonic_col_ne_zero hN t f m)

/-- Nonnegativity of the repaired MacKay update `mackayAlphaUpdate A σ α Y m`. -/
theorem mackayAlphaUpdate_nonneg {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k)
    (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M) : 0 ≤ mackayAlphaUpdate A σ α Y m := by
  rw [mackayAlphaUpdate_def, mackay_denom_eq A hσ hα m]; have hSinv := (posDef_dataCov A hσ hα).inv
  refine div_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg L)
    (mul_nonneg (hα m.succ).le (add_nonneg
      (by simpa only [star_trivial] using hSinv.posSemidef.dotProduct_mulVec_nonneg _)
      (by simpa only [star_trivial] using hSinv.posSemidef.dotProduct_mulVec_nonneg _))))

private lemma mackay_ratio_eq_iff {α₀ Lnum num quad : ℝ} (hα : α₀ ≠ 0)
    (hden : Lnum * (α₀ * quad) ≠ 0) :
    (α₀ ^ 2 * num) / (Lnum * (α₀ * quad)) = α₀ ↔ num - Lnum * quad = 0 := by
  rw [div_eq_iff hden]
  refine ⟨fun h ↦ (mul_eq_zero.mp (by
    have : α₀ ^ 2 * (num - Lnum * quad) = α₀ ^ 2 * num - α₀ * (Lnum * (α₀ * quad)) := by ring
    linarith)).resolve_left (pow_ne_zero 2 hα), fun h ↦ by rw [sub_eq_zero.mp h]; ring⟩

/-- Fixed points of `mackayAlphaUpdate` coincide with stationary points of `logMarginalCost`. -/
theorem mackayAlphaUpdate_eq_self_iff_deriv_eq_zero {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (hL : 0 < L) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k) (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M)
    (hcol : (fun k ↦ A k (cosColIdx M m)) ≠ 0 ∨ (fun k ↦ A k (sinColIdx M m)) ≠ 0) :
    mackayAlphaUpdate A σ α Y m = α m.succ ↔
      deriv (fun t ↦ logMarginalCost A σ (Function.update α m.succ t) Y) (α m.succ) = 0 := by
  rw [(hasDerivAt_logMarginalCost_succ A hσ hα Y m).deriv]
  have hden_pos := (mackay_denom_eq A hσ hα m) ▸ (mackay_denom_pos A hL hσ hα m hcol)
  rw [mackayAlphaUpdate_def, mackay_denom_eq A hσ hα m, sum_postMean_sq_eq, sum_postMean_sq_eq,
    priorVec_cosColIdx, priorVec_sinColIdx, ← mul_add]
  exact mackay_ratio_eq_iff (hα m.succ).ne' hden_pos.ne'

private lemma postCov_diag_pos {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k) (j : Fin (2 * M + 1)) :
    0 < postCov A σ α j j := by
  let e : Fin (2 * M + 1) → ℝ := fun i ↦ if i = j then 1 else 0
  have he : e ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e] using congr_fun h j)
  simpa [e, dotProduct, Matrix.mulVec] using (by simpa only [star_trivial] using
    (posDef_postCov A hσ hα).dotProduct_mulVec_pos he : 0 < e ⬝ᵥ (postCov A σ α *ᵥ e))

/-- Strict positivity of `emAlphaUpdate A σ α Y m` when `0 < L`, `σ ≠ 0`, and `∀ k, 0 < α k`. -/
theorem emAlphaUpdate_pos {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (hL : 0 < L)
    {σ : ℝ} (hσ : σ ≠ 0) {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k)
    (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M) : 0 < emAlphaUpdate A σ α Y m := by
  rw [emAlphaUpdate_def]; have := postCov_diag_pos A hσ hα (cosColIdx M m)
  have := postCov_diag_pos A hσ hα (sinColIdx M m)
  have : (0 : ℝ) < L := Nat.cast_pos.mpr hL; positivity

private lemma em_ratio_eq_iff {α₀ Lnum num quad : ℝ} (hα : α₀ ≠ 0) (hden : 2 * Lnum ≠ 0) :
    (α₀ ^ 2 * num + Lnum * (2 * α₀ - α₀ ^ 2 * quad)) / (2 * Lnum) = α₀ ↔
      num - Lnum * quad = 0 := by
  rw [div_eq_iff hden]
  refine ⟨fun h ↦ (mul_eq_zero.mp (by
    have : α₀ ^ 2 * (num - Lnum * quad) =
      (α₀ ^ 2 * num + Lnum * (2 * α₀ - α₀ ^ 2 * quad)) - α₀ * (2 * Lnum) := by ring
    linarith)).resolve_left (pow_ne_zero 2 hα), fun h ↦ by rw [sub_eq_zero.mp h]; ring⟩

/-- Fixed points of `emAlphaUpdate` coincide with stationary points of `logMarginalCost`. -/
theorem emAlphaUpdate_eq_self_iff_deriv_eq_zero {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (hL : 0 < L) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k) (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M) :
    emAlphaUpdate A σ α Y m = α m.succ ↔
      deriv (fun t ↦ logMarginalCost A σ (Function.update α m.succ t) Y) (α m.succ) = 0 := by
  rw [(hasDerivAt_logMarginalCost_succ A hσ hα Y m).deriv]; set S := dataCov A σ α
  set num := (∑ l : Fin L, ((Yᵀ *ᵥ (S⁻¹ *ᵥ (fun k ↦ A k (cosColIdx M m)))) l) ^ 2) +
    (∑ l : Fin L, ((Yᵀ *ᵥ (S⁻¹ *ᵥ (fun k ↦ A k (sinColIdx M m)))) l) ^ 2)
  set quad := (fun k ↦ A k (cosColIdx M m)) ⬝ᵥ (S⁻¹ *ᵥ (fun k ↦ A k (cosColIdx M m))) +
    (fun k ↦ A k (sinColIdx M m)) ⬝ᵥ (S⁻¹ *ᵥ (fun k ↦ A k (sinColIdx M m)))
  have hnum : (∑ l : Fin L, (postMean A σ α Y (cosColIdx M m) l) ^ 2) +
      (∑ l : Fin L, (postMean A σ α Y (sinColIdx M m) l) ^ 2) = (α m.succ) ^ 2 * num := by
    rw [sum_postMean_sq_eq, sum_postMean_sq_eq, priorVec_cosColIdx, priorVec_sinColIdx]
    dsimp only [num]; ring
  have hcov : postCov A σ α (cosColIdx M m) (cosColIdx M m) +
      postCov A σ α (sinColIdx M m) (sinColIdx M m) = 2 * α m.succ - (α m.succ) ^ 2 * quad := by
    rw [postCov_diag_eq A hσ hα (cosColIdx M m), postCov_diag_eq A hσ hα (sinColIdx M m),
      priorVec_cosColIdx, priorVec_sinColIdx]; dsimp only [quad]; ring
  rw [emAlphaUpdate_def, hnum, hcov]; exact em_ratio_eq_iff (hα m.succ).ne' (by positivity)

private lemma mackayAlphaZeroUpdate_eq_self_iff_deriv_eq_zero {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (hL : 0 < L) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k) (Y : Matrix (Fin N) (Fin L) ℝ)
    (hcol : (fun k ↦ A k 0) ≠ 0) : mackayAlphaZeroUpdate A σ α Y = α 0 ↔
      deriv (fun t ↦ logMarginalCost A σ (Function.update α 0 t) Y) (α 0) = 0 := by
  rw [(hasDerivAt_logMarginalCost_zero A hσ hα Y).deriv]
  set quad := (fun k ↦ A k 0) ⬝ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k 0))
  have hα0 : α 0 ≠ 0 := (hα 0).ne'
  have hden_eq : 1 - postCov A σ α 0 0 / α 0 = α 0 * quad := by
    rw [postCov_diag_eq A hσ hα 0, priorVec_zero]; field_simp; ring
  have hquad_pos : 0 < quad := by
    simpa only [star_trivial] using (posDef_dataCov A hσ hα).inv.dotProduct_mulVec_pos hcol
  rw [mackayAlphaZeroUpdate, sum_postMean_sq_eq, priorVec_zero, hden_eq]
  exact mackay_ratio_eq_iff (hα 0).ne' (mul_pos (Nat.cast_pos.mpr hL)
    (mul_pos (hα 0) hquad_pos)).ne'

/-- Noise variance update `(σ²)ⁿᵉʷ = (1 / (N - K)) * tr((I_N - P_proj) * ((1 / L) • (Y * Yᵀ)))`. -/
noncomputable def sigmaSqUpdate {N L : ℕ} (K : ℕ) (P_proj : Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin N) (Fin L) ℝ) : ℝ :=
  (1 / ((N : ℝ) - K)) * (((1 - P_proj) * ((1 / (L : ℝ)) • (Y * Yᵀ))).trace)

/-- Defining formula for `sigmaSqUpdate`. -/
theorem sigmaSqUpdate_def {N L : ℕ} (K : ℕ) (P_proj : Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin N) (Fin L) ℝ) : sigmaSqUpdate K P_proj Y =
      (1 / ((N : ℝ) - K)) * (((1 - P_proj) * ((1 / (L : ℝ)) • (Y * Yᵀ))).trace) := rfl

/-- Nonnegativity of `sigmaSqUpdate K P_proj Y` when `K < N`, `0 < L`, and `P_proj` is an
orthogonal projection (`P_projᵀ = P_proj` and `P_proj * P_proj = P_proj`). -/
theorem sigmaSqUpdate_nonneg {N L : ℕ} {K : ℕ} (hK : K < N) (hL : 0 < L)
    {P_proj : Matrix (Fin N) (Fin N) ℝ} (hP_symm : P_projᵀ = P_proj)
    (hP_idem : P_proj * P_proj = P_proj) (Y : Matrix (Fin N) (Fin L) ℝ) :
    0 ≤ sigmaSqUpdate K P_proj Y := by
  set Q : Matrix (Fin N) (Fin N) ℝ := 1 - P_proj; have hQ_idem : Q * Q = Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP_idem, sub_self, sub_zero]
  rw [sigmaSqUpdate_def]; change 0 ≤ (1 / ((N : ℝ) - K)) * (Q * ((1 / (L : ℝ)) • (Y * Yᵀ))).trace
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, show (Q * (Y * Yᵀ)).trace =
      ∑ i : Fin N, ∑ l : Fin L, ((Q * Y) i l) ^ 2 from by
    calc (Q * (Y * Yᵀ)).trace = ((Q * Q) * (Y * Yᵀ)).trace := by rw [hQ_idem]
      _ = ((Q * (Y * Yᵀ)) * Q).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm Q]
      _ = ((Q * Y) * (Q * Y)ᵀ).trace := by rw [Matrix.transpose_mul, show Qᵀ = Q from by
          rw [Matrix.transpose_sub, Matrix.transpose_one, hP_symm]]; simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin N, ∑ l : Fin L, ((Q * Y) i l) ^ 2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]]
  have : (0 : ℝ) < (N : ℝ) - K := sub_pos.mpr (Nat.cast_lt.mpr hK)
  have : (0 : ℝ) < L := Nat.cast_pos.mpr hL; positivity

end HyperparameterUpdates

section AlgorithmOne

/-- State of Algorithm 1 (sparse prior estimation via SBL EM), storing `α`, `σ²`, and `ε`. -/
@[ext] structure SBLPriorState (M : ℕ) where
  /-- Current hyperparameter vector `(α₀, α₁, ..., α_M)`. -/
  alpha : Fin (M + 1) → ℝ
  /-- Current observation noise variance `σ²`. -/
  sigmaSq : ℝ
  /-- Relative `ℓ₁` change `ε = ‖α^{new} - α^{old}‖₁ / ‖α^{old}‖₁` from the previous step. -/
  relChange : ℝ

/-- Initial state of Algorithm 1: `α = 1_{M+1}`, `σ₀² = 0.2 = 1 / 5`, and `ε = 1`. -/
noncomputable def SBLPriorState.init (M : ℕ) : SBLPriorState M where
  alpha := fun _ ↦ 1
  sigmaSq := 1 / 5
  relChange := 1

/-- Relative `ℓ₁` change `ε = ‖α^{new} - α^{old}‖₁ / ‖α^{old}‖₁` between consecutive iterates. -/
noncomputable def sblRelChange {M : ℕ} (alphaNew alphaOld : Fin (M + 1) → ℝ) : ℝ :=
  (∑ m : Fin (M + 1), |alphaNew m - alphaOld m|) / (∑ m : Fin (M + 1), |alphaOld m|)

/-- Nonnegativity of `sblRelChange`. -/
theorem sblRelChange_nonneg {M : ℕ} (alphaNew alphaOld : Fin (M + 1) → ℝ) :
    0 ≤ sblRelChange alphaNew alphaOld := by rw [sblRelChange]; positivity

/-- When `∀ m, 0 < alphaOld m`, `sblRelChange alphaNew alphaOld = 0 ↔ alphaNew = alphaOld`. -/
theorem sblRelChange_eq_zero_iff {M : ℕ} {alphaNew alphaOld : Fin (M + 1) → ℝ}
    (hα : ∀ m, 0 < alphaOld m) : sblRelChange alphaNew alphaOld = 0 ↔ alphaNew = alphaOld := by
  rw [sblRelChange, div_eq_zero_iff, or_iff_left (Finset.sum_pos
    (fun m _ ↦ abs_pos.mpr (hα m).ne') Finset.univ_nonempty).ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ abs_nonneg _)]
  exact ⟨fun h ↦ funext fun m ↦ sub_eq_zero.mp (abs_eq_zero.mp (h m (Finset.mem_univ m))),
    fun h m _ ↦ by simp [h]⟩

/-- One iteration of Algorithm 1 updating `α`, `σ²`, and `ε`. -/
noncomputable def sblEMStep {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (Y : Matrix (Fin N) (Fin L) ℝ) (K : ℕ) (P_proj : Matrix (Fin N) (Fin N) ℝ)
    (st : SBLPriorState M) : SBLPriorState M :=
  let α' : Fin (M + 1) → ℝ := Fin.cases (mackayAlphaZeroUpdate A (Real.sqrt st.sigmaSq)
    st.alpha Y) (fun m ↦ mackayAlphaUpdate A (Real.sqrt st.sigmaSq) st.alpha Y m)
  { alpha := α', sigmaSq := sigmaSqUpdate K P_proj Y, relChange := sblRelChange α' st.alpha }

/-- Defining formula for `sblEMStep`. -/
theorem sblEMStep_def {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (Y : Matrix (Fin N) (Fin L) ℝ) (K : ℕ) (P_proj : Matrix (Fin N) (Fin N) ℝ)
    (st : SBLPriorState M) : sblEMStep A Y K P_proj st =
      let α' : Fin (M + 1) → ℝ := Fin.cases (mackayAlphaZeroUpdate A (Real.sqrt st.sigmaSq)
        st.alpha Y) (fun m ↦ mackayAlphaUpdate A (Real.sqrt st.sigmaSq) st.alpha Y m)
      { alpha := α', sigmaSq := sigmaSqUpdate K P_proj Y,
        relChange := sblRelChange α' st.alpha } := rfl

/-- At any stationary point of `logMarginalCost` where all coordinate derivatives vanish, one step
of Algorithm 1 leaves `α` unchanged and sets `relChange = 0`. -/
theorem sblEMStep_fixedPoint_of_deriv_eq_zero {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (hL : 0 < L) (Y : Matrix (Fin N) (Fin L) ℝ)
    (K : ℕ) (P_proj : Matrix (Fin N) (Fin N) ℝ) (st : SBLPriorState M) (hσ2 : 0 < st.sigmaSq)
    (hα : ∀ k, 0 < st.alpha k) (hcol0 : (fun k ↦ A k 0) ≠ 0)
    (hcol : ∀ m : Fin M, (fun k ↦ A k (cosColIdx M m)) ≠ 0 ∨ (fun k ↦ A k (sinColIdx M m)) ≠ 0)
    (hd0 : deriv (fun t ↦ logMarginalCost A (Real.sqrt st.sigmaSq)
      (Function.update st.alpha 0 t) Y) (st.alpha 0) = 0)
    (hdm : ∀ m : Fin M, deriv (fun t ↦ logMarginalCost A (Real.sqrt st.sigmaSq)
      (Function.update st.alpha m.succ t) Y) (st.alpha m.succ) = 0) :
    (sblEMStep A Y K P_proj st).alpha = st.alpha ∧ (sblEMStep A Y K P_proj st).relChange = 0 := by
  have hσ : Real.sqrt st.sigmaSq ≠ 0 := (Real.sqrt_pos.mpr hσ2).ne'
  have halpha : (sblEMStep A Y K P_proj st).alpha = st.alpha := by
    ext j; induction j using Fin.cases with
    | zero => simp only [sblEMStep_def, Fin.cases_zero]
              exact (mackayAlphaZeroUpdate_eq_self_iff_deriv_eq_zero A hL hσ hα Y hcol0).mpr hd0
    | succ m => simp only [sblEMStep_def, Fin.cases_succ]; exact
        (mackayAlphaUpdate_eq_self_iff_deriv_eq_zero A hL hσ hα Y m (hcol m)).mpr (hdm m)
  refine ⟨halpha, ?_⟩; change sblRelChange (sblEMStep A Y K P_proj st).alpha st.alpha = 0
  rw [halpha]; exact (sblRelChange_eq_zero_iff hα).mpr rfl

end AlgorithmOne

end Papers.arxiv_2503_21443
