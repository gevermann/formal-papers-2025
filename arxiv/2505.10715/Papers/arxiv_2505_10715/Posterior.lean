module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, Paul-Christian
   Bürkner, "Dependency-Aware Shrinkage Priors for High Dimensional Regression",
   arXiv:2505.10715 (v1), https://arxiv.org/abs/2505.10715. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.Statistics.Bayesian.AnisotropicGaussian
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Papers.arxiv_2505_10715.Defs

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Conditional Posterior Law, Full-Rank OLS Form, and Posterior Mean Difference

Formalization of Section 2.2.2 (`content/02_methods.tex`, Eqs. 6–8)
of Javier Enrique Aguilar and Paul-Christian Bürkner,
*Dependency-Aware Shrinkage Priors for High Dimensional Regression* (`arXiv:2505.10715v1`).

## Main declarations

* `daspPrecision`, `daspPosteriorMean`, `daspPosteriorCov`: posterior precision matrix
  `Q_Ω = Xᵀ * X + τ⁻² • D_λ⁻¹ * Ω⁻¹ * D_λ⁻¹`, posterior mean `Q_Ω⁻¹ *ᵥ (Xᵀ *ᵥ y)`, and
  posterior covariance `σ² • Q_Ω⁻¹`, with unconditional positive definiteness `posDef_daspPrecision`
  for arbitrary (possibly rank-deficient or `p > n`) design matrices `X`.
* `gibbsPosterior_daspPrior_eq`, `condDistrib_daspLinearModel_ae_eq`: exact conjugate Gaussian
  posterior identity `gibbsPosterior (daspPrior σ τ lam Ω) ... = multivariateGaussian ...` and
  regular conditional distribution bridge for `y = X b + ε` with `ε ~ N_n(0, σ² I_n)`.
* `daspPosteriorMean_eq_shrinkage_mulVec_ols`: full-column-rank identity expressing the posterior
  mean as `(τ² • D_λ Ω D_λ * (τ² • D_λ Ω D_λ + (Xᵀ X)⁻¹)⁻¹) *ᵥ multipleOlsEstimate X y`.
* `daspPosteriorMean_sub_one`, `norm_daspPosteriorMean_sub_one_le`: exact difference between the
  dependency-aware and independent posterior means
  `b̄_Ω - b̄_I = (Q_Ω⁻¹ - Q_I⁻¹) *ᵥ (Xᵀ *ᵥ y)` and its Euclidean operator-norm bound
  `‖toLp 2 b̄_Ω - toLp 2 b̄_I‖ ≤ ‖Q_Ω⁻¹ - Q_I⁻¹‖ * ‖toLp 2 (Xᵀ *ᵥ y)‖`.

## Source correspondence

* `content/01_introduction.tex`, Eq. (1) and `content/02_methods.tex`,
  Section 2.2.2:
  - Eq. (6): `daspPrecision`, `daspPrecision_one`, `daspPosteriorMean`,
    `daspPosteriorCov`, `posDef_daspPrecision`, `posDef_daspPosteriorCov`,
    `gibbsPosterior_daspPrior_eq`, `condDistrib_daspLinearModel_ae_eq`.
  - Eq. (7): `daspPosteriorMean_eq_shrinkage_mulVec_ols`.
  - Eq. (8): `daspPosteriorMean_sub_one`,
    `norm_daspPosteriorMean_sub_one_le`.

## Formalization Notes

* None in this module.
-/

public section

namespace Papers.arxiv_2505_10715

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Conditional Posterior Precision, Mean, Covariance, and Conjugate Law -/

section ConditionalPosterior

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Conditional posterior precision matrix
`Q_Ω = Xᵀ * X + (τ⁻¹ ^ 2) • ((D_λ)⁻¹ * Ω⁻¹ * (D_λ)⁻¹)`. -/
noncomputable def daspPrecision (X : Matrix ι κ ℝ) (τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    Matrix κ κ ℝ :=
  Xᵀ * X + (τ⁻¹ ^ 2) • ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹)

theorem daspPrecision_def (X : Matrix ι κ ℝ) (τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    daspPrecision X τ lam Ω =
      Xᵀ * X + (τ⁻¹ ^ 2) • ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹) := by
  rfl

/-- Isotropic specialization `Q_I = Xᵀ * X + (τ⁻¹ ^ 2) • Matrix.diagonal (fun i ↦ (lam i)⁻¹ ^ 2)`
at `Ω = 1` when `∀ i, lam i ≠ 0`. -/
theorem daspPrecision_one (X : Matrix ι κ ℝ) (τ : ℝ) {lam : κ → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    daspPrecision X τ lam 1 =
      Xᵀ * X + (τ⁻¹ ^ 2) • Matrix.diagonal fun i ↦ (lam i)⁻¹ ^ 2 := by
  rw [daspPrecision_def, inv_one, Matrix.mul_one, inv_daspScaleMatrix hlam,
    Matrix.diagonal_mul_diagonal]
  congr 2; ext i; ring_nf

/-- Conditional posterior mean vector `b̄ = Q_Ω⁻¹ *ᵥ (Xᵀ *ᵥ y)`. -/
noncomputable def daspPosteriorMean (X : Matrix ι κ ℝ) (y : ι → ℝ) (τ : ℝ) (lam : κ → ℝ)
    (Ω : Matrix κ κ ℝ) : κ → ℝ :=
  (daspPrecision X τ lam Ω)⁻¹ *ᵥ (Xᵀ *ᵥ y)

theorem daspPosteriorMean_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (τ : ℝ) (lam : κ → ℝ)
    (Ω : Matrix κ κ ℝ) :
    daspPosteriorMean X y τ lam Ω = (daspPrecision X τ lam Ω)⁻¹ *ᵥ (Xᵀ *ᵥ y) := by
  rfl

/-- Conditional posterior covariance matrix `Σ_post = σ² • Q_Ω⁻¹`. -/
noncomputable def daspPosteriorCov (X : Matrix ι κ ℝ) (σ τ : ℝ) (lam : κ → ℝ)
    (Ω : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  σ ^ 2 • (daspPrecision X τ lam Ω)⁻¹

theorem daspPosteriorCov_def (X : Matrix ι κ ℝ) (σ τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    daspPosteriorCov X σ τ lam Ω = σ ^ 2 • (daspPrecision X τ lam Ω)⁻¹ := by
  rfl

/-- Exact difference between the dependency-aware posterior mean and the independent shrinkage
posterior mean:
`daspPosteriorMean X y τ lam Ω - daspPosteriorMean X y τ lam 1 =
  ((daspPrecision X τ lam Ω)⁻¹ - (daspPrecision X τ lam 1)⁻¹) *ᵥ (Xᵀ *ᵥ y)`. -/
theorem daspPosteriorMean_sub_one (X : Matrix ι κ ℝ) (y : ι → ℝ) (τ : ℝ) (lam : κ → ℝ)
    (Ω : Matrix κ κ ℝ) :
    daspPosteriorMean X y τ lam Ω - daspPosteriorMean X y τ lam 1 =
      ((daspPrecision X τ lam Ω)⁻¹ - (daspPrecision X τ lam 1)⁻¹) *ᵥ (Xᵀ *ᵥ y) := by
  rw [daspPosteriorMean_def, daspPosteriorMean_def, Matrix.sub_mulVec]

/-- Euclidean norm bound on the posterior mean shift induced by correlation `Ω`:
`‖toLp 2 (daspPosteriorMean X y τ lam Ω) - toLp 2 (daspPosteriorMean X y τ lam 1)‖ ≤
  ‖(daspPrecision X τ lam Ω)⁻¹ - (daspPrecision X τ lam 1)⁻¹‖ * ‖toLp 2 (Xᵀ *ᵥ y)‖`. -/
theorem norm_daspPosteriorMean_sub_one_le (X : Matrix ι κ ℝ) (y : ι → ℝ) (τ : ℝ) (lam : κ → ℝ)
    (Ω : Matrix κ κ ℝ) :
    ‖WithLp.toLp 2 (daspPosteriorMean X y τ lam Ω) -
        WithLp.toLp 2 (daspPosteriorMean X y τ lam 1)‖ ≤
      ‖(daspPrecision X τ lam Ω)⁻¹ - (daspPrecision X τ lam 1)⁻¹‖ *
        ‖WithLp.toLp 2 (Xᵀ *ᵥ y)‖ := by
  let Δ := (daspPrecision X τ lam Ω)⁻¹ - (daspPrecision X τ lam 1)⁻¹
  let z : EuclideanSpace ℝ κ := WithLp.toLp 2 (Xᵀ *ᵥ y)
  have heq : WithLp.toLp 2 (daspPosteriorMean X y τ lam Ω) -
      WithLp.toLp 2 (daspPosteriorMean X y τ lam 1) = Matrix.toEuclideanCLM (𝕜 := ℝ) Δ z := by
    ext i
    have hmul : (Δ.toEuclideanLin z).ofLp = Δ *ᵥ z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) Δ z
    change daspPosteriorMean X y τ lam Ω i - daspPosteriorMean X y τ lam 1 i =
      (Δ.toEuclideanLin z).ofLp i
    rw [hmul, ← Pi.sub_apply, daspPosteriorMean_sub_one]
  rw [heq, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) Δ]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Δ).le_opNorm z

/-- Linear forward observation map `b ↦ X b` on `EuclideanSpace ℝ κ → EuclideanSpace ℝ ι`. -/
noncomputable def daspForwardMap {ι : Type*} (X : Matrix ι κ ℝ) (b : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ ι :=
  X.toEuclideanLin b

omit [Fintype ι] in
theorem measurable_daspForwardMap [Finite ι] (X : Matrix ι κ ℝ) :
    Measurable (daspForwardMap X) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  change Measurable (Matrix.toEuclideanLin X)
  exact (Matrix.toEuclideanLin X).continuous_of_finiteDimensional.measurable

/-- Prior precision identity `(daspScaleMatrix lam * Ω * daspScaleMatrix lam)⁻¹ =
(daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹` whenever `∀ i, lam i ≠ 0` and
`IsUnit Ω.det`. -/
theorem inv_daspScale_mul_mul {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hlam : ∀ i, lam i ≠ 0) (hΩ : IsUnit Ω.det) :
    (daspScaleMatrix lam * Ω * daspScaleMatrix lam)⁻¹ =
      (daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹ := by
  have h := inv_daspCov (σ := 1) (τ := 1) one_ne_zero one_ne_zero hlam hΩ
  simpa only [daspCov_def, one_pow, mul_one, one_smul, inv_one] using h

/-- Unconditional positive definiteness of `daspPrecision X τ lam Ω` for any design matrix `X`
(without any rank restriction on `X`), provided `τ ≠ 0`, `∀ i, lam i ≠ 0`, and `Ω.PosDef`. -/
theorem posDef_daspPrecision (X : Matrix ι κ ℝ) {τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef) :
    (daspPrecision X τ lam Ω).PosDef := by
  have hgram : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  have hprior_pd : ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹).PosDef := by
    rw [inv_daspScaleMatrix hlam]
    exact (Matrix.posDef_diagonal_mul_mul_diagonal_iff fun i ↦ inv_ne_zero (hlam i)).mpr hΩ.inv
  have hsmul_pd :
      ((τ⁻¹ ^ 2) • ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹)).PosDef :=
    hprior_pd.smul (sq_pos_of_ne_zero (inv_ne_zero hτ))
  rw [daspPrecision_def, add_comm]
  exact hsmul_pd.add_posSemidef hgram

theorem posDef_daspPosteriorCov (X : Matrix ι κ ℝ) {σ τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef) :
    (daspPosteriorCov X σ τ lam Ω).PosDef :=
  (posDef_daspPrecision X hτ hlam hΩ).inv.smul (sq_pos_of_ne_zero hσ)

private lemma quad_completion_dasp (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι)
    {σ τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef)
    (b : EuclideanSpace ℝ κ) :
    let S := daspCov σ τ lam Ω
    let m : EuclideanSpace ℝ κ :=
      WithLp.toLp 2 (daspPosteriorMean X y.ofLp τ lam Ω)
    let Spost := daspPosteriorCov X σ τ lam Ω
    ⟪b, S⁻¹.toEuclideanLin b⟫_ℝ + ‖y - daspForwardMap X b‖ ^ 2 / σ ^ 2 =
      ⟪b - m, Spost⁻¹.toEuclideanLin (b - m)⟫_ℝ +
        (‖y‖ ^ 2 - (y.ofLp ⬝ᵥ (X *ᵥ m.ofLp))) / σ ^ 2 := by
  intro S m Spost
  let Q := daspPrecision X τ lam Ω
  have hQ_pd := posDef_daspPrecision X hτ hlam hΩ
  have hQ_sym : Qᵀ = Q := hQ_pd.isHermitian
  have hQ_det : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  have hS_inv : S⁻¹ = (σ ^ 2)⁻¹ • ((τ⁻¹ ^ 2) •
      ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹)) := by
    rw [inv_daspCov hσ hτ hlam (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'), smul_smul]
    congr 1; field_simp [hσ, hτ]
  have hSpost_inv : Spost⁻¹ = (σ ^ 2)⁻¹ • Q := by
    have h1 := Matrix.inv_smul' Q⁻¹ (Units.mk0 (σ ^ 2) (pow_ne_zero 2 hσ))
      (isUnit_iff_ne_zero.mpr hQ_pd.inv.det_pos.ne')
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
      Matrix.nonsing_inv_nonsing_inv (A := Q) hQ_det] at h1
    exact h1
  have hQm : Q *ᵥ m.ofLp = Xᵀ *ᵥ y.ofLp := by
    change Q *ᵥ (Q⁻¹ *ᵥ (Xᵀ *ᵥ y.ofLp)) = Xᵀ *ᵥ y.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hQ_det, Matrix.one_mulVec]
  have hinner_eq : ∀ (M : Matrix κ κ ℝ) (u v : EuclideanSpace ℝ κ),
      ⟪u, M.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := fun M u v ↦ by
    simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M u v
  have hnorm_y : ‖y - daspForwardMap X b‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * (b.ofLp ⬝ᵥ (Xᵀ *ᵥ y.ofLp)) + b.ofLp ⬝ᵥ ((Xᵀ * X) *ᵥ b.ofLp) := by
    have hfb : (daspForwardMap X b).ofLp = X *ᵥ b.ofLp := by
      simpa only [daspForwardMap, Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) X b
    have h1 : ‖y - daspForwardMap X b‖ ^ 2 =
        ‖y‖ ^ 2 - 2 * ⟪y, daspForwardMap X b⟫_ℝ + ‖daspForwardMap X b‖ ^ 2 :=
      norm_sub_sq_real y (daspForwardMap X b)
    have h2 : ⟪y, daspForwardMap X b⟫_ℝ = b.ofLp ⬝ᵥ (Xᵀ *ᵥ y.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hfb, dotProduct_comm,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have h3 : ‖daspForwardMap X b‖ ^ 2 = b.ofLp ⬝ᵥ ((Xᵀ * X) *ᵥ b.ofLp) := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        hfb, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        dotProduct_comm]
    linarith
  let P0 := (τ⁻¹ ^ 2) • ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹)
  have hQ_split : Q = Xᵀ * X + P0 := rfl
  have hprior_q : ⟪b, S⁻¹.toEuclideanLin b⟫_ℝ = (b.ofLp ⬝ᵥ (P0 *ᵥ b.ofLp)) / σ ^ 2 := by
    rw [hS_inv, map_smul, LinearMap.smul_apply, inner_smul_right, hinner_eq P0 b b,
      div_eq_inv_mul]
  have hrhs_q : ⟪b - m, Spost⁻¹.toEuclideanLin (b - m)⟫_ℝ =
      ((b.ofLp - m.ofLp) ⬝ᵥ (Q *ᵥ (b.ofLp - m.ofLp))) / σ ^ 2 := by
    rw [hSpost_inv, map_smul, LinearMap.smul_apply, inner_smul_right, hinner_eq Q (b - m) (b - m),
      div_eq_inv_mul]; rfl
  have hquad_id : (b.ofLp - m.ofLp) ⬝ᵥ (Q *ᵥ (b.ofLp - m.ofLp)) =
      b.ofLp ⬝ᵥ (Q *ᵥ b.ofLp) - 2 * (b.ofLp ⬝ᵥ (Xᵀ *ᵥ y.ofLp)) + y.ofLp ⬝ᵥ (X *ᵥ m.ofLp) := by
    have hsym_bm : m.ofLp ⬝ᵥ (Q *ᵥ b.ofLp) = b.ofLp ⬝ᵥ (Q *ᵥ m.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_sym, dotProduct_comm]
    have hmQm : m.ofLp ⬝ᵥ (Q *ᵥ m.ofLp) = y.ofLp ⬝ᵥ (X *ᵥ m.ofLp) := by
      rw [hQm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym_bm, hmQm, hQm]
    ring
  have hbQb : b.ofLp ⬝ᵥ (Q *ᵥ b.ofLp) =
      b.ofLp ⬝ᵥ ((Xᵀ * X) *ᵥ b.ofLp) + b.ofLp ⬝ᵥ (P0 *ᵥ b.ofLp) := by
    rw [hQ_split, Matrix.add_mulVec, dotProduct_add]
  rw [hprior_q, hnorm_y, hrhs_q, hquad_id, hbQb]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hσ2]
  ring

/-- **Exact conjugate conditional posterior law**:
under the DASP prior `daspPrior σ τ lam Ω` (`σ ≠ 0`, `τ ≠ 0`, `∀ i, lam i ≠ 0`, `Ω.PosDef`) and
isotropic Gaussian linear likelihood, the Bayesian Gibbs posterior equals the multivariate Gaussian
`multivariateGaussian (toLp 2 (daspPosteriorMean X y.ofLp τ lam Ω))
(daspPosteriorCov X σ τ lam Ω)`. -/
theorem gibbsPosterior_daspPrior_eq [DecidableEq ι] (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι)
    {σ τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef) :
    gibbsPosterior (daspPrior σ τ lam Ω)
        (anisotropicGaussianPotential (σ ^ 2 • (1 : Matrix ι ι ℝ)) (daspForwardMap X) y) =
      multivariateGaussian (WithLp.toLp 2 (daspPosteriorMean X y.ofLp τ lam Ω))
        (daspPosteriorCov X σ τ lam Ω) := by
  let π₀ := daspPrior σ τ lam Ω
  have : IsProbabilityMeasure π₀ := isProbabilityMeasure_daspPrior σ τ lam Ω
  let R : Matrix ι ι ℝ := σ ^ 2 • (1 : Matrix ι ι ℝ)
  let Φ := anisotropicGaussianPotential R (daspForwardMap X) y
  let m : EuclideanSpace ℝ κ := WithLp.toLp 2 (daspPosteriorMean X y.ofLp τ lam Ω)
  let S₀ := daspCov σ τ lam Ω
  let Spost := daspPosteriorCov X σ τ lam Ω
  have hS₀_pd : S₀.PosDef := posDef_daspCov hσ hτ hlam hΩ
  have hS_post_pd : Spost.PosDef := posDef_daspPosteriorCov X hσ hτ hlam hΩ
  have hR_psd : R.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hh_meas : Measurable (daspForwardMap X) := measurable_daspForwardMap X
  have hΦ_meas : Measurable Φ := measurable_anisotropicGaussianPotential R hh_meas y
  have : IsProbabilityMeasure (gibbsPosterior π₀ Φ) :=
    isProbabilityMeasure_gibbsPosterior_anisotropicGaussianPotential hR_psd hh_meas y
  have hZ_pos : 0 < gibbsPartition π₀ Φ :=
    gibbsPartition_anisotropicGaussianPotential_pos hR_psd hh_meas y
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2)
  let c_post : ℝ := (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * Spost.det ^ (-(1 : ℝ) / 2)
  have hc_post_pos : 0 < c_post :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos hS_post_pd.det_pos _)
  let rem : ℝ := (‖y‖ ^ 2 - (y.ofLp ⬝ᵥ (X *ᵥ m.ofLp))) / σ ^ 2
  let α : ℝ := (gibbsPartition π₀ Φ)⁻¹ * c₀ * Real.exp (-(2⁻¹ * rem)) / c_post
  have hα_nn : 0 ≤ α :=
    div_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hZ_pos.le)
      (mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le
        (Real.rpow_pos_of_pos hS₀_pd.det_pos _).le)) (Real.exp_nonneg _)) hc_post_pos.le
  have hdens_eq : ∀ b : EuclideanSpace ℝ κ,
      multivariateGaussianPDF 0 S₀ b * ENNReal.ofReal (gibbsDensity π₀ Φ b) =
        ENNReal.ofReal α * multivariateGaussianPDF m Spost b := fun b ↦ by
    have hp_nn : 0 ≤ multivariateGaussianPDFReal 0 S₀ b :=
      multivariateGaussianPDFReal_nonneg _ _ _
    rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def]
    dsimp only
    rw [← ENNReal.ofReal_mul hp_nn, ← ENNReal.ofReal_mul hα_nn]
    congr 1
    have hpdf0 : multivariateGaussianPDFReal 0 S₀ b =
        c₀ * Real.exp (-2⁻¹ * ⟪b, S₀⁻¹.toEuclideanLin b⟫_ℝ) := by
      rw [multivariateGaussianPDFReal_def]; simp only [sub_zero]
      dsimp only [c₀]; congr 2; ring
    have hpdf_p : multivariateGaussianPDFReal m Spost b =
        c_post * Real.exp (-2⁻¹ * ⟪b - m, Spost⁻¹.toEuclideanLin (b - m)⟫_ℝ) := by
      rw [multivariateGaussianPDFReal_def]
      dsimp only [c_post]; congr 2; ring
    have hgd : gibbsDensity π₀ Φ b =
        (gibbsPartition π₀ Φ)⁻¹ * Real.exp (-(‖y - daspForwardMap X b‖ ^ 2 / (2 * σ ^ 2))) := by
      rw [gibbsDensity_apply, show Φ b = _ from
        anisotropicGaussianPotential_smul_one hσ (daspForwardMap X) y b]
    have hq := quad_completion_dasp X y hσ hτ hlam hΩ b
    have hexp_eq : (-2⁻¹ * ⟪b, S₀⁻¹.toEuclideanLin b⟫_ℝ) +
        -(‖y - daspForwardMap X b‖ ^ 2 / (2 * σ ^ 2)) =
        (-(2⁻¹ * rem)) + (-2⁻¹ * ⟪b - m, Spost⁻¹.toEuclideanLin (b - m)⟫_ℝ) := by
      have hdiv : ‖y - daspForwardMap X b‖ ^ 2 / (2 * σ ^ 2) =
          2⁻¹ * (‖y - daspForwardMap X b‖ ^ 2 / σ ^ 2) := by ring
      rw [hdiv]; dsimp only [rem, S₀, Spost, m] at hq ⊢; linarith
    rw [hpdf0, hgd, hpdf_p]
    calc c₀ * Real.exp (-2⁻¹ * ⟪b, S₀⁻¹.toEuclideanLin b⟫_ℝ) *
          ((gibbsPartition π₀ Φ)⁻¹ * Real.exp (-(‖y - daspForwardMap X b‖ ^ 2 / (2 * σ ^ 2))))
        = (gibbsPartition π₀ Φ)⁻¹ * c₀ *
            (Real.exp (-2⁻¹ * ⟪b, S₀⁻¹.toEuclideanLin b⟫_ℝ) *
              Real.exp (-(‖y - daspForwardMap X b‖ ^ 2 / (2 * σ ^ 2)))) := by ring
      _ = (gibbsPartition π₀ Φ)⁻¹ * c₀ *
            (Real.exp (-(2⁻¹ * rem)) *
              Real.exp (-2⁻¹ * ⟪b - m, Spost⁻¹.toEuclideanLin (b - m)⟫_ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, hexp_eq]
      _ = α * (c_post * Real.exp (-2⁻¹ * ⟪b - m, Spost⁻¹.toEuclideanLin (b - m)⟫_ℝ)) := by
          dsimp only [α]; field_simp [hc_post_pos.ne']
  have hmeas_eq :
      gibbsPosterior π₀ Φ = ENNReal.ofReal α • multivariateGaussian m Spost := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    simp_rw [← gibbsDensity_def]
    calc π₀.withDensity (fun b ↦ ENNReal.ofReal (gibbsDensity π₀ Φ b))
        = (volume.withDensity (multivariateGaussianPDF 0 S₀)).withDensity
            (fun b ↦ ENNReal.ofReal (gibbsDensity π₀ Φ b)) := by
          rw [show π₀ = multivariateGaussian 0 S₀ from daspPrior_def σ τ lam Ω,
            multivariateGaussian_eq_withDensity hS₀_pd 0]
      _ = volume.withDensity (fun b ↦
            multivariateGaussianPDF 0 S₀ b * ENNReal.ofReal (gibbsDensity π₀ Φ b)) :=
          (withDensity_mul _ (measurable_multivariateGaussianPDF _ _)
            (measurable_gibbsDensity π₀ hΦ_meas).ennreal_ofReal).symm
      _ = volume.withDensity
            (fun b ↦ ENNReal.ofReal α * multivariateGaussianPDF m Spost b) :=
          withDensity_congr_ae (ae_of_all _ hdens_eq)
      _ = ENNReal.ofReal α • multivariateGaussian m Spost := by
          rw [multivariateGaussian_eq_withDensity hS_post_pd m]
          ext s hs
          rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
            lintegral_const_mul _ (measurable_multivariateGaussianPDF m Spost)]
  have huniv : ENNReal.ofReal α = 1 := by
    have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ κ) ↦ μ Set.univ) hmeas_eq
    simpa only [measure_univ, smul_apply, smul_eq_mul, mul_one] using h1.symm
  rw [hmeas_eq, huniv, one_smul]

/-- **Regular conditional distribution bridge**:
for independent regression coefficient vector `B₀ ~ daspPrior σ τ lam Ω` and observation noise
`E₀ ~ N_n(0, σ² I_n)` on a probability space `(Ω₀, P)`, the regular conditional distribution
`condDistrib B₀ (fun ω ↦ daspForwardMap X (B₀ ω) + E₀ ω) P` coincides almost surely under the
marginal law of `Y = X B₀ + E₀` with the conjugate Gaussian kernel
`y ↦ multivariateGaussian (toLp 2 (daspPosteriorMean X y.ofLp τ lam Ω))
(daspPosteriorCov X σ τ lam Ω)`. -/
theorem condDistrib_daspLinearModel_ae_eq [DecidableEq ι]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {B₀ : Ω₀ → EuclideanSpace ℝ κ} {E₀ : Ω₀ → EuclideanSpace ℝ ι}
    (X : Matrix ι κ ℝ) {σ τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef)
    (hB_meas : Measurable B₀) (hE_meas : Measurable E₀)
    (hB_law : Measure.map B₀ P = daspPrior σ τ lam Ω)
    (hE_law : Measure.map E₀ P = multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ)))
    (hindep : IndepFun B₀ E₀ P) :
    condDistrib B₀ (fun ω ↦ daspForwardMap X (B₀ ω) + E₀ ω) P =ᵐ[
        Measure.map (fun ω ↦ daspForwardMap X (B₀ ω) + E₀ ω) P]
      fun y ↦ multivariateGaussian (WithLp.toLp 2 (daspPosteriorMean X y.ofLp τ lam Ω))
        (daspPosteriorCov X σ τ lam Ω) := by
  have : IsProbabilityMeasure (daspPrior σ τ lam Ω) :=
    isProbabilityMeasure_daspPrior σ τ lam Ω
  have hR_pd : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)
  have hh_meas : Measurable (daspForwardMap X) := measurable_daspForwardMap X
  have hbridge := condDistrib_eq_anisotropicGibbsPosteriorKernel
    (π₀ := daspPrior σ τ lam Ω) hR_pd hh_meas hB_meas hE_meas hB_law hE_law hindep
  filter_upwards [hbridge] with y hy
  rw [hy, anisotropicGibbsPosteriorKernel_apply, gibbsPosterior_daspPrior_eq X y hσ hτ hlam hΩ]

/-- **Full-column-rank OLS shrinkage identity**:
when `X` has full column rank (`Function.Injective X.mulVec`, equivalently `(Xᵀ * X).PosDef`),
the DASP posterior mean satisfies
`daspPosteriorMean X y τ lam Ω = (S₀ * (S₀ + (Xᵀ * X)⁻¹)⁻¹) *ᵥ multipleOlsEstimate X y`
where `S₀ = τ ^ 2 • (D_λ * Ω * D_λ)`. -/
theorem daspPosteriorMean_eq_shrinkage_mulVec_ols
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (y : ι → ℝ)
    {τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef) :
    let S₀ := τ ^ 2 • (daspScaleMatrix lam * Ω * daspScaleMatrix lam)
    daspPosteriorMean X y τ lam Ω =
      (S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹) *ᵥ multipleOlsEstimate X y := by
  intro S₀
  have hG_pd : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hG_det : IsUnit (gramMatrix X).det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
  have hS₀_pd : S₀.PosDef := by
    simpa only [daspCov_def, one_pow, one_mul] using posDef_daspCov one_ne_zero hτ hlam hΩ
  have hS₀_det : IsUnit S₀.det := isUnit_iff_ne_zero.mpr hS₀_pd.det_pos.ne'
  have hsum_pd : (S₀ + (gramMatrix X)⁻¹).PosDef := hS₀_pd.add_posSemidef hG_pd.inv.posSemidef
  have hsum_det : IsUnit (S₀ + (gramMatrix X)⁻¹).det :=
    isUnit_iff_ne_zero.mpr hsum_pd.det_pos.ne'
  have hQ_pd := posDef_daspPrecision X hτ hlam hΩ
  have hQ_det : IsUnit (daspPrecision X τ lam Ω).det :=
    isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  have hS₀_inv : S₀⁻¹ = (τ⁻¹ ^ 2) • ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹) := by
    have h := inv_daspCov (σ := 1) one_ne_zero hτ hlam (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne')
    simp only [daspCov_def, one_pow, one_mul] at h
    rw [h, inv_pow]
  have hQ_eq : daspPrecision X τ lam Ω = gramMatrix X + S₀⁻¹ := by
    rw [daspPrecision_def, gramMatrix_def, hS₀_inv]
  have hmat_id : (daspPrecision X τ lam Ω)⁻¹ * gramMatrix X = S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹ := by
    have hprod : daspPrecision X τ lam Ω * (S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹) = gramMatrix X := by
      have hfactor : (gramMatrix X + S₀⁻¹) * S₀ = gramMatrix X * (S₀ + (gramMatrix X)⁻¹) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.nonsing_inv_mul _ hS₀_det,
          Matrix.mul_nonsing_inv _ hG_det, add_comm]
      calc daspPrecision X τ lam Ω * (S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹)
          = ((gramMatrix X + S₀⁻¹) * S₀) * (S₀ + (gramMatrix X)⁻¹)⁻¹ := by
              rw [hQ_eq, Matrix.mul_assoc]
        _ = gramMatrix X * ((S₀ + (gramMatrix X)⁻¹) * (S₀ + (gramMatrix X)⁻¹)⁻¹) := by
              rw [hfactor, Matrix.mul_assoc]
        _ = gramMatrix X := by rw [Matrix.mul_nonsing_inv _ hsum_det, Matrix.mul_one]
    calc (daspPrecision X τ lam Ω)⁻¹ * gramMatrix X
        = (daspPrecision X τ lam Ω)⁻¹ *
            (daspPrecision X τ lam Ω * (S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹)) := by rw [hprod]
      _ = ((daspPrecision X τ lam Ω)⁻¹ * daspPrecision X τ lam Ω) *
            (S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹) := by rw [Matrix.mul_assoc]
      _ = S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hQ_det, Matrix.one_mul]
  calc daspPosteriorMean X y τ lam Ω
      = (daspPrecision X τ lam Ω)⁻¹ *ᵥ ((gramMatrix X * (gramMatrix X)⁻¹) *ᵥ (Xᵀ *ᵥ y)) := by
        rw [daspPosteriorMean_def, Matrix.mul_nonsing_inv (gramMatrix X) hG_det, Matrix.one_mulVec]
    _ = ((daspPrecision X τ lam Ω)⁻¹ * gramMatrix X) *ᵥ
          ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹) *ᵥ multipleOlsEstimate X y := by
        rw [hmat_id, multipleOlsEstimate_def]

end ConditionalPosterior

end Papers.arxiv_2505_10715
