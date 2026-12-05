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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.BetaPrime.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.HalfStudentT.Basic
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian

/-!
# Dependency-Aware Shrinkage Priors: Covariance Structure and Default Hierarchies

Formalization of Sections 2.1–2.2 (`content/02_methods.tex`, Eqs. 2–3) and Appendix 5.1
(`content/appendix.tex`, Section "Shrinkage priors") of Javier Enrique Aguilar and Paul-Christian
Bürkner, *Dependency-Aware Shrinkage Priors for High Dimensional Regression* (`arXiv:2505.10715v1`).

## Main declarations

* `daspScaleMatrix`, `daspCov`, `daspPrior`: the local shrinkage diagonal matrix `D_λ`,
  the dependency-aware prior covariance `S = σ² τ² D_λ Ω D_λ`, and the zero-mean multivariate
  Gaussian DASP prior `multivariateGaussian 0 (daspCov σ τ lam Ω)`.
* `daspCov_one`, `daspPrior_one`: exact reduction at `Ω = 1` to the independent global-local
  shrinkage prior `multivariateGaussian 0 ((σ ^ 2 * τ ^ 2) • Matrix.diagonal (fun i ↦ lam i ^ 2))`.
* `posSemidef_daspCov`, `posDef_daspCov`, `inv_daspCov`, `det_daspCov`: positive semidefiniteness,
  strict positive definiteness, nonsingular inverse, and determinant factorization of `daspCov`.
* `errorScalePrior`, `betaPrimeLocalSqPrior`, `betaPrimeDefaultAlphaPrior`,
  `dirichletLaplaceAuxPrior`, `dirichletLaplaceSimplexPrior`, `dirichletLaplaceGlobalPrior`,
  `horseshoeHalfCauchyPrior`, `normalGammaShapePrior`, `normalGammaScaleHyperPrior`,
  `normalGammaLocalSqPrior`, `r2d2SimplexPrior`, `r2d2TotalVarPrior`: canonical Borel measure
  constructions of the five shrinkage prior hierarchies in Appendix 5.1 (Beta Prime,
  Dirichlet–Laplace, Horseshoe, Normal–Gamma, and R2D2), together with probability measure
  instances and the Horseshoe `(1/2, 1/2)` Beta-Prime pushforward identity
  `horseshoeHalfCauchyPrior_sq_eq_betaPrime`.

## Source correspondence

* `content/02_methods.tex`:
  - Section 2.1, Eq. (2): `daspCov_one`,
    `daspPrior_one`.
  - Section 2.2, Eq. (3): `daspScaleMatrix`,
    `daspCov`, `posSemidef_daspCov`, `posDef_daspCov`, `det_daspCov`, `inv_daspCov`, `daspPrior`,
    `isProbabilityMeasure_daspPrior`, `integral_id_daspPrior`, `covMatrix_daspPrior`.
* `content/appendix.tex`, Section 5.1 (`\subsection{Shrinkage priors}`, lines 8–90):
  - Residual error scale prior (line 12): `errorScalePrior`, `isProbabilityMeasure_errorScalePrior`.
  - Beta Prime (BP, lines 14–26): `betaPrimeLocalSqPrior`, `betaPrimeDefaultAlphaPrior`,
    `isProbabilityMeasure_betaPrimeLocalSqPrior`, `isProbabilityMeasure_betaPrimeDefaultAlphaPrior`.
  - Dirichlet–Laplace (DL, lines 28–40): `dirichletLaplaceAuxPrior`,
    `dirichletLaplaceSimplexPrior`, `dirichletLaplaceGlobalPrior`,
    `isProbabilityMeasure_dirichletLaplaceAuxPrior`,
    `isProbabilityMeasure_dirichletLaplaceSimplexPrior`,
    `isProbabilityMeasure_dirichletLaplaceGlobalPrior`.
  - Horseshoe (HS, lines 42–52): `horseshoeHalfCauchyPrior`,
    `isProbabilityMeasure_horseshoeHalfCauchyPrior`, `horseshoeHalfCauchyPrior_sq_eq_betaPrime`.
  - Normal–Gamma (NG, lines 54–73): `normalGammaShapePrior`, `normalGammaScaleHyperPrior`,
    `normalGammaLocalSqPrior`, `normalGammaEmpiricalMoment`,
    `isProbabilityMeasure_normalGammaShapePrior`, `isProbabilityMeasure_normalGammaScaleHyperPrior`,
    `isProbabilityMeasure_normalGammaLocalSqPrior`.
  - R2D2 (lines 75–90): `r2d2SimplexPrior`, `r2d2TotalVarPrior`,
    `isProbabilityMeasure_r2d2SimplexPrior`, `isProbabilityMeasure_r2d2TotalVarPrior`.

## Formalization Notes

* `content/appendix.tex`, line 36 writes `τ ~ Gamma(n a_π, 1/2)` for the `p`-dimensional
  Dirichlet–Laplace coefficient vector `b ∈ ℝ^p` (`φ ~ Dirichlet(a_π, …, a_π)`); per Bhattacharya
  et al. (2015, JASA, Theorem 2.1), the shape parameter equals `p * a_π` (the predictor dimension),
  which `dirichletLaplaceGlobalPrior p a_pi` parameterizes explicitly by `p : ℕ`. See
  `README.md#formalization-notes`,
  Item 4.
-/

@[expose] public section

namespace Papers.arxiv_2505_10715

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix

/-! ### 1. DASP Covariance Matrix and Conditional Gaussian Prior -/

section DaspScale

variable {κ : Type*} [DecidableEq κ]

/-- Diagonal matrix `D_λ = Matrix.diagonal lam` of local shrinkage scales `lam : κ → ℝ`. -/
def daspScaleMatrix (lam : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal lam

theorem daspScaleMatrix_def (lam : κ → ℝ) :
    daspScaleMatrix lam = Matrix.diagonal lam :=
  rfl

@[simp, grind =]
theorem daspScaleMatrix_apply_same (lam : κ → ℝ) (i : κ) :
    daspScaleMatrix lam i i = lam i := by
  simp [daspScaleMatrix]

@[simp, grind =]
theorem daspScaleMatrix_apply_of_ne (lam : κ → ℝ) {i j : κ} (h : i ≠ j) :
    daspScaleMatrix lam i j = 0 := by
  simp [daspScaleMatrix, h]

theorem isSymm_daspScaleMatrix (lam : κ → ℝ) :
    (daspScaleMatrix lam).IsSymm :=
  Matrix.isSymm_diagonal lam

theorem isHermitian_daspScaleMatrix (lam : κ → ℝ) :
    (daspScaleMatrix lam).IsHermitian :=
  Matrix.isHermitian_diagonal lam

end DaspScale

section DaspPrior

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem inv_daspScaleMatrix {lam : κ → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    (daspScaleMatrix lam)⁻¹ = Matrix.diagonal fun i ↦ (lam i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [daspScaleMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hlam i)]
  · simp [hij]

/-- Dependency-aware shrinkage prior covariance matrix
`S = (σ ^ 2 * τ ^ 2) • (D_λ * Ω * D_λ)`. -/
def daspCov (σ τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  (σ ^ 2 * τ ^ 2) • (daspScaleMatrix lam * Ω * daspScaleMatrix lam)

theorem daspCov_def (σ τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    daspCov σ τ lam Ω = (σ ^ 2 * τ ^ 2) • (daspScaleMatrix lam * Ω * daspScaleMatrix lam) :=
  rfl

@[simp, grind =]
theorem daspCov_apply (σ τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) (i j : κ) :
    daspCov σ τ lam Ω i j = σ ^ 2 * τ ^ 2 * (lam i * Ω i j * lam j) := by
  simp only [daspCov, daspScaleMatrix, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- At `Ω = 1`, `daspCov` reduces to the diagonal covariance of an independent global-local
shrinkage prior. -/
theorem daspCov_one (σ τ : ℝ) (lam : κ → ℝ) :
    daspCov σ τ lam 1 = (σ ^ 2 * τ ^ 2) • Matrix.diagonal fun i ↦ lam i ^ 2 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [daspCov_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul]
    ring
  · simp [daspCov_apply, hij]

theorem isSymm_daspCov (σ τ : ℝ) (lam : κ → ℝ) {Ω : Matrix κ κ ℝ} (hΩ : Ω.IsSymm) :
    (daspCov σ τ lam Ω).IsSymm := by
  ext i j
  have hji : Ω j i = Ω i j := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hΩ i) j
  rw [Matrix.transpose_apply, daspCov_apply, daspCov_apply, hji]
  ring

theorem isHermitian_daspCov (σ τ : ℝ) (lam : κ → ℝ) {Ω : Matrix κ κ ℝ} (hΩ : Ω.IsHermitian) :
    (daspCov σ τ lam Ω).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_daspCov σ τ lam hΩ.isSymm)

/-- Positive semidefiniteness of `daspCov σ τ lam Ω` for any positive-semidefinite `Ω`. -/
theorem posSemidef_daspCov (σ τ : ℝ) (lam : κ → ℝ) {Ω : Matrix κ κ ℝ} (hΩ : Ω.PosSemidef) :
    (daspCov σ τ lam Ω).PosSemidef := by
  have hD : (Matrix.diagonal lam)ᴴ = Matrix.diagonal lam := Matrix.isHermitian_diagonal lam
  have hcong : (daspScaleMatrix lam * Ω * daspScaleMatrix lam).PosSemidef := by
    have h1 := hΩ.mul_mul_conjTranspose_same (Matrix.diagonal lam)
    rwa [hD, ← daspScaleMatrix_def] at h1
  exact hcong.smul (mul_nonneg (sq_nonneg σ) (sq_nonneg τ))

/-- Strict positive definiteness of `daspCov σ τ lam Ω` whenever `σ ≠ 0`, `τ ≠ 0`,
`∀ i, lam i ≠ 0`, and `Ω.PosDef`. -/
theorem posDef_daspCov {σ τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef) :
    (daspCov σ τ lam Ω).PosDef := by
  have hcong : (daspScaleMatrix lam * Ω * daspScaleMatrix lam).PosDef :=
    (Matrix.posDef_diagonal_mul_mul_diagonal_iff hlam).mpr hΩ
  exact hcong.smul (mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hτ))

/-- Exact determinant factorization `det(daspCov σ τ lam Ω) = (σ² τ²)^p * (∏ i, λ_i²) * det Ω`. -/
theorem det_daspCov (σ τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    (daspCov σ τ lam Ω).det =
      (σ ^ 2 * τ ^ 2) ^ Fintype.card κ * (∏ i : κ, lam i ^ 2) * Ω.det := by
  rw [daspCov_def, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, daspScaleMatrix_def,
    Matrix.det_diagonal]
  have hprod : (∏ i : κ, lam i) * Ω.det * (∏ i : κ, lam i) = (∏ i : κ, lam i ^ 2) * Ω.det := by
    rw [mul_right_comm, ← Finset.prod_mul_distrib]
    simp_rw [sq]
  rw [hprod, mul_assoc]

/-- Nonsingular matrix inverse of `daspCov σ τ lam Ω` when `σ ≠ 0`, `τ ≠ 0`, `∀ i, lam i ≠ 0`,
and `IsUnit Ω.det`. -/
theorem inv_daspCov {σ τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hΩ : IsUnit Ω.det) :
    (daspCov σ τ lam Ω)⁻¹ =
      (σ ^ 2 * τ ^ 2)⁻¹ • ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹) := by
  have hc : σ ^ 2 * τ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hσ) (pow_ne_zero 2 hτ)
  have hD_det : IsUnit (daspScaleMatrix lam).det := by
    rw [daspScaleMatrix_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlam i
  have hDΩD_det : IsUnit (daspScaleMatrix lam * Ω * daspScaleMatrix lam).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hD_det.mul hΩ).mul hD_det
  have hsmul := Matrix.inv_smul' (daspScaleMatrix lam * Ω * daspScaleMatrix lam)
    (Units.mk0 (σ ^ 2 * τ ^ 2) hc) hDΩD_det
  simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] at hsmul
  rw [daspCov_def, hsmul]
  congr 1
  refine Matrix.inv_eq_right_inv ?_
  have hDD : daspScaleMatrix lam * (daspScaleMatrix lam)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hD_det
  have hΩΩ : Ω * Ω⁻¹ = 1 := Matrix.mul_nonsing_inv _ hΩ
  calc (daspScaleMatrix lam * Ω * daspScaleMatrix lam) *
        ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹)
      = daspScaleMatrix lam * Ω * (daspScaleMatrix lam * (daspScaleMatrix lam)⁻¹) *
          Ω⁻¹ * (daspScaleMatrix lam)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = daspScaleMatrix lam * (Ω * Ω⁻¹) * (daspScaleMatrix lam)⁻¹ := by
          rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hΩΩ, Matrix.mul_one, hDD]

/-- Conditional Dependency-Aware Shrinkage Prior (DASP) on regression coefficients
`b | σ, τ, λ, Ω ~ N_p(0, σ² τ² D_λ Ω D_λ)` as a Borel probability measure on
`EuclideanSpace ℝ κ`. -/
noncomputable def daspPrior (σ τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    Measure (EuclideanSpace ℝ κ) :=
  multivariateGaussian 0 (daspCov σ τ lam Ω)

theorem daspPrior_def (σ τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    daspPrior σ τ lam Ω = multivariateGaussian 0 (daspCov σ τ lam Ω) :=
  rfl

/-- Isotropic reduction of `daspPrior`: when `Ω = 1`, the DASP prior coincides with the
independent global-local shrinkage prior `multivariateGaussian 0 (σ² τ² diag(λ²))`. -/
theorem daspPrior_one (σ τ : ℝ) (lam : κ → ℝ) :
    daspPrior σ τ lam 1 =
      multivariateGaussian 0 ((σ ^ 2 * τ ^ 2) • Matrix.diagonal fun i ↦ lam i ^ 2) := by
  rw [daspPrior_def, daspCov_one]

/-- `daspPrior σ τ lam Ω` is a Borel probability measure for every `(σ, τ, lam, Ω)`. -/
theorem isProbabilityMeasure_daspPrior (σ τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    IsProbabilityMeasure (daspPrior σ τ lam Ω) := by
  rw [daspPrior_def]; infer_instance

instance instIsProbabilityMeasureDaspPrior (σ τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    IsProbabilityMeasure (daspPrior σ τ lam Ω) :=
  isProbabilityMeasure_daspPrior σ τ lam Ω

/-- Mean of `daspPrior` is zero for every correlation structure `Ω`. -/
theorem integral_id_daspPrior (σ τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    ∫ b, b ∂(daspPrior σ τ lam Ω) = 0 := by
  rw [daspPrior_def]
  exact integral_id_multivariateGaussian

/-- Exact covariance matrix recovery `TauCeti.covMatrix (daspPrior σ τ lam Ω) = daspCov σ τ lam Ω`
for any positive-semidefinite `Ω`. -/
theorem covMatrix_daspPrior (σ τ : ℝ) (lam : κ → ℝ) {Ω : Matrix κ κ ℝ} (hΩ : Ω.PosSemidef) :
    TauCeti.covMatrix (daspPrior σ τ lam Ω) = daspCov σ τ lam Ω := by
  rw [daspPrior_def]
  exact covMatrix_multivariateGaussian 0 (posSemidef_daspCov σ τ lam hΩ)

end DaspPrior

/-! ### 2. Default Global-Local Shrinkage Prior Hierarchies -/

section ShrinkageHierarchies

/-- Half-Student-`t` prior `halfStudentTMeasure ν η` on the residual scale parameter `σ`. -/
noncomputable def errorScalePrior (ν η : ℝ) : Measure ℝ :=
  halfStudentTMeasure ν η

theorem isProbabilityMeasure_errorScalePrior {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) :
    IsProbabilityMeasure (errorScalePrior ν η) :=
  isProbabilityMeasure_halfStudentTMeasure hν hη

/-- **Beta Prime (BP)** local variance prior `λ_j² ~ BetaPrime(α, β)`. -/
noncomputable def betaPrimeLocalSqPrior (α β : ℝ) : Measure ℝ :=
  betaPrimeMeasure α β

/-- Suggested hyperprior `α ~ Gamma(1, 2)` for the Beta Prime shrinkage hierarchy. -/
noncomputable def betaPrimeDefaultAlphaPrior : Measure ℝ :=
  gammaMeasure 1 2

theorem isProbabilityMeasure_betaPrimeLocalSqPrior {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (betaPrimeLocalSqPrior α β) :=
  isProbabilityMeasure_betaPrimeMeasure hα hβ

theorem isProbabilityMeasure_betaPrimeDefaultAlphaPrior :
    IsProbabilityMeasure betaPrimeDefaultAlphaPrior :=
  isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_two

/-- **Dirichlet–Laplace (DL)** local exponential scale `ψ_j ~ Exp(1/2)`. -/
noncomputable def dirichletLaplaceAuxPrior : Measure ℝ :=
  expMeasure (1 / 2)

/-- **Dirichlet–Laplace (DL)** simplex allocation `φ ~ Dirichlet(a_π, …, a_π)`. -/
noncomputable def dirichletLaplaceSimplexPrior (κ : Type*) [Fintype κ] (a_pi : ℝ) :
    Measure (EuclideanSpace ℝ κ) :=
  dirichletMeasure fun _ : κ ↦ a_pi

/-- **Dirichlet–Laplace (DL)** global scale `τ ~ Gamma(p * a_π, 1/2)` for `p` regression
predictors. -/
noncomputable def dirichletLaplaceGlobalPrior (p : ℕ) (a_pi : ℝ) : Measure ℝ :=
  gammaMeasure ((p : ℝ) * a_pi) (1 / 2)

theorem isProbabilityMeasure_dirichletLaplaceAuxPrior :
    IsProbabilityMeasure dirichletLaplaceAuxPrior :=
  isProbabilityMeasure_expMeasure (by norm_num)

theorem isProbabilityMeasure_dirichletLaplaceSimplexPrior {κ : Type*} [Fintype κ] [Nonempty κ]
    {a_pi : ℝ} (ha : 0 < a_pi) :
    IsProbabilityMeasure (dirichletLaplaceSimplexPrior κ a_pi) :=
  isProbabilityMeasure_dirichletMeasure_iff.mpr ⟨‹Nonempty κ›, fun _ ↦ ha⟩

theorem isProbabilityMeasure_dirichletLaplaceGlobalPrior {p : ℕ} (hp : 0 < p) {a_pi : ℝ}
    (ha : 0 < a_pi) :
    IsProbabilityMeasure (dirichletLaplaceGlobalPrior p a_pi) :=
  isProbabilityMeasure_gammaMeasure (mul_pos (Nat.cast_pos.mpr hp) ha) (by norm_num)

/-- **Horseshoe (HS)** half-Cauchy prior `C⁺(0, 1) = halfStudentTMeasure 1 1` on each local scale
`λ_j` and global scale `τ`. -/
noncomputable def horseshoeHalfCauchyPrior : Measure ℝ :=
  halfStudentTMeasure 1 1

theorem isProbabilityMeasure_horseshoeHalfCauchyPrior :
    IsProbabilityMeasure horseshoeHalfCauchyPrior :=
  isProbabilityMeasure_halfStudentTMeasure zero_lt_one zero_lt_one

/-- Exact distributional bridge between the Horseshoe and Beta Prime hierarchies: if
`λ ~ C⁺(0, 1)`, then `λ² ~ BetaPrime(1/2, 1/2)`. -/
theorem horseshoeHalfCauchyPrior_sq_eq_betaPrime :
    horseshoeHalfCauchyPrior.map (fun x : ℝ ↦ x ^ 2) = betaPrimeMeasure (1 / 2) (1 / 2) := by
  rw [horseshoeHalfCauchyPrior, halfStudentTMeasure_eq_map_betaPrimeMeasure zero_lt_one zero_lt_one,
    Measure.map_map (continuous_pow 2).measurable (by fun_prop)]
  simp only [one_div, one_mul]
  have hsupp : ∀ᵐ x ∂betaPrimeMeasure 2⁻¹ 2⁻¹,
      ((fun y : ℝ ↦ y ^ 2) ∘ fun x : ℝ ↦ √x) x = id x := by
    filter_upwards [ae_mem_Ioi_betaPrimeMeasure 2⁻¹ 2⁻¹] with x hx
    exact Real.sq_sqrt hx.le
  rw [Measure.map_congr hsupp, Measure.map_id]

/-- **Normal–Gamma (NG)** shape hyperprior `λ ~ Exponential(1)`. -/
noncomputable def normalGammaShapePrior : Measure ℝ :=
  expMeasure 1

/-- **Normal–Gamma (NG)** inverse-Gamma hyperprior `ν ~ InverseGamma(2, M)` on `ν = 2 λ γ²`. -/
noncomputable def normalGammaScaleHyperPrior (M : ℝ) : Measure ℝ :=
  inverseGammaMeasure 2 M

/-- **Normal–Gamma (NG)** conditional local variance prior `ψ_i² | λ, γ ~ Gamma(λ, 1 / (2 γ²))`. -/
noncomputable def normalGammaLocalSqPrior (lam γ : ℝ) : Measure ℝ :=
  gammaMeasure lam (1 / (2 * γ ^ 2))

/-- Empirical prior-guess statistic `M = (1 / p) ∑_i b̂_i²` for the Normal–Gamma prior. -/
noncomputable def normalGammaEmpiricalMoment {κ : Type*} [Fintype κ] (b_hat : κ → ℝ) : ℝ :=
  (∑ i : κ, b_hat i ^ 2) / (Fintype.card κ : ℝ)

theorem isProbabilityMeasure_normalGammaShapePrior :
    IsProbabilityMeasure normalGammaShapePrior :=
  isProbabilityMeasure_expMeasure zero_lt_one

theorem isProbabilityMeasure_normalGammaScaleHyperPrior {M : ℝ} (hM : 0 < M) :
    IsProbabilityMeasure (normalGammaScaleHyperPrior M) :=
  isProbabilityMeasure_inverseGammaMeasure zero_lt_two hM

theorem isProbabilityMeasure_normalGammaLocalSqPrior {lam γ : ℝ} (hlam : 0 < lam) (hγ : γ ≠ 0) :
    IsProbabilityMeasure (normalGammaLocalSqPrior lam γ) :=
  isProbabilityMeasure_gammaMeasure hlam (div_pos zero_lt_one (mul_pos zero_lt_two
    (sq_pos_of_ne_zero hγ)))

/-- **R2D2** Dirichlet variance-allocation prior `φ ~ Dirichlet(a_π, …, a_π)`. -/
noncomputable def r2d2SimplexPrior (κ : Type*) [Fintype κ] (a_pi : ℝ) :
    Measure (EuclideanSpace ℝ κ) :=
  dirichletMeasure fun _ : κ ↦ a_pi

/-- **R2D2** total prior variance `ω² ~ BetaPrime(a₁, a₂)` induced by a Beta prior on `R²`. -/
noncomputable def r2d2TotalVarPrior (a₁ a₂ : ℝ) : Measure ℝ :=
  betaPrimeMeasure a₁ a₂

theorem isProbabilityMeasure_r2d2SimplexPrior {κ : Type*} [Fintype κ] [Nonempty κ]
    {a_pi : ℝ} (ha : 0 < a_pi) :
    IsProbabilityMeasure (r2d2SimplexPrior κ a_pi) :=
  isProbabilityMeasure_dirichletMeasure_iff.mpr ⟨‹Nonempty κ›, fun _ ↦ ha⟩

theorem isProbabilityMeasure_r2d2TotalVarPrior {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsProbabilityMeasure (r2d2TotalVarPrior a₁ a₂) :=
  isProbabilityMeasure_betaPrimeMeasure ha₁ ha₂

end ShrinkageHierarchies

end Papers.arxiv_2505_10715
