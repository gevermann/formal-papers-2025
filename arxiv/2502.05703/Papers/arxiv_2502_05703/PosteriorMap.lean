module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse
   Problems", arXiv:2502.05703, https://arxiv.org/abs/2502.05703. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Gaussian Posterior Precision, Covariance, Mean, Woodbury Identity, and MAP Objective

This module formalizes the linear-Gaussian posterior algebraic foundations, Woodbury
identities, completion of squares, and joint-to-posterior density factorization from Sections 1
and 2 (through the data-space posterior covariance and mean identities) of Calvetti and Somersalo,
*Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse Problems*
(`arXiv:2502.05703v1`, 2025).

## Main declarations

* `Papers.«arxiv-2502.05703».posteriorPrecision`,
  `Papers.«arxiv-2502.05703».posteriorCov`,
  `Papers.«arxiv-2502.05703».posteriorMean`: posterior precision `Aᵀ * Sₘ⁻¹ * A + Γ⁻¹`,
  posterior covariance `C = P⁻¹`, and posterior mean `μ = C (Aᵀ Sₘ⁻¹ b + Γ⁻¹ x₀)`.
* `Papers.«arxiv-2502.05703».mahalanobisSq`,
  `Papers.«arxiv-2502.05703».mapObjective`: squared Mahalanobis norm and MAP quadratic objective.
* `Papers.«arxiv-2502.05703».posDef_posteriorPrecision`,
  `Papers.«arxiv-2502.05703».posDef_posteriorCov`,
  `Papers.«arxiv-2502.05703».posDef_dataCov`: positive definiteness of `posteriorPrecision`,
  `posteriorCov`, and the marginal data covariance `A * Γ * Aᵀ + Sₘ`.
* `Papers.«arxiv-2502.05703».posteriorCov_eq_woodbury`,
  `Papers.«arxiv-2502.05703».posteriorMean_eq_woodbury`: Woodbury matrix-inversion identities
  expressing the posterior covariance and mean via `A * Γ * Aᵀ + Sₘ`.
* `Papers.«arxiv-2502.05703».mapObjective_eq_inner_posteriorPrecision_add`,
  `Papers.«arxiv-2502.05703».det_dataCov_mul_posteriorCov`,
  `Papers.«arxiv-2502.05703».multivariateGaussianPDFReal_prior_mul_likelihood`: exact completion
  of squares, determinant lemma, and joint-to-posterior Gaussian density factorization.

## Source correspondence

Corresponds to Sections 1–2 (through `\label{post_cov2}`) of
`FastGaussianSampler.tex` (`arXiv:2502.05703v1`):
* `\label{post x}`, `\label{posterior_cov}`: `posteriorPrecision`, `posteriorCov`,
  `posteriorMean`, `multivariateGaussianPDFReal_prior_mul_likelihood`.
* `\label{MAP}`: `mahalanobisSq`, `mapObjective`, `mapObjective_eq_inner_posteriorPrecision_add`.
* `\label{post_cov2}`: `posteriorCov_eq_woodbury`, `posteriorMean_eq_woodbury`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05703

noncomputable section

open Matrix
open scoped RealInnerProductSpace Real

/-! ### 1. Posterior precision, covariance, mean, and MAP quadratic objective -/

section Definitions

variable {k m n : ℕ}

/-- The posterior precision matrix `Aᵀ * Sₘ⁻¹ * A + Γ⁻¹` for the linear Gaussian inverse problem
`b = A x + ε` with prior covariance `Γ` and noise covariance `Sₘ`. -/
def posteriorPrecision (A : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (Sₘ : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * Sₘ⁻¹ * A + Γ⁻¹

/-- Definitional formula for `posteriorPrecision`. -/
theorem posteriorPrecision_def (A : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (Sₘ : Matrix (Fin m) (Fin m) ℝ) :
    posteriorPrecision A Γ Sₘ = Aᵀ * Sₘ⁻¹ * A + Γ⁻¹ := rfl

/-- For the zero forward operator, the posterior precision reduces to the prior precision `Γ⁻¹`. -/
@[simp, grind =]
theorem posteriorPrecision_zero_left (Γ : Matrix (Fin n) (Fin n) ℝ)
    (Sₘ : Matrix (Fin m) (Fin m) ℝ) :
    posteriorPrecision (0 : Matrix (Fin m) (Fin n) ℝ) Γ Sₘ = Γ⁻¹ := by
  simp [posteriorPrecision]

/-- For unit prior and noise covariances, the posterior precision is `Aᵀ * A + 1`. -/
@[simp, grind =]
theorem posteriorPrecision_one (A : Matrix (Fin m) (Fin n) ℝ) :
    posteriorPrecision A (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) =
      Aᵀ * A + 1 := by
  simp [posteriorPrecision]

/-- The posterior covariance matrix `(Aᵀ * Sₘ⁻¹ * A + Γ⁻¹)⁻¹`. -/
def posteriorCov (A : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (Sₘ : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (posteriorPrecision A Γ Sₘ)⁻¹

/-- Definitional formula for `posteriorCov`. -/
theorem posteriorCov_def (A : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (Sₘ : Matrix (Fin m) (Fin m) ℝ) :
    posteriorCov A Γ Sₘ = (posteriorPrecision A Γ Sₘ)⁻¹ := rfl

/-- For the zero forward operator and unit prior covariance, the posterior covariance is `1`. -/
@[simp, grind =]
theorem posteriorCov_zero_one (Sₘ : Matrix (Fin m) (Fin m) ℝ) :
    posteriorCov (0 : Matrix (Fin m) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) Sₘ = 1 := by
  simp [posteriorCov]

/-- For unit prior and noise covariances, the posterior covariance is `(Aᵀ * A + 1)⁻¹`. -/
@[simp, grind =]
theorem posteriorCov_one (A : Matrix (Fin m) (Fin n) ℝ) :
    posteriorCov A (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) =
      (Aᵀ * A + 1)⁻¹ := by
  simp [posteriorCov]

/-- The posterior mean `C (Aᵀ Sₘ⁻¹ b + Γ⁻¹ x₀)` for the linear Gaussian inverse problem
`b = A x + ε` with prior `N(x₀, Γ)` and noise `N(0, Sₘ)`. -/
def posteriorMean (A : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (Sₘ : Matrix (Fin m) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  (posteriorCov A Γ Sₘ).toEuclideanLin
    (Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin b) + Γ⁻¹.toEuclideanLin x₀)

/-- Definitional formula for `posteriorMean`. -/
theorem posteriorMean_def (A : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (Sₘ : Matrix (Fin m) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    posteriorMean A Γ Sₘ x₀ b = (posteriorCov A Γ Sₘ).toEuclideanLin
      (Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin b) + Γ⁻¹.toEuclideanLin x₀) := rfl

/-- When both prior mean and observation vanish, the posterior mean is zero. -/
@[simp, grind =]
theorem posteriorMean_zero_rhs (A : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (Sₘ : Matrix (Fin m) (Fin m) ℝ) :
    posteriorMean A Γ Sₘ 0 0 = 0 := by
  simp [posteriorMean]

/-- For the zero forward operator and unit prior covariance, the posterior mean equals `x₀`. -/
@[simp, grind =]
theorem posteriorMean_zero_left_one (Sₘ : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    posteriorMean (0 : Matrix (Fin m) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) Sₘ x₀ b = x₀ := by
  simp [posteriorMean]

/-- Additivity of the posterior mean in the prior mean and data vector. -/
theorem posteriorMean_add (A : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (Sₘ : Matrix (Fin m) (Fin m) ℝ) (x₀ ν : EuclideanSpace ℝ (Fin n))
    (b η : EuclideanSpace ℝ (Fin m)) :
    posteriorMean A Γ Sₘ (x₀ + ν) (b + η) =
      posteriorMean A Γ Sₘ x₀ b + posteriorMean A Γ Sₘ ν η := by
  simp only [posteriorMean, map_add]
  abel

/-- The squared Mahalanobis norm `⟪z, M⁻¹ z⟫` with respect to a matrix `M`. -/
def mahalanobisSq (M : Matrix (Fin k) (Fin k) ℝ) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ⟪z, M⁻¹.toEuclideanLin z⟫

/-- Definitional formula for `mahalanobisSq`. -/
theorem mahalanobisSq_def (M : Matrix (Fin k) (Fin k) ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    mahalanobisSq M z = ⟪z, M⁻¹.toEuclideanLin z⟫ := rfl

/-- The squared Mahalanobis norm vanishes at the origin. -/
@[simp, grind =]
theorem mahalanobisSq_zero (M : Matrix (Fin k) (Fin k) ℝ) : mahalanobisSq M 0 = 0 := by
  simp [mahalanobisSq]

/-- The squared Mahalanobis norm is an even function of its vector argument. -/
@[simp, grind =]
theorem mahalanobisSq_neg (M : Matrix (Fin k) (Fin k) ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    mahalanobisSq M (-z) = mahalanobisSq M z := by
  simp [mahalanobisSq]

/-- With the identity covariance, the squared Mahalanobis norm equals the squared Euclidean
norm. -/
@[simp, grind =]
theorem mahalanobisSq_one (z : EuclideanSpace ℝ (Fin k)) :
    mahalanobisSq (1 : Matrix (Fin k) (Fin k) ℝ) z = ‖z‖ ^ 2 := by
  simp [mahalanobisSq]

/-- Homogeneity of degree two for the squared Mahalanobis norm. -/
theorem mahalanobisSq_smul (M : Matrix (Fin k) (Fin k) ℝ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin k)) :
    mahalanobisSq M (c • z) = c ^ 2 * mahalanobisSq M z := by
  simp only [mahalanobisSq, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The MAP quadratic objective `‖b - A x‖_{Sₘ}² + ‖x - x₀‖_Γ²`. -/
def mapObjective (A : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (Sₘ : Matrix (Fin m) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  mahalanobisSq Sₘ (b - A.toEuclideanLin x) + mahalanobisSq Γ (x - x₀)

/-- Definitional formula for `mapObjective`. -/
theorem mapObjective_def (A : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (Sₘ : Matrix (Fin m) (Fin m) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    mapObjective A Γ Sₘ x₀ b x =
      mahalanobisSq Sₘ (b - A.toEuclideanLin x) + mahalanobisSq Γ (x - x₀) := rfl

/-- At zero prior mean, zero observation, and `x = 0`, the MAP objective vanishes. -/
@[simp, grind =]
theorem mapObjective_zero_rhs (A : Matrix (Fin m) (Fin n) ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ)
    (Sₘ : Matrix (Fin m) (Fin m) ℝ) :
    mapObjective A Γ Sₘ 0 0 0 = 0 := by
  simp [mapObjective]

/-- With unit prior and noise covariances, the MAP objective reduces to the sum of squared
Euclidean norms. -/
@[simp, grind =]
theorem mapObjective_one (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    mapObjective A (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) x₀ b x =
      ‖b - A.toEuclideanLin x‖ ^ 2 + ‖x - x₀‖ ^ 2 := by
  simp [mapObjective]

end Definitions

section Positivity

variable {k m n : ℕ}

/-- Express the Euclidean inner product `⟪u, M v⟫` as the matrix-vector dot product
`u.ofLp ⬝ᵥ M *ᵥ v.ofLp`. -/
theorem inner_toEuclideanLin_eq_dotProduct {M : Matrix (Fin k) (Fin k) ℝ}
    (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, M.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [Matrix.ofLp_toLpLin]

/-- If `M` is positive semidefinite, then `mahalanobisSq M z ≥ 0` for every vector `z`. -/
theorem mahalanobisSq_nonneg {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef)
    (z : EuclideanSpace ℝ (Fin k)) : 0 ≤ mahalanobisSq M z := by
  rw [mahalanobisSq_def, inner_toEuclideanLin_eq_dotProduct]
  simpa using hM.inv.dotProduct_mulVec_nonneg z.ofLp

/-- If `M` is positive definite and `z ≠ 0`, then `mahalanobisSq M z > 0`. -/
theorem mahalanobisSq_pos {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    {z : EuclideanSpace ℝ (Fin k)} (hz : z ≠ 0) : 0 < mahalanobisSq M z := by
  rw [mahalanobisSq_def, inner_toEuclideanLin_eq_dotProduct]
  have hz' : z.ofLp ≠ 0 := fun h ↦ hz ((WithLp.ofLp_injective 2) h)
  simpa using hM.inv.dotProduct_mulVec_pos hz'

/-- For a positive-definite matrix `M`, `mahalanobisSq M z = 0` if and only if `z = 0`. -/
theorem mahalanobisSq_eq_zero_iff {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    {z : EuclideanSpace ℝ (Fin k)} : mahalanobisSq M z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hz
  exact (mahalanobisSq_pos hM hz).ne' h

/-- When `Γ` and `Sₘ` are positive semidefinite, the MAP objective is nonnegative everywhere. -/
theorem mapObjective_nonneg (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosSemidef) (hS : Sₘ.PosSemidef)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ mapObjective A Γ Sₘ x₀ b x :=
  add_nonneg (mahalanobisSq_nonneg hS _) (mahalanobisSq_nonneg hΓ _)

/-- If `Γ` and `Sₘ` are positive definite, then `posteriorPrecision A Γ Sₘ` is positive
definite. -/
theorem posDef_posteriorPrecision (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    (posteriorPrecision A Γ Sₘ).PosDef := by
  rw [posteriorPrecision_def, add_comm]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΓ.inv.woodbury_posDef hS.inv A

/-- If `Γ` and `Sₘ` are positive definite, then `posteriorPrecision A Γ Sₘ` is invertible. -/
theorem isUnit_posteriorPrecision (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    IsUnit (posteriorPrecision A Γ Sₘ) :=
  (posDef_posteriorPrecision A hΓ hS).isUnit

/-- If `Γ` and `Sₘ` are positive definite, then `posteriorCov A Γ Sₘ` is positive definite. -/
theorem posDef_posteriorCov (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    (posteriorCov A Γ Sₘ).PosDef :=
  (posDef_posteriorPrecision A hΓ hS).inv

/-- If `Γ` and `Sₘ` are positive definite, then `posteriorCov A Γ Sₘ` is invertible. -/
theorem isUnit_posteriorCov (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    IsUnit (posteriorCov A Γ Sₘ) :=
  (posDef_posteriorCov A hΓ hS).isUnit

/-- Product of `posteriorPrecision` and `posteriorCov` equals the identity matrix. -/
theorem posteriorPrecision_mul_posteriorCov (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    posteriorPrecision A Γ Sₘ * posteriorCov A Γ Sₘ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_posteriorPrecision A hΓ hS))

/-- Product of `posteriorCov` and `posteriorPrecision` equals the identity matrix. -/
theorem posteriorCov_mul_posteriorPrecision (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    posteriorCov A Γ Sₘ * posteriorPrecision A Γ Sₘ = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_posteriorPrecision A hΓ hS))

/-- The inverse of `posteriorCov A Γ Sₘ` is `posteriorPrecision A Γ Sₘ`. -/
theorem posteriorCov_inv (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    (posteriorCov A Γ Sₘ)⁻¹ = posteriorPrecision A Γ Sₘ :=
  Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_posteriorPrecision A hΓ hS))

/-- When `Γ` and `Sₘ` are positive definite, the marginal data covariance `A * Γ * Aᵀ + Sₘ` is
positive definite. -/
theorem posDef_dataCov (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    (A * Γ * Aᵀ + Sₘ).PosDef := by
  rw [add_comm]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.add_mul_posSemidef_mul_conjTranspose hΓ.posSemidef A

end Positivity

/-! ### 2. Woodbury posterior equivalence -/

section Woodbury

variable {m n : ℕ}

private lemma inv_inv_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    (M⁻¹)⁻¹ = M :=
  Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)

private lemma mul_inv_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)

private lemma inv_mul_of_posDef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)

/-- **Woodbury identity for the posterior covariance**:
`posteriorCov A Γ Sₘ = Γ - Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹ * A * Γ`. -/
theorem posteriorCov_eq_woodbury (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    posteriorCov A Γ Sₘ = Γ - Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹ * A * Γ := by
  rw [posteriorCov_def, posteriorPrecision_def, add_comm]
  have hw := hΓ.inv.woodbury_inv_eq_sub hS.inv A
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, inv_inv_of_posDef hΓ,
    inv_inv_of_posDef hS, add_comm Sₘ (A * Γ * Aᵀ)] using hw

/-- Push-through identity `C * Aᵀ * Sₘ⁻¹ = Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹`. -/
theorem posteriorCov_mul_transpose_mul_inv (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    posteriorCov A Γ Sₘ * Aᵀ * Sₘ⁻¹ = Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹ := by
  have hD : (A * Γ * Aᵀ + Sₘ).PosDef := posDef_dataCov A hΓ hS
  have hmid : posteriorPrecision A Γ Sₘ * (Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹) = Aᵀ * Sₘ⁻¹ := by
    calc
      posteriorPrecision A Γ Sₘ * (Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹)
          = Aᵀ * Sₘ⁻¹ * (A * Γ * Aᵀ) * (A * Γ * Aᵀ + Sₘ)⁻¹ +
              (Γ⁻¹ * Γ) * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹ := by
            rw [posteriorPrecision_def, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Aᵀ * Sₘ⁻¹ * ((A * Γ * Aᵀ + Sₘ) - Sₘ) * (A * Γ * Aᵀ + Sₘ)⁻¹ +
            Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹ := by
          rw [inv_mul_of_posDef hΓ, Matrix.one_mul, add_sub_cancel_right]
      _ = Aᵀ * Sₘ⁻¹ * ((A * Γ * Aᵀ + Sₘ) * (A * Γ * Aᵀ + Sₘ)⁻¹) -
            Aᵀ * (Sₘ⁻¹ * Sₘ) * (A * Γ * Aᵀ + Sₘ)⁻¹ + Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = Aᵀ * Sₘ⁻¹ := by
          rw [mul_inv_of_posDef hD, inv_mul_of_posDef hS, Matrix.mul_one, Matrix.mul_one,
            sub_add_cancel]
  calc
    posteriorCov A Γ Sₘ * Aᵀ * Sₘ⁻¹
        = posteriorCov A Γ Sₘ * (Aᵀ * Sₘ⁻¹) := Matrix.mul_assoc _ _ _
    _ = posteriorCov A Γ Sₘ *
          (posteriorPrecision A Γ Sₘ * (Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹)) := by rw [hmid]
    _ = (posteriorCov A Γ Sₘ * posteriorPrecision A Γ Sₘ) *
          (Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹) := (Matrix.mul_assoc _ _ _).symm
    _ = Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹ := by
        rw [posteriorCov_mul_posteriorPrecision A hΓ hS, Matrix.one_mul]

/-- Right-multiplication identity `C * Γ⁻¹ = 1 - Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹ * A`. -/
theorem posteriorCov_mul_inv (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    posteriorCov A Γ Sₘ * Γ⁻¹ = 1 - Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹ * A := by
  rw [posteriorCov_eq_woodbury A hΓ hS, Matrix.sub_mul, mul_inv_of_posDef hΓ]
  simp only [Matrix.mul_assoc, mul_inv_of_posDef hΓ, Matrix.mul_one]

/-- **Woodbury identity for the posterior mean**:
`posteriorMean A Γ Sₘ x₀ b = x₀ + (Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹) (b - A x₀)`. -/
theorem posteriorMean_eq_woodbury (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    posteriorMean A Γ Sₘ x₀ b =
      x₀ + (Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹).toEuclideanLin (b - A.toEuclideanLin x₀) := by
  let K : Matrix (Fin n) (Fin m) ℝ := Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹
  have hK1 : posteriorCov A Γ Sₘ * Aᵀ * Sₘ⁻¹ = K := posteriorCov_mul_transpose_mul_inv A hΓ hS
  have hK2 : posteriorCov A Γ Sₘ * Γ⁻¹ = 1 - K * A := posteriorCov_mul_inv A hΓ hS
  have h1 : (posteriorCov A Γ Sₘ).toEuclideanLin (Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin b)) =
      K.toEuclideanLin b := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hK1]
  have h2 : (posteriorCov A Γ Sₘ).toEuclideanLin (Γ⁻¹.toEuclideanLin x₀) =
      x₀ - K.toEuclideanLin (A.toEuclideanLin x₀) := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hK2, map_sub, LinearMap.sub_apply,
      Matrix.toLpLin_one, LinearMap.id_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [posteriorMean_def, map_add, h1, h2, map_sub]
  abel

end Woodbury

/-! ### 3. Completion of squares and Gaussian density factorization -/

section CompletionAndDensity

variable {m n : ℕ}

private lemma inner_toEuclideanLin_symm {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪M.toEuclideanLin u, v⟫ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM u v).symm

/-- **Exact completion-of-squares identity** for the linear Gaussian MAP objective:
`mapObjective A Γ Sₘ x₀ b x = ⟪x - μ, P (x - μ)⟫ + mahalanobisSq (A * Γ * Aᵀ + Sₘ) (b - A x₀)`. -/
theorem mapObjective_eq_inner_posteriorPrecision_add (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    mapObjective A Γ Sₘ x₀ b x =
      ⟪x - posteriorMean A Γ Sₘ x₀ b,
        (posteriorPrecision A Γ Sₘ).toEuclideanLin (x - posteriorMean A Γ Sₘ x₀ b)⟫ +
        mahalanobisSq (A * Γ * Aᵀ + Sₘ) (b - A.toEuclideanLin x₀) := by
  let P := posteriorPrecision A Γ Sₘ
  let C := posteriorCov A Γ Sₘ
  let μ := posteriorMean A Γ Sₘ x₀ b
  let u := x - x₀
  let y := b - A.toEuclideanLin x₀
  let μ₀ := C.toEuclideanLin (Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin y))
  have hP : P.PosDef := posDef_posteriorPrecision A hΓ hS
  have hP_symm : P.IsHermitian := hP.isHermitian
  have hS_symm : Sₘ⁻¹.IsHermitian := hS.inv.isHermitian
  have hμ_shift : μ - x₀ = μ₀ := by
    have hlin : Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin b) + Γ⁻¹.toEuclideanLin x₀ =
        Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin y) + P.toEuclideanLin x₀ := by
      simp only [y, P, posteriorPrecision_def, map_sub, map_add, LinearMap.add_apply,
        ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc]
      abel
    have hCx : C.toEuclideanLin (P.toEuclideanLin x₀) = x₀ := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        posteriorCov_mul_posteriorPrecision A hΓ hS, Matrix.toLpLin_one, LinearMap.id_apply]
    have hμeq : μ = μ₀ + x₀ := by
      rw [show μ = posteriorMean A Γ Sₘ x₀ b from rfl, posteriorMean_def, hlin, map_add, hCx]
    rw [hμeq, add_sub_cancel_right]
  have hxu : x - μ = u - μ₀ := by rw [← hμ_shift]; dsimp only [u]; abel
  have hby : b - A.toEuclideanLin x = y - A.toEuclideanLin u := by
    simp only [y, u, map_sub]; abel
  have hPμ₀ : P.toEuclideanLin μ₀ = Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin y) := by
    rw [show μ₀ = C.toEuclideanLin (Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin y)) from rfl,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      posteriorPrecision_mul_posteriorCov A hΓ hS, Matrix.toLpLin_one, LinearMap.id_apply]
  have hquad_u : mahalanobisSq Sₘ (y - A.toEuclideanLin u) + mahalanobisSq Γ u =
      ⟪u, P.toEuclideanLin u⟫ - 2 * ⟪u, P.toEuclideanLin μ₀⟫ +
        ⟪y, Sₘ⁻¹.toEuclideanLin y⟫ := by
    have hcross1 : ⟪y, Sₘ⁻¹.toEuclideanLin (A.toEuclideanLin u)⟫ =
        ⟪A.toEuclideanLin u, Sₘ⁻¹.toEuclideanLin y⟫ := by
      rw [inner_toEuclideanLin_symm hS_symm, real_inner_comm]
    have hcross2 : ⟪A.toEuclideanLin u, Sₘ⁻¹.toEuclideanLin y⟫ = ⟪u, P.toEuclideanLin μ₀⟫ := by
      rw [hPμ₀, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have hASA : ⟪A.toEuclideanLin u, Sₘ⁻¹.toEuclideanLin (A.toEuclideanLin u)⟫ =
        ⟪u, (Aᵀ * Sₘ⁻¹ * A).toEuclideanLin u⟫ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.inner_toEuclideanLin_toEuclideanLin A Sₘ⁻¹ u
    have hPsplit : ⟪u, P.toEuclideanLin u⟫ =
        ⟪u, (Aᵀ * Sₘ⁻¹ * A).toEuclideanLin u⟫ + ⟪u, Γ⁻¹.toEuclideanLin u⟫ := by
      simp [P, posteriorPrecision_def, map_add, inner_add_right]
    simp only [mahalanobisSq_def, map_sub, inner_sub_left, inner_sub_right]
    rw [hcross1, hcross2, hASA]
    linarith [hPsplit]
  have hcomp : ⟪u - μ₀, P.toEuclideanLin (u - μ₀)⟫ =
      ⟪u, P.toEuclideanLin u⟫ - 2 * ⟪u, P.toEuclideanLin μ₀⟫ + ⟪μ₀, P.toEuclideanLin μ₀⟫ := by
    have hsym : ⟪μ₀, P.toEuclideanLin u⟫ = ⟪u, P.toEuclideanLin μ₀⟫ := by
      rw [inner_toEuclideanLin_symm hP_symm, real_inner_comm]
    simp only [map_sub, inner_sub_left, inner_sub_right]
    linarith
  have hconst : ⟪y, Sₘ⁻¹.toEuclideanLin y⟫ - ⟪μ₀, P.toEuclideanLin μ₀⟫ =
      mahalanobisSq (A * Γ * Aᵀ + Sₘ) y := by
    have hμ₀_term : ⟪μ₀, P.toEuclideanLin μ₀⟫ =
        ⟪y, (Sₘ⁻¹ * A * C * Aᵀ * Sₘ⁻¹).toEuclideanLin y⟫ := by
      rw [hPμ₀]
      have hadj1 : ⟪μ₀, Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin y)⟫ =
          ⟪A.toEuclideanLin μ₀, Sₘ⁻¹.toEuclideanLin y⟫ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      have hadj2 : ⟪A.toEuclideanLin μ₀, Sₘ⁻¹.toEuclideanLin y⟫ =
          ⟪Sₘ⁻¹.toEuclideanLin y, A.toEuclideanLin μ₀⟫ := real_inner_comm _ _
      have hadj3 : ⟪Sₘ⁻¹.toEuclideanLin y, A.toEuclideanLin μ₀⟫ =
          ⟪y, (Sₘ⁻¹ * A * C * Aᵀ * Sₘ⁻¹).toEuclideanLin y⟫ := by
        rw [← inner_toEuclideanLin_symm hS_symm]
        simp only [μ₀, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_assoc]
      exact hadj1.trans (hadj2.trans hadj3)
    have hwood : (A * Γ * Aᵀ + Sₘ)⁻¹ = Sₘ⁻¹ - Sₘ⁻¹ * A * C * Aᵀ * Sₘ⁻¹ := by
      rw [add_comm]
      have hw := hS.woodbury_inv_eq_sub' hΓ A
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hw
      rwa [add_comm Γ⁻¹ (Aᵀ * Sₘ⁻¹ * A)] at hw
    have hsub : (Sₘ⁻¹ - Sₘ⁻¹ * A * C * Aᵀ * Sₘ⁻¹).toEuclideanLin y =
        Sₘ⁻¹.toEuclideanLin y - (Sₘ⁻¹ * A * C * Aᵀ * Sₘ⁻¹).toEuclideanLin y := by
      rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]
    rw [hμ₀_term, mahalanobisSq_def, hwood, hsub, inner_sub_right]
  rw [mapObjective_def, hby, hquad_u, hxu, hcomp, ← hconst]
  ring

/-- Determinant identity `(A * Γ * Aᵀ + Sₘ).det * (posteriorCov A Γ Sₘ).det = Sₘ.det * Γ.det`. -/
theorem det_dataCov_mul_posteriorCov (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef) :
    (A * Γ * Aᵀ + Sₘ).det * (posteriorCov A Γ Sₘ).det = Sₘ.det * Γ.det := by
  have hPpos : (posteriorPrecision A Γ Sₘ).PosDef := posDef_posteriorPrecision A hΓ hS
  have hdet := Matrix.det_add_mul_mul_eq_mul_det A Aᵀ hS.isUnit hΓ.isUnit
  have hPdet : (posteriorPrecision A Γ Sₘ).det ≠ 0 := hPpos.det_pos.ne'
  have hCdet : (posteriorCov A Γ Sₘ).det = (posteriorPrecision A Γ Sₘ).det⁻¹ := by
    rw [posteriorCov_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [add_comm (A * Γ * Aᵀ) Sₘ, hdet, hCdet]
  have hPrec : Γ⁻¹ + Aᵀ * Sₘ⁻¹ * A = posteriorPrecision A Γ Sₘ := by
    rw [posteriorPrecision_def, add_comm]
  rw [hPrec, mul_assoc, mul_inv_cancel₀ hPdet, mul_one]

/-- **Joint-to-posterior multivariate Gaussian density factorization**:
`N(x | x₀, Γ) * N(b | A x, Sₘ) = N(b | A x₀, A Γ Aᵀ + Sₘ) * N(x | μ, C)`. -/
theorem multivariateGaussianPDFReal_prior_mul_likelihood (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {Sₘ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hS : Sₘ.PosDef)
    (x₀ x : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    TauCeti.Probability.multivariateGaussianPDFReal x₀ Γ x *
        TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x) Sₘ b =
      TauCeti.Probability.multivariateGaussianPDFReal (A.toEuclideanLin x₀) (A * Γ * Aᵀ + Sₘ) b *
        TauCeti.Probability.multivariateGaussianPDFReal
          (posteriorMean A Γ Sₘ x₀ b) (posteriorCov A Γ Sₘ) x := by
  have hC : (posteriorCov A Γ Sₘ).PosDef := posDef_posteriorCov A hΓ hS
  have hD : (A * Γ * Aᵀ + Sₘ).PosDef := posDef_dataCov A hΓ hS
  have hdet : Γ.det ^ (-(1 : ℝ) / 2) * Sₘ.det ^ (-(1 : ℝ) / 2) =
      (A * Γ * Aᵀ + Sₘ).det ^ (-(1 : ℝ) / 2) * (posteriorCov A Γ Sₘ).det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow hΓ.det_pos.le hS.det_pos.le,
      ← Real.mul_rpow hD.det_pos.le hC.det_pos.le, mul_comm Γ.det Sₘ.det,
      det_dataCov_mul_posteriorCov A hΓ hS]
  have hexp :
      -⟪x - x₀, Γ⁻¹.toEuclideanLin (x - x₀)⟫ / 2 +
          (-⟪b - A.toEuclideanLin x, Sₘ⁻¹.toEuclideanLin (b - A.toEuclideanLin x)⟫ / 2) =
        -⟪b - A.toEuclideanLin x₀, (A * Γ * Aᵀ + Sₘ)⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)⟫ /
            2 +
          (-⟪x - posteriorMean A Γ Sₘ x₀ b,
            (posteriorCov A Γ Sₘ)⁻¹.toEuclideanLin (x - posteriorMean A Γ Sₘ x₀ b)⟫ / 2) := by
    have hcs := mapObjective_eq_inner_posteriorPrecision_add A hΓ hS x₀ b x
    rw [mapObjective_def, mahalanobisSq_def, mahalanobisSq_def, mahalanobisSq_def,
      ← posteriorCov_inv A hΓ hS] at hcs
    linarith
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
  calc
    ((2 * π) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - x₀, Γ⁻¹.toEuclideanLin (x - x₀)⟫ / 2)) *
      ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * Sₘ.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪b - A.toEuclideanLin x, Sₘ⁻¹.toEuclideanLin (b - A.toEuclideanLin x)⟫ / 2))
        = ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
              (2 * π) ^ (-(Fintype.card (Fin n) : ℝ) / 2)) *
            (Γ.det ^ (-(1 : ℝ) / 2) * Sₘ.det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-⟪x - x₀, Γ⁻¹.toEuclideanLin (x - x₀)⟫ / 2 +
              (-⟪b - A.toEuclideanLin x,
                Sₘ⁻¹.toEuclideanLin (b - A.toEuclideanLin x)⟫ / 2)) := by
          rw [Real.exp_add]; ring
    _ = ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
              (2 * π) ^ (-(Fintype.card (Fin n) : ℝ) / 2)) *
            ((A * Γ * Aᵀ + Sₘ).det ^ (-(1 : ℝ) / 2) *
              (posteriorCov A Γ Sₘ).det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-⟪b - A.toEuclideanLin x₀,
                (A * Γ * Aᵀ + Sₘ)⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)⟫ / 2 +
              (-⟪x - posteriorMean A Γ Sₘ x₀ b,
                (posteriorCov A Γ Sₘ)⁻¹.toEuclideanLin
                  (x - posteriorMean A Γ Sₘ x₀ b)⟫ / 2)) := by
          rw [hdet, hexp]
    _ = ((2 * π) ^ (-(Fintype.card (Fin m) : ℝ) / 2) *
          (A * Γ * Aᵀ + Sₘ).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪b - A.toEuclideanLin x₀,
            (A * Γ * Aᵀ + Sₘ)⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)⟫ / 2)) *
        ((2 * π) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
          (posteriorCov A Γ Sₘ).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪x - posteriorMean A Γ Sₘ x₀ b,
            (posteriorCov A Γ Sₘ)⁻¹.toEuclideanLin
              (x - posteriorMean A Γ Sₘ x₀ b)⟫ / 2)) := by
          rw [Real.exp_add]; ring

end CompletionAndDensity

end

end Papers.arxiv_2502_05703
