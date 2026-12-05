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

public import Papers.arxiv_2502_05703.StandardNormalRto

import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# General Covariance Whitening for Linear-Gaussian Inverse Problems

This module formalizes the first part of Section 3 ("Priors and linear transformations",
`\label{sec:qr}`, lines 624–636) of Daniela Calvetti and Erkki Somersalo, *Subspace Splitting
Fast Sampling from Gaussian Posterior Distributions of Linear Inverse Problems*
(`arXiv:2502.05703v1`, 2025):

1. **Affine whitening transforms**: `whitenedMatrix` (`S * A * L⁻¹`), `whitenedObs`
   (`S (b - A x₀)`), `whitenedState` (`L (x - x₀)`), and `unwhitenedState` (`x₀ + L⁻¹ x'`),
   with round-trip inversion identities.
2. **Algebraic posterior & RTO reduction**: `posteriorPrecision_eq_whitened`,
   `posteriorCov_eq_whitened`, `posteriorMean_eq_whitened`, `mapObjective_rto_eq_whitened`,
   `mapObjective_eq_whitened`, and `posteriorMean_rto_eq_whitened`.
3. **Probabilistic whitening & unwhitening**: `hasLaw_toEuclideanLin_of_inv_eq_transpose_mul`,
   `indepFun_whitened_noise_prior`, `hasLaw_whitened_stdRtoSample`, and
   `hasLaw_unwhitened_stdRtoSample`.
4. **Concrete non-diagonal `2 × 2` whitening witness**:
   `exists_covarianceWhitening_fin_two_witness`.

## Main declarations

* `Papers.«arxiv-2502.05703».{whitenedMatrix, whitenedObs, whitenedState, unwhitenedState}`
* `Papers.«arxiv-2502.05703».{posteriorPrecision_eq_whitened, posteriorCov_eq_whitened,
  posteriorMean_eq_whitened, mapObjective_rto_eq_whitened, mapObjective_eq_whitened,
  posteriorMean_rto_eq_whitened}`
* `Papers.«arxiv-2502.05703».{hasLaw_toEuclideanLin_of_inv_eq_transpose_mul,
  indepFun_whitened_noise_prior, hasLaw_whitened_stdRtoSample, hasLaw_unwhitened_stdRtoSample}`
* `Papers.«arxiv-2502.05703».exists_covarianceWhitening_fin_two_witness`

## Source correspondence

Corresponds to Section 3 (`\label{sec:qr}`, lines 624–636) of
`FastGaussianSampler.tex` (`arXiv:2502.05703v1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace Real

namespace Papers.arxiv_2502_05703

/-! ### 1. General Gaussian covariance whitening definitions -/

section WhiteningDefs

variable {m n : ℕ}

/-- The whitened forward operator `S * A * L⁻¹` associated with precision factorizations
`Γ⁻¹ = Lᵀ * L` and `Sₘ⁻¹ = Sᵀ * S`. -/
def whitenedMatrix (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin n) ℝ := S * A * L⁻¹

/-- Definitional formula for `whitenedMatrix`. -/
theorem whitenedMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) : whitenedMatrix A L S = S * A * L⁻¹ := rfl

/-- When both whitening factors are identities, `whitenedMatrix` reduces to `A`. -/
@[simp, grind =]
theorem whitenedMatrix_one (A : Matrix (Fin m) (Fin n) ℝ) :
    whitenedMatrix A (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) = A := by
  simp [whitenedMatrix]

/-- Whitening the zero forward operator yields the zero matrix. -/
@[simp, grind =]
theorem whitenedMatrix_zero (L : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin m) (Fin m) ℝ) :
    whitenedMatrix (0 : Matrix (Fin m) (Fin n) ℝ) L S = 0 := by simp [whitenedMatrix]

/-- The whitened observation vector `S (b - A x₀)` centered at the prior mean `x₀`. -/
def whitenedObs (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := S.toEuclideanLin (b - A.toEuclideanLin x₀)

/-- Definitional formula for `whitenedObs`. -/
theorem whitenedObs_def (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    whitenedObs A S x₀ b = S.toEuclideanLin (b - A.toEuclideanLin x₀) := rfl

/-- With `S = 1` and `x₀ = 0`, `whitenedObs` equals `b`. -/
@[simp, grind =]
theorem whitenedObs_zero_one (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    whitenedObs A (1 : Matrix (Fin m) (Fin m) ℝ) 0 b = b := by simp [whitenedObs]

/-- For exact data `b = A x₀`, `whitenedObs` vanishes. -/
@[simp, grind =]
theorem whitenedObs_self (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    whitenedObs A S x₀ (A.toEuclideanLin x₀) = 0 := by simp [whitenedObs]

/-- For the zero forward operator, `whitenedObs` equals `S b`. -/
@[simp, grind =]
theorem whitenedObs_zero_left (S : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    whitenedObs (0 : Matrix (Fin m) (Fin n) ℝ) S x₀ b = S.toEuclideanLin b := by
  simp [whitenedObs]

/-- Perturbing `b` by `η` shifts `whitenedObs` by `S η`. -/
theorem whitenedObs_add_right (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b η : EuclideanSpace ℝ (Fin m)) :
    whitenedObs A S x₀ (b + η) = whitenedObs A S x₀ b + S.toEuclideanLin η := by
  simp only [whitenedObs_def, add_sub_right_comm, map_add]

/-- The whitened state variable `L (x - x₀)`. -/
def whitenedState (L : Matrix (Fin n) (Fin n) ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := L.toEuclideanLin (x - x₀)

/-- Definitional formula for `whitenedState`. -/
theorem whitenedState_def (L : Matrix (Fin n) (Fin n) ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    whitenedState L x₀ x = L.toEuclideanLin (x - x₀) := rfl

/-- Evaluating `whitenedState` at the prior mean `x₀` gives `0`. -/
@[simp, grind =]
theorem whitenedState_self (L : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    whitenedState L x₀ x₀ = 0 := by simp [whitenedState]

/-- With `L = 1` and `x₀ = 0`, `whitenedState` reduces to the identity. -/
@[simp, grind =]
theorem whitenedState_one_zero (x : EuclideanSpace ℝ (Fin n)) :
    whitenedState (1 : Matrix (Fin n) (Fin n) ℝ) 0 x = x := by simp [whitenedState]

/-- The inverse whitening change of variables `x₀ + L⁻¹ x'`. -/
def unwhitenedState (L : Matrix (Fin n) (Fin n) ℝ) (x₀ x' : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := x₀ + L⁻¹.toEuclideanLin x'

/-- Definitional formula for `unwhitenedState`. -/
theorem unwhitenedState_def (L : Matrix (Fin n) (Fin n) ℝ) (x₀ x' : EuclideanSpace ℝ (Fin n)) :
    unwhitenedState L x₀ x' = x₀ + L⁻¹.toEuclideanLin x' := rfl

/-- Unwhitening `0` returns the prior mean `x₀`. -/
@[simp, grind =]
theorem unwhitenedState_zero (L : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    unwhitenedState L x₀ 0 = x₀ := by simp [unwhitenedState]

/-- With `L = 1` and `x₀ = 0`, `unwhitenedState` reduces to the identity. -/
@[simp, grind =]
theorem unwhitenedState_one_zero (x' : EuclideanSpace ℝ (Fin n)) :
    unwhitenedState (1 : Matrix (Fin n) (Fin n) ℝ) 0 x' = x' := by simp [unwhitenedState]

/-- Round-trip inversion `unwhitenedState L x₀ (whitenedState L x₀ x) = x` when `IsUnit L`. -/
@[simp]
theorem unwhitenedState_whitenedState {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    unwhitenedState L x₀ (whitenedState L x₀ x) = x := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  rw [unwhitenedState_def, whitenedState_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.nonsing_inv_mul L hdet, Matrix.toLpLin_one, LinearMap.id_apply, add_sub_cancel]

/-- Round-trip inversion `whitenedState L x₀ (unwhitenedState L x₀ x') = x'` when `IsUnit L`. -/
@[simp]
theorem whitenedState_unwhitenedState {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsUnit L)
    (x₀ x' : EuclideanSpace ℝ (Fin n)) :
    whitenedState L x₀ (unwhitenedState L x₀ x') = x' := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  rw [whitenedState_def, unwhitenedState_def, add_sub_cancel_left, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv L hdet, Matrix.toLpLin_one,
    LinearMap.id_apply]

end WhiteningDefs

section WhiteningHelpers

private lemma isUnit_transpose_of_isUnit {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsUnit M) : IsUnit Mᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det M).mp hM

private lemma hasLaw_matrix_linear {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (M : Matrix κ ι ℝ)
    (hξ : HasLaw ξ (multivariateGaussian 0 C) P) :
    HasLaw (fun ω ↦ M.toEuclideanLin (ξ ω)) (multivariateGaussian 0 (M * C * Mᵀ)) P := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hC M 0
  rw [map_zero, zero_add] at hmap
  exact (⟨by fun_prop, by simpa only [add_zero] using hmap⟩ :
    HasLaw (fun u ↦ M.toEuclideanLin u) (multivariateGaussian 0 (M * C * Mᵀ))
      (multivariateGaussian 0 C)).fun_comp hξ

private lemma hasLaw_const_add_of_hasLaw_zero {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (μ : EuclideanSpace ℝ ι)
    (hX : HasLaw X (multivariateGaussian 0 C) P) :
    HasLaw (fun ω ↦ μ + X ω) (multivariateGaussian μ C) P := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hC (1 : Matrix ι ι ℝ) μ
  simp only [map_zero, zero_add, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
    Matrix.toLpLin_one, LinearMap.id_apply] at hmap
  exact (⟨by fun_prop, by simpa only [add_comm _ μ] using hmap⟩ :
    HasLaw (fun u ↦ μ + u) (multivariateGaussian μ C) (multivariateGaussian 0 C)).fun_comp hX

end WhiteningHelpers

/-! ### 2. Algebraic reduction to standard normal form -/

section WhiteningAlgebra

variable {m n : ℕ}

/-- **Whitened posterior precision factorization**: when `Γ.PosDef`, `Γ⁻¹ = Lᵀ * L`, and
`Sₘ⁻¹ = Sᵀ * S`, the posterior precision factors as
`Lᵀ * ((whitenedMatrix A L S)ᵀ * (whitenedMatrix A L S) + 1) * L`. -/
theorem posteriorPrecision_eq_whitened (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ L : Matrix (Fin n) (Fin n) ℝ} {Sₘ S : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hΓL : Γ⁻¹ = Lᵀ * L) (hSₘS : Sₘ⁻¹ = Sᵀ * S) :
    posteriorPrecision A Γ Sₘ =
      Lᵀ * ((whitenedMatrix A L S)ᵀ * (whitenedMatrix A L S) + 1) * L := by
  have hL : IsUnit L := (cov_eq_inv_mul_inv_transpose_of_inv_eq_transpose_mul hΓ hΓL).1
  have hdetL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hdetLt : IsUnit Lᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det Lᵀ).mp (isUnit_transpose_of_isUnit hL)
  rw [posteriorPrecision_def, whitenedMatrix_def, hΓL, hSₘS, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc
    Aᵀ * (Sᵀ * S) * A + Lᵀ * L
        = Lᵀ * (Lᵀ⁻¹ * Aᵀ * Sᵀ * S * A * L⁻¹) * L + Lᵀ * 1 * L := by
          simp only [Matrix.mul_assoc, Matrix.mul_one]
          rw [← Matrix.mul_assoc Lᵀ Lᵀ⁻¹, Matrix.mul_nonsing_inv _ hdetLt, Matrix.one_mul,
            Matrix.nonsing_inv_mul _ hdetL, Matrix.mul_one]
    _ = Lᵀ * (Lᵀ⁻¹ * (Aᵀ * Sᵀ) * (S * A * L⁻¹) + 1) * L := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- **Whitened posterior covariance factorization**: when `Γ.PosDef`, `Γ⁻¹ = Lᵀ * L`, and
`Sₘ⁻¹ = Sᵀ * S`,
`posteriorCov A Γ Sₘ = L⁻¹ * stdPosteriorCov (whitenedMatrix A L S) * (L⁻¹)ᵀ`. -/
theorem posteriorCov_eq_whitened (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ L : Matrix (Fin n) (Fin n) ℝ} {Sₘ S : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hΓL : Γ⁻¹ = Lᵀ * L) (hSₘS : Sₘ⁻¹ = Sᵀ * S) :
    posteriorCov A Γ Sₘ = L⁻¹ * stdPosteriorCov (whitenedMatrix A L S) * (L⁻¹)ᵀ := by
  have hL : IsUnit L := (cov_eq_inv_mul_inv_transpose_of_inv_eq_transpose_mul hΓ hΓL).1
  have hdetL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hdetLt : IsUnit Lᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det Lᵀ).mp (isUnit_transpose_of_isUnit hL)
  let A' := whitenedMatrix A L S
  have hstd : (A'ᵀ * A' + 1).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_conjTranspose_mul_self_add_smul_one A' one_pos
  have hdetM : IsUnit (A'ᵀ * A' + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hstd.isUnit
  rw [posteriorCov_def, posteriorPrecision_eq_whitened A hΓ hΓL hSₘS, stdPosteriorCov_def]
  refine Matrix.inv_eq_right_inv ?_
  calc
    (Lᵀ * (A'ᵀ * A' + 1) * L) * (L⁻¹ * (A'ᵀ * A' + 1)⁻¹ * (L⁻¹)ᵀ)
        = Lᵀ * (A'ᵀ * A' + 1) * (L * L⁻¹) * (A'ᵀ * A' + 1)⁻¹ * Lᵀ⁻¹ := by
          rw [Matrix.transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
    _ = Lᵀ * ((A'ᵀ * A' + 1) * (A'ᵀ * A' + 1)⁻¹) * Lᵀ⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hdetL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Lᵀ * Lᵀ⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdetM, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ hdetLt

/-- **Whitened posterior mean formula**:
`posteriorMean A Γ Sₘ x₀ b = x₀ + L⁻¹ (stdPosteriorMean A' b')` where `A' = whitenedMatrix A L S`
and `b' = whitenedObs A S x₀ b`. -/
theorem posteriorMean_eq_whitened (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ L : Matrix (Fin n) (Fin n) ℝ} {Sₘ S : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hΓL : Γ⁻¹ = Lᵀ * L) (hSₘS : Sₘ⁻¹ = Sᵀ * S)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    posteriorMean A Γ Sₘ x₀ b =
      x₀ + L⁻¹.toEuclideanLin
        (stdPosteriorMean (whitenedMatrix A L S) (whitenedObs A S x₀ b)) := by
  let A' := whitenedMatrix A L S
  have hPpos : (posteriorPrecision A Γ Sₘ).PosDef := by
    rw [posteriorPrecision_def, hSₘS]
    have hSA : (Aᵀ * (Sᵀ * S) * A).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.mul_assoc] using Matrix.posSemidef_conjTranspose_mul_self (S * A)
    exact Matrix.PosDef.posSemidef_add hSA hΓ.inv
  have hCP : posteriorCov A Γ Sₘ * posteriorPrecision A Γ Sₘ = 1 := by
    rw [posteriorCov_def]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPpos.isUnit)
  have hrhs : Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin b) + Γ⁻¹.toEuclideanLin x₀ =
      Aᵀ.toEuclideanLin (Sₘ⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)) +
        (posteriorPrecision A Γ Sₘ).toEuclideanLin x₀ := by
    simp only [posteriorPrecision_def, map_sub, map_add, LinearMap.add_apply,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc]
    abel
  have hCx :
      (posteriorCov A Γ Sₘ).toEuclideanLin ((posteriorPrecision A Γ Sₘ).toEuclideanLin x₀) =
        x₀ := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hCP, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hmat : posteriorCov A Γ Sₘ * Aᵀ * Sₘ⁻¹ =
      L⁻¹ * stdPosteriorCov (whitenedMatrix A L S) * (whitenedMatrix A L S)ᵀ * S := by
    change posteriorCov A Γ Sₘ * Aᵀ * Sₘ⁻¹ = L⁻¹ * stdPosteriorCov A' * A'ᵀ * S
    rw [posteriorCov_eq_whitened A hΓ hΓL hSₘS, hSₘS]
    have hAt : A'ᵀ = (L⁻¹)ᵀ * Aᵀ * Sᵀ := by
      simp [A', whitenedMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]
    calc
      L⁻¹ * stdPosteriorCov A' * (L⁻¹)ᵀ * Aᵀ * (Sᵀ * S)
          = L⁻¹ * stdPosteriorCov A' * ((L⁻¹)ᵀ * Aᵀ * Sᵀ) * S := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * stdPosteriorCov A' * A'ᵀ * S := by rw [← hAt]
  rw [posteriorMean_def, hrhs, map_add, hCx, add_comm _ x₀]
  congr 1
  rw [stdPosteriorMean_def, whitenedObs_def]
  simp only [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc, hmat]

/-- **Whitened MAP objective under perturbations**:
`mapObjective A Γ Sₘ (x₀ + ν) (b + η) x = ‖b' + S η - A' (L (x - x₀))‖² + ‖L (x - x₀) - L ν‖²`. -/
theorem mapObjective_rto_eq_whitened (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ L : Matrix (Fin n) (Fin n) ℝ} {Sₘ S : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hΓL : Γ⁻¹ = Lᵀ * L) (hSₘS : Sₘ⁻¹ = Sᵀ * S)
    (x₀ ν : EuclideanSpace ℝ (Fin n)) (b η : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    mapObjective A Γ Sₘ (x₀ + ν) (b + η) x =
      ‖whitenedObs A S x₀ b + S.toEuclideanLin η -
          (whitenedMatrix A L S).toEuclideanLin (L.toEuclideanLin (x - x₀))‖ ^ 2 +
        ‖L.toEuclideanLin (x - x₀) - L.toEuclideanLin ν‖ ^ 2 := by
  have hL : IsUnit L := (cov_eq_inv_mul_inv_transpose_of_inv_eq_transpose_mul hΓ hΓL).1
  have hdetL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hnorm_sq {k : ℕ} (G M : Matrix (Fin k) (Fin k) ℝ) (hMG : M⁻¹ = Gᵀ * G)
      (z : EuclideanSpace ℝ (Fin k)) : mahalanobisSq M z = ‖G.toEuclideanLin z‖ ^ 2 := by
    have hq := Matrix.inner_toEuclideanLin_toEuclideanLin G 1 z
    simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hq
    rw [mahalanobisSq_def, hMG, ← real_inner_self_eq_norm_sq, hq]
  have hres : S.toEuclideanLin (b + η - A.toEuclideanLin x) =
      whitenedObs A S x₀ b + S.toEuclideanLin η -
        (whitenedMatrix A L S).toEuclideanLin (L.toEuclideanLin (x - x₀)) := by
    have hAx : (whitenedMatrix A L S).toEuclideanLin (L.toEuclideanLin (x - x₀)) =
        S.toEuclideanLin (A.toEuclideanLin (x - x₀)) := by
      rw [whitenedMatrix_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul L hdetL, Matrix.mul_one]
      simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hAx, whitenedObs_def]; simp only [map_add, map_sub]; abel
  have hprior : L.toEuclideanLin (x - (x₀ + ν)) =
      L.toEuclideanLin (x - x₀) - L.toEuclideanLin ν := by
    rw [← map_sub]; congr 1; abel
  rw [mapObjective_def, hnorm_sq S Sₘ hSₘS, hnorm_sq L Γ hΓL, hres, hprior]

/-- Unperturbed whitened MAP objective (`ν = 0`, `η = 0`):
`mapObjective A Γ Sₘ x₀ b x = ‖whitenedObs A S x₀ b - A' (L (x - x₀))‖² + ‖L (x - x₀)‖²`. -/
theorem mapObjective_eq_whitened (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ L : Matrix (Fin n) (Fin n) ℝ} {Sₘ S : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hΓL : Γ⁻¹ = Lᵀ * L) (hSₘS : Sₘ⁻¹ = Sᵀ * S)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    mapObjective A Γ Sₘ x₀ b x =
      ‖whitenedObs A S x₀ b -
          (whitenedMatrix A L S).toEuclideanLin (L.toEuclideanLin (x - x₀))‖ ^ 2 +
        ‖L.toEuclideanLin (x - x₀)‖ ^ 2 := by
  simpa using mapObjective_rto_eq_whitened A hΓ hΓL hSₘS x₀ 0 b 0 x

/-- **Exact RTO transport under whitening**: the perturbed general MAP minimizer equals
`x₀ + L⁻¹ (stdPosteriorMean A' (b' + S η) + stdPosteriorCov A' (L ν))`. -/
theorem posteriorMean_rto_eq_whitened (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ L : Matrix (Fin n) (Fin n) ℝ} {Sₘ S : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hΓL : Γ⁻¹ = Lᵀ * L) (hSₘS : Sₘ⁻¹ = Sᵀ * S)
    (x₀ ν : EuclideanSpace ℝ (Fin n)) (b η : EuclideanSpace ℝ (Fin m)) :
    posteriorMean A Γ Sₘ (x₀ + ν) (b + η) =
      x₀ + L⁻¹.toEuclideanLin
        (stdPosteriorMean (whitenedMatrix A L S) (whitenedObs A S x₀ b + S.toEuclideanLin η) +
          (stdPosteriorCov (whitenedMatrix A L S)).toEuclideanLin (L.toEuclideanLin ν)) := by
  have hL : IsUnit L := (cov_eq_inv_mul_inv_transpose_of_inv_eq_transpose_mul hΓ hΓL).1
  have hdetL : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  let A' := whitenedMatrix A L S
  let b' := whitenedObs A S x₀ b
  have hstd : (A'ᵀ * A' + 1).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_conjTranspose_mul_self_add_smul_one A' one_pos
  have hdetM : IsUnit (A'ᵀ * A' + 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hstd.isUnit
  have hobs : whitenedObs A S (x₀ + ν) (b + η) =
      (b' + S.toEuclideanLin η) - A'.toEuclideanLin (L.toEuclideanLin ν) := by
    have hAL : A'.toEuclideanLin (L.toEuclideanLin ν) = S.toEuclideanLin (A.toEuclideanLin ν) := by
      dsimp only [A']
      rw [whitenedMatrix_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul L hdetL, Matrix.mul_one]
      simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    dsimp only [b']
    rw [hAL, whitenedObs_def, whitenedObs_def]; simp only [map_add, map_sub]; abel
  have hν_eq : ν = L⁻¹.toEuclideanLin (L.toEuclideanLin ν) := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul L hdetL,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hshift : L.toEuclideanLin ν + stdPosteriorMean A' (whitenedObs A S (x₀ + ν) (b + η)) =
      stdPosteriorMean A' (b' + S.toEuclideanLin η) +
        (stdPosteriorCov A').toEuclideanLin (L.toEuclideanLin ν) := by
    have hcancel : (stdPosteriorCov A').toEuclideanLin
        ((A'ᵀ * A' + 1).toEuclideanLin (L.toEuclideanLin ν)) = L.toEuclideanLin ν := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, stdPosteriorCov_def,
        Matrix.nonsing_inv_mul _ hdetM, Matrix.toLpLin_one, LinearMap.id_apply]
    have hmean_sub : stdPosteriorMean A'
        ((b' + S.toEuclideanLin η) - A'.toEuclideanLin (L.toEuclideanLin ν)) =
        stdPosteriorMean A' (b' + S.toEuclideanLin η) -
          (stdPosteriorCov A').toEuclideanLin ((A'ᵀ * A').toEuclideanLin (L.toEuclideanLin ν)) := by
      simp only [stdPosteriorMean_def, map_sub, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, Matrix.mul_assoc]
    rw [hobs, hmean_sub]
    conv_lhs => enter [1]; rw [← hcancel]
    have hsplit : (stdPosteriorCov A').toEuclideanLin ((A'ᵀ * A' + 1).toEuclideanLin
        (L.toEuclideanLin ν)) =
        (stdPosteriorCov A').toEuclideanLin ((A'ᵀ * A').toEuclideanLin (L.toEuclideanLin ν)) +
          (stdPosteriorCov A').toEuclideanLin (L.toEuclideanLin ν) := by simp [map_add]
    rw [hsplit]; abel
  rw [posteriorMean_eq_whitened A hΓ hΓL hSₘS (x₀ + ν) (b + η)]
  calc
    (x₀ + ν) + L⁻¹.toEuclideanLin (stdPosteriorMean A' (whitenedObs A S (x₀ + ν) (b + η)))
        = x₀ + (L⁻¹.toEuclideanLin (L.toEuclideanLin ν) +
            L⁻¹.toEuclideanLin (stdPosteriorMean A' (whitenedObs A S (x₀ + ν) (b + η)))) := by
          conv_lhs => enter [1, 2]; rw [hν_eq]
          abel
    _ = x₀ + L⁻¹.toEuclideanLin
          (L.toEuclideanLin ν + stdPosteriorMean A' (whitenedObs A S (x₀ + ν) (b + η))) := by
          rw [map_add]
    _ = x₀ + L⁻¹.toEuclideanLin (stdPosteriorMean A' (b' + S.toEuclideanLin η) +
          (stdPosteriorCov A').toEuclideanLin (L.toEuclideanLin ν)) := by rw [hshift]

end WhiteningAlgebra

/-! ### 3. Probabilistic whitening and unwhitening of RTO samples -/

section WhiteningProbability

variable {m n : ℕ}

/-- **Probabilistic whitening of a centered Gaussian**: if `ξ ~ N(0, C)` with `C.PosDef` and
`C⁻¹ = Gᵀ * G`, then `G ξ ~ N(0, I)`. -/
theorem hasLaw_toEuclideanLin_of_inv_eq_transpose_mul
    {k : ℕ} {C G : Matrix (Fin k) (Fin k) ℝ} (hC : C.PosDef) (hCG : C⁻¹ = Gᵀ * G)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin k)}
    (hξ : HasLaw ξ (multivariateGaussian 0 C) P) :
    HasLaw (fun ω ↦ G.toEuclideanLin (ξ ω)) (multivariateGaussian 0 1) P := by
  obtain ⟨hG, hCeq⟩ := cov_eq_inv_mul_inv_transpose_of_inv_eq_transpose_mul hC hCG
  have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hdetGt : IsUnit Gᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det Gᵀ).mp (isUnit_transpose_of_isUnit hG)
  have hcov : G * C * Gᵀ = 1 := by
    calc
      G * C * Gᵀ = (G * G⁻¹) * (Gᵀ⁻¹ * Gᵀ) := by
          rw [hCeq, Matrix.transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv G hdetG, Matrix.nonsing_inv_mul Gᵀ hdetGt, Matrix.mul_one]
  simpa [hcov] using hasLaw_matrix_linear hC.posSemidef G hξ

/-- Independence is preserved under linear whitening transformations `S` and `L`. -/
theorem indepFun_whitened_noise_prior
    (S : Matrix (Fin m) (Fin m) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin m)} {ν : Ω → EuclideanSpace ℝ (Fin n)}
    (hην : IndepFun η ν P) :
    IndepFun (fun ω ↦ S.toEuclideanLin (η ω)) (fun ω ↦ L.toEuclideanLin (ν ω)) P :=
  hην.comp (by fun_prop) (by fun_prop)

/-- **Whitened standard-normal RTO posterior law**: the whitened RTO sampler has law
`N(stdPosteriorMean A' b', stdPosteriorCov A')`. -/
theorem hasLaw_whitened_stdRtoSample (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ L : Matrix (Fin n) (Fin n) ℝ} {Sₘ S : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hSₘ : Sₘ.PosDef) (hΓL : Γ⁻¹ = Lᵀ * L) (hSₘS : Sₘ⁻¹ = Sᵀ * S)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin m)} {ν : Ω → EuclideanSpace ℝ (Fin n)}
    (hην : IndepFun η ν P)
    (hη : HasLaw η (multivariateGaussian 0 Sₘ) P)
    (hν : HasLaw ν (multivariateGaussian 0 Γ) P) :
    HasLaw
      (fun ω ↦ stdPosteriorMean (whitenedMatrix A L S)
        (whitenedObs A S x₀ b + S.toEuclideanLin (η ω)) +
        (stdPosteriorCov (whitenedMatrix A L S)).toEuclideanLin (L.toEuclideanLin (ν ω)))
      (multivariateGaussian (stdPosteriorMean (whitenedMatrix A L S) (whitenedObs A S x₀ b))
        (stdPosteriorCov (whitenedMatrix A L S))) P :=
  hasLaw_stdRtoSample (whitenedMatrix A L S) (whitenedObs A S x₀ b)
    (indepFun_whitened_noise_prior S L hην)
    (hasLaw_toEuclideanLin_of_inv_eq_transpose_mul hSₘ hSₘS hη)
    (hasLaw_toEuclideanLin_of_inv_eq_transpose_mul hΓ hΓL hν)

/-- **Unwhitening recovers the exact posterior law**: mapping the whitened standard-normal RTO
sampler back via `x₀ + L⁻¹ x'` produces a sample from
`N(posteriorMean A Γ Sₘ x₀ b, posteriorCov A Γ Sₘ)`. -/
theorem hasLaw_unwhitened_stdRtoSample (A : Matrix (Fin m) (Fin n) ℝ)
    {Γ L : Matrix (Fin n) (Fin n) ℝ} {Sₘ S : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (hSₘ : Sₘ.PosDef) (hΓL : Γ⁻¹ = Lᵀ * L) (hSₘS : Sₘ⁻¹ = Sᵀ * S)
    (x₀ : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin m)} {ν : Ω → EuclideanSpace ℝ (Fin n)}
    (hην : IndepFun η ν P)
    (hη : HasLaw η (multivariateGaussian 0 Sₘ) P)
    (hν : HasLaw ν (multivariateGaussian 0 Γ) P) :
    HasLaw
      (fun ω ↦ x₀ + L⁻¹.toEuclideanLin
        (stdPosteriorMean (whitenedMatrix A L S) (whitenedObs A S x₀ b + S.toEuclideanLin (η ω)) +
          (stdPosteriorCov (whitenedMatrix A L S)).toEuclideanLin (L.toEuclideanLin (ν ω))))
      (multivariateGaussian (posteriorMean A Γ Sₘ x₀ b) (posteriorCov A Γ Sₘ)) P := by
  have hw := hasLaw_whitened_stdRtoSample A hΓ hSₘ hΓL hSₘS x₀ b hην hη hν
  have hcov_psd := (posDef_stdPosteriorCov (whitenedMatrix A L S)).posSemidef
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (stdPosteriorMean (whitenedMatrix A L S) (whitenedObs A S x₀ b)) hcov_psd L⁻¹ x₀
  rw [add_comm _ x₀, ← posteriorMean_eq_whitened A hΓ hΓL hSₘS x₀ b,
    ← posteriorCov_eq_whitened A hΓ hΓL hSₘS] at hmap
  have hback : HasLaw (fun x' ↦ x₀ + L⁻¹.toEuclideanLin x')
      (multivariateGaussian (posteriorMean A Γ Sₘ x₀ b) (posteriorCov A Γ Sₘ))
      (multivariateGaussian (stdPosteriorMean (whitenedMatrix A L S) (whitenedObs A S x₀ b))
        (stdPosteriorCov (whitenedMatrix A L S))) :=
    ⟨by fun_prop, by simpa only [add_comm x₀] using hmap⟩
  exact hback.fun_comp hw

end WhiteningProbability

/-! ### 4. Concrete non-diagonal `2 × 2` whitening witness -/

section Witness

private lemma posDef_and_inv_eq_of_mul_transpose_mul_eq_one {k : ℕ}
    {M G : Matrix (Fin k) (Fin k) ℝ} (hG : G.det ≠ 0) (hMG : M * (Gᵀ * G) = 1) :
    M.PosDef ∧ M⁻¹ = Gᵀ * G := by
  have hGu : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hG)
  have hGpsd : (Gᵀ * G).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self G
  have hGunit : IsUnit (Gᵀ * G) := (isUnit_transpose_of_isUnit hGu).mul hGu
  have hGpos : (Gᵀ * G).PosDef := hGpsd.posDef_iff_isUnit.mpr hGunit
  have hdetG : IsUnit (Gᵀ * G).det := (Matrix.isUnit_iff_isUnit_det _).mp hGunit
  have hMeq : M = (Gᵀ * G)⁻¹ := by
    calc
      M = M * ((Gᵀ * G) * (Gᵀ * G)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdetG, Matrix.mul_one]
      _ = (M * (Gᵀ * G)) * (Gᵀ * G)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (Gᵀ * G)⁻¹ := by rw [hMG, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · rw [hMeq]; exact hGpos.inv
  · rw [hMeq, Matrix.nonsing_inv_nonsing_inv _ hdetG]

/-- **Concrete `2 × 2` non-diagonal covariance whitening witness**: verifies `Γ₁ 0 1 ≠ 0`,
`Sₘ₁ ≠ 1`, `Γ₁.PosDef`, `Sₘ₁.PosDef`, `Γ₁⁻¹ = L₁ᵀ * L₁`, `Sₘ₁⁻¹ = S₁ᵀ * S₁`, whitened posterior
covariance and mean identities, and exact unwhitened RTO posterior `HasLaw`. -/
theorem exists_covarianceWhitening_fin_two_witness :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
    let L₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    let Γ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 1]]
    let Sₘ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 2]]
    let x₀₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let b₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let P₁ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      (multivariateGaussian 0 Sₘ₁).prod (multivariateGaussian 0 Γ₁)
    Γ₁ 0 1 ≠ 0 ∧ Sₘ₁ ≠ 1 ∧ Γ₁.PosDef ∧ Sₘ₁.PosDef ∧
      Γ₁⁻¹ = L₁ᵀ * L₁ ∧ Sₘ₁⁻¹ = S₁ᵀ * S₁ ∧
      posteriorCov A₁ Γ₁ Sₘ₁ = L₁⁻¹ * stdPosteriorCov (whitenedMatrix A₁ L₁ S₁) * (L₁⁻¹)ᵀ ∧
      posteriorMean A₁ Γ₁ Sₘ₁ x₀₁ b₁ =
        x₀₁ + L₁⁻¹.toEuclideanLin
          (stdPosteriorMean (whitenedMatrix A₁ L₁ S₁) (whitenedObs A₁ S₁ x₀₁ b₁)) ∧
      HasLaw
        (fun ω ↦ x₀₁ + L₁⁻¹.toEuclideanLin
          (stdPosteriorMean (whitenedMatrix A₁ L₁ S₁)
              (whitenedObs A₁ S₁ x₀₁ b₁ + S₁.toEuclideanLin ω.1) +
            (stdPosteriorCov (whitenedMatrix A₁ L₁ S₁)).toEuclideanLin (L₁.toEuclideanLin ω.2)))
        (multivariateGaussian (posteriorMean A₁ Γ₁ Sₘ₁ x₀₁ b₁) (posteriorCov A₁ Γ₁ Sₘ₁)) P₁ := by
  intro A₁ L₁ S₁ Γ₁ Sₘ₁ x₀₁ b₁ P₁
  have hΓ01 : Γ₁ 0 1 ≠ 0 := by simp [Γ₁]
  have hSₘ1_ne : Sₘ₁ ≠ 1 := fun h ↦ by simpa [Sₘ₁] using congrFun (congrFun h 0) 1
  have hL₁_det : L₁.det ≠ 0 := by simp [L₁, Matrix.det_fin_two]
  have hS₁_det : S₁.det ≠ 0 := by simp [S₁, Matrix.det_fin_two]
  have hΓ₁_mul : Γ₁ * (L₁ᵀ * L₁) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Γ₁, L₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hSₘ₁_mul : Sₘ₁ * (S₁ᵀ * S₁) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Sₘ₁, S₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hΓ₁_pos, hΓ₁L₁⟩ := posDef_and_inv_eq_of_mul_transpose_mul_eq_one hL₁_det hΓ₁_mul
  obtain ⟨hSₘ₁_pos, hSₘ₁S₁⟩ := posDef_and_inv_eq_of_mul_transpose_mul_eq_one hS₁_det hSₘ₁_mul
  have hind₁ : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _)
      Prod.snd P₁ := indepFun_prod measurable_id measurable_id
  have hη₁ : HasLaw (Prod.fst : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _)
      (multivariateGaussian 0 Sₘ₁) P₁ := measurePreserving_fst.hasLaw
  have hν₁ : HasLaw (Prod.snd : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → _)
      (multivariateGaussian 0 Γ₁) P₁ := measurePreserving_snd.hasLaw
  exact ⟨hΓ01, hSₘ1_ne, hΓ₁_pos, hSₘ₁_pos, hΓ₁L₁, hSₘ₁S₁,
    posteriorCov_eq_whitened A₁ hΓ₁_pos hΓ₁L₁ hSₘ₁S₁,
    posteriorMean_eq_whitened A₁ hΓ₁_pos hΓ₁L₁ hSₘ₁S₁ x₀₁ b₁,
    hasLaw_unwhitened_stdRtoSample A₁ hΓ₁_pos hSₘ₁_pos hΓ₁L₁ hSₘ₁S₁ x₀₁ b₁ hind₁ hη₁ hν₁⟩

end Witness

end Papers.arxiv_2502_05703

end
