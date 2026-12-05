module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Terhag, Philipp Knechtges, Achim
   Basermann, Anja Bach, Darius Gerlach, Jens Tank, Raúl Tempone, "Sparse Bayesian Learning for
   Label Efficiency in Cardiac Real-Time MRI", arXiv:2503.21443 (v1),
   https://arxiv.org/abs/2503.21443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.MatrixNormal.PDF
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Bayesian Learning Linear Model, Transfer Matrix, and Prior/Likelihood

Formalization of the real-valued harmonic linear observation model, Fourier transfer matrix,
phase-invariant Gaussian prior covariance, and Gaussian likelihood from Section 2.1 and
Section 2.2 of Terhag, Knechtges, Basermann, Bach, Gerlach, Tank, and Tempone,
"Sparse Bayesian Learning for Label Efficiency in Cardiac Real-Time MRI" (`arXiv:2503.21443v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.21443».timeGrid`, `Papers.«arxiv-2503.21443».timeGrid_apply`,
  `Papers.«arxiv-2503.21443».timeGrid_injective`: equidistant acquisition time grid
  `t_k = t₀ + k * Δt` and its injectivity when `Δt ≠ 0`.
* `Papers.«arxiv-2503.21443».freqGrid`, `Papers.«arxiv-2503.21443».freqGrid_apply`: positive
  harmonic frequency grid `f_m = (m + 1) * Δf`.
* `Papers.«arxiv-2503.21443».cosColIdx`, `Papers.«arxiv-2503.21443».sinColIdx`,
  `Papers.«arxiv-2503.21443».sum_fin_two_mul_add_one`,
  `Papers.«arxiv-2503.21443».prod_fin_two_mul_add_one`: column index embeddings for cosine and
  sine components in `Fin (2 * M + 1)` and sum/product splitting over DC, cosine, and sine
  blocks.
* `Papers.«arxiv-2503.21443».transferMatrix`, `Papers.«arxiv-2503.21443».transferMatrix_def`,
  `Papers.«arxiv-2503.21443».transferMatrix_apply_zero`,
  `Papers.«arxiv-2503.21443».transferMatrix_apply_cosColIdx`,
  `Papers.«arxiv-2503.21443».transferMatrix_apply_sinColIdx`,
  `Papers.«arxiv-2503.21443».complex_exp_eq_transferMatrix`,
  `Papers.«arxiv-2503.21443».transferMatrix_row_ne_zero`: real Fourier transfer matrix
  `A = [1_N, Re(B), Im(B)]` with `B_{k,m} = exp (-i * 2 * π * f_m * t_k)` and row nonvanishing.
* `Papers.«arxiv-2503.21443».priorVec`, `Papers.«arxiv-2503.21443».priorCov`,
  `Papers.«arxiv-2503.21443».posDef_priorCov`, `Papers.«arxiv-2503.21443».inv_priorCov_eq`,
  `Papers.«arxiv-2503.21443».det_priorCov_eq`: augmented hyperparameter variance vector
  `γ = [α₀, α₁, ..., α_M, α₁, ..., α_M]` and diagonal covariance `Γ = diag(γ)`.
* `Papers.«arxiv-2503.21443».sblLikelihood`, `Papers.«arxiv-2503.21443».sblLikelihood_eq_frobenius`:
  matrix-normal likelihood `p(Y ∣ X, σ²)` and its Frobenius-norm closed form.
* `Papers.«arxiv-2503.21443».sblPrior`, `Papers.«arxiv-2503.21443».sblPrior_eq_prod`:
  matrix-normal prior `p(X ∣ α)` and its slice-wise univariate Gaussian factorization.

## Source correspondence

* Section 2.1 (`\label{sec:methods}`, `\eqref{eq:lin_model}` of `arXiv:2503.21443v1`): linear
  model `Y = A * X + N` with equidistant time grid `timeGrid`, positive frequency grid `freqGrid`,
  and real transfer matrix `transferMatrix`.
* Section 2.2 (`\eqref{eq:likelihood}` of `arXiv:2503.21443v1`): Gaussian observation likelihood
  `sblLikelihood` and `sblLikelihood_eq_frobenius`.
* Section 2.2 (`\eqref{eq:prior}` of `arXiv:2503.21443v1`): phase-invariant Gaussian prior
  `priorVec`, `priorCov`, `sblPrior`, and `sblPrior_eq_prod` (see `README.md#formalization-notes`
  for row-indexing details).
-/

@[expose] public section

open scoped Matrix
open Real

namespace Papers.arxiv_2503_21443

section Grids

/-- Equidistant acquisition time grid `t_k = t₀ + k * Δt` over `N` frames. -/
def timeGrid (N : ℕ) (t₀ Δt : ℝ) : Fin N → ℝ :=
  fun k ↦ t₀ + (k : ℝ) * Δt

@[simp]
theorem timeGrid_apply (N : ℕ) (t₀ Δt : ℝ) (k : Fin N) :
    timeGrid N t₀ Δt k = t₀ + (k : ℝ) * Δt := rfl

/-- Equidistant time steps are pairwise distinct whenever `Δt ≠ 0`. -/
theorem timeGrid_injective {N : ℕ} {t₀ Δt : ℝ} (hΔ : Δt ≠ 0) :
    Function.Injective (timeGrid N t₀ Δt) := by
  intro k₁ k₂ hk
  simp only [timeGrid_apply] at hk
  have hk' : (k₁ : ℝ) = (k₂ : ℝ) := mul_right_cancel₀ hΔ (add_left_cancel hk)
  exact Fin.ext (Nat.cast_injective hk')

/-- Equidistant positive frequency grid `f_m = (m + 1) * Δf` over `M` nonzero frequencies. -/
def freqGrid (M : ℕ) (Δf : ℝ) : Fin M → ℝ :=
  fun m ↦ ((m : ℝ) + 1) * Δf

@[simp]
theorem freqGrid_apply (M : ℕ) (Δf : ℝ) (m : Fin M) :
    freqGrid M Δf m = ((m : ℝ) + 1) * Δf := rfl

end Grids

section ColumnIndices

/-- Column index in `Fin (2 * M + 1)` corresponding to the cosine term of frequency `m`. -/
def cosColIdx (M : ℕ) (m : Fin M) : Fin (2 * M + 1) :=
  ⟨1 + m.1, by omega⟩

/-- Column index in `Fin (2 * M + 1)` corresponding to the sine term of frequency `m`. -/
def sinColIdx (M : ℕ) (m : Fin M) : Fin (2 * M + 1) :=
  ⟨1 + M + m.1, by omega⟩

@[simp]
theorem val_cosColIdx (M : ℕ) (m : Fin M) : (cosColIdx M m).1 = 1 + m.1 := rfl

@[simp]
theorem val_sinColIdx (M : ℕ) (m : Fin M) : (sinColIdx M m).1 = 1 + M + m.1 := rfl

@[simp]
theorem cosColIdx_ne_zero (M : ℕ) (m : Fin M) : cosColIdx M m ≠ 0 :=
  Fin.ne_of_val_ne (by simp)

@[simp]
theorem sinColIdx_ne_zero (M : ℕ) (m : Fin M) : sinColIdx M m ≠ 0 :=
  Fin.ne_of_val_ne (by simp)

@[simp]
theorem cosColIdx_ne_sinColIdx (M : ℕ) (m₁ m₂ : Fin M) :
    cosColIdx M m₁ ≠ sinColIdx M m₂ :=
  Fin.ne_of_val_ne (by simp; omega)

@[simp]
theorem cosColIdx_injective (M : ℕ) : Function.Injective (cosColIdx M) := by
  intro m₁ m₂ h
  have hv : (cosColIdx M m₁).1 = (cosColIdx M m₂).1 := congrArg Fin.val h
  simp only [val_cosColIdx] at hv
  exact Fin.ext (by omega)

@[simp]
theorem sinColIdx_injective (M : ℕ) : Function.Injective (sinColIdx M) := by
  intro m₁ m₂ h
  have hv : (sinColIdx M m₁).1 = (sinColIdx M m₂).1 := congrArg Fin.val h
  simp only [val_sinColIdx] at hv
  exact Fin.ext (by omega)

/-- Splits a product over `Fin (2 * M + 1)` into index `0`, cosine indices, and sine indices. -/
@[to_additive sum_fin_two_mul_add_one]
theorem prod_fin_two_mul_add_one {α : Type*} [CommMonoid α] (M : ℕ)
    (g : Fin (2 * M + 1) → α) :
    ∏ j : Fin (2 * M + 1), g j =
      g 0 * (∏ m : Fin M, g (cosColIdx M m)) * ∏ m : Fin M, g (sinColIdx M m) := by
  rw [Fin.prod_univ_succ]
  have hcast :
      ∏ j : Fin (2 * M), g j.succ =
        (∏ m : Fin M, g (cosColIdx M m)) * ∏ m : Fin M, g (sinColIdx M m) := by
    rw [← Equiv.prod_comp (finCongr (two_mul M)).symm (fun j : Fin (2 * M) ↦ g j.succ),
      Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun m _ ↦ ?_
      congr 1
      exact Fin.ext (by simp; omega)
    · refine Finset.prod_congr rfl fun m _ ↦ ?_
      congr 1
      exact Fin.ext (by simp; omega)
  rw [hcast, mul_assoc]

end ColumnIndices

section TransferMatrix

/-- Real Fourier transfer matrix `A = [1_N, Re(B), Im(B)]` of size `N × (2 * M + 1)`, where
`B_{k,m} = exp (-i * 2 * π * f_m * t_k)`. -/
noncomputable def transferMatrix {N M : ℕ} (t : Fin N → ℝ) (f : Fin M → ℝ) :
    Matrix (Fin N) (Fin (2 * M + 1)) ℝ :=
  Matrix.of fun k (j : Fin (2 * M + 1)) ↦
    have hj : j.1 < 2 * M + 1 := j.isLt
    if hj0 : j.1 = 0 then 1
    else if h : j.1 ≤ M then
      (Complex.exp (-(Complex.I * (2 * π * (f ⟨j.1 - 1, by omega⟩ : ℂ) * (t k : ℂ))))).re
    else
      (Complex.exp
        (-(Complex.I * (2 * π * (f ⟨j.1 - 1 - M, by omega⟩ : ℂ) * (t k : ℂ))))).im

/-- Defining entry formula for `transferMatrix`. -/
theorem transferMatrix_def {N M : ℕ} (t : Fin N → ℝ) (f : Fin M → ℝ) :
    transferMatrix t f =
      Matrix.of fun k (j : Fin (2 * M + 1)) ↦
        have hj : j.1 < 2 * M + 1 := j.isLt
        if hj0 : j.1 = 0 then 1
        else if h : j.1 ≤ M then
          (Complex.exp (-(Complex.I * (2 * π * (f ⟨j.1 - 1, by omega⟩ : ℂ) * (t k : ℂ))))).re
        else
          (Complex.exp
            (-(Complex.I * (2 * π * (f ⟨j.1 - 1 - M, by omega⟩ : ℂ) * (t k : ℂ))))).im :=
  rfl

@[simp]
theorem transferMatrix_apply_zero {N M : ℕ} (t : Fin N → ℝ) (f : Fin M → ℝ) (k : Fin N) :
    transferMatrix t f k 0 = 1 := by
  rw [transferMatrix_def]
  simp

@[simp]
theorem transferMatrix_apply_cosColIdx {N M : ℕ} (t : Fin N → ℝ) (f : Fin M → ℝ)
    (k : Fin N) (m : Fin M) :
    transferMatrix t f k (cosColIdx M m) = Real.cos (2 * π * f m * t k) := by
  rw [transferMatrix_def, Matrix.of_apply]
  split_ifs with h1 h2
  · simp only [val_cosColIdx] at h1
    omega
  · have hidx : (⟨(cosColIdx M m).1 - 1, by omega⟩ : Fin M) = m := Fin.ext (by simp)
    rw [hidx]
    have hexp :
        -(Complex.I * (2 * π * (f m : ℂ) * (t k : ℂ))) =
          ((-(2 * π * f m * t k) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · simp only [val_cosColIdx] at h2
    omega

@[simp]
theorem transferMatrix_apply_sinColIdx {N M : ℕ} (t : Fin N → ℝ) (f : Fin M → ℝ)
    (k : Fin N) (m : Fin M) :
    transferMatrix t f k (sinColIdx M m) = -Real.sin (2 * π * f m * t k) := by
  rw [transferMatrix_def, Matrix.of_apply]
  split_ifs with h1 h2
  · simp only [val_sinColIdx] at h1
    omega
  · simp only [val_sinColIdx] at h2
    omega
  · dsimp only
    have hidx : (⟨(sinColIdx M m).1 - 1 - M, by omega⟩ : Fin M) = m :=
      Fin.ext (by simp; omega)
    rw [hidx]
    have hexp :
        -(Complex.I * (2 * π * (f m : ℂ) * (t k : ℂ))) =
          ((-(2 * π * f m * t k) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- Reconstructs the complex Fourier entry `exp (-i * 2 * π * f_m * t_k)` from the cosine and
sine columns of `transferMatrix`. -/
theorem complex_exp_eq_transferMatrix {N M : ℕ} (t : Fin N → ℝ) (f : Fin M → ℝ)
    (k : Fin N) (m : Fin M) :
    Complex.exp (-(Complex.I * (2 * π * (f m : ℂ) * (t k : ℂ)))) =
      (transferMatrix t f k (cosColIdx M m) : ℂ) +
        Complex.I * (transferMatrix t f k (sinColIdx M m) : ℂ) := by
  rw [transferMatrix_apply_cosColIdx, transferMatrix_apply_sinColIdx]
  have hexp :
      -(Complex.I * (2 * π * (f m : ℂ) * (t k : ℂ))) =
        ((-(2 * π * f m * t k) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- Every row of `transferMatrix` is nonzero because its DC entry (column `0`) equals `1`. -/
theorem transferMatrix_row_ne_zero {N M : ℕ} (t : Fin N → ℝ) (f : Fin M → ℝ) (k : Fin N) :
    (fun j ↦ transferMatrix t f k j) ≠ 0 := by
  intro h
  have h0 : transferMatrix t f k 0 = 0 := congr_fun h 0
  rw [transferMatrix_apply_zero] at h0
  exact one_ne_zero h0

end TransferMatrix

section PriorCovariance

/-- Augmented prior variance vector `γ = [α₀, α₁, ..., α_M, α₁, ..., α_M]` in
`ℝ ^ (2 * M + 1)` tying the cosine and sine variances of frequency `m` to `α_{m+1}`. -/
def priorVec {M : ℕ} (α : Fin (M + 1) → ℝ) : Fin (2 * M + 1) → ℝ :=
  fun (j : Fin (2 * M + 1)) ↦
    have hj : j.1 < 2 * M + 1 := j.isLt
    if h : j.1 ≤ M then α ⟨j.1, by omega⟩ else α ⟨j.1 - M, by omega⟩

/-- Defining formula for `priorVec`. -/
theorem priorVec_def {M : ℕ} (α : Fin (M + 1) → ℝ) :
    priorVec α =
      fun (j : Fin (2 * M + 1)) ↦
        have hj : j.1 < 2 * M + 1 := j.isLt
        if h : j.1 ≤ M then α ⟨j.1, by omega⟩ else α ⟨j.1 - M, by omega⟩ :=
  rfl

@[simp]
theorem priorVec_zero {M : ℕ} (α : Fin (M + 1) → ℝ) : priorVec α 0 = α 0 := by
  rw [priorVec_def]
  simp

@[simp]
theorem priorVec_cosColIdx {M : ℕ} (α : Fin (M + 1) → ℝ) (m : Fin M) :
    priorVec α (cosColIdx M m) = α m.succ := by
  rw [priorVec_def]
  dsimp only
  split_ifs with h
  · congr 1
    exact Fin.ext (by simp; omega)
  · simp only [val_cosColIdx] at h
    omega

@[simp]
theorem priorVec_sinColIdx {M : ℕ} (α : Fin (M + 1) → ℝ) (m : Fin M) :
    priorVec α (sinColIdx M m) = α m.succ := by
  rw [priorVec_def]
  dsimp only
  split_ifs with h
  · simp only [val_sinColIdx] at h
    omega
  · congr 1
    exact Fin.ext (by simp; omega)

/-- Positivity of all hyperparameters `α_m` implies positivity of every entry of `priorVec α`. -/
theorem priorVec_pos {M : ℕ} {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (j : Fin (2 * M + 1)) : 0 < priorVec α j := by
  rw [priorVec_def]
  dsimp only
  split_ifs
  · exact hα _
  · exact hα _

/-- Diagonal prior covariance matrix `Γ = diag(γ)` of size `(2 * M + 1) × (2 * M + 1)`. -/
def priorCov {M : ℕ} (α : Fin (M + 1) → ℝ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ :=
  Matrix.diagonal (priorVec α)

/-- Defining formula for `priorCov`. -/
theorem priorCov_def {M : ℕ} (α : Fin (M + 1) → ℝ) :
    priorCov α = Matrix.diagonal (priorVec α) :=
  rfl

/-- When every hyperparameter `α_m` is positive, `priorCov α` is positive definite. -/
theorem posDef_priorCov {M : ℕ} {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) :
    (priorCov α).PosDef := by
  rw [priorCov_def]
  exact Matrix.PosDef.diagonal (priorVec_pos hα)

/-- Entrywise reciprocal formula for `(priorCov α)⁻¹` when every hyperparameter `α_m` is
positive. -/
theorem inv_priorCov_eq {M : ℕ} {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) :
    (priorCov α)⁻¹ = Matrix.diagonal (fun j ↦ (priorVec α j)⁻¹) := by
  rw [priorCov_def]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  have hdiag : (fun j ↦ priorVec α j * (priorVec α j)⁻¹) = fun _ ↦ (1 : ℝ) := by
    funext j
    exact mul_inv_cancel₀ (priorVec_pos hα j).ne'
  rw [hdiag, Matrix.diagonal_one]

/-- Determinant formula `det(Γ) = α₀ * ∏_{m=1}^M α_m²`. -/
theorem det_priorCov_eq {M : ℕ} (α : Fin (M + 1) → ℝ) :
    (priorCov α).det = α 0 * (∏ m : Fin M, α m.succ) ^ 2 := by
  rw [priorCov_def, Matrix.det_diagonal, prod_fin_two_mul_add_one]
  simp only [priorVec_zero, priorVec_cosColIdx, priorVec_sinColIdx]
  ring

end PriorCovariance

section LikelihoodAndPrior

/-- Sparse Bayesian learning Gaussian likelihood density `p(Y ∣ X, σ²)` under `Y = A * X + N`
with independent zero-mean Gaussian noise entries of variance `σ²`. -/
noncomputable def sblLikelihood {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (X : Matrix (Fin (2 * M + 1)) (Fin L) ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) : ℝ :=
  TauCeti.Probability.matrixNormalPDFReal (A * X) ((σ ^ 2) • 1) 1 Y

/-- Defining formula for `sblLikelihood`. -/
theorem sblLikelihood_def {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    (σ : ℝ) (X : Matrix (Fin (2 * M + 1)) (Fin L) ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) :
    sblLikelihood A σ X Y =
      TauCeti.Probability.matrixNormalPDFReal (A * X) ((σ ^ 2) • 1) 1 Y :=
  rfl

/-- For nonzero noise scale `σ`, the SBL likelihood equals the Frobenius-norm Gaussian density
`exp (-‖A * X - Y‖_F² / (2 * σ²)) / (2 * π * σ²)^(N * L / 2)`. -/
theorem sblLikelihood_eq_frobenius {N M L : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (X : Matrix (Fin (2 * M + 1)) (Fin L) ℝ)
    (Y : Matrix (Fin N) (Fin L) ℝ) :
    sblLikelihood A σ X Y =
      Real.exp (- (1 / (2 * σ ^ 2)) * ((A * X - Y)ᵀ * (A * X - Y)).trace) /
        (2 * Real.pi * σ ^ 2) ^ (((N : ℝ) * L) / 2) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hU : ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := Matrix.PosDef.one.smul hσ2
  have hV : (1 : Matrix (Fin L) (Fin L) ℝ).PosDef := Matrix.PosDef.one
  rw [sblLikelihood_def, TauCeti.Probability.matrixNormalPDFReal_of_posDef (A * X) Y hU hV]
  have hUinv : ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ = (σ ^ 2)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hσ2.ne',
      one_smul]
  have htr :
      ((1 : Matrix (Fin L) (Fin L) ℝ)⁻¹ * (Y - A * X)ᵀ *
          ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * (Y - A * X)).trace =
        (σ ^ 2)⁻¹ * ((A * X - Y)ᵀ * (A * X - Y)).trace := by
    rw [inv_one, Matrix.one_mul, hUinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul]
    have hdiff : (Y - A * X)ᵀ * (Y - A * X) = (A * X - Y)ᵀ * (A * X - Y) := by
      have hneg : Y - A * X = -(A * X - Y) := (neg_sub (A * X) Y).symm
      rw [hneg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hdiff]
  have hdetU :
      ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)).det ^ (-(Fintype.card (Fin L) : ℝ) / 2) =
        (σ ^ 2) ^ (-((N : ℝ) * L) / 2) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul hσ2.le]
    congr 1
    ring
  have hdetV :
      (1 : Matrix (Fin L) (Fin L) ℝ).det ^ (-(Fintype.card (Fin N) : ℝ) / 2) = 1 := by
    rw [Matrix.det_one, Real.one_rpow]
  rw [htr, hdetU, hdetV, mul_one, Fintype.card_fin, Fintype.card_fin]
  have hpref :
      (2 * π) ^ (-((N : ℝ) * L) / 2) * (σ ^ 2) ^ (-((N : ℝ) * L) / 2) =
        ((2 * π * σ ^ 2) ^ (((N : ℝ) * L) / 2))⁻¹ := by
    rw [← Real.mul_rpow (by positivity) hσ2.le, ← Real.rpow_neg (by positivity)]
    congr 1
    ring
  rw [hpref, inv_mul_eq_div]
  congr 2
  ring

/-- Sparse Bayesian learning zero-mean Gaussian prior density `p(X ∣ α)` across `L` slices. -/
noncomputable def sblPrior {M L : ℕ} (α : Fin (M + 1) → ℝ)
    (X : Matrix (Fin (2 * M + 1)) (Fin L) ℝ) : ℝ :=
  TauCeti.Probability.matrixNormalPDFReal 0 (priorCov α) 1 X

/-- Defining formula for `sblPrior`. -/
theorem sblPrior_def {M L : ℕ} (α : Fin (M + 1) → ℝ)
    (X : Matrix (Fin (2 * M + 1)) (Fin L) ℝ) :
    sblPrior α X = TauCeti.Probability.matrixNormalPDFReal 0 (priorCov α) 1 X :=
  rfl

/-- For positive hyperparameter variances `α`, the SBL prior factors across slices `ℓ` and
rows `j` as a product of univariate zero-mean Gaussian densities with variance `priorVec α j`. -/
theorem sblPrior_eq_prod {M L : ℕ} {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m)
    (X : Matrix (Fin (2 * M + 1)) (Fin L) ℝ) :
    sblPrior α X =
      ∏ l : Fin L, ∏ j : Fin (2 * M + 1),
        Real.exp (- (X j l) ^ 2 / (2 * priorVec α j)) /
          Real.sqrt (2 * Real.pi * priorVec α j) := by
  have hU : (priorCov α).PosDef := posDef_priorCov hα
  have hV : (1 : Matrix (Fin L) (Fin L) ℝ).PosDef := Matrix.PosDef.one
  rw [sblPrior_def, TauCeti.Probability.matrixNormalPDFReal_of_posDef 0 X hU hV]
  have hdet_pos : 0 < (priorCov α).det := hU.det_pos
  have htr :
      ((1 : Matrix (Fin L) (Fin L) ℝ)⁻¹ * (X - 0)ᵀ * (priorCov α)⁻¹ * (X - 0)).trace =
        ∑ l : Fin L, ∑ j : Fin (2 * M + 1), (X j l) ^ 2 * (priorVec α j)⁻¹ := by
    rw [inv_one, Matrix.one_mul, sub_zero, inv_priorCov_eq hα, Matrix.trace]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hexp_prod :
      Real.exp (-((1 : Matrix (Fin L) (Fin L) ℝ)⁻¹ * (X - 0)ᵀ * (priorCov α)⁻¹ *
          (X - 0)).trace / 2) =
        ∏ l : Fin L, ∏ j : Fin (2 * M + 1),
          Real.exp (- (X j l) ^ 2 / (2 * priorVec α j)) := by
    rw [htr]
    simp_rw [← Real.exp_sum]
    congr 1
    simp only [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsqrt_prod :
      (∏ l : Fin L, ∏ j : Fin (2 * M + 1), Real.sqrt (2 * Real.pi * priorVec α j))⁻¹ =
        (2 * Real.pi) ^ (-((Fintype.card (Fin (2 * M + 1)) : ℝ) * Fintype.card (Fin L)) / 2) *
          (priorCov α).det ^ (-(Fintype.card (Fin L) : ℝ) / 2) *
          (1 : Matrix (Fin L) (Fin L) ℝ).det ^ (-(Fintype.card (Fin (2 * M + 1)) : ℝ) / 2) := by
    rw [Matrix.det_one, Real.one_rpow, mul_one, Fintype.card_fin, Fintype.card_fin]
    have hinner :
        ∏ j : Fin (2 * M + 1), Real.sqrt (2 * Real.pi * priorVec α j) =
          Real.sqrt ((2 * Real.pi) ^ (2 * M + 1) * (priorCov α).det) := by
      rw [← Real.sqrt_prod _ (fun j _ ↦ (mul_pos (by positivity) (priorVec_pos hα j)).le)]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, priorCov_def,
        Matrix.det_diagonal]
    rw [Finset.prod_const, Finset.card_fin, hinner, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) hdet_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_neg hdet_pos.le]
    congr 1
    · congr 1
      push_cast
      ring
    · congr 1
      ring
  simp_rw [Finset.prod_div_distrib]
  rw [div_eq_mul_inv _ (∏ l : Fin L, ∏ j : Fin (2 * M + 1), Real.sqrt (2 * Real.pi * priorVec α j)),
    ← hexp_prod, ← hsqrt_prod, mul_comm]

end LikelihoodAndPrior

end Papers.arxiv_2503_21443
