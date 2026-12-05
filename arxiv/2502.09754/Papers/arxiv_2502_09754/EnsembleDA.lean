module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Buenger, Weizhang Huang, Erik Van
   Vleck, "Robust Adaptive Meshing, Mesh Density Functions, and Nonlocal Observations for
   Ensemble Based Data Assimilation", arXiv:2502.09754 (v1), https://arxiv.org/abs/2502.09754.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Congruence

/-!
# Ensemble Kalman Filtering, Domain Localization, and Dynamic Metric-Tensor Radii

This module formalizes the ensemble-based data assimilation framework in Lean under standard Lean
axioms, covering discrete forecast-observation dynamics, Ensemble Kalman Filter (EnKF) normalized
anomaly factorizations on canonical `PaperLib` ensemble statistics, the Ensemble Transform
Kalman Filter (ETKF) square-root formulation and Sherman--Morrison--Woodbury identity, Local
Ensemble Transform Kalman Filter (LETKF) domain localization (for both scalar and coupled/uncoupled
multi-component systems), and exponential metric-tensor dynamic localization radii.

## Main declarations

* `daForecastStep`, `daObsStep`: discrete-time state forecast and noisy observation operators.
* `normalizedAnomalyMatrix`, `ensembleCovarianceMatrix_eq_normalizedAnomalyMatrix_mul_transpose`,
  `esrfPrecisionMatrix_zero_eq_etkfPrecision`: $(N_e - 1)^{-1/2}$-normalized anomaly factor scaling
  `ProbabilityTheory.ensembleAnomalyMatrix`, square-root factorization of
  `ProbabilityTheory.ensembleCovarianceMatrix`, and bridge to
  `ProbabilityTheory.esrfPrecisionMatrix`.
* `innovation`, `enkfAnalysisUpdate`: observation innovation and state-space EnKF analysis update
  built on `ProbabilityTheory.kalmanFilterGain`.
* `etkfWeightObsSpace`, `etkfWeightEnsSpace`, `etkfWeight_woodbury_eq`,
  `enkfAnalysisUpdate_eq_etkfAnalysisUpdate`: observation-space and ensemble-space ETKF weight
  vectors, unconditional Sherman--Morrison--Woodbury equivalence under positive definite
  observation covariance, and equivalence of EnKF and ETKF analysis updates.
* `coordSelectMatrix`, `coordSelectProj`, `ballIndexEmbedding`: coordinate selection matrices,
  orthogonal coordinate projections, and Euclidean localization-ball index embeddings.
* `letkfLocalWeight`, `letkfLocalPatchUpdate`, `letkfGlobalUpdate`,
  `letkfGlobalUpdate_eq_etkf_of_global_radius`: local LETKF ensemble weights, patch analysis
  updates, global coordinate assembly, and reduction to global ETKF for global localization radii.
* `uncoupledMultiLETKFUpdate`, `coupledMultiLETKFUpdate`: componentwise uncoupled and block-coupled
  multi-component LETKF updates on a common spatial mesh, coincidence under zero cross-component
  forecast covariance or single-component systems, and cross-covariance separation for partially
  observed two-component systems.
* `mtTruncatedDet`, `mtMinTruncatedDet`, `mtMidpointCutoff`, `mtLocalizationRadius`,
  `mtLocalizationRadius_bounds`: metric-tensor truncated determinants, midpoint cutoff, exponential
  dynamic localization radii, and sharp upper and lower radius bounds.

## Source correspondence

Formalizes Section 2 and
Section 4 through Section 4.1 of `main.tex` (`arXiv:2502.09754v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09754

open Matrix
open scoped BigOperators

/-! ### 1. EnKF Forecast Sample Mean, Sample Covariance, and Anomaly Factorization -/

/-- Discrete-time forecast step advancing a state `u` under physical model map `Ψ` with additive
model noise `xi`. -/
def daForecastStep {N_u : ℕ} (Ψ : (Fin N_u → ℝ) → (Fin N_u → ℝ))
    (u xi : Fin N_u → ℝ) : Fin N_u → ℝ := Ψ u + xi

theorem daForecastStep_def {N_u : ℕ} (Ψ : (Fin N_u → ℝ) → (Fin N_u → ℝ))
    (u xi : Fin N_u → ℝ) : daForecastStep Ψ u xi = Ψ u + xi := by rfl

@[simp, grind =]
theorem daForecastStep_apply {N_u : ℕ} (Ψ : (Fin N_u → ℝ) → (Fin N_u → ℝ))
    (u xi : Fin N_u → ℝ) (j : Fin N_u) : daForecastStep Ψ u xi j = Ψ u j + xi j := by rfl

/-- Discrete-time observation step evaluating observation operator `H_op` on state `u` with
additive observation noise `eta`. -/
def daObsStep {N_u N_y : ℕ} (H_op : (Fin N_u → ℝ) → (Fin N_y → ℝ))
    (u : Fin N_u → ℝ) (eta : Fin N_y → ℝ) : Fin N_y → ℝ := H_op u + eta

theorem daObsStep_def {N_u N_y : ℕ} (H_op : (Fin N_u → ℝ) → (Fin N_y → ℝ))
    (u : Fin N_u → ℝ) (eta : Fin N_y → ℝ) : daObsStep H_op u eta = H_op u + eta := by rfl

@[simp, grind =]
theorem daObsStep_apply {N_u N_y : ℕ} (H_op : (Fin N_u → ℝ) → (Fin N_y → ℝ))
    (u : Fin N_u → ℝ) (eta : Fin N_y → ℝ) (ℓ : Fin N_y) :
    daObsStep H_op u eta ℓ = H_op u ℓ + eta ℓ := by rfl

/-- Normalized ensemble anomaly matrix `X = (√(N_e - 1))⁻¹ • A(u) ∈ ℝ^{N_u × N_e}` scaling
`ProbabilityTheory.ensembleAnomalyMatrix u` by `(√(N_e - 1))⁻¹`. -/
noncomputable def normalizedAnomalyMatrix {N_e N_u : ℕ} (u : Fin N_e → Fin N_u → ℝ) :
    Matrix (Fin N_u) (Fin N_e) ℝ :=
  (Real.sqrt ((N_e : ℝ) - 1))⁻¹ • ProbabilityTheory.ensembleAnomalyMatrix u

theorem normalizedAnomalyMatrix_def {N_e N_u : ℕ} (u : Fin N_e → Fin N_u → ℝ) :
    normalizedAnomalyMatrix u =
      (Real.sqrt ((N_e : ℝ) - 1))⁻¹ • ProbabilityTheory.ensembleAnomalyMatrix u := by rfl

@[simp, grind =]
theorem normalizedAnomalyMatrix_apply {N_e N_u : ℕ} (u : Fin N_e → Fin N_u → ℝ)
    (j : Fin N_u) (i : Fin N_e) :
    normalizedAnomalyMatrix u j i =
      (Real.sqrt ((N_e : ℝ) - 1))⁻¹ * (u i j - ProbabilityTheory.ensembleMean u j) := by
  simp [normalizedAnomalyMatrix]

/-- Whenever `2 ≤ N_e`, multiplying `normalizedAnomalyMatrix u` on the right by the all-ones vector
yields zero, reflecting centering of the ensemble perturbations. -/
theorem normalizedAnomalyMatrix_mulVec_ones {N_e N_u : ℕ} (hNe : 2 ≤ N_e)
    (u : Fin N_e → Fin N_u → ℝ) :
    normalizedAnomalyMatrix u *ᵥ (fun _ : Fin N_e ↦ (1 : ℝ)) = 0 := by
  rw [normalizedAnomalyMatrix_def, Matrix.smul_mulVec,
    ProbabilityTheory.ensembleAnomalyMatrix_mulVec_ones (by omega : 0 < N_e) u, smul_zero]

/-- Square-root factorization of the unbiased sample forecast covariance: for `2 ≤ N_e`,
`ProbabilityTheory.ensembleCovarianceMatrix u = X * Xᵀ` where `X = normalizedAnomalyMatrix u`. -/
theorem ensembleCovarianceMatrix_eq_normalizedAnomalyMatrix_mul_transpose {N_e N_u : ℕ}
    (hNe : 2 ≤ N_e) (u : Fin N_e → Fin N_u → ℝ) :
    ProbabilityTheory.ensembleCovarianceMatrix u =
      normalizedAnomalyMatrix u * (normalizedAnomalyMatrix u)ᵀ := by
  have hpos : (0 : ℝ) < (N_e : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N_e : ℝ) := by exact_mod_cast hNe
    linarith
  have hsq : (Real.sqrt ((N_e : ℝ) - 1))⁻¹ * (Real.sqrt ((N_e : ℝ) - 1))⁻¹ =
      ((N_e : ℝ) - 1)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  rw [normalizedAnomalyMatrix_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hsq, ProbabilityTheory.ensembleCovarianceMatrix_def]

/-- Observation innovation vector `y - H_op u_hat` comparing data `y` against predicted
observation `H_op u_hat`. -/
def innovation {N_u N_y : ℕ} (H_op : (Fin N_u → ℝ) → (Fin N_y → ℝ))
    (y : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ) : Fin N_y → ℝ := y - H_op u_hat

theorem innovation_def {N_u N_y : ℕ} (H_op : (Fin N_u → ℝ) → (Fin N_y → ℝ))
    (y : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ) : innovation H_op y u_hat = y - H_op u_hat := by rfl

@[simp, grind =]
theorem innovation_apply {N_u N_y : ℕ} (H_op : (Fin N_u → ℝ) → (Fin N_y → ℝ))
    (y : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ) (ℓ : Fin N_y) :
    innovation H_op y u_hat ℓ = y ℓ - H_op u_hat ℓ := by rfl

/-- State-space EnKF analysis update `u_hat + K *ᵥ (y - H_op u_hat)` for a forecast member `u_hat`
using `ProbabilityTheory.kalmanFilterGain H R P_f`. -/
noncomputable def enkfAnalysisUpdate {N_u N_y : ℕ} (P_f : Matrix (Fin N_u) (Fin N_u) ℝ)
    (H : Matrix (Fin N_y) (Fin N_u) ℝ) (R : Matrix (Fin N_y) (Fin N_y) ℝ)
    (H_op : (Fin N_u → ℝ) → (Fin N_y → ℝ)) (y : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ) :
    Fin N_u → ℝ :=
  u_hat + ProbabilityTheory.kalmanFilterGain H R P_f *ᵥ innovation H_op y u_hat

theorem enkfAnalysisUpdate_def {N_u N_y : ℕ} (P_f : Matrix (Fin N_u) (Fin N_u) ℝ)
    (H : Matrix (Fin N_y) (Fin N_u) ℝ) (R : Matrix (Fin N_y) (Fin N_y) ℝ)
    (H_op : (Fin N_u → ℝ) → (Fin N_y → ℝ)) (y : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ) :
    enkfAnalysisUpdate P_f H R H_op y u_hat =
      u_hat + ProbabilityTheory.kalmanFilterGain H R P_f *ᵥ innovation H_op y u_hat := by rfl

@[simp, grind =]
theorem enkfAnalysisUpdate_apply {N_u N_y : ℕ} (P_f : Matrix (Fin N_u) (Fin N_u) ℝ)
    (H : Matrix (Fin N_y) (Fin N_u) ℝ) (R : Matrix (Fin N_y) (Fin N_y) ℝ)
    (H_op : (Fin N_u → ℝ) → (Fin N_y → ℝ)) (y : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ)
    (j : Fin N_u) :
    enkfAnalysisUpdate P_f H R H_op y u_hat j =
      u_hat j + (ProbabilityTheory.kalmanFilterGain H R P_f *ᵥ innovation H_op y u_hat) j := by rfl

/-! ### 2. ETKF Square-Root Update and Sherman--Morrison--Woodbury Identity -/

private theorem posDef_etkfPrecision_gen {ι : Type*} [Fintype ι] [DecidableEq ι] {N_e : ℕ}
    (Y : Matrix ι (Fin N_e) ℝ) {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    (1 + Yᵀ * R⁻¹ * Y).PosDef := by
  have hYRY : (Yᵀ * R⁻¹ * Y).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hR.inv.posSemidef.conjTranspose_mul_mul_same Y
  exact PosDef.one.add_posSemidef hYRY

/-- For `2 ≤ N_e`, the ETKF ensemble-space precision matrix `1 + Yᵀ * R⁻¹ * Y` built from
`Y = H * normalizedAnomalyMatrix u` coincides with
`ProbabilityTheory.esrfPrecisionMatrix 0 R⁻¹ (H * ProbabilityTheory.ensembleAnomalyMatrix u)`. -/
theorem esrfPrecisionMatrix_zero_eq_etkfPrecision {N_e N_u N_y : ℕ} (hNe : 2 ≤ N_e)
    (u : Fin N_e → Fin N_u → ℝ) (H : Matrix (Fin N_y) (Fin N_u) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) :
    let Y := H * normalizedAnomalyMatrix u
    ProbabilityTheory.esrfPrecisionMatrix 0 R⁻¹ (H * ProbabilityTheory.ensembleAnomalyMatrix u) =
      1 + Yᵀ * R⁻¹ * Y := by
  intro Y
  have hpos : (0 : ℝ) < (N_e : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N_e : ℝ) := by exact_mod_cast hNe
    linarith
  have hsq : (Real.sqrt ((N_e : ℝ) - 1))⁻¹ * (Real.sqrt ((N_e : ℝ) - 1))⁻¹ =
      (1 - 0) / ((N_e : ℝ) - 1) := by
    rw [sub_zero, one_div, ← mul_inv, Real.mul_self_sqrt hpos.le]
  have hY :
      Y = (Real.sqrt ((N_e : ℝ) - 1))⁻¹ • (H * ProbabilityTheory.ensembleAnomalyMatrix u) := by
    dsimp [Y]; rw [normalizedAnomalyMatrix_def, Matrix.mul_smul]
  rw [ProbabilityTheory.esrfPrecisionMatrix_def, hY, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]

/-- Observation-space ETKF weight vector `(Yᵀ * (Y * Yᵀ + R)⁻¹) *ᵥ innov`. -/
noncomputable def etkfWeightObsSpace {N_y N_e : ℕ} (Y : Matrix (Fin N_y) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) : Fin N_e → ℝ :=
  (Yᵀ * (Y * Yᵀ + R)⁻¹) *ᵥ innov

theorem etkfWeightObsSpace_def {N_y N_e : ℕ} (Y : Matrix (Fin N_y) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) :
    etkfWeightObsSpace Y R innov = (Yᵀ * (Y * Yᵀ + R)⁻¹) *ᵥ innov := by rfl

/-- Ensemble-space ETKF weight vector `((1 + Yᵀ * R⁻¹ * Y)⁻¹ * Yᵀ * R⁻¹) *ᵥ innov`, where matrix
inversion takes place in `N_e × N_e` ensemble space rather than `N_y × N_y` observation space. -/
noncomputable def etkfWeightEnsSpace {N_y N_e : ℕ} (Y : Matrix (Fin N_y) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) : Fin N_e → ℝ :=
  ((1 + Yᵀ * R⁻¹ * Y)⁻¹ * Yᵀ * R⁻¹) *ᵥ innov

theorem etkfWeightEnsSpace_def {N_y N_e : ℕ} (Y : Matrix (Fin N_y) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) :
    etkfWeightEnsSpace Y R innov = ((1 + Yᵀ * R⁻¹ * Y)⁻¹ * Yᵀ * R⁻¹) *ᵥ innov := by rfl

private theorem woodbury_gain_gen {ι : Type*} [Fintype ι] [DecidableEq ι] {N_e : ℕ}
    (Y : Matrix ι (Fin N_e) ℝ) {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    Yᵀ * (Y * Yᵀ + R)⁻¹ = (1 + Yᵀ * R⁻¹ * Y)⁻¹ * Yᵀ * R⁻¹ := by
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det _).mp hR.isUnit
  have hYY : (Y * Yᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Y
  have hInnDet : IsUnit (Y * Yᵀ + R).det :=
    (isUnit_iff_isUnit_det _).mp (PosDef.posSemidef_add hYY hR).isUnit
  have hPrecDet : IsUnit (1 + Yᵀ * R⁻¹ * Y).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_etkfPrecision_gen Y hR).isUnit
  have hCross : (1 + Yᵀ * R⁻¹ * Y) * Yᵀ = Yᵀ * R⁻¹ * (Y * Yᵀ + R) := by
    calc
      (1 + Yᵀ * R⁻¹ * Y) * Yᵀ = Yᵀ + Yᵀ * R⁻¹ * (Y * Yᵀ) := by
        simp [Matrix.add_mul, Matrix.mul_assoc]
      _ = Yᵀ * (R⁻¹ * R) + Yᵀ * R⁻¹ * (Y * Yᵀ) := by rw [nonsing_inv_mul R hRdet, Matrix.mul_one]
      _ = Yᵀ * R⁻¹ * (Y * Yᵀ + R) := by simp [Matrix.mul_add, Matrix.mul_assoc, add_comm]
  calc
    Yᵀ * (Y * Yᵀ + R)⁻¹
      = (1 + Yᵀ * R⁻¹ * Y)⁻¹ * ((1 + Yᵀ * R⁻¹ * Y) * Yᵀ) * (Y * Yᵀ + R)⁻¹ := by
        rw [nonsing_inv_mul_cancel_left _ _ hPrecDet]
    _ = (1 + Yᵀ * R⁻¹ * Y)⁻¹ * (Yᵀ * R⁻¹ * (Y * Yᵀ + R)) * (Y * Yᵀ + R)⁻¹ := by rw [hCross]
    _ = ((1 + Yᵀ * R⁻¹ * Y)⁻¹ * Yᵀ * R⁻¹) * (Y * Yᵀ + R) * (Y * Yᵀ + R)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (1 + Yᵀ * R⁻¹ * Y)⁻¹ * Yᵀ * R⁻¹ := by rw [mul_nonsing_inv_cancel_right _ _ hInnDet]

/-- Sherman--Morrison--Woodbury matrix identity for the ETKF gain operator: for any observation
anomaly matrix `Y` and positive definite covariance `R`,
`Yᵀ * (Y * Yᵀ + R)⁻¹ = (1 + Yᵀ * R⁻¹ * Y)⁻¹ * Yᵀ * R⁻¹`. -/
theorem etkfGain_woodbury_eq {N_y N_e : ℕ} (Y : Matrix (Fin N_y) (Fin N_e) ℝ)
    {R : Matrix (Fin N_y) (Fin N_y) ℝ} (hR : R.PosDef) :
    Yᵀ * (Y * Yᵀ + R)⁻¹ = (1 + Yᵀ * R⁻¹ * Y)⁻¹ * Yᵀ * R⁻¹ := woodbury_gain_gen Y hR

/-- Sherman--Morrison--Woodbury equivalence of observation-space and ensemble-space ETKF weight
operators and vectors for every `Y`, positive definite `R`, and innovation vector `innov`. -/
theorem etkfWeight_woodbury_eq {N_y N_e : ℕ} (Y : Matrix (Fin N_y) (Fin N_e) ℝ)
    {R : Matrix (Fin N_y) (Fin N_y) ℝ} (hR : R.PosDef) (innov : Fin N_y → ℝ) :
    Yᵀ * (Y * Yᵀ + R)⁻¹ = (1 + Yᵀ * R⁻¹ * Y)⁻¹ * Yᵀ * R⁻¹ ∧
      etkfWeightObsSpace Y R innov = etkfWeightEnsSpace Y R innov := by
  have hGain := etkfGain_woodbury_eq Y hR
  exact ⟨hGain, by simp [etkfWeightObsSpace, etkfWeightEnsSpace, hGain]⟩

/-- When the forecast covariance factors as `P_f = X * Xᵀ` and `Y = H * X` with `R` positive
definite, the EnKF analysis update equals `u_hat + X *ᵥ etkfWeightEnsSpace Y R innov` and the
analysis increment lies in the column space of the ensemble anomaly matrix `X`. -/
theorem enkfAnalysisUpdate_eq_etkfAnalysisUpdate {N_u N_y N_e : ℕ}
    {P_f : Matrix (Fin N_u) (Fin N_u) ℝ} {X : Matrix (Fin N_u) (Fin N_e) ℝ}
    (hP : P_f = X * Xᵀ) (H : Matrix (Fin N_y) (Fin N_u) ℝ)
    {Y : Matrix (Fin N_y) (Fin N_e) ℝ} (hY : Y = H * X)
    {R : Matrix (Fin N_y) (Fin N_y) ℝ} (hR : R.PosDef)
    (H_op : (Fin N_u → ℝ) → (Fin N_y → ℝ)) (y : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ) :
    enkfAnalysisUpdate P_f H R H_op y u_hat =
        u_hat + X *ᵥ etkfWeightEnsSpace Y R (innovation H_op y u_hat) ∧
      enkfAnalysisUpdate P_f H R H_op y u_hat - u_hat ∈ LinearMap.range X.mulVecLin := by
  have hHY : H * P_f * Hᵀ = Y * Yᵀ := by subst hP hY; simp [transpose_mul, Matrix.mul_assoc]
  have hKalman : ProbabilityTheory.kalmanFilterGain H R P_f =
      X * ((1 + Yᵀ * R⁻¹ * Y)⁻¹ * Yᵀ * R⁻¹) := by
    rw [ProbabilityTheory.kalmanFilterGain_def, hHY, hP]
    calc
      X * Xᵀ * Hᵀ * (Y * Yᵀ + R)⁻¹ = X * (Yᵀ * (Y * Yᵀ + R)⁻¹) := by
        subst hY; simp [transpose_mul, Matrix.mul_assoc]
      _ = X * ((1 + Yᵀ * R⁻¹ * Y)⁻¹ * Yᵀ * R⁻¹) := by rw [etkfGain_woodbury_eq Y hR]
  have hEq : enkfAnalysisUpdate P_f H R H_op y u_hat =
      u_hat + X *ᵥ etkfWeightEnsSpace Y R (innovation H_op y u_hat) := by
    rw [enkfAnalysisUpdate, hKalman, etkfWeightEnsSpace, mulVec_mulVec]
  exact ⟨hEq, ⟨etkfWeightEnsSpace Y R (innovation H_op y u_hat), by simp [hEq]⟩⟩

/-! ### 3. LETKF Domain Localization and Multi-Component Updates -/

/-- Coordinate selection matrix `S ∈ ℝ^{n × m}` associated with an index embedding
`e : Fin m ↪ Fin n`, whose `j`-th column is the `e j`-th standard basis vector. -/
def coordSelectMatrix {n m : ℕ} (e : Fin m ↪ Fin n) : Matrix (Fin n) (Fin m) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id e

theorem coordSelectMatrix_def {n m : ℕ} (e : Fin m ↪ Fin n) :
    coordSelectMatrix e = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id e := by rfl

@[simp, grind =]
theorem coordSelectMatrix_apply {n m : ℕ} (e : Fin m ↪ Fin n) (i : Fin n) (j : Fin m) :
    coordSelectMatrix e i j = if i = e j then 1 else 0 := by
  simp [coordSelectMatrix, Matrix.one_apply]

/-- The transpose of `coordSelectMatrix e` restricts rows along `e`. -/
theorem transpose_coordSelectMatrix {n m : ℕ} (e : Fin m ↪ Fin n) :
    (coordSelectMatrix e)ᵀ = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id := by
  ext i j; simp [coordSelectMatrix, Matrix.one_apply, eq_comm]

/-- Congruating a square matrix `A` by `coordSelectMatrix e` extracts its principal submatrix
`A.submatrix e e`. -/
@[simp]
theorem transpose_coordSelectMatrix_mul_mul_self {n m : ℕ} (e : Fin m ↪ Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (coordSelectMatrix e)ᵀ * A * coordSelectMatrix e = A.submatrix e e := by
  rw [transpose_coordSelectMatrix]; exact Matrix.submatrix_one_mul_mul_submatrix_one e A

/-- Columns of `coordSelectMatrix e` are orthonormal: `(coordSelectMatrix e)ᵀ * coordSelectMatrix e`
is the `m × m` identity matrix. -/
@[simp]
theorem transpose_coordSelectMatrix_mul_self {n m : ℕ} (e : Fin m ↪ Fin n) :
    (coordSelectMatrix e)ᵀ * coordSelectMatrix e = 1 := by
  ext i j
  simp [Matrix.mul_apply, coordSelectMatrix_apply, Matrix.one_apply, e.injective.eq_iff, eq_comm]

/-- Principal-submatrix congruence by `coordSelectMatrix e` preserves positive definiteness for
every index embedding `e`. -/
theorem posDef_transpose_coordSelectMatrix_mul_mul_self {n m : ℕ} (e : Fin m ↪ Fin n)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) :
    ((coordSelectMatrix e)ᵀ * R * coordSelectMatrix e).PosDef := by
  rw [transpose_coordSelectMatrix_mul_mul_self]; exact hR.submatrix e.injective

/-- Orthogonal coordinate projection matrix `P = S * Sᵀ` onto the coordinates in `Set.range e`. -/
def coordSelectProj {n m : ℕ} (e : Fin m ↪ Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  coordSelectMatrix e * (coordSelectMatrix e)ᵀ

theorem coordSelectProj_def {n m : ℕ} (e : Fin m ↪ Fin n) :
    coordSelectProj e = coordSelectMatrix e * (coordSelectMatrix e)ᵀ := by rfl

/-- The coordinate projection matrix `coordSelectProj e` equals its transpose. -/
@[simp]
theorem coordSelectProj_transpose {n m : ℕ} (e : Fin m ↪ Fin n) :
    (coordSelectProj e)ᵀ = coordSelectProj e := by simp [coordSelectProj, transpose_mul]

/-- The coordinate projection matrix `coordSelectProj e` is symmetric. -/
theorem isSymm_coordSelectProj {n m : ℕ} (e : Fin m ↪ Fin n) :
    (coordSelectProj e).IsSymm := coordSelectProj_transpose e

/-- The coordinate projection matrix `coordSelectProj e` is idempotent. -/
@[simp]
theorem coordSelectProj_mul_self {n m : ℕ} (e : Fin m ↪ Fin n) :
    coordSelectProj e * coordSelectProj e = coordSelectProj e := by
  rw [coordSelectProj, Matrix.mul_assoc, ← Matrix.mul_assoc (coordSelectMatrix e)ᵀ,
    transpose_coordSelectMatrix_mul_self, Matrix.one_mul]

/-- Entrywise characterization of `coordSelectProj e`: diagonal indicator of `Set.range e`. -/
theorem coordSelectProj_apply {n m : ℕ} (e : Fin m ↪ Fin n) (i j : Fin n) :
    coordSelectProj e i j = if i = j ∧ i ∈ Set.range e then 1 else 0 := by
  classical
  rw [coordSelectProj, Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hmem : i ∈ Set.range e
    · rcases hmem with ⟨a, rfl⟩
      rw [Finset.sum_eq_single a]
      · simp [coordSelectMatrix_apply]
      · intro b _ hba; simp [coordSelectMatrix_apply, e.injective.ne hba.symm]
      · simp
    · simp only [true_and, hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : i ≠ e a := fun h ↦ hmem ⟨a, h.symm⟩
      simp [coordSelectMatrix_apply, hne]
  · simp only [hij, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : i = e a
    · have hja : j ≠ e a := fun hj ↦ hij (ha.trans hj.symm)
      simp [coordSelectMatrix_apply, ha, hja]
    · simp [coordSelectMatrix_apply, ha]

/-- Action of `coordSelectProj e` on a vector `v`: keeps coordinates in `Set.range e` and zeroes
all remaining coordinates. -/
@[simp]
theorem coordSelectProj_mulVec_apply {n m : ℕ} (e : Fin m ↪ Fin n) (v : Fin n → ℝ) (j : Fin n) :
    (coordSelectProj e *ᵥ v) j = if j ∈ Set.range e then v j else 0 := by
  classical
  simp only [mulVec, dotProduct, coordSelectProj_apply]
  rw [Finset.sum_eq_single j]
  · by_cases h : j ∈ Set.range e <;> simp [h]
  · intro i _ hij; simp [Ne.symm hij]
  · simp

/-- When `e` covers every coordinate of `Fin n`, `coordSelectProj e` is the identity matrix. -/
theorem coordSelectProj_eq_one_of_mem_range {n m : ℕ} (e : Fin m ↪ Fin n)
    (h : ∀ i : Fin n, i ∈ Set.range e) : coordSelectProj e = 1 := by
  classical ext i j; simp [coordSelectProj_apply, h i, Matrix.one_apply]

private theorem coordSelectMatrix_mul_inv_loc_mul_transpose_of_mem_range {n m : ℕ}
    (e : Fin m ↪ Fin n) (he : ∀ i : Fin n, i ∈ Set.range e)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) :
    let S := coordSelectMatrix e
    S * (Sᵀ * R * S)⁻¹ * Sᵀ = R⁻¹ := by
  intro S
  have hSS : S * Sᵀ = 1 := coordSelectProj_eq_one_of_mem_range e he
  have hStS : Sᵀ * S = 1 := transpose_coordSelectMatrix_mul_self e
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det _).mp hR.isUnit
  have hLocDet : IsUnit (Sᵀ * R * S).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_transpose_coordSelectMatrix_mul_mul_self e hR).isUnit
  have hProd : (Sᵀ * R * S) * (Sᵀ * R⁻¹ * S) = 1 := by
    calc
      (Sᵀ * R * S) * (Sᵀ * R⁻¹ * S)
        = Sᵀ * R * (S * Sᵀ) * R⁻¹ * S := by simp only [Matrix.mul_assoc]
      _ = Sᵀ * (R * R⁻¹) * S := by rw [hSS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Sᵀ * S := by rw [mul_nonsing_inv R hRdet, Matrix.mul_one]
      _ = 1 := hStS
  have hInvLoc : (Sᵀ * R * S)⁻¹ = Sᵀ * R⁻¹ * S := by
    calc
      (Sᵀ * R * S)⁻¹ = (Sᵀ * R * S)⁻¹ * ((Sᵀ * R * S) * (Sᵀ * R⁻¹ * S)) := by
        rw [hProd, Matrix.mul_one]
      _ = Sᵀ * R⁻¹ * S := nonsing_inv_mul_cancel_left _ _ hLocDet
  calc
    S * (Sᵀ * R * S)⁻¹ * Sᵀ = S * (Sᵀ * R⁻¹ * S) * Sᵀ := by rw [hInvLoc]
    _ = (S * Sᵀ) * R⁻¹ * (S * Sᵀ) := by simp only [Matrix.mul_assoc]
    _ = R⁻¹ := by rw [hSS, Matrix.one_mul, Matrix.mul_one]

/-- Finite set of indices `j : Fin N` whose spatial location `pts j` lies within closed Euclidean
distance `r` of `center`. -/
noncomputable def ballIndexFinset {N d : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (center : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun j ↦ ‖center - pts j‖ ≤ r) (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_ballIndexFinset {N d : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (center : EuclideanSpace ℝ (Fin d)) (r : ℝ) (j : Fin N) :
    j ∈ ballIndexFinset pts center r ↔ ‖center - pts j‖ ≤ r := by simp [ballIndexFinset]

/-- Number of points in `pts` lying within closed Euclidean distance `r` of `center`. -/
noncomputable def ballCard {N d : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (center : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℕ := (ballIndexFinset pts center r).card

theorem ballCard_def {N d : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (center : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ballCard pts center r = (ballIndexFinset pts center r).card := by rfl

/-- Canonical order-preserving index embedding of points `pts j` with `‖center - pts j‖ ≤ r`. -/
noncomputable def ballIndexEmbedding {N d : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (center : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Fin (ballCard pts center r) ↪ Fin N :=
  ((ballIndexFinset pts center r).orderEmbOfFin rfl).toEmbedding

/-- The range of `ballIndexEmbedding pts center r` is `{j : Fin N | ‖center - pts j‖ ≤ r}`. -/
@[simp]
theorem range_ballIndexEmbedding {N d : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (center : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set.range (ballIndexEmbedding pts center r) = {j : Fin N | ‖center - pts j‖ ≤ r} := by
  change Set.range ((ballIndexFinset pts center r).orderEmbOfFin rfl) = _
  rw [Finset.range_orderEmbOfFin]; ext j; simp

/-- Localized LETKF ensemble weight vector for spatial selection matrix `S` and observation
selection matrix `S_o`, inverted in `N_e × N_e` ensemble space. -/
noncomputable def letkfLocalWeight {N_u N_y N_e m_k q_k : ℕ}
    (S : Matrix (Fin N_u) (Fin m_k) ℝ) (S_o : Matrix (Fin N_y) (Fin q_k) ℝ)
    (H : Matrix (Fin N_y) (Fin N_u) ℝ) (X : Matrix (Fin N_u) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) : Fin N_e → ℝ :=
  let Y_S := H * (S * Sᵀ) * X; let R_loc := S_oᵀ * R * S_o
  ((1 + Y_Sᵀ * S_o * R_loc⁻¹ * S_oᵀ * Y_S)⁻¹ * Y_Sᵀ * S_o * R_loc⁻¹) *ᵥ (S_oᵀ *ᵥ innov)

theorem letkfLocalWeight_def {N_u N_y N_e m_k q_k : ℕ}
    (S : Matrix (Fin N_u) (Fin m_k) ℝ) (S_o : Matrix (Fin N_y) (Fin q_k) ℝ)
    (H : Matrix (Fin N_y) (Fin N_u) ℝ) (X : Matrix (Fin N_u) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) :
    letkfLocalWeight S S_o H X R innov =
      let Y_S := H * (S * Sᵀ) * X; let R_loc := S_oᵀ * R * S_o
      ((1 + Y_Sᵀ * S_o * R_loc⁻¹ * S_oᵀ * Y_S)⁻¹ * Y_Sᵀ * S_o * R_loc⁻¹) *ᵥ (S_oᵀ *ᵥ innov) := by
  rfl

/-- `letkfLocalWeight` equals `etkfWeightEnsSpace` applied to projected local observation anomalies
`S_oᵀ * Y_S`, localized covariance `S_oᵀ * R * S_o`, and projected innovation `S_oᵀ *ᵥ innov`. -/
theorem letkfLocalWeight_eq_etkfWeightEnsSpace {N_u N_y N_e m_k q_k : ℕ}
    (S : Matrix (Fin N_u) (Fin m_k) ℝ) (S_o : Matrix (Fin N_y) (Fin q_k) ℝ)
    (H : Matrix (Fin N_y) (Fin N_u) ℝ) (X : Matrix (Fin N_u) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) :
    letkfLocalWeight S S_o H X R innov =
      etkfWeightEnsSpace (S_oᵀ * (H * (S * Sᵀ) * X)) (S_oᵀ * R * S_o) (S_oᵀ *ᵥ innov) := by
  simp [letkfLocalWeight, etkfWeightEnsSpace, transpose_mul, Matrix.mul_assoc]

/-- When `R` is positive definite and `S_o = coordSelectMatrix e_o`, the local LETKF precision
matrix `1 + Y_Sᵀ * S_o * (S_oᵀ * R * S_o)⁻¹ * S_oᵀ * Y_S` is positive definite. -/
theorem posDef_letkfLocalPrecision {N_u N_y N_e m_k q_k : ℕ}
    (S : Matrix (Fin N_u) (Fin m_k) ℝ) (e_o : Fin q_k ↪ Fin N_y)
    (H : Matrix (Fin N_y) (Fin N_u) ℝ) (X : Matrix (Fin N_u) (Fin N_e) ℝ)
    {R : Matrix (Fin N_y) (Fin N_y) ℝ} (hR : R.PosDef) :
    let S_o := coordSelectMatrix e_o; let Y_S := H * (S * Sᵀ) * X; let R_loc := S_oᵀ * R * S_o
    (1 + Y_Sᵀ * S_o * R_loc⁻¹ * S_oᵀ * Y_S).PosDef := by
  intro S_o Y_S R_loc
  have hRloc : R_loc.PosDef := posDef_transpose_coordSelectMatrix_mul_mul_self e_o hR
  have hEq : 1 + Y_Sᵀ * S_o * R_loc⁻¹ * S_oᵀ * Y_S =
      1 + (S_oᵀ * Y_S)ᵀ * R_loc⁻¹ * (S_oᵀ * Y_S) := by simp [transpose_mul, Matrix.mul_assoc]
  rw [hEq]; exact posDef_etkfPrecision_gen (S_oᵀ * Y_S) hRloc

/-- When the local observation patch is empty (`q_k = 0`), the local LETKF weight vector is zero. -/
@[simp]
theorem letkfLocalWeight_eq_zero_of_obs_empty {N_u N_y N_e m_k : ℕ}
    (S : Matrix (Fin N_u) (Fin m_k) ℝ) (S_o : Matrix (Fin N_y) (Fin 0) ℝ)
    (H : Matrix (Fin N_y) (Fin N_u) ℝ) (X : Matrix (Fin N_u) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) :
    letkfLocalWeight S S_o H X R innov = 0 := by simp [letkfLocalWeight]

/-- Local patch LETKF analysis update `(S * Sᵀ) *ᵥ u_hat + (S * Sᵀ) *ᵥ (X *ᵥ w_S)` supported on the
spatial patch selected by `S`. -/
noncomputable def letkfLocalPatchUpdate {N_u N_y N_e m_k q_k : ℕ}
    (S : Matrix (Fin N_u) (Fin m_k) ℝ) (S_o : Matrix (Fin N_y) (Fin q_k) ℝ)
    (H : Matrix (Fin N_y) (Fin N_u) ℝ) (X : Matrix (Fin N_u) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ) :
    Fin N_u → ℝ :=
  (S * Sᵀ) *ᵥ u_hat + (S * Sᵀ) *ᵥ (X *ᵥ letkfLocalWeight S S_o H X R innov)

theorem letkfLocalPatchUpdate_def {N_u N_y N_e m_k q_k : ℕ}
    (S : Matrix (Fin N_u) (Fin m_k) ℝ) (S_o : Matrix (Fin N_y) (Fin q_k) ℝ)
    (H : Matrix (Fin N_y) (Fin N_u) ℝ) (X : Matrix (Fin N_u) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ) :
    letkfLocalPatchUpdate S S_o H X R innov u_hat =
      (S * Sᵀ) *ᵥ u_hat + (S * Sᵀ) *ᵥ (X *ᵥ letkfLocalWeight S S_o H X R innov) := by rfl

/-- Local patch LETKF update centered at spatial node `k` with Euclidean radius `r k`. -/
noncomputable def letkfBallPatchUpdate {N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (H : Matrix (Fin N_y) (Fin N_u) ℝ) (X : Matrix (Fin N_u) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ)
    (k : Fin N_u) : Fin N_u → ℝ :=
  letkfLocalPatchUpdate
    (coordSelectMatrix (ballIndexEmbedding x (x k) (r k)))
    (coordSelectMatrix (ballIndexEmbedding x_o (x k) (r k))) H X R innov u_hat

/-- Global LETKF analysis update assembled from nodewise local patch updates via rank-one
coordinate projections `∑ k, e_k e_kᵀ *ᵥ patch_k`. -/
noncomputable def letkfGlobalUpdate {N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (H : Matrix (Fin N_y) (Fin N_u) ℝ) (X : Matrix (Fin N_u) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ) :
    Fin N_u → ℝ :=
  ∑ k : Fin N_u, vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) *ᵥ
    letkfBallPatchUpdate x x_o r H X R innov u_hat k

theorem letkfGlobalUpdate_def {N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (H : Matrix (Fin N_y) (Fin N_u) ℝ) (X : Matrix (Fin N_u) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ) :
    letkfGlobalUpdate x x_o r H X R innov u_hat =
      ∑ k : Fin N_u, vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) *ᵥ
        letkfBallPatchUpdate x x_o r H X R innov u_hat k := by rfl

/-- Resolution of the identity into rank-one coordinate projections: `∑ k, e_k e_kᵀ = 1`. -/
theorem sum_rankOneCoordProj {N_u : ℕ} :
    ∑ k : Fin N_u, vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) =
      (1 : Matrix (Fin N_u) (Fin N_u) ℝ) := by
  ext i j
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h, eq_comm]
  · intro k _ hki; simp [Ne.symm hki]
  · simp

private theorem vecMulVec_single_one_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (v : ι → ℝ) (j : ι) :
    (vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) *ᵥ v) j =
      if j = k then v k else 0 := by
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · by_cases h : j = k <;> simp [h]
  · intro i _ hik; simp [hik]
  · simp

/-- Coordinatewise evaluation of `letkfGlobalUpdate`: whenever `0 ≤ r k`, node `k` belongs to its
own Euclidean localization ball (`‖x k - x k‖ = 0 ≤ r k`), so the `k`-th component of the global
update equals `u_hat k + (X *ᵥ w_k) k`. -/
theorem letkfGlobalUpdate_apply {N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (H : Matrix (Fin N_y) (Fin N_u) ℝ) (X : Matrix (Fin N_u) (Fin N_e) ℝ)
    (R : Matrix (Fin N_y) (Fin N_y) ℝ) (innov : Fin N_y → ℝ)
    (u_hat : Fin N_u → ℝ) {k : Fin N_u} (hr : 0 ≤ r k) :
    letkfGlobalUpdate x x_o r H X R innov u_hat k =
      u_hat k + (X *ᵥ letkfLocalWeight
        (coordSelectMatrix (ballIndexEmbedding x (x k) (r k)))
        (coordSelectMatrix (ballIndexEmbedding x_o (x k) (r k))) H X R innov) k := by
  simp only [letkfGlobalUpdate, Finset.sum_apply, vecMulVec_single_one_mulVec_apply]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte, letkfBallPatchUpdate, letkfLocalPatchUpdate, Pi.add_apply]
    change (coordSelectProj (ballIndexEmbedding x (x k) (r k)) *ᵥ u_hat) k +
        (coordSelectProj (ballIndexEmbedding x (x k) (r k)) *ᵥ
          (X *ᵥ letkfLocalWeight _ _ H X R innov)) k = _
    simp [coordSelectProj_mulVec_apply, hr]
  · intro i _ hik; simp [Ne.symm hik]
  · simp

/-- Global-radius consistency: when every state node and every observation location lies within the
localization radius `r k` of every node `k` and `R` is positive definite, `letkfGlobalUpdate`
recovers the exact global ETKF analysis update `u_hat + X *ᵥ etkfWeightEnsSpace (H * X) R innov`. -/
theorem letkfGlobalUpdate_eq_etkf_of_global_radius {N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (H : Matrix (Fin N_y) (Fin N_u) ℝ) (X : Matrix (Fin N_u) (Fin N_e) ℝ)
    {R : Matrix (Fin N_y) (Fin N_y) ℝ} (hR : R.PosDef) (innov : Fin N_y → ℝ) (u_hat : Fin N_u → ℝ)
    (hx : ∀ k j : Fin N_u, ‖x k - x j‖ ≤ r k)
    (hxo : ∀ (k : Fin N_u) (ℓ : Fin N_y), ‖x k - x_o ℓ‖ ≤ r k) :
    letkfGlobalUpdate x x_o r H X R innov u_hat =
      u_hat + X *ᵥ etkfWeightEnsSpace (H * X) R innov := by
  ext k
  have hrk : 0 ≤ r k := by simpa using hx k k
  rw [letkfGlobalUpdate_apply x x_o r H X R innov u_hat hrk, Pi.add_apply]
  congr 2
  set e_k := ballIndexEmbedding x (x k) (r k); set e_ok := ballIndexEmbedding x_o (x k) (r k)
  set S := coordSelectMatrix e_k; set S_o := coordSelectMatrix e_ok
  have he_k : ∀ j : Fin N_u, j ∈ Set.range e_k := fun j ↦ by
    simp [e_k, range_ballIndexEmbedding, hx k j]
  have he_ok : ∀ ℓ : Fin N_y, ℓ ∈ Set.range e_ok := fun ℓ ↦ by
    simp [e_ok, range_ballIndexEmbedding, hxo k ℓ]
  have hSS : S * Sᵀ = 1 := coordSelectProj_eq_one_of_mem_range e_k he_k
  have hRinv : S_o * (S_oᵀ * R * S_o)⁻¹ * S_oᵀ = R⁻¹ :=
    coordSelectMatrix_mul_inv_loc_mul_transpose_of_mem_range e_ok he_ok hR
  simp only [letkfLocalWeight, hSS, Matrix.mul_one, etkfWeightEnsSpace]
  have hTerm1 : (H * X)ᵀ * S_o * (S_oᵀ * R * S_o)⁻¹ * S_oᵀ * (H * X) =
      (H * X)ᵀ * R⁻¹ * (H * X) := by
    calc
      (H * X)ᵀ * S_o * (S_oᵀ * R * S_o)⁻¹ * S_oᵀ * (H * X)
        = (H * X)ᵀ * (S_o * (S_oᵀ * R * S_o)⁻¹ * S_oᵀ) * (H * X) := by simp only [Matrix.mul_assoc]
      _ = (H * X)ᵀ * R⁻¹ * (H * X) := by rw [hRinv]
  rw [hTerm1, mulVec_mulVec]
  refine congrArg (· *ᵥ innov) ?_
  calc
    (1 + (H * X)ᵀ * R⁻¹ * (H * X))⁻¹ * (H * X)ᵀ * S_o * (S_oᵀ * R * S_o)⁻¹ * S_oᵀ
      = (1 + (H * X)ᵀ * R⁻¹ * (H * X))⁻¹ * (H * X)ᵀ * (S_o * (S_oᵀ * R * S_o)⁻¹ * S_oᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = (1 + (H * X)ᵀ * R⁻¹ * (H * X))⁻¹ * (H * X)ᵀ * R⁻¹ := by rw [hRinv]

/-! #### Multi-Component Coupled vs. Uncoupled LETKF -/

/-- Ensemble anomaly block `X_c ∈ ℝ^{N_u × N_e}` associated with physical component `c : Fin C` of
a multi-component anomaly matrix `X`. -/
def componentAnomaly {C N_u N_e : ℕ} (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ) (c : Fin C) :
    Matrix (Fin N_u) (Fin N_e) ℝ := X.submatrix (fun j ↦ (c, j)) id

theorem componentAnomaly_def {C N_u N_e : ℕ}
    (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ) (c : Fin C) :
    componentAnomaly X c = X.submatrix (fun j ↦ (c, j)) id := by rfl

@[simp, grind =]
theorem componentAnomaly_apply {C N_u N_e : ℕ}
    (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ) (c : Fin C) (j : Fin N_u) (i : Fin N_e) :
    componentAnomaly X c j i = X (c, j) i := by rfl

/-- Diagonal `(c, c)` block `A_{cc} ∈ ℝ^{m × n}` of a multi-component operator `A`. -/
def componentBlock {C m n : ℕ} (A : Matrix (Fin C × Fin m) (Fin C × Fin n) ℝ) (c : Fin C) :
    Matrix (Fin m) (Fin n) ℝ := A.submatrix (fun i ↦ (c, i)) (fun j ↦ (c, j))

theorem componentBlock_def {C m n : ℕ}
    (A : Matrix (Fin C × Fin m) (Fin C × Fin n) ℝ) (c : Fin C) :
    componentBlock A c = A.submatrix (fun i ↦ (c, i)) (fun j ↦ (c, j)) := by rfl

@[simp, grind =]
theorem componentBlock_apply {C m n : ℕ}
    (A : Matrix (Fin C × Fin m) (Fin C × Fin n) ℝ) (c : Fin C) (i : Fin m) (j : Fin n) :
    componentBlock A c i j = A (c, i) (c, j) := by rfl

/-- Multi-component coordinate selection matrix formed from the `C`-fold block-diagonal operator
`blockDiagonal (fun _ : Fin C ↦ coordSelectMatrix e)` indexed on `Fin C × Fin n`. -/
def multiCoordSelectMatrix (C : ℕ) {n m : ℕ} (e : Fin m ↪ Fin n) :
    Matrix (Fin C × Fin n) (Fin C × Fin m) ℝ :=
  (Matrix.blockDiagonal fun _ : Fin C ↦ coordSelectMatrix e).submatrix
    (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem multiCoordSelectMatrix_def (C : ℕ) {n m : ℕ} (e : Fin m ↪ Fin n) :
    multiCoordSelectMatrix C e =
      (Matrix.blockDiagonal fun _ : Fin C ↦ coordSelectMatrix e).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by rfl

/-- Block-diagonal multi-component coordinate projection `diag(S Sᵀ, ..., S Sᵀ)` acting
identically on each of the `C` physical components over the common spatial mesh. -/
def multiCoordSelectProj (C : ℕ) {n m : ℕ} (e : Fin m ↪ Fin n) :
    Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ :=
  (Matrix.blockDiagonal fun _ : Fin C ↦ coordSelectProj e).submatrix
    (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem multiCoordSelectProj_def (C : ℕ) {n m : ℕ} (e : Fin m ↪ Fin n) :
    multiCoordSelectProj C e =
      (Matrix.blockDiagonal fun _ : Fin C ↦ coordSelectProj e).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by rfl

private theorem multiCoordSelectMatrix_eq_submatrix_one (C : ℕ) {n m : ℕ} (e : Fin m ↪ Fin n) :
    multiCoordSelectMatrix C e =
      (1 : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ).submatrix
        id ((Function.Embedding.refl (Fin C)).prodMap e) := by
  ext ⟨c, i⟩ ⟨c', j⟩
  simp only [multiCoordSelectMatrix, submatrix_apply, Equiv.prodComm_apply,
    blockDiagonal_apply, coordSelectMatrix_apply, id_eq, Matrix.one_apply]
  dsimp only [Function.Embedding.prodMap, Function.Embedding.refl]
  by_cases hc : c = c' <;> by_cases hi : i = e j <;> simp [hc, hi]

/-- The block-diagonal projection `multiCoordSelectProj C e` factors as `S_multi * S_multiᵀ`. -/
theorem multiCoordSelectProj_eq_mul_transpose (C : ℕ) {n m : ℕ} (e : Fin m ↪ Fin n) :
    multiCoordSelectProj C e = multiCoordSelectMatrix C e * (multiCoordSelectMatrix C e)ᵀ := by
  rw [multiCoordSelectProj, multiCoordSelectMatrix, transpose_submatrix, submatrix_mul_equiv]
  simp [← blockDiagonal_mul, coordSelectProj]

/-- Columns of `multiCoordSelectMatrix C e` are orthonormal. -/
@[simp]
theorem transpose_multiCoordSelectMatrix_mul_self (C : ℕ) {n m : ℕ} (e : Fin m ↪ Fin n) :
    (multiCoordSelectMatrix C e)ᵀ * multiCoordSelectMatrix C e = 1 := by
  rw [multiCoordSelectMatrix, transpose_submatrix, submatrix_mul_equiv,
    blockDiagonal_transpose, ← blockDiagonal_mul]
  ext ⟨c₁, i⟩ ⟨c₂, j⟩
  simp only [transpose_coordSelectMatrix_mul_self, submatrix_apply, Equiv.prodComm_apply,
    blockDiagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c₁ = c₂ <;> by_cases hi : i = j <;> simp [hc, hi]

/-- The block-diagonal projection `multiCoordSelectProj C e` equals its transpose. -/
@[simp]
theorem multiCoordSelectProj_transpose (C : ℕ) {n m : ℕ} (e : Fin m ↪ Fin n) :
    (multiCoordSelectProj C e)ᵀ = multiCoordSelectProj C e := by
  rw [multiCoordSelectProj_eq_mul_transpose, transpose_mul, transpose_transpose]

/-- The block-diagonal projection `multiCoordSelectProj C e` is symmetric. -/
theorem isSymm_multiCoordSelectProj (C : ℕ) {n m : ℕ} (e : Fin m ↪ Fin n) :
    (multiCoordSelectProj C e).IsSymm := multiCoordSelectProj_transpose C e

/-- The block-diagonal projection `multiCoordSelectProj C e` is idempotent. -/
@[simp]
theorem multiCoordSelectProj_mul_self (C : ℕ) {n m : ℕ} (e : Fin m ↪ Fin n) :
    multiCoordSelectProj C e * multiCoordSelectProj C e = multiCoordSelectProj C e := by
  rw [multiCoordSelectProj_eq_mul_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (multiCoordSelectMatrix C e)ᵀ,
    transpose_multiCoordSelectMatrix_mul_self, Matrix.one_mul]

/-- Action of `multiCoordSelectProj C e` on a multi-component vector `v`: retains `(c, j)` iff
spatial node `j` belongs to `Set.range e`. -/
@[simp]
theorem multiCoordSelectProj_mulVec_apply (C : ℕ) {n m : ℕ} (e : Fin m ↪ Fin n)
    (v : Fin C × Fin n → ℝ) (c : Fin C) (j : Fin n) :
    (multiCoordSelectProj C e *ᵥ v) (c, j) = if j ∈ Set.range e then v (c, j) else 0 := by
  classical
  simp only [mulVec, dotProduct, multiCoordSelectProj, submatrix_apply,
    Equiv.prodComm_apply, blockDiagonal_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · simpa [mulVec, dotProduct] using coordSelectProj_mulVec_apply e (fun i ↦ v (c, i)) j
  · intro c' _ hcc'; simp [Ne.symm hcc']
  · simp

/-- Congruating a positive definite multi-component covariance `R` by `multiCoordSelectMatrix C e`
yields a positive definite localized covariance matrix. -/
theorem posDef_transpose_multiCoordSelectMatrix_mul_mul_self (C : ℕ) {n m : ℕ}
    (e : Fin m ↪ Fin n) {R : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ} (hR : R.PosDef) :
    ((multiCoordSelectMatrix C e)ᵀ * R * multiCoordSelectMatrix C e).PosDef := by
  have hSub : (multiCoordSelectMatrix C e)ᵀ * R * multiCoordSelectMatrix C e =
      R.submatrix ((Function.Embedding.refl (Fin C)).prodMap e)
        ((Function.Embedding.refl (Fin C)).prodMap e) := by
    rw [multiCoordSelectMatrix_eq_submatrix_one, transpose_submatrix, transpose_one]
    exact Matrix.submatrix_one_mul_mul_submatrix_one _ R
  rw [hSub]; exact hR.submatrix ((Function.Embedding.refl (Fin C)).prodMap e).injective

/-- Uncoupled multi-component LETKF global update: assimilates each physical component `c : Fin C`
separately using its own diagonal observation operator `componentBlock H c`, anomaly block
`componentAnomaly X c`, and error covariance block `componentBlock R c`. -/
noncomputable def uncoupledMultiLETKFUpdate {C N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (H : Matrix (Fin C × Fin N_y) (Fin C × Fin N_u) ℝ)
    (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ) (R : Matrix (Fin C × Fin N_y) (Fin C × Fin N_y) ℝ)
    (innov : Fin C × Fin N_y → ℝ) (u_hat : Fin C × Fin N_u → ℝ) : Fin C × Fin N_u → ℝ :=
  fun ⟨c, k⟩ ↦
    letkfGlobalUpdate x x_o r (componentBlock H c) (componentAnomaly X c)
      (componentBlock R c) (fun ℓ ↦ innov (c, ℓ)) (fun j ↦ u_hat (c, j)) k

theorem uncoupledMultiLETKFUpdate_def {C N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (H : Matrix (Fin C × Fin N_y) (Fin C × Fin N_u) ℝ)
    (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ) (R : Matrix (Fin C × Fin N_y) (Fin C × Fin N_y) ℝ)
    (innov : Fin C × Fin N_y → ℝ) (u_hat : Fin C × Fin N_u → ℝ) :
    uncoupledMultiLETKFUpdate x x_o r H X R innov u_hat =
      fun ⟨c, k⟩ ↦
        letkfGlobalUpdate x x_o r (componentBlock H c) (componentAnomaly X c)
          (componentBlock R c) (fun ℓ ↦ innov (c, ℓ)) (fun j ↦ u_hat (c, j)) k := by rfl

/-- Shared ensemble weight vector for coupled multi-component LETKF on a local patch `(S, S_o)`,
combining innovations and forecast cross-covariances across all `C` components. -/
noncomputable def coupledMultiLocalWeight {C N_u N_y N_e m_k q_k : ℕ}
    (S : Matrix (Fin C × Fin N_u) (Fin C × Fin m_k) ℝ)
    (S_o : Matrix (Fin C × Fin N_y) (Fin C × Fin q_k) ℝ)
    (H : Matrix (Fin C × Fin N_y) (Fin C × Fin N_u) ℝ) (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ)
    (R : Matrix (Fin C × Fin N_y) (Fin C × Fin N_y) ℝ) (innov : Fin C × Fin N_y → ℝ) :
    Fin N_e → ℝ :=
  let Y_S := H * (S * Sᵀ) * X
  let R_loc := S_oᵀ * R * S_o
  ((1 + Y_Sᵀ * S_o * R_loc⁻¹ * S_oᵀ * Y_S)⁻¹ * Y_Sᵀ * S_o * R_loc⁻¹) *ᵥ (S_oᵀ *ᵥ innov)

/-- Positive definiteness of the coupled multi-component local LETKF precision matrix whenever
`R` is positive definite and `S_o = multiCoordSelectMatrix C e_o`. -/
theorem posDef_coupledMultiLocalPrecision {C N_u N_y N_e m_k q_k : ℕ}
    (S : Matrix (Fin C × Fin N_u) (Fin C × Fin m_k) ℝ) (e_o : Fin q_k ↪ Fin N_y)
    (H : Matrix (Fin C × Fin N_y) (Fin C × Fin N_u) ℝ) (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ)
    {R : Matrix (Fin C × Fin N_y) (Fin C × Fin N_y) ℝ} (hR : R.PosDef) :
    let S_o := multiCoordSelectMatrix C e_o
    let Y_S := H * (S * Sᵀ) * X
    let R_loc := S_oᵀ * R * S_o
    (1 + Y_Sᵀ * S_o * R_loc⁻¹ * S_oᵀ * Y_S).PosDef := by
  intro S_o Y_S R_loc
  have hRloc : R_loc.PosDef := posDef_transpose_multiCoordSelectMatrix_mul_mul_self C e_o hR
  have hEq : 1 + Y_Sᵀ * S_o * R_loc⁻¹ * S_oᵀ * Y_S =
      1 + (S_oᵀ * Y_S)ᵀ * R_loc⁻¹ * (S_oᵀ * Y_S) := by simp [transpose_mul, Matrix.mul_assoc]
  rw [hEq]; exact posDef_etkfPrecision_gen (S_oᵀ * Y_S) hRloc

/-- Coupled multi-component local patch analysis update on a spatial patch selected by `S`. -/
noncomputable def coupledMultiPatchUpdate {C N_u N_y N_e m_k q_k : ℕ}
    (S : Matrix (Fin C × Fin N_u) (Fin C × Fin m_k) ℝ)
    (S_o : Matrix (Fin C × Fin N_y) (Fin C × Fin q_k) ℝ)
    (H : Matrix (Fin C × Fin N_y) (Fin C × Fin N_u) ℝ) (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ)
    (R : Matrix (Fin C × Fin N_y) (Fin C × Fin N_y) ℝ) (innov : Fin C × Fin N_y → ℝ)
    (u_hat : Fin C × Fin N_u → ℝ) : Fin C × Fin N_u → ℝ :=
  (S * Sᵀ) *ᵥ u_hat + (S * Sᵀ) *ᵥ (X *ᵥ coupledMultiLocalWeight S S_o H X R innov)

/-- Coupled multi-component LETKF global analysis update assembled across all components and mesh
nodes using block-diagonal projections `diag(S_k S_kᵀ, ..., S_k S_kᵀ)`. -/
noncomputable def coupledMultiLETKFUpdate {C N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (H : Matrix (Fin C × Fin N_y) (Fin C × Fin N_u) ℝ)
    (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ) (R : Matrix (Fin C × Fin N_y) (Fin C × Fin N_y) ℝ)
    (innov : Fin C × Fin N_y → ℝ) (u_hat : Fin C × Fin N_u → ℝ) : Fin C × Fin N_u → ℝ :=
  ∑ ck : Fin C × Fin N_u,
    vecMulVec (Pi.single ck (1 : ℝ)) (Pi.single ck (1 : ℝ)) *ᵥ
      coupledMultiPatchUpdate
        (multiCoordSelectMatrix C (ballIndexEmbedding x (x ck.2) (r ck.2)))
        (multiCoordSelectMatrix C (ballIndexEmbedding x_o (x ck.2) (r ck.2))) H X R innov u_hat

theorem coupledMultiLETKFUpdate_def {C N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (H : Matrix (Fin C × Fin N_y) (Fin C × Fin N_u) ℝ)
    (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ) (R : Matrix (Fin C × Fin N_y) (Fin C × Fin N_y) ℝ)
    (innov : Fin C × Fin N_y → ℝ) (u_hat : Fin C × Fin N_u → ℝ) :
    coupledMultiLETKFUpdate x x_o r H X R innov u_hat =
      ∑ ck : Fin C × Fin N_u,
        vecMulVec (Pi.single ck (1 : ℝ)) (Pi.single ck (1 : ℝ)) *ᵥ
          coupledMultiPatchUpdate
            (multiCoordSelectMatrix C (ballIndexEmbedding x (x ck.2) (r ck.2)))
            (multiCoordSelectMatrix C (ballIndexEmbedding x_o (x ck.2) (r ck.2)))
            H X R innov u_hat := by rfl

/-- Coordinatewise evaluation of `coupledMultiLETKFUpdate` at `(c, k)` whenever `0 ≤ r k`. -/
theorem coupledMultiLETKFUpdate_apply {C N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (H : Matrix (Fin C × Fin N_y) (Fin C × Fin N_u) ℝ)
    (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ) (R : Matrix (Fin C × Fin N_y) (Fin C × Fin N_y) ℝ)
    (innov : Fin C × Fin N_y → ℝ) (u_hat : Fin C × Fin N_u → ℝ)
    (c : Fin C) {k : Fin N_u} (hr : 0 ≤ r k) :
    coupledMultiLETKFUpdate x x_o r H X R innov u_hat (c, k) =
      u_hat (c, k) +
        (X *ᵥ coupledMultiLocalWeight
          (multiCoordSelectMatrix C (ballIndexEmbedding x (x k) (r k)))
          (multiCoordSelectMatrix C (ballIndexEmbedding x_o (x k) (r k))) H X R innov) (c, k) := by
  simp only [coupledMultiLETKFUpdate, Finset.sum_apply, vecMulVec_single_one_mulVec_apply]
  rw [Finset.sum_eq_single (c, k)]
  · simp only [↓reduceIte, coupledMultiPatchUpdate, Pi.add_apply,
      ← multiCoordSelectProj_eq_mul_transpose]
    simp [multiCoordSelectProj_mulVec_apply, hr]
  · intro ck _ hck; simp [Ne.symm hck]
  · simp

private def finOneProdEquiv (n : ℕ) : Fin 1 × Fin n ≃ Fin n where
  toFun p := p.2
  invFun j := (0, j)
  left_inv p := by rcases p with ⟨c, j⟩; simp [Subsingleton.elim c 0]
  right_inv _ := rfl

/-- For a single-component system (`C = 1`), coupled and uncoupled multi-component LETKF updates
coincide identically for all inputs. -/
theorem coupledMultiLETKFUpdate_eq_uncoupled_of_single_component {N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (H : Matrix (Fin 1 × Fin N_y) (Fin 1 × Fin N_u) ℝ)
    (X : Matrix (Fin 1 × Fin N_u) (Fin N_e) ℝ) (R : Matrix (Fin 1 × Fin N_y) (Fin 1 × Fin N_y) ℝ)
    (innov : Fin 1 × Fin N_y → ℝ) (u_hat : Fin 1 × Fin N_u → ℝ) :
    coupledMultiLETKFUpdate x x_o r H X R innov u_hat =
      uncoupledMultiLETKFUpdate x x_o r H X R innov u_hat := by
  ext ⟨c, k⟩
  rw [Subsingleton.elim c 0]
  simp only [coupledMultiLETKFUpdate, uncoupledMultiLETKFUpdate, letkfGlobalUpdate,
    Finset.sum_apply, vecMulVec_single_one_mulVec_apply]
  rw [Finset.sum_eq_single ((0 : Fin 1), k), Finset.sum_eq_single k]
  · simp only [↓reduceIte, coupledMultiPatchUpdate, letkfBallPatchUpdate, letkfLocalPatchUpdate,
      Pi.add_apply, ← multiCoordSelectProj_eq_mul_transpose, ← coordSelectProj_def]
    set e_k := ballIndexEmbedding x (x k) (r k)
    set e_ok := ballIndexEmbedding x_o (x k) (r k)
    have hW : coupledMultiLocalWeight (multiCoordSelectMatrix 1 e_k)
        (multiCoordSelectMatrix 1 e_ok) H X R innov =
        letkfLocalWeight (coordSelectMatrix e_k) (coordSelectMatrix e_ok)
          (componentBlock H 0) (componentAnomaly X 0) (componentBlock R 0)
          (fun ℓ ↦ innov (0, ℓ)) := by
      set Y₀ := (coordSelectMatrix e_ok)ᵀ *
        (componentBlock H 0 * (coordSelectMatrix e_k * (coordSelectMatrix e_k)ᵀ) *
          componentAnomaly X 0)
      set R₀ := (coordSelectMatrix e_ok)ᵀ * componentBlock R 0 * coordSelectMatrix e_ok
      set eq_o := finOneProdEquiv (ballCard x_o (x k) (r k))
      have hYm : (multiCoordSelectMatrix 1 e_ok)ᵀ *
          (H * (multiCoordSelectMatrix 1 e_k * (multiCoordSelectMatrix 1 e_k)ᵀ) * X) =
          Y₀.submatrix eq_o id := by
        ext ⟨c₁, a⟩ i; rw [Subsingleton.elim c₁ 0]
        simp only [Y₀, multiCoordSelectMatrix, eq_o, finOneProdEquiv, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_one, submatrix_apply, Equiv.prodComm_apply,
          blockDiagonal_apply, transpose_apply, id_eq, componentBlock_apply,
          componentAnomaly_apply, Prod.swap_prod_mk, ↓reduceIte]
        rfl
      have hRm : (multiCoordSelectMatrix 1 e_ok)ᵀ * R * multiCoordSelectMatrix 1 e_ok =
          R₀.submatrix eq_o eq_o := by
        ext ⟨c₁, a⟩ ⟨c₂, b⟩; rw [Subsingleton.elim c₁ 0, Subsingleton.elim c₂ 0]
        simp [R₀, multiCoordSelectMatrix, eq_o, finOneProdEquiv, Matrix.mul_apply,
          Fintype.sum_prod_type]
      have hRmInv : ((multiCoordSelectMatrix 1 e_ok)ᵀ * R * multiCoordSelectMatrix 1 e_ok)⁻¹ =
          R₀⁻¹.submatrix eq_o eq_o := by rw [hRm, inv_submatrix_equiv]
      have hForm1 : coupledMultiLocalWeight (multiCoordSelectMatrix 1 e_k)
          (multiCoordSelectMatrix 1 e_ok) H X R innov =
          (1 + (Y₀.submatrix eq_o id)ᵀ * R₀⁻¹.submatrix eq_o eq_o * (Y₀.submatrix eq_o id))⁻¹ *ᵥ
            (((Y₀.submatrix eq_o id)ᵀ * R₀⁻¹.submatrix eq_o eq_o) *ᵥ
              ((multiCoordSelectMatrix 1 e_ok)ᵀ *ᵥ innov)) := by
        dsimp only [coupledMultiLocalWeight]
        rw [← hYm, ← hRmInv, mulVec_mulVec]; simp [transpose_mul, Matrix.mul_assoc]
      have hForm2 : letkfLocalWeight (coordSelectMatrix e_k) (coordSelectMatrix e_ok)
          (componentBlock H 0) (componentAnomaly X 0) (componentBlock R 0)
          (fun ℓ ↦ innov (0, ℓ)) =
          (1 + Y₀ᵀ * R₀⁻¹ * Y₀)⁻¹ *ᵥ
            ((Y₀ᵀ * R₀⁻¹) *ᵥ ((coordSelectMatrix e_ok)ᵀ *ᵥ fun ℓ ↦ innov (0, ℓ))) := by
        dsimp only [letkfLocalWeight, Y₀, R₀]
        rw [mulVec_mulVec]; simp [transpose_mul, Matrix.mul_assoc]
      have hGram : (Y₀.submatrix eq_o id)ᵀ * R₀⁻¹.submatrix eq_o eq_o * (Y₀.submatrix eq_o id) =
          Y₀ᵀ * R₀⁻¹ * Y₀ := by
        ext i₁ i₂; simp [Matrix.mul_apply, Fintype.sum_prod_type, eq_o, finOneProdEquiv]
      rw [hForm1, hForm2, hGram]
      refine congrArg ((1 + Y₀ᵀ * R₀⁻¹ * Y₀)⁻¹ *ᵥ ·) ?_
      ext i
      simp [mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
        multiCoordSelectMatrix, eq_o, finOneProdEquiv]
    rw [hW]
    simp only [multiCoordSelectProj_mulVec_apply, coordSelectProj_mulVec_apply]
    have hXv : ∀ w : Fin N_e → ℝ, (X *ᵥ w) (0, k) = (componentAnomaly X 0 *ᵥ w) k := fun _ ↦ rfl
    by_cases hk : k ∈ Set.range e_k <;> simp [hk, hXv]
  · intro j _ hjk; simp [Ne.symm hjk]
  · simp
  · intro ck _ hck; simp [Ne.symm hck]
  · simp

/-- When `H` and `R` are block-diagonal across components (`R` positive definite, `0 ≤ r k`) and
distinct components have zero forecast cross-covariance
(`c₁ ≠ c₂ → componentAnomaly X c₁ * (componentAnomaly X c₂)ᵀ = 0`), coupled and uncoupled
multi-component LETKF updates coincide identically across all `C` components. -/
theorem coupledMultiLETKFUpdate_eq_uncoupled_of_zero_crossCov {C N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (hr : ∀ k : Fin N_u, 0 ≤ r k)
    (H : Matrix (Fin C × Fin N_y) (Fin C × Fin N_u) ℝ) (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ)
    {R : Matrix (Fin C × Fin N_y) (Fin C × Fin N_y) ℝ} (hR : R.PosDef)
    (innov : Fin C × Fin N_y → ℝ) (u_hat : Fin C × Fin N_u → ℝ)
    (hH_diag : ∀ c₁ c₂ ℓ j, c₁ ≠ c₂ → H (c₁, ℓ) (c₂, j) = 0)
    (hR_diag : ∀ c₁ c₂ ℓ ℓ', c₁ ≠ c₂ → R (c₁, ℓ) (c₂, ℓ') = 0)
    (hX_orth : ∀ c₁ c₂, c₁ ≠ c₂ → componentAnomaly X c₁ * (componentAnomaly X c₂)ᵀ = 0) :
    coupledMultiLETKFUpdate x x_o r H X R innov u_hat =
      uncoupledMultiLETKFUpdate x x_o r H X R innov u_hat := by
  ext ⟨c, k⟩
  rw [coupledMultiLETKFUpdate_apply x x_o r H X R innov u_hat c (hr k),
    uncoupledMultiLETKFUpdate,
    letkfGlobalUpdate_apply x x_o r (componentBlock H c) (componentAnomaly X c)
      (componentBlock R c) (fun ℓ ↦ innov (c, ℓ)) (fun j ↦ u_hat (c, j)) (hr k)]
  congr 1
  set e_k := ballIndexEmbedding x (x k) (r k); set e_ok := ballIndexEmbedding x_o (x k) (r k)
  set S := coordSelectMatrix e_k; set S_o := coordSelectMatrix e_ok
  set S_m := multiCoordSelectMatrix C e_k; set So_m := multiCoordSelectMatrix C e_ok
  have hRm : (So_mᵀ * R * So_m).PosDef :=
    posDef_transpose_multiCoordSelectMatrix_mul_mul_self C e_ok hR
  have hRc : ∀ c' : Fin C, (componentBlock R c').PosDef :=
    fun c' ↦ hR.submatrix (fun i₁ i₂ h ↦ by simpa using h)
  have hRloc_c : ∀ c' : Fin C, (S_oᵀ * componentBlock R c' * S_o).PosDef :=
    fun c' ↦ posDef_transpose_coordSelectMatrix_mul_mul_self e_ok (hRc c')
  set Z_m := H * (S_m * S_mᵀ) * X
  set Z_c := fun c' : Fin C ↦ componentBlock H c' * (S * Sᵀ) * componentAnomaly X c'
  set Y_m := So_mᵀ * Z_m; set Y_c := fun c' : Fin C ↦ S_oᵀ * Z_c c'
  have hZ_entry : ∀ (c₁ : Fin C) (ℓ : Fin N_y) (i : Fin N_e), Z_m (c₁, ℓ) i = Z_c c₁ ℓ i := by
    intro c₁ ℓ i
    have hSmX : ∀ (c₂ : Fin C) (j : Fin N_u),
        ((S_m * S_mᵀ) * X) (c₂, j) i = ((S * Sᵀ) * componentAnomaly X c₂) j i := by
      intro c₂ j
      change ((multiCoordSelectMatrix C e_k * (multiCoordSelectMatrix C e_k)ᵀ) *ᵥ
          fun p ↦ X p i) (c₂, j) =
        ((coordSelectMatrix e_k * (coordSelectMatrix e_k)ᵀ) *ᵥ fun j' ↦ X (c₂, j') i) j
      rw [← multiCoordSelectProj_eq_mul_transpose, ← coordSelectProj_def]
      simp [multiCoordSelectProj_mulVec_apply, coordSelectProj_mulVec_apply]
    have hZm_eq : Z_m (c₁, ℓ) i = (H * ((S_m * S_mᵀ) * X)) (c₁, ℓ) i := by
      simp [Z_m, Matrix.mul_assoc]
    have hZc_eq : Z_c c₁ ℓ i = (componentBlock H c₁ * ((S * Sᵀ) * componentAnomaly X c₁)) ℓ i := by
      simp [Z_c, Matrix.mul_assoc]
    rw [hZm_eq, hZc_eq, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single c₁]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hSmX c₁ j]; rfl
    · intro c₂ _ hc₂; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hH_diag c₁ c₂ ℓ j hc₂.symm, zero_mul]
    · simp
  have hYm_entry : ∀ (c' : Fin C) (a : Fin (ballCard x_o (x k) (r k))) (i : Fin N_e),
      Y_m (c', a) i = Y_c c' a i := by
    intro c' a i
    change ((multiCoordSelectMatrix C e_ok)ᵀ * Z_m) (c', a) i = (S_oᵀ * Z_c c') a i
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, multiCoordSelectMatrix,
      submatrix_apply, Equiv.prodComm_apply, blockDiagonal_apply]
    rw [Finset.sum_eq_single c']
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [Prod.swap_prod_mk, ↓reduceIte, hZ_entry c' ℓ i]; rfl
    · intro c₁ _ hc₁; simp [hc₁]
    · simp
  have hRm_entry : ∀ (c₁ c₂ : Fin C) (a b : Fin (ballCard x_o (x k) (r k))),
      (So_mᵀ * R * So_m) (c₁, a) (c₂, b) =
        if c₁ = c₂ then (S_oᵀ * componentBlock R c₁ * S_o) a b else 0 := by
    intro c₁ c₂ a b
    change ((multiCoordSelectMatrix C e_ok)ᵀ * R * multiCoordSelectMatrix C e_ok) (c₁, a) (c₂, b) =
      if c₁ = c₂ then ((coordSelectMatrix e_ok)ᵀ * componentBlock R c₁ *
        coordSelectMatrix e_ok) a b else 0
    rw [multiCoordSelectMatrix_eq_submatrix_one, transpose_submatrix, transpose_one,
      Matrix.submatrix_one_mul_mul_submatrix_one, transpose_coordSelectMatrix_mul_mul_self]
    simp only [submatrix_apply]; dsimp only [Function.Embedding.prodMap, Function.Embedding.refl]
    by_cases hc : c₁ = c₂
    · subst hc; simp [componentBlock]
    · simp [hc, hR_diag c₁ c₂ (e_ok a) (e_ok b) hc]
  have hYc_orth : ∀ c₁ c₂ : Fin C, c₁ ≠ c₂ → Y_c c₁ * (Y_c c₂)ᵀ = 0 := fun c₁ c₂ hne ↦ by
    calc
      Y_c c₁ * (Y_c c₂)ᵀ = S_oᵀ * componentBlock H c₁ * (S * Sᵀ) *
          (componentAnomaly X c₁ * (componentAnomaly X c₂)ᵀ) *
          ((S * Sᵀ)ᵀ * (componentBlock H c₂)ᵀ * S_o) := by
        simp [Y_c, Z_c, transpose_mul, Matrix.mul_assoc]
      _ = 0 := by simp [hX_orth c₁ c₂ hne]
  set B_c := fun c' : Fin C ↦ Y_c c' * (Y_c c')ᵀ + (S_oᵀ * componentBlock R c' * S_o)
  have hBc_pos : ∀ c' : Fin C, (B_c c').PosDef := fun c' ↦ by
    have hPSD : (Y_c c' * (Y_c c')ᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose (Y_c c')
    exact PosDef.posSemidef_add hPSD (hRloc_c c')
  set D_inv : Matrix (Fin C × Fin (ballCard x_o (x k) (r k)))
      (Fin C × Fin (ballCard x_o (x k) (r k))) ℝ :=
    Matrix.of fun ⟨c₁, a⟩ ⟨c₂, b⟩ ↦ if c₁ = c₂ then (B_c c₁)⁻¹ a b else 0
  have hBm_entry : ∀ (c₁ c₂ : Fin C) (a b : Fin (ballCard x_o (x k) (r k))),
      (Y_m * Y_mᵀ + So_mᵀ * R * So_m) (c₁, a) (c₂, b) =
        if c₁ = c₂ then B_c c₁ a b else 0 := by
    intro c₁ c₂ a b
    have hYYm : (Y_m * Y_mᵀ) (c₁, a) (c₂, b) = (Y_c c₁ * (Y_c c₂)ᵀ) a b := by
      simp [Matrix.mul_apply, hYm_entry]
    rw [Matrix.add_apply, hYYm, hRm_entry]
    by_cases hc : c₁ = c₂
    · subst hc; simp [B_c]
    · have h0 : (Y_c c₁ * (Y_c c₂)ᵀ) a b = 0 := by rw [hYc_orth c₁ c₂ hc]; rfl
      simp [hc, h0]
  have hBm_pos : (Y_m * Y_mᵀ + So_mᵀ * R * So_m).PosDef := by
    have hPSD : (Y_m * Y_mᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose Y_m
    exact PosDef.posSemidef_add hPSD hRm
  have hBm_inv : (Y_m * Y_mᵀ + So_mᵀ * R * So_m)⁻¹ = D_inv := by
    have hDet : IsUnit (Y_m * Y_mᵀ + So_mᵀ * R * So_m).det :=
      (isUnit_iff_isUnit_det _).mp hBm_pos.isUnit
    have hMul : (Y_m * Y_mᵀ + So_mᵀ * R * So_m) * D_inv = 1 := by
      ext ⟨c₁, a⟩ ⟨c₂, b⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, hBm_entry, D_inv, of_apply,
        Matrix.one_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single c₁]
      · by_cases hc : c₁ = c₂
        · subst hc
          have hDet_c : IsUnit (B_c c₁).det := (isUnit_iff_isUnit_det _).mp (hBc_pos c₁).isUnit
          simpa [Matrix.mul_apply, Matrix.one_apply] using
            congr_fun (congr_fun (mul_nonsing_inv (B_c c₁) hDet_c) a) b
        · simp [hc]
      · intro c' _ hc'; simp [Ne.symm hc']
      · simp
    calc
      (Y_m * Y_mᵀ + So_mᵀ * R * So_m)⁻¹
        = (Y_m * Y_mᵀ + So_mᵀ * R * So_m)⁻¹ *
            ((Y_m * Y_mᵀ + So_mᵀ * R * So_m) * D_inv) := by rw [hMul, Matrix.mul_one]
      _ = D_inv := nonsing_inv_mul_cancel_left _ _ hDet
  have hW_coupled : coupledMultiLocalWeight S_m So_m H X R innov =
      (Y_mᵀ * D_inv) *ᵥ (So_mᵀ *ᵥ innov) := by
    have hGain := woodbury_gain_gen Y_m hRm
    have hDef : coupledMultiLocalWeight S_m So_m H X R innov =
        ((1 + Y_mᵀ * (So_mᵀ * R * So_m)⁻¹ * Y_m)⁻¹ * Y_mᵀ *
          (So_mᵀ * R * So_m)⁻¹) *ᵥ (So_mᵀ *ᵥ innov) := by
      simp [coupledMultiLocalWeight, Y_m, Z_m, transpose_mul, Matrix.mul_assoc]
    rw [hDef, ← hGain, hBm_inv]
  have hW_uncoupled : letkfLocalWeight S S_o (componentBlock H c) (componentAnomaly X c)
      (componentBlock R c) (fun ℓ ↦ innov (c, ℓ)) =
      ((Y_c c)ᵀ * (B_c c)⁻¹) *ᵥ (S_oᵀ *ᵥ fun ℓ ↦ innov (c, ℓ)) := by
    rw [letkfLocalWeight_eq_etkfWeightEnsSpace, etkfWeightEnsSpace]
    rw [← etkfGain_woodbury_eq (Y_c c) (hRloc_c c)]
  have hInnov_m : ∀ (c' : Fin C) (a : Fin (ballCard x_o (x k) (r k))),
      (So_mᵀ *ᵥ innov) (c', a) = (S_oᵀ *ᵥ fun ℓ ↦ innov (c', ℓ)) a := by
    intro c' a
    change ((multiCoordSelectMatrix C e_ok)ᵀ *ᵥ innov) (c', a) = (S_oᵀ *ᵥ fun ℓ ↦ innov (c', ℓ)) a
    simp only [mulVec, dotProduct, transpose_apply, multiCoordSelectMatrix, submatrix_apply,
      Equiv.prodComm_apply, blockDiagonal_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c']
    · simp only [Prod.swap_prod_mk, ↓reduceIte]; rfl
    · intro c₁ _ hc₁; simp [hc₁]
    · simp
  have hYmD : ∀ (i : Fin N_e) (c₁ : Fin C) (a : Fin (ballCard x_o (x k) (r k))),
      (Y_mᵀ * D_inv) i (c₁, a) = ((Y_c c₁)ᵀ * (B_c c₁)⁻¹) i a := by
    intro i c₁ a
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, hYm_entry, D_inv, of_apply]
    rw [Finset.sum_eq_single c₁]
    · simp
    · intro c₂ _ hc₂; simp [hc₂]
    · simp
  have hW_sum : (Y_mᵀ * D_inv) *ᵥ (So_mᵀ *ᵥ innov) =
      ∑ c₁ : Fin C, ((Y_c c₁)ᵀ * (B_c c₁)⁻¹) *ᵥ (S_oᵀ *ᵥ fun ℓ ↦ innov (c₁, ℓ)) := by
    ext i
    rw [Finset.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hYmD i c₁ a, hInnov_m c₁ a]
  have hXY_orth : ∀ c' : Fin C, c ≠ c' → componentAnomaly X c * (Y_c c')ᵀ = 0 := fun c' hne ↦ by
    calc
      componentAnomaly X c * (Y_c c')ᵀ
        = (componentAnomaly X c * (componentAnomaly X c')ᵀ) *
            ((S * Sᵀ)ᵀ * (componentBlock H c')ᵀ * S_o) := by
          simp [Y_c, Z_c, transpose_mul, Matrix.mul_assoc]
      _ = 0 := by simp [hX_orth c c' hne]
  change (componentAnomaly X c *ᵥ coupledMultiLocalWeight S_m So_m H X R innov) k = _
  rw [hW_coupled, hW_sum, hW_uncoupled, mulVec_sum, Finset.sum_apply, Finset.sum_eq_single c]
  · intro c₁ _ hc₁; rw [mulVec_mulVec, ← Matrix.mul_assoc, hXY_orth c₁ hc₁.symm]; simp
  · simp

/-- When component `c` is unobserved (`componentBlock H c = 0`) and `0 ≤ r k`, uncoupled
multi-component LETKF leaves component `c` unchanged (`= u_hat (c, k)`), regardless of any
nonzero cross-component forecast covariances. -/
theorem uncoupledMultiLETKFUpdate_unobserved_eq_forecast {C N_u N_y N_e d : ℕ}
    (x : Fin N_u → EuclideanSpace ℝ (Fin d)) (x_o : Fin N_y → EuclideanSpace ℝ (Fin d))
    (r : Fin N_u → ℝ) (H : Matrix (Fin C × Fin N_y) (Fin C × Fin N_u) ℝ)
    (X : Matrix (Fin C × Fin N_u) (Fin N_e) ℝ) (R : Matrix (Fin C × Fin N_y) (Fin C × Fin N_y) ℝ)
    (innov : Fin C × Fin N_y → ℝ) (u_hat : Fin C × Fin N_u → ℝ)
    (c : Fin C) (hHc : componentBlock H c = 0) {k : Fin N_u} (hr : 0 ≤ r k) :
    uncoupledMultiLETKFUpdate x x_o r H X R innov u_hat (c, k) = u_hat (c, k) := by
  rw [uncoupledMultiLETKFUpdate,
    letkfGlobalUpdate_apply x x_o r (componentBlock H c) (componentAnomaly X c)
      (componentBlock R c) (fun ℓ ↦ innov (c, ℓ)) (fun j ↦ u_hat (c, j)) hr]
  simp [letkfLocalWeight, hHc]

/-- Concrete two-component (`C = 2`) separation theorem on a two-node, two-observation, two-member,
two-dimensional mesh: when component `0` is observed and component `1` is unobserved (`H` reads
only component `0`) with nonzero cross-component forecast covariance
`componentAnomaly X 1 * (componentAnomaly X 0)ᵀ ≠ 0`, `uncoupledMultiLETKFUpdate` leaves component
`1` equal to `u_hat (1, ·)` whereas `coupledMultiLETKFUpdate` produces a nonzero cross-covariance
analysis increment on component `1`. -/
theorem exists_coupled_ne_uncoupled_twoComponent :
    ∃ (x x_o : Fin 2 → EuclideanSpace ℝ (Fin 2)) (r : Fin 2 → ℝ)
      (H R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (X : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ) (innov u_hat : Fin 2 × Fin 2 → ℝ),
      R.PosDef ∧ (∀ ℓ j : Fin 2, H (0, ℓ) (1, j) = 0) ∧
      (∀ (c : Fin 2) (ℓ j : Fin 2), H (1, ℓ) (c, j) = 0) ∧
      componentAnomaly X 1 * (componentAnomaly X 0)ᵀ ≠ 0 ∧
      (∀ k : Fin 2,
        uncoupledMultiLETKFUpdate x x_o r H X R innov u_hat (1, k) = u_hat (1, k)) ∧
      coupledMultiLETKFUpdate x x_o r H X R innov u_hat (1, 0) ≠ u_hat (1, 0) := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let x_o : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let r : Fin 2 → ℝ := fun _ ↦ 1
  let H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun ⟨c₁, ℓ⟩ ⟨c₂, j⟩ ↦ if c₁ = 0 ∧ c₂ = 0 ∧ ℓ = j then 1 else 0
  let X : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := Matrix.of fun ⟨_, j⟩ i ↦ if j = i then 1 else 0
  let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
  let innov : Fin 2 × Fin 2 → ℝ := fun ⟨c, ℓ⟩ ↦ if c = 0 ∧ ℓ = 0 then 1 else 0
  let u_hat : Fin 2 × Fin 2 → ℝ := 0
  refine ⟨x, x_o, r, H, R, X, innov, u_hat, PosDef.one, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ j; simp [H]
  · intro c ℓ j; simp [H]
  · intro hZero
    have h00 : (componentAnomaly X 1 * (componentAnomaly X 0)ᵀ) 0 0 = 0 := by rw [hZero]; rfl
    have hOne : (componentAnomaly X 1 * (componentAnomaly X 0)ᵀ) 0 0 = 1 := by
      simp [componentAnomaly, X, Matrix.mul_apply]
    linarith
  · intro k
    have hH1 : componentBlock H 1 = 0 := by ext ℓ j; simp [componentBlock, H]
    exact uncoupledMultiLETKFUpdate_unobserved_eq_forecast x x_o r H X R innov u_hat 1 hH1
      (by simp [r])
  · rw [coupledMultiLETKFUpdate_apply x x_o r H X R innov u_hat 1 (by simp [r])]
    simp only [u_hat, Pi.zero_apply, zero_add, ne_eq]
    set e_k := ballIndexEmbedding x (x 0) (r 0)
    set e_ok := ballIndexEmbedding x_o (x 0) (r 0)
    set S_m := multiCoordSelectMatrix 2 e_k; set So_m := multiCoordSelectMatrix 2 e_ok
    have hMultiOne : ∀ {m : ℕ} (e : Fin m ↪ Fin 2), (∀ i : Fin 2, i ∈ Set.range e) →
        multiCoordSelectMatrix 2 e * (multiCoordSelectMatrix 2 e)ᵀ = 1 := by
      intro m e he; rw [← multiCoordSelectProj_eq_mul_transpose]; ext ⟨c₁, i⟩ ⟨c₂, j⟩
      simp only [multiCoordSelectProj, submatrix_apply, Equiv.prodComm_apply,
        blockDiagonal_apply, coordSelectProj_eq_one_of_mem_range e he,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases hc : c₁ = c₂ <;> by_cases hi : i = j <;> simp [hc, hi]
    have hSmProj : S_m * S_mᵀ = 1 :=
      hMultiOne e_k fun j ↦ by simp [e_k, range_ballIndexEmbedding, x, r]
    have hSomProj : So_m * So_mᵀ = 1 :=
      hMultiOne e_ok fun ℓ ↦ by simp [e_ok, range_ballIndexEmbedding, x, x_o, r]
    have hRloc : So_mᵀ * R * So_m = 1 := by simp [R, So_m]
    have hYS : H * (S_m * S_mᵀ) * X = H * X := by rw [hSmProj, Matrix.mul_one]
    have hHX_gram : (H * X)ᵀ * (H * X) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i₁ i₂
      have hHX : ∀ (c : Fin 2) (ℓ i : Fin 2),
          (H * X) (c, ℓ) i = if c = 0 ∧ ℓ = i then 1 else 0 := by
        intro c ℓ i
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, H, X, of_apply]
        fin_cases c <;> fin_cases ℓ <;> fin_cases i <;> simp
      simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        hHX, Matrix.one_apply]
      fin_cases i₁ <;> fin_cases i₂ <;> simp
    have hPrec : 1 + (H * (S_m * S_mᵀ) * X)ᵀ * So_m * (So_mᵀ * R * So_m)⁻¹ * So_mᵀ *
        (H * (S_m * S_mᵀ) * X) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hYS, hRloc, inv_one, Matrix.mul_one]
      have hMid : (H * X)ᵀ * So_m * So_mᵀ * (H * X) = (H * X)ᵀ * (H * X) := by
        calc
          (H * X)ᵀ * So_m * So_mᵀ * (H * X)
            = (H * X)ᵀ * (So_m * So_mᵀ) * (H * X) := by simp only [Matrix.mul_assoc]
          _ = (H * X)ᵀ * (H * X) := by rw [hSomProj, Matrix.mul_one]
      rw [hMid, hHX_gram]; ext i₁ i₂; simp [Matrix.one_apply]; split_ifs <;> norm_num
    have hPrecInv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hProd : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
        ext i₁ i₂; simp [Matrix.mul_apply, Matrix.one_apply]
      have hDet : IsUnit ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by simp
      calc
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹
          = ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
              (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
                ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by rw [hProd, Matrix.mul_one]
        _ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := nonsing_inv_mul_cancel_left _ _ hDet
    have hWeight : coupledMultiLocalWeight S_m So_m H X R innov =
        (2⁻¹ : ℝ) • ((H * X)ᵀ *ᵥ innov) := by
      dsimp only [coupledMultiLocalWeight]
      have hAssoc : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (H * X)ᵀ * So_m * So_mᵀ =
          (2⁻¹ : ℝ) • (H * X)ᵀ := by
        calc
          ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (H * X)ᵀ * So_m * So_mᵀ
            = ((2⁻¹ : ℝ) • (H * X)ᵀ) * (So_m * So_mᵀ) := by simp [Matrix.mul_assoc]
          _ = (2⁻¹ : ℝ) • (H * X)ᵀ := by rw [hSomProj, Matrix.mul_one]
      rw [hPrec, hPrecInv, hYS, hRloc, inv_one, Matrix.mul_one, mulVec_mulVec, hAssoc, smul_mulVec]
    rw [hWeight]
    have hVal : (X *ᵥ (2⁻¹ : ℝ) • ((H * X)ᵀ *ᵥ innov)) (1, 0) = (2⁻¹ : ℝ) := by
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.mul_apply, H, X, innov]
    rw [hVal]; norm_num

/-! ### 4. Exponential Metric-Tensor Dynamic Localization -/

/-- Nodal metric-tensor determinant truncated above at cutoff parameter `c`:
`d_i = min(det(M_i), c)`. -/
noncomputable def mtTruncatedDet {N_u d : ℕ}
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (i : Fin N_u) : ℝ :=
  min (M i).det c

theorem mtTruncatedDet_def {N_u d : ℕ}
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (i : Fin N_u) :
    mtTruncatedDet M c i = min (M i).det c := by rfl

/-- Minimum truncated metric-tensor determinant `d_min = min_i d_i` across a nonempty spatial
mesh. -/
noncomputable def mtMinTruncatedDet {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) (c : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (mtTruncatedDet M c)

theorem mtMinTruncatedDet_def {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    mtMinTruncatedDet M c = Finset.univ.inf' Finset.univ_nonempty (mtTruncatedDet M c) := by rfl

/-- Minimum raw nodal metric-tensor determinant `min_i det(M_i)` across a nonempty mesh. -/
noncomputable def mtRawMinDet {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (M i).det)

theorem mtRawMinDet_def {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) :
    mtRawMinDet M = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (M i).det) := by rfl

/-- Maximum raw nodal metric-tensor determinant `max_i det(M_i)` across a nonempty mesh. -/
noncomputable def mtRawMaxDet {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (M i).det)

theorem mtRawMaxDet_def {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) :
    mtRawMaxDet M = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (M i).det) := by rfl

/-- Midpoint determinant cutoff `(d_max + d_min) / 2` recomputed from the nodal metric tensors
prior to each analysis update. -/
noncomputable def mtMidpointCutoff {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (mtRawMaxDet M + mtRawMinDet M) / 2

theorem mtMidpointCutoff_def {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) :
    mtMidpointCutoff M = (mtRawMaxDet M + mtRawMinDet M) / 2 := by rfl

/-- Exponential metric-tensor dynamic localization radius at node `i`:
`r_i = r₀ * exp(-(d_i - d_min) / (2 * d_min))`. -/
noncomputable def mtLocalizationRadius {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) (c r₀ : ℝ) (i : Fin N_u) : ℝ :=
  r₀ * Real.exp (-(mtTruncatedDet M c i - mtMinTruncatedDet M c) / (2 * mtMinTruncatedDet M c))

theorem mtLocalizationRadius_def {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) (c r₀ : ℝ) (i : Fin N_u) :
    mtLocalizationRadius M c r₀ i =
      r₀ * Real.exp (-(mtTruncatedDet M c i - mtMinTruncatedDet M c) /
        (2 * mtMinTruncatedDet M c)) := by rfl

/-- The midpoint cutoff lies between the minimum and maximum nodal metric-tensor determinants. -/
theorem mtRawMinDet_le_mtMidpointCutoff {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) :
    mtRawMinDet M ≤ mtMidpointCutoff M ∧ mtMidpointCutoff M ≤ mtRawMaxDet M := by
  have hMinLe : mtRawMinDet M ≤ (M 0).det :=
    Finset.inf'_le (fun i ↦ (M i).det) (Finset.mem_univ 0)
  have hLeMax : (M 0).det ≤ mtRawMaxDet M :=
    Finset.le_sup' (fun i ↦ (M i).det) (Finset.mem_univ 0)
  rw [mtMidpointCutoff]
  constructor <;> linarith

/-- Whenever the cutoff `c` is at least `mtRawMinDet M`, truncating at `c` preserves the minimum
determinant: `mtMinTruncatedDet M c = mtRawMinDet M`. -/
theorem mtMinTruncatedDet_eq_mtRawMinDet {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : mtRawMinDet M ≤ c) :
    mtMinTruncatedDet M c = mtRawMinDet M := by
  apply le_antisymm
  · obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin N_u ↦ (M i).det)
    have hTrunc : mtTruncatedDet M c i₀ = mtRawMinDet M := by
      rw [mtTruncatedDet, ← hi₀]; exact min_eq_left hc
    exact (Finset.inf'_le (mtTruncatedDet M c) (Finset.mem_univ i₀)).trans_eq hTrunc
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    exact le_min (Finset.inf'_le (fun j ↦ (M j).det) (Finset.mem_univ i)) hc

/-- When every nodal metric tensor `M i` is positive definite and `mtRawMinDet M ≤ c`, the minimum
truncated determinant `mtMinTruncatedDet M c` is strictly positive. -/
theorem mtMinTruncatedDet_pos {N_u d : ℕ} [NeZero N_u]
    {M : Fin N_u → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i : Fin N_u, (M i).PosDef)
    {c : ℝ} (hc : mtRawMinDet M ≤ c) :
    0 < mtMinTruncatedDet M c := by
  rw [mtMinTruncatedDet_eq_mtRawMinDet M hc]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hM i).det_pos

/-- For positive base radius `0 < r₀`, every nodal dynamic localization radius is strictly
positive. -/
theorem mtLocalizationRadius_pos {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) (c : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (i : Fin N_u) :
    0 < mtLocalizationRadius M c r₀ i :=
  mul_pos hr₀ (Real.exp_pos _)

/-- Two-sided bounds on the exponential metric-tensor localization radius: when all nodal metric
tensors `M i` are positive definite, `0 < r₀`, and `mtRawMinDet M ≤ c`, every nodal radius `r_i`
satisfies `r₀ * exp(-(c - d_min) / (2 * d_min)) ≤ r_i ≤ r₀`. -/
theorem mtLocalizationRadius_bounds {N_u d : ℕ} [NeZero N_u]
    {M : Fin N_u → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i : Fin N_u, (M i).PosDef)
    {c r₀ : ℝ} (hr₀ : 0 < r₀) (hc : mtRawMinDet M ≤ c) (i : Fin N_u) :
    r₀ * Real.exp (-(c - mtMinTruncatedDet M c) / (2 * mtMinTruncatedDet M c)) ≤
        mtLocalizationRadius M c r₀ i ∧
      mtLocalizationRadius M c r₀ i ≤ r₀ := by
  set d_min := mtMinTruncatedDet M c
  have hd_pos : 0 < d_min := mtMinTruncatedDet_pos hM hc
  have h2d_pos : 0 < 2 * d_min := by linarith
  have hdi_ge : d_min ≤ mtTruncatedDet M c i :=
    Finset.inf'_le (mtTruncatedDet M c) (Finset.mem_univ i)
  have hdi_le : mtTruncatedDet M c i ≤ c := min_le_right _ _
  constructor
  · rw [mtLocalizationRadius]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr₀.le
    exact div_le_div_of_nonneg_right (by linarith) h2d_pos.le
  · rw [mtLocalizationRadius]
    have hExpLe : Real.exp (-(mtTruncatedDet M c i - d_min) / (2 * d_min)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) h2d_pos.le)
    exact (mul_le_mul_of_nonneg_left hExpLe hr₀.le).trans_eq (mul_one r₀)

/-- Sharpness of the upper localization-radius bound: when `mtRawMinDet M ≤ c`, a mesh node
minimizing `det(M_i)` attains the maximum localization radius `r₀`. -/
theorem exists_mtLocalizationRadius_eq_base {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : mtRawMinDet M ≤ c) (r₀ : ℝ) :
    ∃ i_min : Fin N_u,
      (M i_min).det = mtRawMinDet M ∧ mtLocalizationRadius M c r₀ i_min = r₀ := by
  obtain ⟨i_min, _, hi_min⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin N_u ↦ (M i).det)
  refine ⟨i_min, hi_min.symm, ?_⟩
  have hTrunc : mtTruncatedDet M c i_min = mtMinTruncatedDet M c := by
    rw [mtMinTruncatedDet_eq_mtRawMinDet M hc, mtTruncatedDet, ← hi_min]; exact min_eq_left hc
  simp [mtLocalizationRadius, hTrunc]

/-- Sharpness of the lower localization-radius bound under the midpoint cutoff
`c = mtMidpointCutoff M`: a mesh node maximizing `det(M_i)` attains
`r₀ * exp(-(c - d_min) / (2 * d_min))`. -/
theorem exists_mtLocalizationRadius_eq_lowerBound_midpoint {N_u d : ℕ} [NeZero N_u]
    (M : Fin N_u → Matrix (Fin d) (Fin d) ℝ) (r₀ : ℝ) :
    let c := mtMidpointCutoff M
    ∃ i_max : Fin N_u,
      (M i_max).det = mtRawMaxDet M ∧
        mtLocalizationRadius M c r₀ i_max =
          r₀ * Real.exp (-(c - mtMinTruncatedDet M c) / (2 * mtMinTruncatedDet M c)) := by
  intro c
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin N_u ↦ (M i).det)
  refine ⟨i_max, hi_max.symm, ?_⟩
  have hMaxGe : c ≤ (M i_max).det := hi_max ▸ (mtRawMinDet_le_mtMidpointCutoff M).2
  have hTrunc : mtTruncatedDet M c i_max = c := min_eq_right hMaxGe
  simp [mtLocalizationRadius, hTrunc]

end Papers.arxiv_2502_09754
