

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from Sydney Vernon, Eviatar Bach, Oliver R. A. Dunbar
   (https://arxiv.org/abs/2501.08779v2); copyright (c) 2025 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md.
-/

public import Papers.arxiv_2501_08779.DiscreteEKIAndSubspace
public import Papers.arxiv_2501_08779.MomentumSchedules
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real

/-!
# Unscented Kalman Inversion and Nesterov-Accelerated Sigma-Point Dynamics

This module formalizes Unscented Kalman Inversion (UKI) and Nesterov-accelerated UKI
(`Algorithm 3`, `\label{alg:nest-uki}`) together with the canonical prior/noise regularization
of Appendix C (`\label{sec:uki_etki}`) from Sydney Vernon, Eviatar Bach, and Oliver R. A. Dunbar,
*Nesterov Acceleration for Ensemble Kalman Inversion and Variants*
(`arXiv:2501.08779v2`, `Revised_Manuscript.tex`).

## Main declarations

* **Unscented spread, prior-regularized prediction, and canonical hyperparameters**:
  `Papers.arxiv_2501_08779.ukiSpread`, `Papers.arxiv_2501_08779.ukiSpread_eq_min`,
  `Papers.arxiv_2501_08779.ukiSpread_pos`, `Papers.arxiv_2501_08779.ukiSpread_ne_zero`,
  `Papers.arxiv_2501_08779.ukiPredMean`, `Papers.arxiv_2501_08779.ukiPredCov`,
  `Papers.arxiv_2501_08779.posDef_ukiPredCov`,
  `Papers.arxiv_2501_08779.ukiCanonicalObsNoise`,
  `Papers.arxiv_2501_08779.ukiCanonicalProcessNoise`,
  `Papers.arxiv_2501_08779.posDef_two_smul`,
  `Papers.arxiv_2501_08779.posDef_two_sub_sq_smul`,
  `Papers.arxiv_2501_08779.posDef_ukiCanonicalObsNoise`,
  `Papers.arxiv_2501_08779.posDef_ukiCanonicalProcessNoise`,
  `Papers.arxiv_2501_08779.ukiPredCov_canonical_self`.
* **Cholesky sigma-point generation and center-mean coincidence**:
  `Papers.arxiv_2501_08779.ukiCholeskyFactor`,
  `Papers.arxiv_2501_08779.ukiCholeskyFactor_of_posDef`,
  `Papers.arxiv_2501_08779.ukiCholeskyFactor_mul_transpose`,
  `Papers.arxiv_2501_08779.ukiCholeskyFactor_diag_pos`,
  `Papers.arxiv_2501_08779.isLowerTriangular_ukiCholeskyFactor`,
  `Papers.arxiv_2501_08779.ukiSigmaPoints`,
  `Papers.arxiv_2501_08779.ukiGenerateEnsemble`, `Papers.arxiv_2501_08779.ukiEnsCenter`,
  `Papers.arxiv_2501_08779.ensembleMean_ukiSigmaPoints`,
  `Papers.arxiv_2501_08779.ensembleMean_ukiGenerateEnsemble`,
  `Papers.arxiv_2501_08779.ensembleMean_particleNudge_ukiSigmaPoints`.
* **Weighted empirical moments and exact unscented quadrature recovery**:
  `Papers.arxiv_2501_08779.ukiEmpCov`, `Papers.arxiv_2501_08779.ukiCrossCov`,
  `Papers.arxiv_2501_08779.ukiObsCov`, `Papers.arxiv_2501_08779.ukiParamDev`,
  `Papers.arxiv_2501_08779.ukiObsDev`, `Papers.arxiv_2501_08779.ukiEmpCov_ukiSigmaPoints`,
  `Papers.arxiv_2501_08779.ukiCrossCov_affine`, `Papers.arxiv_2501_08779.ukiObsCov_affine`,
  `Papers.arxiv_2501_08779.ukiCrossCov_affine_ukiSigmaPoints`,
  `Papers.arxiv_2501_08779.ukiObsCov_affine_ukiSigmaPoints`,
  `Papers.arxiv_2501_08779.ukiCrossCov_even_ukiSigmaPoints_eq_zero`.
* **Kalman mean/covariance update and unconditional Schur–Woodbury positivity**:
  `Papers.arxiv_2501_08779.ukiUpdateMeanCov`, `Papers.arxiv_2501_08779.posDef_ukiObsCov`,
  `Papers.arxiv_2501_08779.isUnit_ukiObsCov`,
  `Papers.arxiv_2501_08779.ukiUpdateCov_eq_sandwich`,
  `Papers.arxiv_2501_08779.ukiKalmanGain_eq_ensemble_space`,
  `Papers.arxiv_2501_08779.posSemidef_ukiUpdateCov`,
  `Papers.arxiv_2501_08779.posDef_ukiUpdateCov_of_posDef_ukiEmpCov`,
  `Papers.arxiv_2501_08779.ukiUpdateMeanCov_affine_ukiSigmaPoints`,
  `Papers.arxiv_2501_08779.ukiUpdateCov_affine_ukiSigmaPoints_eq_inv`.
* **Nesterov-accelerated UKI recursion and all-step Cholesky nondegeneracy**:
  `Papers.arxiv_2501_08779.ukiStep`, `Papers.arxiv_2501_08779.ukiTrajectory`,
  `Papers.arxiv_2501_08779.nesterovUkiState`, `Papers.arxiv_2501_08779.nesterovUkiMeanCov`,
  `Papers.arxiv_2501_08779.nesterovUkiEnsemble`, `Papers.arxiv_2501_08779.nesterovUkiNudged`,
  `Papers.arxiv_2501_08779.nesterovUkiAlgorithm`,
  `Papers.arxiv_2501_08779.nesterovUkiMeanCov_zero_momentum`,
  `Papers.arxiv_2501_08779.ensembleMean_nesterovUkiEnsemble`,
  `Papers.arxiv_2501_08779.ensembleMean_nesterovUkiNudged`,
  `Papers.arxiv_2501_08779.posSemidef_nesterovUkiMeanCov`,
  `Papers.arxiv_2501_08779.posDef_ukiPredCov_nesterovUkiMeanCov`,
  `Papers.arxiv_2501_08779.posDef_ukiPredCov_nesterovUkiMeanCov_canonical`,
  `Papers.arxiv_2501_08779.nesterovUki_all_step_wellPosed`.
* **Two-dimensional nonlinear inverse problem witness**:
  `Papers.arxiv_2501_08779.ukiWitnessPriorCov`,
  `Papers.arxiv_2501_08779.ukiWitnessObsNoise`,
  `Papers.arxiv_2501_08779.ukiWitnessNonlinearModel`,
  `Papers.arxiv_2501_08779.uki_witness_fin2_joint_satisfaction`.

## Source correspondence

Read against `Revised_Manuscript.tex`:

* Appendix C (`\label{sec:uki_etki}`, line 548, canonical prior/noise regularization $r = m$,
  $\Sigma_\nu = 2\Gamma$, $\Sigma_\omega = (2 - \alpha^2)C$ with $\alpha \in (0, 1]$):
  `ukiCanonicalObsNoise`, `ukiCanonicalProcessNoise`, `posDef_two_smul`,
  `posDef_two_sub_sq_smul`, `posDef_ukiCanonicalObsNoise`, `posDef_ukiCanonicalProcessNoise`,
  `ukiPredCov_canonical_self`, `posDef_ukiPredCov_nesterovUkiMeanCov_canonical`.
* Appendix C, Algorithm 3 (`\label{alg:nest-uki}`, lines 586–596, `generate_ensemble`):
  `ukiSpread`, `ukiSpread_eq_min`, `ukiSpread_pos`, `ukiPredMean`, `ukiPredCov`,
  `posDef_ukiPredCov`, `ukiCholeskyFactor`, `ukiSigmaPoints`, `ukiGenerateEnsemble`,
  `ensembleMean_ukiSigmaPoints`.
* Appendix C, Algorithm 3 (`\label{alg:nest-uki}`, lines 598–607, `update_mean_cov`):
  `ukiEnsCenter`, `ukiEmpCov`, `ukiCrossCov`, `ukiObsCov`, `ukiEmpCov_ukiSigmaPoints`,
  `ukiCrossCov_affine_ukiSigmaPoints`, `ukiObsCov_affine_ukiSigmaPoints`, `ukiUpdateMeanCov`,
  `posDef_ukiObsCov`, `ukiUpdateCov_eq_sandwich`, `posSemidef_ukiUpdateCov`.
* Appendix C, Algorithm 3 (`\label{alg:nest-uki}`, lines 609–621, Nesterov-accelerated UKI loop):
  `ensembleMean_particleNudge_ukiSigmaPoints`, `nesterovUkiState`, `nesterovUkiMeanCov`,
  `nesterovUkiEnsemble`, `nesterovUkiNudged`, `nesterovUkiAlgorithm`,
  `nesterovUkiMeanCov_zero_momentum`, `posSemidef_nesterovUkiMeanCov`,
  `posDef_ukiPredCov_nesterovUkiMeanCov`, `nesterovUki_all_step_wellPosed`.
-/

@[expose] public section

noncomputable section

open Matrix Set

namespace Papers.arxiv_2501_08779

/-! ### 1. Unscented spread, prior-regularized prediction, and canonical hyperparameters -/

section SpreadAndPrediction

/-- Unscented spread parameter $\gamma = \sqrt{p} \min\{\sqrt{4 / p}, 1\}$ for parameter space
dimension `p` (`\label{alg:nest-uki}`, lines 589 and 600). -/
def ukiSpread (p : ℕ) : ℝ :=
  Real.sqrt (p : ℝ) * min (Real.sqrt (4 / (p : ℝ))) 1

/-- Unapplied defining formula for `Optimization.ukiSpread`. -/
theorem ukiSpread_def :
    ukiSpread = fun p : ℕ ↦ Real.sqrt (p : ℝ) * min (Real.sqrt (4 / (p : ℝ))) 1 := rfl

@[simp, grind =]
theorem ukiSpread_apply (p : ℕ) :
    ukiSpread p = Real.sqrt (p : ℝ) * min (Real.sqrt (4 / (p : ℝ))) 1 := rfl

/-- In dimension zero, `Optimization.ukiSpread 0 = 0`. -/
theorem ukiSpread_zero : ukiSpread 0 = 0 := by simp [ukiSpread]

/-- `Optimization.ukiSpread p` is nonnegative for every `p : ℕ`. -/
theorem ukiSpread_nonneg (p : ℕ) : 0 ≤ ukiSpread p := by
  rw [ukiSpread_apply]
  exact mul_nonneg (Real.sqrt_nonneg _) (le_min (Real.sqrt_nonneg _) zero_le_one)

/-- Closed-form simplification $\gamma = \min\{2, \sqrt{p}\}$ of `Optimization.ukiSpread` in any
positive parameter dimension `0 < p`. -/
theorem ukiSpread_eq_min {p : ℕ} (hp : 0 < p) :
    ukiSpread p = min 2 (Real.sqrt (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [ukiSpread_apply, mul_min_of_nonneg _ _ (Real.sqrt_nonneg (p : ℝ)), mul_one,
    ← Real.sqrt_mul hp_pos.le, mul_div_cancel₀ 4 hp_pos.ne']
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [hsqrt4]

/-- For `p ≤ 4`, the unscented spread equals $\sqrt{p}$. -/
theorem ukiSpread_eq_sqrt_of_le_four {p : ℕ} (hp : p ≤ 4) :
    ukiSpread p = Real.sqrt (p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · simp
  · rw [ukiSpread_eq_min hpos, min_eq_right]
    have hp4 : (p : ℝ) ≤ 2 ^ 2 := by
      have hp' : (p : ℝ) ≤ 4 := Nat.cast_le.mpr hp
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hp4⟩

/-- For `4 ≤ p`, the unscented spread saturates at `2`. -/
theorem ukiSpread_eq_two_of_four_le {p : ℕ} (hp : 4 ≤ p) : ukiSpread p = 2 := by
  have hpos : 0 < p := by omega
  rw [ukiSpread_eq_min hpos, min_eq_left]
  have hp4 : (2 : ℝ) ^ 2 ≤ p := by
    have hp' : (4 : ℝ) ≤ p := Nat.cast_le.mpr hp
    linarith
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr hp4

/-- For every `p : ℕ`, `Optimization.ukiSpread p ≤ 2`. -/
theorem ukiSpread_le_two (p : ℕ) : ukiSpread p ≤ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · simp
  · rw [ukiSpread_eq_min hpos]; exact min_le_left _ _

/-- In any positive parameter dimension `0 < p`, `Optimization.ukiSpread p` is strictly positive. -/
theorem ukiSpread_pos {p : ℕ} (hp : 0 < p) : 0 < ukiSpread p := by
  rw [ukiSpread_eq_min hp]
  exact lt_min zero_lt_two (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp))

/-- In any positive parameter dimension `0 < p`, `Optimization.ukiSpread p` is nonzero. -/
theorem ukiSpread_ne_zero {p : ℕ} (hp : 0 < p) : ukiSpread p ≠ 0 :=
  (ukiSpread_pos hp).ne'

/-- In any positive parameter dimension `0 < p`, `2 * ukiSpread p ^ 2 > 0`. -/
theorem two_mul_ukiSpread_sq_pos {p : ℕ} (hp : 0 < p) : 0 < 2 * ukiSpread p ^ 2 := by
  have h := ukiSpread_pos hp; positivity

/-- In any positive parameter dimension `0 < p`, `2 * ukiSpread p ^ 2 ≠ 0`. -/
theorem two_mul_ukiSpread_sq_ne_zero {p : ℕ} (hp : 0 < p) : 2 * ukiSpread p ^ 2 ≠ 0 :=
  (two_mul_ukiSpread_sq_pos hp).ne'

/-- Prior-regularized predicted mean $\hat{m} = r + \alpha (m - r)$ (`\label{alg:nest-uki}`,
line 587). -/
def ukiPredMean {p : ℕ} (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  r + α • (m - r)

/-- Defining formula for `Optimization.ukiPredMean`. -/
theorem ukiPredMean_def {p : ℕ} (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (m : EuclideanSpace ℝ (Fin p)) : ukiPredMean r α m = r + α • (m - r) := rfl

@[simp, grind =]
theorem ukiPredMean_apply {p : ℕ} (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (m : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    ukiPredMean r α m i = r i + α * (m i - r i) := rfl

@[simp]
theorem ukiPredMean_zero_alpha {p : ℕ} (r m : EuclideanSpace ℝ (Fin p)) :
    ukiPredMean r 0 m = r := by rw [ukiPredMean_def, zero_smul, add_zero]

@[simp]
theorem ukiPredMean_one_alpha {p : ℕ} (r m : EuclideanSpace ℝ (Fin p)) :
    ukiPredMean r 1 m = m := by rw [ukiPredMean_def, one_smul, add_sub_cancel]

@[simp]
theorem ukiPredMean_self {p : ℕ} (r : EuclideanSpace ℝ (Fin p)) (α : ℝ) :
    ukiPredMean r α r = r := by rw [ukiPredMean_def, sub_self, smul_zero, add_zero]

/-- Prior-regularized predicted covariance $\hat{C} = \alpha^2 C + \Sigma_\omega$
(`\label{alg:nest-uki}`, line 587). -/
def ukiPredCov {p : ℕ} (α : ℝ) (Sω C : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  α ^ 2 • C + Sω

/-- Defining formula for `Optimization.ukiPredCov`. -/
theorem ukiPredCov_def {p : ℕ} (α : ℝ) (Sω C : Matrix (Fin p) (Fin p) ℝ) :
    ukiPredCov α Sω C = α ^ 2 • C + Sω := rfl

@[simp, grind =]
theorem ukiPredCov_apply {p : ℕ} (α : ℝ) (Sω C : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    ukiPredCov α Sω C i j = α ^ 2 * C i j + Sω i j := rfl

@[simp]
theorem ukiPredCov_zero_alpha {p : ℕ} (Sω C : Matrix (Fin p) (Fin p) ℝ) :
    ukiPredCov 0 Sω C = Sω := by ext i j; simp

/-- Symmetry of `Optimization.ukiPredCov` when `C` and `Sω` are symmetric. -/
theorem isSymm_ukiPredCov {p : ℕ} (α : ℝ) {Sω C : Matrix (Fin p) (Fin p) ℝ}
    (hSω : Sω.IsSymm) (hC : C.IsSymm) : (ukiPredCov α Sω C).IsSymm := by
  rw [ukiPredCov_def]; exact (hC.smul (α ^ 2)).add hSω

/-- Positive semidefiniteness of `Optimization.ukiPredCov` when `C` and `Sω` are positive
semidefinite. -/
theorem posSemidef_ukiPredCov {p : ℕ} (α : ℝ) {Sω C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.PosSemidef) (hSω : Sω.PosSemidef) : (ukiPredCov α Sω C).PosSemidef := by
  rw [ukiPredCov_def]; exact (hC.smul (sq_nonneg α)).add hSω

/-- **Predicted covariance positive definiteness**: for any positive-semidefinite `C`,
positive-definite `Sω`, and arbitrary scalar `α : ℝ`, `ukiPredCov α Sω C` is strictly positive
definite. -/
theorem posDef_ukiPredCov {p : ℕ} (α : ℝ) {Sω C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.PosSemidef) (hSω : Sω.PosDef) : (ukiPredCov α Sω C).PosDef := by
  rw [ukiPredCov_def, add_comm]
  exact hSω.add_posSemidef (hC.smul (sq_nonneg α))

/-- Canonical UKI effective observation noise covariance $\Sigma_\nu = 2\Gamma$
(`\label{sec:uki_etki}`, line 548). -/
def ukiCanonicalObsNoise {k : Type*} (Γ : Matrix k k ℝ) : Matrix k k ℝ := (2 : ℝ) • Γ

/-- Defining formula for `Optimization.ukiCanonicalObsNoise`. -/
theorem ukiCanonicalObsNoise_def {k : Type*} (Γ : Matrix k k ℝ) :
    ukiCanonicalObsNoise Γ = (2 : ℝ) • Γ := rfl

@[simp, grind =]
theorem ukiCanonicalObsNoise_apply {k : Type*} (Γ : Matrix k k ℝ) (m₁ m₂ : k) :
    ukiCanonicalObsNoise Γ m₁ m₂ = 2 * Γ m₁ m₂ := rfl

/-- Canonical UKI artificial process noise covariance $\Sigma_\omega = (2 - \alpha^2) C_0$
(`\label{sec:uki_etki}`, line 548). -/
def ukiCanonicalProcessNoise {p : ℕ} (α : ℝ) (C₀ : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ := (2 - α ^ 2) • C₀

/-- Defining formula for `Optimization.ukiCanonicalProcessNoise`. -/
theorem ukiCanonicalProcessNoise_def {p : ℕ} (α : ℝ) (C₀ : Matrix (Fin p) (Fin p) ℝ) :
    ukiCanonicalProcessNoise α C₀ = (2 - α ^ 2) • C₀ := rfl

@[simp, grind =]
theorem ukiCanonicalProcessNoise_apply {p : ℕ} (α : ℝ) (C₀ : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin p) : ukiCanonicalProcessNoise α C₀ i j = (2 - α ^ 2) * C₀ i j := rfl

/-- Doubling a positive-definite noise covariance `Γ` yields `((2 : ℝ) • Γ).PosDef`
(`\label{sec:uki_etki}`, line 548). -/
theorem posDef_two_smul {k : Type*} {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) :
    ((2 : ℝ) • Γ).PosDef := hΓ.smul zero_lt_two

/-- `Optimization.ukiCanonicalObsNoise Γ` is positive definite whenever `Γ` is positive definite. -/
theorem posDef_ukiCanonicalObsNoise {k : Type*} {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) :
    (ukiCanonicalObsNoise Γ).PosDef := posDef_two_smul hΓ

/-- For `α ∈ Set.Ioc 0 1` and `C₀.PosDef`, `((2 - α ^ 2) • C₀).PosDef`
(`\label{sec:uki_etki}`, line 548). -/
theorem posDef_two_sub_sq_smul {p : ℕ} {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    {C₀ : Matrix (Fin p) (Fin p) ℝ} (hC₀ : C₀.PosDef) : ((2 - α ^ 2) • C₀).PosDef := by
  have hsq : α ^ 2 ≤ 1 := by nlinarith [hα.1, hα.2]
  exact hC₀.smul (by linarith)

/-- `Optimization.ukiCanonicalProcessNoise α C₀` is positive definite whenever `α ∈ Set.Ioc 0 1`
and `C₀` is positive definite. -/
theorem posDef_ukiCanonicalProcessNoise {p : ℕ} {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    {C₀ : Matrix (Fin p) (Fin p) ℝ} (hC₀ : C₀.PosDef) :
    (ukiCanonicalProcessNoise α C₀).PosDef := posDef_two_sub_sq_smul hα hC₀

/-- Under the canonical process noise `(2 - α ^ 2) • C₀`, the initial predicted covariance
`ukiPredCov α ((2 - α ^ 2) • C₀) C₀` equals `(2 : ℝ) • C₀` independently of `α`. -/
theorem ukiPredCov_canonical_self {p : ℕ} (α : ℝ) (C₀ : Matrix (Fin p) (Fin p) ℝ) :
    ukiPredCov α ((2 - α ^ 2) • C₀) C₀ = (2 : ℝ) • C₀ := by
  ext i j; simp only [ukiPredCov_apply, Matrix.smul_apply, smul_eq_mul]; ring

end SpreadAndPrediction

/-! ### 2. Cholesky sigma-point generation and ensemble-mean coincidence -/

section SigmaPoints

/-- Totalized lower-triangular Cholesky factor of `cHat`: equals `(TauCeti.cholesky ...).1` when
`cHat.PosDef`, and `0` otherwise (`\label{alg:nest-uki}`, line 588). -/
def ukiCholeskyFactor {p : ℕ} (cHat : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  @dite _ cHat.PosDef (Classical.propDecidable _)
    (fun h ↦ (TauCeti.cholesky ⟨⟨cHat, Matrix.isHermitian_iff_isSelfAdjoint.mp h.1⟩, h⟩).1)
    (fun _ ↦ 0)

/-- Defining formula for `Optimization.ukiCholeskyFactor`. -/
theorem ukiCholeskyFactor_def {p : ℕ} (cHat : Matrix (Fin p) (Fin p) ℝ) :
    ukiCholeskyFactor cHat =
      @dite _ cHat.PosDef (Classical.propDecidable _)
        (fun h ↦ (TauCeti.cholesky ⟨⟨cHat, Matrix.isHermitian_iff_isSelfAdjoint.mp h.1⟩, h⟩).1)
        (fun _ ↦ 0) := rfl

/-- When `cHat` is positive definite, `Optimization.ukiCholeskyFactor cHat` is the underlying
matrix of `TauCeti.cholesky`. -/
@[simp]
theorem ukiCholeskyFactor_of_posDef {p : ℕ} {cHat : Matrix (Fin p) (Fin p) ℝ}
    (h : cHat.PosDef) :
    ukiCholeskyFactor cHat =
      (TauCeti.cholesky ⟨⟨cHat, Matrix.isHermitian_iff_isSelfAdjoint.mp h.1⟩, h⟩).1 := by
  rw [ukiCholeskyFactor_def, dite_eq_left_of_eq_true (eq_true h)]

/-- When `cHat` is not positive definite, `Optimization.ukiCholeskyFactor cHat = 0`. -/
theorem ukiCholeskyFactor_of_not_posDef {p : ℕ} {cHat : Matrix (Fin p) (Fin p) ℝ}
    (h : ¬ cHat.PosDef) : ukiCholeskyFactor cHat = 0 := by
  rw [ukiCholeskyFactor_def, dite_eq_right_of_eq_false (eq_false h)]

/-- `Optimization.ukiCholeskyFactor cHat` is always lower triangular. -/
theorem isLowerTriangular_ukiCholeskyFactor {p : ℕ} (cHat : Matrix (Fin p) (Fin p) ℝ) :
    (ukiCholeskyFactor cHat).IsLowerTriangular := by
  by_cases h : cHat.PosDef
  · rw [ukiCholeskyFactor_of_posDef h]; exact (TauCeti.cholesky _).2.1
  · rw [ukiCholeskyFactor_of_not_posDef h]; intro _ _ _; rfl

/-- For positive-definite `cHat`, every diagonal entry of `Optimization.ukiCholeskyFactor cHat` is
strictly positive. -/
theorem ukiCholeskyFactor_diag_pos {p : ℕ} {cHat : Matrix (Fin p) (Fin p) ℝ}
    (h : cHat.PosDef) (i : Fin p) : 0 < ukiCholeskyFactor cHat i i := by
  rw [ukiCholeskyFactor_of_posDef h]; exact (TauCeti.cholesky _).2.2 i

/-- Cholesky reconstruction identity `L * Lᵀ = cHat` for positive-definite `cHat`. -/
theorem ukiCholeskyFactor_mul_transpose {p : ℕ} {cHat : Matrix (Fin p) (Fin p) ℝ}
    (h : cHat.PosDef) : ukiCholeskyFactor cHat * (ukiCholeskyFactor cHat)ᵀ = cHat := by
  rw [ukiCholeskyFactor_of_posDef h]; exact TauCeti.cholesky_mul_transpose _

/-- For positive-definite `cHat`, `Optimization.ukiCholeskyFactor cHat` is nonsingular. -/
theorem isUnit_ukiCholeskyFactor {p : ℕ} {cHat : Matrix (Fin p) (Fin p) ℝ}
    (h : cHat.PosDef) : IsUnit (ukiCholeskyFactor cHat) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_of_isLowerTriangular _ (isLowerTriangular_ukiCholeskyFactor cHat)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ukiCholeskyFactor_diag_pos h i).ne'

/-- Deterministic $(2p + 1)$-point unscented sigma-point ensemble around `mHat` with Cholesky
spread columns of `cHat` (`\label{alg:nest-uki}`, lines 590–594):
* index `0` is `mHat`,
* index `i + 1` (`i : Fin p`) is `mHat + γ • col_i(L)`,
* index `p + 1 + i` (`i : Fin p`) is `mHat - γ • col_i(L)`. -/
def ukiSigmaPoints {p : ℕ} (mHat : EuclideanSpace ℝ (Fin p))
    (cHat : Matrix (Fin p) (Fin p) ℝ) (n : Fin (2 * p + 1)) : EuclideanSpace ℝ (Fin p) :=
  if h0 : n.val = 0 then
    mHat
  else if hp : n.val ≤ p then
    mHat + ukiSpread p •
      WithLp.toLp 2 (fun r ↦ ukiCholeskyFactor cHat r ⟨n.val - 1, by omega⟩)
  else
    mHat - ukiSpread p •
      WithLp.toLp 2 (fun r ↦ ukiCholeskyFactor cHat r ⟨n.val - (p + 1), by omega⟩)

/-- Defining formula for `Optimization.ukiSigmaPoints`. -/
theorem ukiSigmaPoints_def {p : ℕ} (mHat : EuclideanSpace ℝ (Fin p))
    (cHat : Matrix (Fin p) (Fin p) ℝ) (n : Fin (2 * p + 1)) :
    ukiSigmaPoints mHat cHat n =
      if h0 : n.val = 0 then
        mHat
      else if hp : n.val ≤ p then
        mHat + ukiSpread p •
          WithLp.toLp 2 (fun r ↦ ukiCholeskyFactor cHat r ⟨n.val - 1, by omega⟩)
      else
        mHat - ukiSpread p •
          WithLp.toLp 2 (fun r ↦ ukiCholeskyFactor cHat r ⟨n.val - (p + 1), by omega⟩) := rfl

@[simp, grind =]
theorem ukiSigmaPoints_zero {p : ℕ} (mHat : EuclideanSpace ℝ (Fin p))
    (cHat : Matrix (Fin p) (Fin p) ℝ) : ukiSigmaPoints mHat cHat 0 = mHat :=
  dite_eq_left_of_eq_true (eq_true (Fin.val_zero (2 * p + 1)))

@[simp, grind =]
theorem ukiSigmaPoints_pos {p : ℕ} (mHat : EuclideanSpace ℝ (Fin p))
    (cHat : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (hi : i.val + 1 < 2 * p + 1) :
    ukiSigmaPoints mHat cHat ⟨i.val + 1, hi⟩ =
      mHat + ukiSpread p • WithLp.toLp 2 (fun r ↦ ukiCholeskyFactor cHat r i) := by
  have h0 : ¬ ((⟨i.val + 1, hi⟩ : Fin (2 * p + 1)).val = 0) := by dsimp; omega
  have hp : (⟨i.val + 1, hi⟩ : Fin (2 * p + 1)).val ≤ p := by dsimp; omega
  exact (dite_eq_right_of_eq_false (eq_false h0)).trans
    (dite_eq_left_of_eq_true (eq_true hp))

@[simp, grind =]
theorem ukiSigmaPoints_neg {p : ℕ} (mHat : EuclideanSpace ℝ (Fin p))
    (cHat : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (hi : p + 1 + i.val < 2 * p + 1) :
    ukiSigmaPoints mHat cHat ⟨p + 1 + i.val, hi⟩ =
      mHat - ukiSpread p • WithLp.toLp 2 (fun r ↦ ukiCholeskyFactor cHat r i) := by
  have h0 : ¬ ((⟨p + 1 + i.val, hi⟩ : Fin (2 * p + 1)).val = 0) := by dsimp; omega
  have hp : ¬ ((⟨p + 1 + i.val, hi⟩ : Fin (2 * p + 1)).val ≤ p) := by dsimp; omega
  refine (dite_eq_right_of_eq_false (eq_false h0)).trans ?_
  refine (dite_eq_right_of_eq_false (eq_false hp)).trans ?_
  congr 3; ext r; congr 1; apply Fin.ext; dsimp; omega

/-- Full `generate_ensemble` procedure (`\label{alg:nest-uki}`, lines 586–596), composing
prior-regularized prediction `(ukiPredMean r α m, ukiPredCov α Sω C)` with Cholesky sigma-point
generation. -/
def ukiGenerateEnsemble {p : ℕ} (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (m : EuclideanSpace ℝ (Fin p))
    (C : Matrix (Fin p) (Fin p) ℝ) : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p) :=
  ukiSigmaPoints (ukiPredMean r α m) (ukiPredCov α Sω C)

/-- Defining formula for `Optimization.ukiGenerateEnsemble`. -/
theorem ukiGenerateEnsemble_def {p : ℕ} (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (m : EuclideanSpace ℝ (Fin p))
    (C : Matrix (Fin p) (Fin p) ℝ) :
    ukiGenerateEnsemble r α Sω m C = ukiSigmaPoints (ukiPredMean r α m) (ukiPredCov α Sω C) := rfl

@[simp, grind =]
theorem ukiGenerateEnsemble_zero {p : ℕ} (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (m : EuclideanSpace ℝ (Fin p))
    (C : Matrix (Fin p) (Fin p) ℝ) : ukiGenerateEnsemble r α Sω m C 0 = ukiPredMean r α m :=
  ukiSigmaPoints_zero _ _

@[simp, grind =]
theorem ukiGenerateEnsemble_pos {p : ℕ} (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (m : EuclideanSpace ℝ (Fin p))
    (C : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (hi : i.val + 1 < 2 * p + 1) :
    ukiGenerateEnsemble r α Sω m C ⟨i.val + 1, hi⟩ =
      ukiPredMean r α m + ukiSpread p •
        WithLp.toLp 2 (fun s ↦ ukiCholeskyFactor (ukiPredCov α Sω C) s i) :=
  ukiSigmaPoints_pos _ _ i hi

@[simp, grind =]
theorem ukiGenerateEnsemble_neg {p : ℕ} (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (m : EuclideanSpace ℝ (Fin p))
    (C : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (hi : p + 1 + i.val < 2 * p + 1) :
    ukiGenerateEnsemble r α Sω m C ⟨p + 1 + i.val, hi⟩ =
      ukiPredMean r α m - ukiSpread p •
        WithLp.toLp 2 (fun s ↦ ukiCholeskyFactor (ukiPredCov α Sω C) s i) :=
  ukiSigmaPoints_neg _ _ i hi

/-- Central particle `u 0` of a $(2p + 1)$-member UKI ensemble `u`. -/
def ukiEnsCenter {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) := u 0

/-- Defining formula for `Optimization.ukiEnsCenter`. -/
theorem ukiEnsCenter_def {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiEnsCenter u = u 0 := rfl

@[simp, grind =]
theorem ukiEnsCenter_apply {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) (r : Fin p) :
    ukiEnsCenter u r = u 0 r := rfl

@[simp]
theorem ukiEnsCenter_ukiSigmaPoints {p : ℕ} (mHat : EuclideanSpace ℝ (Fin p))
    (cHat : Matrix (Fin p) (Fin p) ℝ) : ukiEnsCenter (ukiSigmaPoints mHat cHat) = mHat := rfl

private lemma sum_fin_two_mul_add_one {p : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (2 * p + 1) → M) :
    ∑ n : Fin (2 * p + 1), f n =
      f 0 + (∑ i : Fin p, f ⟨i.val + 1, by omega⟩) +
        ∑ i : Fin p, f ⟨p + 1 + i.val, by omega⟩ := by
  let g : ℕ → M := fun n ↦ if h : n < 2 * p + 1 then f ⟨n, h⟩ else 0
  have hfg : ∀ n : Fin (2 * p + 1), g n.val = f n := fun n ↦
    dite_eq_left_of_eq_true (eq_true n.isLt)
  conv_lhs =>
    arg 2; ext n; rw [← hfg n]
  conv_lhs =>
    rw [Fin.sum_univ_eq_sum_range g, show 2 * p + 1 = 1 + p + p by omega,
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
  have hg0 : g 0 = f 0 := dite_eq_left_of_eq_true (eq_true (Nat.zero_lt_succ (2 * p)))
  have h1 : (∑ k ∈ Finset.range p, g (1 + k)) = ∑ i : Fin p, f ⟨i.val + 1, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (1 + k))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : 1 + i.val < 2 * p + 1 := by omega
    refine (dite_eq_left_of_eq_true (eq_true hi)).trans ?_
    congr 1; apply Fin.ext; dsimp; omega
  have h2 : (∑ k ∈ Finset.range p, g (1 + p + k)) = ∑ i : Fin p, f ⟨p + 1 + i.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (1 + p + k))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : 1 + p + i.val < 2 * p + 1 := by omega
    refine (dite_eq_left_of_eq_true (eq_true hi)).trans ?_
    congr 1; apply Fin.ext; dsimp; omega
  rw [hg0, h1, h2]

/-- Antipodal cancellation of the sigma-point ensemble: the uniform empirical mean
`ensembleMean (ukiSigmaPoints mHat cHat)` coincides identically with the center `mHat`. -/
@[simp]
theorem ensembleMean_ukiSigmaPoints {p : ℕ} (mHat : EuclideanSpace ℝ (Fin p))
    (cHat : Matrix (Fin p) (Fin p) ℝ) : ensembleMean (ukiSigmaPoints mHat cHat) = mHat := by
  rw [ensembleMean_def, sum_fin_two_mul_add_one]
  simp only [ukiSigmaPoints_zero, ukiSigmaPoints_pos, ukiSigmaPoints_neg]
  rw [add_assoc, ← Finset.sum_add_distrib]
  have hpair : ∀ i : Fin p,
      (mHat + ukiSpread p • WithLp.toLp 2 (fun r ↦ ukiCholeskyFactor cHat r i)) +
        (mHat - ukiSpread p • WithLp.toLp 2 (fun r ↦ ukiCholeskyFactor cHat r i)) =
          (2 : ℝ) • mHat := by
    intro i; ext r
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hsum : mHat + ((p : ℝ) * 2) • mHat = ((2 * p + 1 : ℕ) : ℝ) • mHat := by
    ext r; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
  have hcard : ((2 * p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hsum, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- The uniform empirical mean of `Optimization.ukiGenerateEnsemble r α Sω m C` equals the
predicted mean `ukiPredMean r α m`. -/
@[simp]
theorem ensembleMean_ukiGenerateEnsemble {p : ℕ} (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (m : EuclideanSpace ℝ (Fin p))
    (C : Matrix (Fin p) (Fin p) ℝ) :
    ensembleMean (ukiGenerateEnsemble r α Sω m C) = ukiPredMean r α m :=
  ensembleMean_ukiSigmaPoints _ _

/-- If two $(2p + 1)$-member ensembles `u₁` and `u₀` have their centers `u₁ 0` and `u₀ 0` equal to
their uniform empirical means, then any momentum nudge `particleNudge lam u₁ u₀` preserves that
property. -/
theorem ukiEnsCenter_particleNudge_eq_ensembleMean {p : ℕ} (lam : ℝ)
    {u₁ u₀ : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)}
    (hu₁ : u₁ 0 = ensembleMean u₁) (hu₀ : u₀ 0 = ensembleMean u₀) :
    particleNudge lam u₁ u₀ 0 = ensembleMean (particleNudge lam u₁ u₀) := by
  rw [particleNudge_apply, ensembleMean_particleNudge, hu₁, hu₀]

/-- **Nudge center coincidence**: for any momentum coefficient `lam : ℝ`, the central particle of
`particleNudge lam (ukiSigmaPoints m₁ C₁) (ukiSigmaPoints m₀ C₀)` agrees identically with its
uniform empirical mean `ensembleMean`. -/
theorem ensembleMean_particleNudge_ukiSigmaPoints {p : ℕ} (lam : ℝ)
    (m₁ m₀ : EuclideanSpace ℝ (Fin p)) (C₁ C₀ : Matrix (Fin p) (Fin p) ℝ) :
    particleNudge lam (ukiSigmaPoints m₁ C₁) (ukiSigmaPoints m₀ C₀) 0 =
      ensembleMean (particleNudge lam (ukiSigmaPoints m₁ C₁) (ukiSigmaPoints m₀ C₀)) :=
  ukiEnsCenter_particleNudge_eq_ensembleMean lam
    (ensembleMean_ukiSigmaPoints m₁ C₁).symm (ensembleMean_ukiSigmaPoints m₀ C₀).symm

/-- Explicit evaluation of `ensembleMean` on a nudged sigma-point ensemble. -/
@[simp]
theorem ensembleMean_particleNudge_ukiSigmaPoints_eq {p : ℕ} (lam : ℝ)
    (m₁ m₀ : EuclideanSpace ℝ (Fin p)) (C₁ C₀ : Matrix (Fin p) (Fin p) ℝ) :
    ensembleMean (particleNudge lam (ukiSigmaPoints m₁ C₁) (ukiSigmaPoints m₀ C₀)) =
      m₁ + lam • (m₁ - m₀) := by
  rw [← ensembleMean_particleNudge_ukiSigmaPoints, particleNudge_apply, ukiSigmaPoints_zero,
    ukiSigmaPoints_zero]

end SigmaPoints

/-! ### 3. Weighted empirical moments and exact unscented quadrature recovery -/

section QuadratureMoments

/-- UKI quadrature-weighted empirical parameter covariance
$\hat{C} = \sum_{n=0}^{2p} \frac{1}{2\gamma^2} (u^{(n)} - u^{(0)}) (u^{(n)} - u^{(0)})^\top$
(`\label{alg:nest-uki}`, line 599). -/
def ukiEmpCov {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun r s ↦ ∑ n : Fin (2 * p + 1),
    (1 / (2 * ukiSpread p ^ 2)) * (u n r - u 0 r) * (u n s - u 0 s)

/-- Defining formula for `Optimization.ukiEmpCov`. -/
theorem ukiEmpCov_def {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiEmpCov u = Matrix.of fun r s ↦ ∑ n : Fin (2 * p + 1),
      (1 / (2 * ukiSpread p ^ 2)) * (u n r - u 0 r) * (u n s - u 0 s) := rfl

@[simp, grind =]
theorem ukiEmpCov_apply {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) (r s : Fin p) :
    ukiEmpCov u r s = ∑ n : Fin (2 * p + 1),
      (1 / (2 * ukiSpread p ^ 2)) * (u n r - u 0 r) * (u n s - u 0 s) := rfl

/-- UKI quadrature-weighted parameter-observation cross-covariance
$\hat{C}^{u\mathcal{G}} = \sum_{n=0}^{2p} \frac{1}{2\gamma^2} (u^{(n)} - u^{(0)})
(\mathcal{G}(u^{(n)}) - \mathcal{G}(u^{(0)}))^\top$ (`\label{alg:nest-uki}`, line 602). -/
def ukiCrossCov {p : ℕ} {k : Type*} (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) k ℝ :=
  Matrix.of fun r m ↦ ∑ n : Fin (2 * p + 1),
    (1 / (2 * ukiSpread p ^ 2)) * (u n r - u 0 r) * (G (u n) m - G (u 0) m)

/-- Defining formula for `Optimization.ukiCrossCov`. -/
theorem ukiCrossCov_def {p : ℕ} {k : Type*} (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiCrossCov G u = Matrix.of fun r m ↦ ∑ n : Fin (2 * p + 1),
      (1 / (2 * ukiSpread p ^ 2)) * (u n r - u 0 r) * (G (u n) m - G (u 0) m) := rfl

@[simp, grind =]
theorem ukiCrossCov_apply {p : ℕ} {k : Type*} (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) (r : Fin p) (m : k) :
    ukiCrossCov G u r m = ∑ n : Fin (2 * p + 1),
      (1 / (2 * ukiSpread p ^ 2)) * (u n r - u 0 r) * (G (u n) m - G (u 0) m) := rfl

@[simp]
theorem ukiCrossCov_id {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiCrossCov id u = ukiEmpCov u := rfl

/-- UKI regularized innovation covariance
$\hat{C}^{\mathcal{G}\mathcal{G}} = \sum_{n=0}^{2p} \frac{1}{2\gamma^2}
(\mathcal{G}(u^{(n)}) - \mathcal{G}(u^{(0)}))
(\mathcal{G}(u^{(n)}) - \mathcal{G}(u^{(0)}))^\top + \Sigma_\nu$
(`\label{alg:nest-uki}`, line 603). -/
def ukiObsCov {p : ℕ} {k : Type*} (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (Sν : Matrix k k ℝ) (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) : Matrix k k ℝ :=
  Matrix.of (fun m₁ m₂ ↦ ∑ n : Fin (2 * p + 1),
    (1 / (2 * ukiSpread p ^ 2)) * (G (u n) m₁ - G (u 0) m₁) * (G (u n) m₂ - G (u 0) m₂)) + Sν

/-- Defining formula for `Optimization.ukiObsCov`. -/
theorem ukiObsCov_def {p : ℕ} {k : Type*} (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (Sν : Matrix k k ℝ) (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiObsCov G Sν u =
      Matrix.of (fun m₁ m₂ ↦ ∑ n : Fin (2 * p + 1),
        (1 / (2 * ukiSpread p ^ 2)) * (G (u n) m₁ - G (u 0) m₁) * (G (u n) m₂ - G (u 0) m₂)) +
        Sν := rfl

@[simp, grind =]
theorem ukiObsCov_apply {p : ℕ} {k : Type*} (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (Sν : Matrix k k ℝ) (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) (m₁ m₂ : k) :
    ukiObsCov G Sν u m₁ m₂ =
      (∑ n : Fin (2 * p + 1),
        (1 / (2 * ukiSpread p ^ 2)) * (G (u n) m₁ - G (u 0) m₁) * (G (u n) m₂ - G (u 0) m₂)) +
        Sν m₁ m₂ := rfl

/-- Scaled parameter deviation matrix $X \in \mathbb{R}^{p \times (2p + 1)}$ with entries
$X_{r, n} = \sqrt{1 / (2\gamma^2)} (u^{(n)}_r - u^{(0)}_r)$. -/
def ukiParamDev {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin (2 * p + 1)) ℝ :=
  Matrix.of fun r n ↦ Real.sqrt (1 / (2 * ukiSpread p ^ 2)) * (u n r - u 0 r)

/-- Defining formula for `Optimization.ukiParamDev`. -/
theorem ukiParamDev_def {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiParamDev u = Matrix.of fun r n ↦
      Real.sqrt (1 / (2 * ukiSpread p ^ 2)) * (u n r - u 0 r) := rfl

@[simp, grind =]
theorem ukiParamDev_apply {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p))
    (r : Fin p) (n : Fin (2 * p + 1)) :
    ukiParamDev u r n = Real.sqrt (1 / (2 * ukiSpread p ^ 2)) * (u n r - u 0 r) := rfl

/-- Scaled observation deviation matrix $Y \in \mathbb{R}^{k \times (2p + 1)}$ with entries
$Y_{m, n} = \sqrt{1 / (2\gamma^2)} (\mathcal{G}(u^{(n)})_m - \mathcal{G}(u^{(0)})_m)$. -/
def ukiObsDev {p : ℕ} {k : Type*} (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) : Matrix k (Fin (2 * p + 1)) ℝ :=
  Matrix.of fun m n ↦ Real.sqrt (1 / (2 * ukiSpread p ^ 2)) * (G (u n) m - G (u 0) m)

/-- Defining formula for `Optimization.ukiObsDev`. -/
theorem ukiObsDev_def {p : ℕ} {k : Type*} (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiObsDev G u = Matrix.of fun m n ↦
      Real.sqrt (1 / (2 * ukiSpread p ^ 2)) * (G (u n) m - G (u 0) m) := rfl

@[simp, grind =]
theorem ukiObsDev_apply {p : ℕ} {k : Type*} (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) (m : k) (n : Fin (2 * p + 1)) :
    ukiObsDev G u m n = Real.sqrt (1 / (2 * ukiSpread p ^ 2)) * (G (u n) m - G (u 0) m) := rfl

/-- Exact Gram factorization `ukiEmpCov u = X * Xᵀ` for every ensemble `u`. -/
theorem ukiEmpCov_eq_mul_transpose {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiEmpCov u = ukiParamDev u * (ukiParamDev u)ᵀ := by
  have hsq : Real.sqrt (1 / (2 * ukiSpread p ^ 2)) ^ 2 = 1 / (2 * ukiSpread p ^ 2) :=
    Real.sq_sqrt (by positivity)
  ext r s; rw [ukiEmpCov_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [transpose_apply, ukiParamDev_apply, ukiParamDev_apply]
  linear_combination -(u n r - u 0 r) * (u n s - u 0 s) * hsq

/-- Exact cross-Gram factorization `ukiCrossCov G u = X * Yᵀ` for every ensemble `u` and map `G`. -/
theorem ukiCrossCov_eq_mul_transpose {p : ℕ} {k : Type*}
    (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiCrossCov G u = ukiParamDev u * (ukiObsDev G u)ᵀ := by
  have hsq : Real.sqrt (1 / (2 * ukiSpread p ^ 2)) ^ 2 = 1 / (2 * ukiSpread p ^ 2) :=
    Real.sq_sqrt (by positivity)
  ext r m; rw [ukiCrossCov_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [transpose_apply, ukiParamDev_apply, ukiObsDev_apply]
  linear_combination -(u n r - u 0 r) * (G (u n) m - G (u 0) m) * hsq

/-- Exact Gram-plus-noise factorization `ukiObsCov G Sν u = Y * Yᵀ + Sν` for every ensemble `u`
and map `G`. -/
theorem ukiObsCov_eq_mul_transpose_add {p : ℕ} {k : Type*}
    (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k) (Sν : Matrix k k ℝ)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiObsCov G Sν u = ukiObsDev G u * (ukiObsDev G u)ᵀ + Sν := by
  have hsq : Real.sqrt (1 / (2 * ukiSpread p ^ 2)) ^ 2 = 1 / (2 * ukiSpread p ^ 2) :=
    Real.sq_sqrt (by positivity)
  ext m₁ m₂; rw [ukiObsCov_apply, Matrix.add_apply, Matrix.mul_apply]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [transpose_apply, ukiObsDev_apply, ukiObsDev_apply]
  linear_combination -(G (u n) m₁ - G (u 0) m₁) * (G (u n) m₂ - G (u 0) m₂) * hsq

/-- Symmetry of `Optimization.ukiEmpCov`. -/
theorem isSymm_ukiEmpCov {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    (ukiEmpCov u).IsSymm := by
  ext r s; simp only [transpose_apply, ukiEmpCov_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `Optimization.ukiObsCov` whenever `Sν` is symmetric. -/
theorem isSymm_ukiObsCov {p : ℕ} {k : Type*} (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    {Sν : Matrix k k ℝ} (hSν : Sν.IsSymm) (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    (ukiObsCov G Sν u).IsSymm := by
  ext m₁ m₂; simp only [transpose_apply, ukiObsCov_apply, hSν.apply m₁ m₂]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Whenever an ensemble satisfies `u 0 = ensembleMean u`, `ukiEmpCov u` coincides with centering
around `ensembleMean u`. -/
theorem ukiEmpCov_eq_sum_sub_ensembleMean {p : ℕ}
    {u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)} (hu : u 0 = ensembleMean u) (r s : Fin p) :
    ukiEmpCov u r s = ∑ n : Fin (2 * p + 1),
      (1 / (2 * ukiSpread p ^ 2)) * (u n r - ensembleMean u r) * (u n s - ensembleMean u s) := by
  rw [ukiEmpCov_apply, hu]

/-- **Exact unscented parameter covariance recovery**: for `0 < p` and positive-definite `cHat`,
the quadrature covariance `ukiEmpCov (ukiSigmaPoints mHat cHat)` recovers `cHat` identically. -/
theorem ukiEmpCov_ukiSigmaPoints {p : ℕ} (hp : 0 < p) (mHat : EuclideanSpace ℝ (Fin p))
    {cHat : Matrix (Fin p) (Fin p) ℝ} (hCHat : cHat.PosDef) :
    ukiEmpCov (ukiSigmaPoints mHat cHat) = cHat := by
  have hγ : 2 * ukiSpread p ^ 2 ≠ 0 := two_mul_ukiSpread_sq_ne_zero hp
  ext r s
  rw [ukiEmpCov_apply, sum_fin_two_mul_add_one]
  simp only [ukiSigmaPoints_zero, ukiSigmaPoints_pos, ukiSigmaPoints_neg, sub_self, mul_zero,
    zero_add]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin p,
      1 / (2 * ukiSpread p ^ 2) *
          ((mHat + ukiSpread p • WithLp.toLp 2 (fun q ↦ ukiCholeskyFactor cHat q i)) r - mHat r) *
          ((mHat + ukiSpread p • WithLp.toLp 2 (fun q ↦ ukiCholeskyFactor cHat q i)) s - mHat s) +
        1 / (2 * ukiSpread p ^ 2) *
          ((mHat - ukiSpread p • WithLp.toLp 2 (fun q ↦ ukiCholeskyFactor cHat q i)) r - mHat r) *
          ((mHat - ukiSpread p • WithLp.toLp 2 (fun q ↦ ukiCholeskyFactor cHat q i)) s - mHat s) =
        ukiCholeskyFactor cHat r i * (ukiCholeskyFactor cHat)ᵀ i s := by
    intro i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, transpose_apply]
    have hnum :
        1 / (2 * ukiSpread p ^ 2) *
            (mHat r + ukiSpread p * ukiCholeskyFactor cHat r i - mHat r) *
            (mHat s + ukiSpread p * ukiCholeskyFactor cHat s i - mHat s) +
          1 / (2 * ukiSpread p ^ 2) *
            (mHat r - ukiSpread p * ukiCholeskyFactor cHat r i - mHat r) *
            (mHat s - ukiSpread p * ukiCholeskyFactor cHat s i - mHat s) =
          ((2 * ukiSpread p ^ 2) / (2 * ukiSpread p ^ 2)) *
            (ukiCholeskyFactor cHat r i * ukiCholeskyFactor cHat s i) := by ring
    rw [hnum, div_self hγ, one_mul]
  simp_rw [hterm]
  rw [← Matrix.mul_apply, ukiCholeskyFactor_mul_transpose hCHat]

private lemma ukiObsDev_affine {p : ℕ} {k : Type*} (A : Matrix k (Fin p) ℝ)
    (b : EuclideanSpace ℝ k) (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiObsDev (fun v ↦ A.toEuclideanLin v + b) u = A * ukiParamDev u := by
  ext m n
  rw [ukiObsDev_apply, Matrix.mul_apply]
  have hsub : (A.toEuclideanLin (u n) + b) m - (A.toEuclideanLin (u 0) + b) m =
      ∑ s : Fin p, A m s * (u n s - u 0 s) := by
    simp only [PiLp.add_apply, add_sub_add_right_eq_sub, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ (mul_sub (A m s) (u n s) (u 0 s)).symm
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ukiParamDev_apply]; ring

/-- For any ensemble `u` and affine forward map `v ↦ A.toEuclideanLin v + b`,
`ukiCrossCov (fun v ↦ A.toEuclideanLin v + b) u = ukiEmpCov u * Aᵀ`. -/
theorem ukiCrossCov_affine {p : ℕ} {k : Type*} (A : Matrix k (Fin p) ℝ) (b : EuclideanSpace ℝ k)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiCrossCov (fun v ↦ A.toEuclideanLin v + b) u = ukiEmpCov u * Aᵀ := by
  rw [ukiCrossCov_eq_mul_transpose, ukiObsDev_affine, Matrix.transpose_mul, ← Matrix.mul_assoc,
    ← ukiEmpCov_eq_mul_transpose]

/-- For any ensemble `u` and affine forward map `v ↦ A.toEuclideanLin v + b`,
`ukiObsCov (fun v ↦ A.toEuclideanLin v + b) Sν u = A * ukiEmpCov u * Aᵀ + Sν`. -/
theorem ukiObsCov_affine {p : ℕ} {k : Type*} (A : Matrix k (Fin p) ℝ) (b : EuclideanSpace ℝ k)
    (Sν : Matrix k k ℝ) (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiObsCov (fun v ↦ A.toEuclideanLin v + b) Sν u = A * ukiEmpCov u * Aᵀ + Sν := by
  rw [ukiObsCov_eq_mul_transpose_add, ukiObsDev_affine, Matrix.transpose_mul,
    ukiEmpCov_eq_mul_transpose]
  simp only [Matrix.mul_assoc]

/-- **Exact unscented cross-covariance recovery for affine forward models**: for `0 < p` and
positive-definite `cHat`, `ukiCrossCov (fun v ↦ A.toEuclideanLin v + b) (ukiSigmaPoints mHat cHat)`
equals `cHat * Aᵀ`. -/
theorem ukiCrossCov_affine_ukiSigmaPoints {p : ℕ} {k : Type*} (hp : 0 < p)
    (A : Matrix k (Fin p) ℝ) (b : EuclideanSpace ℝ k) (mHat : EuclideanSpace ℝ (Fin p))
    {cHat : Matrix (Fin p) (Fin p) ℝ} (hCHat : cHat.PosDef) :
    ukiCrossCov (fun v ↦ A.toEuclideanLin v + b) (ukiSigmaPoints mHat cHat) = cHat * Aᵀ := by
  rw [ukiCrossCov_affine, ukiEmpCov_ukiSigmaPoints hp mHat hCHat]

/-- **Exact unscented innovation-covariance recovery for affine forward models**: for `0 < p` and
positive-definite `cHat`,
`ukiObsCov (fun v ↦ A.toEuclideanLin v + b) Sν (ukiSigmaPoints mHat cHat)` equals
`A * cHat * Aᵀ + Sν`. -/
theorem ukiObsCov_affine_ukiSigmaPoints {p : ℕ} {k : Type*} (hp : 0 < p)
    (A : Matrix k (Fin p) ℝ) (b : EuclideanSpace ℝ k) (Sν : Matrix k k ℝ)
    (mHat : EuclideanSpace ℝ (Fin p)) {cHat : Matrix (Fin p) (Fin p) ℝ} (hCHat : cHat.PosDef) :
    ukiObsCov (fun v ↦ A.toEuclideanLin v + b) Sν (ukiSigmaPoints mHat cHat) =
      A * cHat * Aᵀ + Sν := by
  rw [ukiObsCov_affine, ukiEmpCov_ukiSigmaPoints hp mHat hCHat]

/-- **Second-order antipodal cancellation**: any map `q` symmetric around `mHat`
(`∀ d, q (mHat - d) = q (mHat + d)`, such as any pure quadratic Hessian term around `mHat`) has
identically zero unscented cross-covariance on `ukiSigmaPoints mHat cHat`. -/
theorem ukiCrossCov_even_ukiSigmaPoints_eq_zero {p : ℕ} {k : Type*}
    {q : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k} {mHat : EuclideanSpace ℝ (Fin p)}
    (hq : ∀ d : EuclideanSpace ℝ (Fin p), q (mHat - d) = q (mHat + d))
    (cHat : Matrix (Fin p) (Fin p) ℝ) :
    ukiCrossCov q (ukiSigmaPoints mHat cHat) = 0 := by
  ext r m
  rw [ukiCrossCov_apply, sum_fin_two_mul_add_one]
  simp only [ukiSigmaPoints_zero, ukiSigmaPoints_pos, ukiSigmaPoints_neg, sub_self, mul_zero,
    zero_add, Matrix.zero_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hq (ukiSpread p • WithLp.toLp 2 (fun s ↦ ukiCholeskyFactor cHat s i))]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `Optimization.ukiEmpCov u` is positive semidefinite for every ensemble `u`. -/
theorem posSemidef_ukiEmpCov {p : ℕ} (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    (ukiEmpCov u).PosSemidef := by
  rw [ukiEmpCov_eq_mul_transpose]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose (ukiParamDev u)

/-- **Innovation covariance positive definiteness**: for any positive-definite `Sν`, arbitrary
forward model `G`, and arbitrary ensemble `u`, `ukiObsCov G Sν u` is strictly positive definite. -/
theorem posDef_ukiObsCov {p : ℕ} {k : Type*} [Finite k]
    (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p))
    {Sν : Matrix k k ℝ} (hSν : Sν.PosDef) :
    (ukiObsCov G Sν u).PosDef := by
  rw [ukiObsCov_eq_mul_transpose_add, add_comm]
  exact hSν.add_posSemidef (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (ukiObsDev G u))

end QuadratureMoments

/-! ### 4. Kalman mean/covariance update and unconditional Schur–Woodbury positivity -/

section UpdateAndWoodbury

variable {p : ℕ} {k : Type*} [Fintype k] [DecidableEq k]

/-- For any positive-definite `Sν`, `ukiObsCov G Sν u` is an invertible matrix. -/
theorem isUnit_ukiObsCov (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) {Sν : Matrix k k ℝ} (hSν : Sν.PosDef) :
    IsUnit (ukiObsCov G Sν u) := (posDef_ukiObsCov G u hSν).isUnit

/-- UKI mean and covariance analysis step (`update_mean_cov`, `\label{alg:nest-uki}`,
lines 598–607):
$$(m, C) = \left(\hat{m} + \hat{C}^{u\mathcal{G}} (\hat{C}^{\mathcal{G}\mathcal{G}})^{-1}
  (y - \mathcal{G}(\hat{m})),\;
  \hat{C} - \hat{C}^{u\mathcal{G}} (\hat{C}^{\mathcal{G}\mathcal{G}})^{-1}
    (\hat{C}^{u\mathcal{G}})^\top\right).$$ -/
def ukiUpdateMeanCov (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (Sν : Matrix k k ℝ)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) × Matrix (Fin p) (Fin p) ℝ :=
  let mHat := u 0
  let cHat := ukiEmpCov u
  let cUG := ukiCrossCov G u
  let cGG := ukiObsCov G Sν u
  (mHat + (cUG * cGG⁻¹).toEuclideanLin (y - G mHat), cHat - cUG * cGG⁻¹ * cUGᵀ)

/-- Defining formula for `Optimization.ukiUpdateMeanCov`. -/
theorem ukiUpdateMeanCov_def (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (Sν : Matrix k k ℝ)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiUpdateMeanCov G y Sν u =
      (u 0 + (ukiCrossCov G u * (ukiObsCov G Sν u)⁻¹).toEuclideanLin (y - G (u 0)),
       ukiEmpCov u - ukiCrossCov G u * (ukiObsCov G Sν u)⁻¹ * (ukiCrossCov G u)ᵀ) := rfl

@[simp, grind =]
theorem ukiUpdateMeanCov_fst (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (Sν : Matrix k k ℝ)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    (ukiUpdateMeanCov G y Sν u).1 =
      u 0 + (ukiCrossCov G u * (ukiObsCov G Sν u)⁻¹).toEuclideanLin (y - G (u 0)) := rfl

@[simp, grind =]
theorem ukiUpdateMeanCov_snd (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (Sν : Matrix k k ℝ)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    (ukiUpdateMeanCov G y Sν u).2 =
      ukiEmpCov u - ukiCrossCov G u * (ukiObsCov G Sν u)⁻¹ * (ukiCrossCov G u)ᵀ := rfl

private lemma posDef_ukiEnsembleCapacitance (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) {Sν : Matrix k k ℝ} (hSν : Sν.PosDef) :
    ((1 : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ) +
      (ukiObsDev G u)ᵀ * Sν⁻¹ * ukiObsDev G u).PosDef := by
  simpa only [inv_one, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hSν.woodbury_capacitance_posDef
      (PosDef.one (n := Fin (2 * p + 1)) (R := ℝ)) (ukiObsDev G u)ᵀ

/-- **Woodbury / Schur-complement sandwich identity**: for any ensemble `u`, any (possibly
nonlinear) forward model `G`, and any positive-definite `Sν`, the updated covariance equals the
symmetric Gram sandwich `X * (1 + Yᵀ * Sν⁻¹ * Y)⁻¹ * Xᵀ`. -/
theorem ukiUpdateCov_eq_sandwich (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) {Sν : Matrix k k ℝ} (hSν : Sν.PosDef)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    (ukiUpdateMeanCov G y Sν u).2 =
      ukiParamDev u *
        ((1 : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ) +
          (ukiObsDev G u)ᵀ * Sν⁻¹ * ukiObsDev G u)⁻¹ *
        (ukiParamDev u)ᵀ := by
  have hCapPos := posDef_ukiEnsembleCapacitance G u hSν
  have hCapEq :
      ((1 : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ) +
          (ukiObsDev G u)ᵀ * Sν⁻¹ * ukiObsDev G u)⁻¹ =
        (1 : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ) -
          (ukiObsDev G u)ᵀ * (ukiObsDev G u * (ukiObsDev G u)ᵀ + Sν)⁻¹ * ukiObsDev G u := by
    have hW := Matrix.woodbury_capacitance_inv_eq_sub_of_isUnit
      (A₁ := Sν) (A₂ := ukiObsDev G u)
      (A₃ := (1 : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ)) (A₄ := (ukiObsDev G u)ᵀ)
      hSν.isUnit isUnit_one (by simpa only [inv_one] using hCapPos.isUnit)
    simpa only [inv_one, Matrix.one_mul, Matrix.mul_one,
      add_comm Sν (ukiObsDev G u * (ukiObsDev G u)ᵀ)] using hW
  rw [ukiUpdateMeanCov_snd, ukiEmpCov_eq_mul_transpose, ukiCrossCov_eq_mul_transpose,
    ukiObsCov_eq_mul_transpose_add, hCapEq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Ensemble-space push-through formula for the UKI Kalman gain:
`ukiCrossCov G u * (ukiObsCov G Sν u)⁻¹ = X * (1 + Yᵀ * Sν⁻¹ * Y)⁻¹ * Yᵀ * Sν⁻¹`. -/
theorem ukiKalmanGain_eq_ensemble_space (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    {Sν : Matrix k k ℝ} (hSν : Sν.PosDef) (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ukiCrossCov G u * (ukiObsCov G Sν u)⁻¹ =
      ukiParamDev u *
        ((1 : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ) +
          (ukiObsDev G u)ᵀ * Sν⁻¹ * ukiObsDev G u)⁻¹ *
        (ukiObsDev G u)ᵀ * Sν⁻¹ := by
  have hCapPos := posDef_ukiEnsembleCapacitance G u hSν
  have hPush := Matrix.mul_woodbury_inv_eq
    (A₁ := Sν) (A₂ := ukiObsDev G u)
    (A₃ := (1 : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ)) (A₄ := (ukiObsDev G u)ᵀ)
    hSν.isUnit isUnit_one (by simpa only [inv_one] using hCapPos.isUnit)
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one,
    add_comm Sν (ukiObsDev G u * (ukiObsDev G u)ᵀ)] at hPush
  rw [ukiCrossCov_eq_mul_transpose, ukiObsCov_eq_mul_transpose_add,
    Matrix.mul_assoc (ukiParamDev u) (ukiObsDev G u)ᵀ, hPush]
  simp only [Matrix.mul_assoc]

/-- **Unconditional positive semidefiniteness of the UKI covariance update**: for EVERY ensemble
`u`, EVERY (possibly nonlinear) forward model `G`, and EVERY positive-definite `Sν`,
`((ukiUpdateMeanCov G y Sν u).2).PosSemidef`. -/
theorem posSemidef_ukiUpdateCov (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) {Sν : Matrix k k ℝ} (hSν : Sν.PosDef)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ((ukiUpdateMeanCov G y Sν u).2).PosSemidef := by
  rw [ukiUpdateCov_eq_sandwich G y hSν u]
  have hInvPsd := (posDef_ukiEnsembleCapacitance G u hSν).inv.posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hInvPsd.mul_mul_conjTranspose_same (ukiParamDev u)

/-- Symmetry of `(ukiUpdateMeanCov G y Sν u).2` whenever `Sν` is positive definite. -/
theorem isSymm_ukiUpdateCov (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) {Sν : Matrix k k ℝ} (hSν : Sν.PosDef)
    (u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)) :
    ((ukiUpdateMeanCov G y Sν u).2).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_ukiUpdateCov G y hSν u).1

/-- Whenever `ukiEmpCov u` is strictly positive definite and `Sν` is positive definite, the updated
covariance `(ukiUpdateMeanCov G y Sν u).2` is strictly positive definite as well. -/
theorem posDef_ukiUpdateCov_of_posDef_ukiEmpCov
    (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k) (y : EuclideanSpace ℝ k)
    {Sν : Matrix k k ℝ} (hSν : Sν.PosDef)
    {u : Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p)} (hu : (ukiEmpCov u).PosDef) :
    ((ukiUpdateMeanCov G y Sν u).2).PosDef := by
  rw [ukiUpdateCov_eq_sandwich G y hSν u]
  have hXinj : Function.Injective (ukiParamDev u).vecMul := by
    intro v₁ v₂ hv
    change v₁ ᵥ* ukiParamDev u = v₂ ᵥ* ukiParamDev u at hv
    have hmul : v₁ ᵥ* ukiEmpCov u = v₂ ᵥ* ukiEmpCov u := by
      rw [ukiEmpCov_eq_mul_transpose, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hv]
    exact Matrix.vecMul_injective_of_isUnit hu.isUnit hmul
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posDef_ukiEnsembleCapacitance G u hSν).inv.mul_mul_conjTranspose_same hXinj

/-- Exact Gauss–Markov / Kalman update formula of `ukiUpdateMeanCov` on `ukiSigmaPoints mHat cHat`
for an affine forward model `v ↦ A.toEuclideanLin v + b`. -/
theorem ukiUpdateMeanCov_affine_ukiSigmaPoints (hp : 0 < p) (A : Matrix k (Fin p) ℝ)
    (b y : EuclideanSpace ℝ k) (Sν : Matrix k k ℝ) (mHat : EuclideanSpace ℝ (Fin p))
    {cHat : Matrix (Fin p) (Fin p) ℝ} (hCHat : cHat.PosDef) :
    ukiUpdateMeanCov (fun v ↦ A.toEuclideanLin v + b) y Sν (ukiSigmaPoints mHat cHat) =
      (mHat +
        (cHat * Aᵀ * (A * cHat * Aᵀ + Sν)⁻¹).toEuclideanLin (y - (A.toEuclideanLin mHat + b)),
       cHat - cHat * Aᵀ * (A * cHat * Aᵀ + Sν)⁻¹ * (cHat * Aᵀ)ᵀ) := by
  rw [ukiUpdateMeanCov_def, ukiSigmaPoints_zero, ukiEmpCov_ukiSigmaPoints hp mHat hCHat,
    ukiCrossCov_affine_ukiSigmaPoints hp A b mHat hCHat,
    ukiObsCov_affine_ukiSigmaPoints hp A b Sν mHat hCHat]

private lemma matrix_inv_inv_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : IsUnit M) : M⁻¹⁻¹ = M :=
  Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM))

/-- Precision-matrix form `(cHat⁻¹ + Aᵀ * Sν⁻¹ * A)⁻¹` of the updated UKI covariance on an affine
forward model `v ↦ A.toEuclideanLin v + b`. -/
theorem ukiUpdateCov_affine_ukiSigmaPoints_eq_inv (hp : 0 < p) (A : Matrix k (Fin p) ℝ)
    (b y : EuclideanSpace ℝ k) {Sν : Matrix k k ℝ} (hSν : Sν.PosDef)
    (mHat : EuclideanSpace ℝ (Fin p)) {cHat : Matrix (Fin p) (Fin p) ℝ} (hCHat : cHat.PosDef) :
    (ukiUpdateMeanCov (fun v ↦ A.toEuclideanLin v + b) y Sν (ukiSigmaPoints mHat cHat)).2 =
      (cHat⁻¹ + Aᵀ * Sν⁻¹ * A)⁻¹ := by
  rw [ukiUpdateMeanCov_affine_ukiSigmaPoints hp A b y Sν mHat hCHat]
  dsimp only
  have hW := hCHat.inv.woodbury_inv_eq_sub hSν.inv A
  simp only [conjTranspose_eq_transpose_of_trivial] at hW
  rw [matrix_inv_inv_of_isUnit hCHat.isUnit, matrix_inv_inv_of_isUnit hSν.isUnit] at hW
  have hcSymm : cHatᵀ = cHat := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hCHat.1.eq
  rw [hW, Matrix.transpose_mul, Matrix.transpose_transpose, hcSymm, add_comm (A * cHat * Aᵀ) Sν]
  simp only [Matrix.mul_assoc]

end UpdateAndWoodbury

/-! ### 5. Nesterov-accelerated UKI recursion and all-step Cholesky nondegeneracy -/

section NesterovUKI

variable {p : ℕ} {k : Type*} [Fintype k] [DecidableEq k]

/-- Single-step unaccelerated UKI transition
`(m, C) ↦ ukiUpdateMeanCov G y Sν (ukiGenerateEnsemble r α Sω m C)`. -/
def ukiStep (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k) (y : EuclideanSpace ℝ k)
    (r : EuclideanSpace ℝ (Fin p)) (α : ℝ) (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ)
    (mc : EuclideanSpace ℝ (Fin p) × Matrix (Fin p) (Fin p) ℝ) :
    EuclideanSpace ℝ (Fin p) × Matrix (Fin p) (Fin p) ℝ :=
  ukiUpdateMeanCov G y Sν (ukiGenerateEnsemble r α Sω mc.1 mc.2)

/-- Defining formula for `Optimization.ukiStep`. -/
theorem ukiStep_def (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k) (y : EuclideanSpace ℝ k)
    (r : EuclideanSpace ℝ (Fin p)) (α : ℝ) (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ)
    (mc : EuclideanSpace ℝ (Fin p) × Matrix (Fin p) (Fin p) ℝ) :
    ukiStep G y r α Sω Sν mc = ukiUpdateMeanCov G y Sν (ukiGenerateEnsemble r α Sω mc.1 mc.2) :=
  rfl

/-- Unaccelerated UKI mean-covariance trajectory `(ukiStep G y r α Sω Sν)^[j] (m₀, C₀)`. -/
def ukiTrajectory (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k) (y : EuclideanSpace ℝ k)
    (r : EuclideanSpace ℝ (Fin p)) (α : ℝ) (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    EuclideanSpace ℝ (Fin p) × Matrix (Fin p) (Fin p) ℝ :=
  (ukiStep G y r α Sω Sν)^[j] (m₀, C₀)

/-- Defining formula for `Optimization.ukiTrajectory`. -/
theorem ukiTrajectory_def (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    ukiTrajectory G y r α Sω Sν m₀ C₀ j = (ukiStep G y r α Sω Sν)^[j] (m₀, C₀) := rfl

@[simp]
theorem ukiTrajectory_zero (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) :
    ukiTrajectory G y r α Sω Sν m₀ C₀ 0 = (m₀, C₀) := rfl

@[simp]
theorem ukiTrajectory_succ (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    ukiTrajectory G y r α Sω Sν m₀ C₀ (j + 1) =
      ukiStep G y r α Sω Sν (ukiTrajectory G y r α Sω Sν m₀ C₀ j) :=
  Function.iterate_succ_apply' _ j (m₀, C₀)

/-- Coupled state `((m_j, C_j), u_{j - 1})` of Nesterov-accelerated UKI under momentum schedule
`lam : ℕ → ℝ` (`\label{alg:nest-uki}`, lines 609–621). -/
def nesterovUkiState (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k) (y : EuclideanSpace ℝ k)
    (r : EuclideanSpace ℝ (Fin p)) (α : ℝ) (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ)
    (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) :
    ℕ → (EuclideanSpace ℝ (Fin p) × Matrix (Fin p) (Fin p) ℝ) ×
      (Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p))
  | 0 => ((m₀, C₀), ukiGenerateEnsemble r α Sω m₀ C₀)
  | j + 1 =>
    let st := nesterovUkiState G y r α Sω Sν lam m₀ C₀ j
    let uCurr := ukiGenerateEnsemble r α Sω st.1.1 st.1.2
    (ukiUpdateMeanCov G y Sν (particleNudge (lam j) uCurr st.2), uCurr)

@[simp, grind =]
theorem nesterovUkiState_zero (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ) (lam : ℕ → ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) :
    nesterovUkiState G y r α Sω Sν lam m₀ C₀ 0 =
      ((m₀, C₀), ukiGenerateEnsemble r α Sω m₀ C₀) := rfl

@[simp, grind =]
theorem nesterovUkiState_succ (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ) (lam : ℕ → ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    nesterovUkiState G y r α Sω Sν lam m₀ C₀ (j + 1) =
      let st := nesterovUkiState G y r α Sω Sν lam m₀ C₀ j
      let uCurr := ukiGenerateEnsemble r α Sω st.1.1 st.1.2
      (ukiUpdateMeanCov G y Sν (particleNudge (lam j) uCurr st.2), uCurr) := rfl

/-- Mean and covariance trajectory `(m_j, C_j)` of Nesterov-accelerated UKI under momentum schedule
`lam : ℕ → ℝ` (`\label{alg:nest-uki}`, lines 609–621). -/
def nesterovUkiMeanCov (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ) (lam : ℕ → ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    EuclideanSpace ℝ (Fin p) × Matrix (Fin p) (Fin p) ℝ :=
  (nesterovUkiState G y r α Sω Sν lam m₀ C₀ j).1

/-- Defining formula for `Optimization.nesterovUkiMeanCov`. -/
theorem nesterovUkiMeanCov_def (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ) (lam : ℕ → ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j =
      (nesterovUkiState G y r α Sω Sν lam m₀ C₀ j).1 := rfl

/-- Sigma-point ensemble `u_j = ukiGenerateEnsemble r α Sω m_j C_j` generated at step `j` of
Nesterov-accelerated UKI (`\label{alg:nest-uki}`, lines 610 and 614). -/
def nesterovUkiEnsemble (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ) (lam : ℕ → ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p) :=
  ukiGenerateEnsemble r α Sω
    (nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j).1
    (nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j).2

/-- Defining formula for `Optimization.nesterovUkiEnsemble`. -/
theorem nesterovUkiEnsemble_def (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ) (lam : ℕ → ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ j =
      ukiGenerateEnsemble r α Sω
        (nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j).1
        (nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j).2 := rfl

/-- Nudged ensemble `v_j = particleNudge (lam j) u_j u_{j - 1}` evaluated by the forward model in
Nesterov-accelerated UKI (`\label{alg:nest-uki}`, line 616). -/
def nesterovUkiNudged (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ) (lam : ℕ → ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    Fin (2 * p + 1) → EuclideanSpace ℝ (Fin p) :=
  particleNudge (lam j)
    (nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ j)
    (nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ (j - 1))

/-- Defining formula for `Optimization.nesterovUkiNudged`. -/
theorem nesterovUkiNudged_def (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ) (lam : ℕ → ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    nesterovUkiNudged G y r α Sω Sν lam m₀ C₀ j =
      particleNudge (lam j)
        (nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ j)
        (nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ (j - 1)) := rfl

/-- Algorithm 3 (`\label{alg:nest-uki}`, lines 609–621) specialized to Nesterov's rational schedule
`Optimization.originalMomentum`: after `J` loop iterations (`j = 1, …, J`), line 620 returns
`nesterovUkiAlgorithm G y r α Sω Sν m₀ C₀ (J + 1)`. -/
def nesterovUkiAlgorithm (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    EuclideanSpace ℝ (Fin p) × Matrix (Fin p) (Fin p) ℝ :=
  nesterovUkiMeanCov G y r α Sω Sν originalMomentum m₀ C₀ j

/-- Defining formula for `Optimization.nesterovUkiAlgorithm`. -/
theorem nesterovUkiAlgorithm_def (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    nesterovUkiAlgorithm G y r α Sω Sν m₀ C₀ j =
      nesterovUkiMeanCov G y r α Sω Sν originalMomentum m₀ C₀ j := rfl

section NesterovUKIProperties

variable (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k) (y : EuclideanSpace ℝ k)
  (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
  (Sω : Matrix (Fin p) (Fin p) ℝ) (Sν : Matrix k k ℝ)

private lemma nesterovUkiState_snd_eq (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    (nesterovUkiState G y r α Sω Sν lam m₀ C₀ j).2 =
      nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ (j - 1) := by cases j <;> rfl

@[simp]
theorem nesterovUkiMeanCov_zero (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    (C₀ : Matrix (Fin p) (Fin p) ℝ) :
    nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ 0 = (m₀, C₀) := rfl

@[simp]
theorem nesterovUkiEnsemble_zero (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    (C₀ : Matrix (Fin p) (Fin p) ℝ) :
    nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ 0 = ukiGenerateEnsemble r α Sω m₀ C₀ := rfl

@[simp]
theorem nesterovUkiNudged_zero (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    (C₀ : Matrix (Fin p) (Fin p) ℝ) :
    nesterovUkiNudged G y r α Sω Sν lam m₀ C₀ 0 = ukiGenerateEnsemble r α Sω m₀ C₀ := by
  rw [nesterovUkiNudged_def, Nat.zero_sub, particleNudge_self, nesterovUkiEnsemble_zero]

/-- Coupled step formula: `(m_{j+1}, C_{j+1}) = ukiUpdateMeanCov G y Sν v_j` for all `j : ℕ`. -/
theorem nesterovUkiMeanCov_succ (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ (j + 1) =
      ukiUpdateMeanCov G y Sν (nesterovUkiNudged G y r α Sω Sν lam m₀ C₀ j) := by
  rw [nesterovUkiMeanCov_def, nesterovUkiState_succ]
  dsimp only
  rw [nesterovUkiState_snd_eq]
  rfl

/-- Explicit initialization `(m_1, C_1) = ukiUpdateMeanCov G y Sν u_0` matching lines 610–611 of
Algorithm 3. -/
@[simp]
theorem nesterovUkiMeanCov_one (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    (C₀ : Matrix (Fin p) (Fin p) ℝ) :
    nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ 1 =
      ukiUpdateMeanCov G y Sν (ukiGenerateEnsemble r α Sω m₀ C₀) := by
  rw [nesterovUkiMeanCov_succ, nesterovUkiNudged_zero]

/-- Subtraction-free form of `nesterovUkiNudged` at index `j + 1`. -/
theorem nesterovUkiNudged_succ (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    nesterovUkiNudged G y r α Sω Sν lam m₀ C₀ (j + 1) =
      particleNudge (lam (j + 1))
        (nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ (j + 1))
        (nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ j) := rfl

/-- Subtraction-free step equation matching lines 613–619 of Algorithm 3. -/
theorem nesterovUkiMeanCov_add_two (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ (j + 2) =
      ukiUpdateMeanCov G y Sν
        (particleNudge (lam (j + 1))
          (nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ (j + 1))
          (nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ j)) :=
  nesterovUkiMeanCov_succ G y r α Sω Sν lam m₀ C₀ (j + 1)

@[simp]
theorem nesterovUkiAlgorithm_zero (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) :
    nesterovUkiAlgorithm G y r α Sω Sν m₀ C₀ 0 = (m₀, C₀) := rfl

@[simp]
theorem nesterovUkiAlgorithm_one (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) :
    nesterovUkiAlgorithm G y r α Sω Sν m₀ C₀ 1 =
      ukiUpdateMeanCov G y Sν (ukiGenerateEnsemble r α Sω m₀ C₀) :=
  nesterovUkiMeanCov_one G y r α Sω Sν originalMomentum m₀ C₀

/-- When the momentum schedule vanishes identically (`∀ j, lam j = 0`), Nesterov-accelerated UKI
reduces at every iteration `j` to the unaccelerated UKI trajectory `ukiTrajectory`. -/
theorem nesterovUkiMeanCov_zero_momentum {lam : ℕ → ℝ} (hlam : ∀ j, lam j = 0)
    (m₀ : EuclideanSpace ℝ (Fin p)) (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j = ukiTrajectory G y r α Sω Sν m₀ C₀ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nesterovUkiMeanCov_succ, nesterovUkiNudged_def, hlam j, particleNudge_zero_left,
      nesterovUkiEnsemble_def, ih, ukiTrajectory_succ, ukiStep_def]

@[simp]
theorem nesterovUkiMeanCov_zero_schedule (m₀ : EuclideanSpace ℝ (Fin p))
    (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    nesterovUkiMeanCov G y r α Sω Sν 0 m₀ C₀ j = ukiTrajectory G y r α Sω Sν m₀ C₀ j :=
  nesterovUkiMeanCov_zero_momentum G y r α Sω Sν (fun _ ↦ rfl) m₀ C₀ j

/-- At every iteration `j`, the central particle of `nesterovUkiEnsemble` agrees with its uniform
empirical mean `ensembleMean`. -/
theorem ensembleMean_nesterovUkiEnsemble (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ j 0 =
      ensembleMean (nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ j) := by
  rw [nesterovUkiEnsemble_def, ukiGenerateEnsemble_zero, ensembleMean_ukiGenerateEnsemble]

/-- At every iteration `j`, the central particle of the nudged ensemble `nesterovUkiNudged` agrees
identically with its uniform empirical mean `ensembleMean`. -/
theorem ensembleMean_nesterovUkiNudged (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    (C₀ : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    nesterovUkiNudged G y r α Sω Sν lam m₀ C₀ j 0 =
      ensembleMean (nesterovUkiNudged G y r α Sω Sν lam m₀ C₀ j) := by
  rw [nesterovUkiNudged_def, nesterovUkiEnsemble_def, nesterovUkiEnsemble_def,
    ukiGenerateEnsemble_def, ukiGenerateEnsemble_def]
  exact ensembleMean_particleNudge_ukiSigmaPoints (lam j) _ _ _ _

end NesterovUKIProperties

/-- **All-step covariance positive semidefiniteness**: whenever `C₀.PosSemidef` and `Sν.PosDef`,
every covariance `(nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j).2` is positive semidefinite for
all `j : ℕ`, any forward model `G`, and any momentum schedule `lam`. -/
theorem posSemidef_nesterovUkiMeanCov (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    (Sω : Matrix (Fin p) (Fin p) ℝ) {Sν : Matrix k k ℝ} (hSν : Sν.PosDef)
    (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    {C₀ : Matrix (Fin p) (Fin p) ℝ} (hC₀ : C₀.PosSemidef) (j : ℕ) :
    ((nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j).2).PosSemidef := by
  induction j with
  | zero => exact hC₀
  | succ _ _ =>
    rw [nesterovUkiMeanCov_succ]
    exact posSemidef_ukiUpdateCov G y hSν _

/-- **All-step Cholesky nondegeneracy theorem**: whenever `C₀.PosSemidef`, `Sω.PosDef`, and
`Sν.PosDef`, at EVERY iteration `j : ℕ`, `(nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j).2` is
positive semidefinite AND its predicted covariance
`ukiPredCov α Sω (nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j).2` is strictly positive definite
for any nonlinear forward model `G` and any momentum schedule `lam`. -/
theorem posDef_ukiPredCov_nesterovUkiMeanCov (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k)
    (y : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    {Sω : Matrix (Fin p) (Fin p) ℝ} (hSω : Sω.PosDef) {Sν : Matrix k k ℝ} (hSν : Sν.PosDef)
    (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    {C₀ : Matrix (Fin p) (Fin p) ℝ} (hC₀ : C₀.PosSemidef) (j : ℕ) :
    ((nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j).2).PosSemidef ∧
      (ukiPredCov α Sω (nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j).2).PosDef := by
  have hpsd := posSemidef_nesterovUkiMeanCov G y r α Sω hSν lam m₀ hC₀ j
  exact ⟨hpsd, posDef_ukiPredCov α hpsd hSω⟩

/-- **Canonical hyperparameter Cholesky nondegeneracy** (`\label{sec:uki_etki}`, line 548): for
`r = m₀`, `Sν = (2 : ℝ) • Γ`, and `Sω = (2 - α ^ 2) • C₀` with `Γ.PosDef`, `C₀.PosDef`, and
`α ∈ Set.Ioc 0 1`, every step `j : ℕ` of Nesterov-accelerated UKI has positive-semidefinite
posterior covariance and strictly positive-definite predicted covariance. -/
theorem posDef_ukiPredCov_nesterovUkiMeanCov_canonical
    (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k) (y : EuclideanSpace ℝ k)
    {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    {C₀ : Matrix (Fin p) (Fin p) ℝ} (hC₀ : C₀.PosDef) (j : ℕ) :
    ((nesterovUkiMeanCov G y m₀ α ((2 - α ^ 2) • C₀) ((2 : ℝ) • Γ) lam m₀ C₀ j).2).PosSemidef ∧
      (ukiPredCov α ((2 - α ^ 2) • C₀)
        (nesterovUkiMeanCov G y m₀ α ((2 - α ^ 2) • C₀) ((2 : ℝ) • Γ) lam m₀ C₀ j).2).PosDef :=
  posDef_ukiPredCov_nesterovUkiMeanCov G y m₀ α
    (posDef_two_sub_sq_smul hα hC₀) (posDef_two_smul hΓ) lam m₀ hC₀.posSemidef j

/-- **All-step Nesterov-UKI well-posedness and quadrature fidelity**: for `0 < p`, `C₀.PosSemidef`,
`Sω.PosDef`, and `Sν.PosDef`, at every iteration `j : ℕ` and for any nonlinear forward map `G` and
momentum schedule `lam : ℕ → ℝ`, the posterior covariance is positive semidefinite, the predicted
covariance `cHat_j` is positive definite, `ukiCholeskyFactor cHat_j` has positive diagonal and
reconstructs `cHat_j`, `ukiEmpCov (nesterovUkiEnsemble ... j) = cHat_j`, and the nudged innovation
covariance `ukiObsCov G Sν (nesterovUkiNudged ... j)` is strictly positive definite. -/
theorem nesterovUki_all_step_wellPosed (hp : 0 < p)
    (G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ k) (y : EuclideanSpace ℝ k)
    (r : EuclideanSpace ℝ (Fin p)) (α : ℝ)
    {Sω : Matrix (Fin p) (Fin p) ℝ} (hSω : Sω.PosDef) {Sν : Matrix k k ℝ} (hSν : Sν.PosDef)
    (lam : ℕ → ℝ) (m₀ : EuclideanSpace ℝ (Fin p))
    {C₀ : Matrix (Fin p) (Fin p) ℝ} (hC₀ : C₀.PosSemidef) (j : ℕ) :
    let Cj := (nesterovUkiMeanCov G y r α Sω Sν lam m₀ C₀ j).2
    let cHat := ukiPredCov α Sω Cj
    Cj.PosSemidef ∧
      cHat.PosDef ∧
      (∀ i : Fin p, 0 < ukiCholeskyFactor cHat i i) ∧
      ukiCholeskyFactor cHat * (ukiCholeskyFactor cHat)ᵀ = cHat ∧
      ukiEmpCov (nesterovUkiEnsemble G y r α Sω Sν lam m₀ C₀ j) = cHat ∧
      (ukiObsCov G Sν (nesterovUkiNudged G y r α Sω Sν lam m₀ C₀ j)).PosDef := by
  obtain ⟨hpsd, hpd⟩ := posDef_ukiPredCov_nesterovUkiMeanCov G y r α hSω hSν lam m₀ hC₀ j
  refine ⟨hpsd, hpd, ukiCholeskyFactor_diag_pos hpd, ukiCholeskyFactor_mul_transpose hpd, ?_,
    posDef_ukiObsCov G _ hSν⟩
  rw [nesterovUkiEnsemble_def, ukiGenerateEnsemble_def]
  exact ukiEmpCov_ukiSigmaPoints hp _ hpd

end NesterovUKI

/-! ### 6. Two-dimensional nonlinear inverse problem witness -/

section NonlinearWitness

/-- Non-diagonal symmetric `2 × 2` prior covariance `C₀ = [[2, 1], [1, 2]]` for the concrete UKI
domain witness. -/
def ukiWitnessPriorCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]

/-- Non-diagonal symmetric `2 × 2` observation noise covariance `Γ = [[2, -1], [-1, 2]]` for the
concrete UKI domain witness. -/
def ukiWitnessObsNoise : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]

/-- Genuinely nonlinear smooth forward map `G(u) = (u₀ + u₁^2, u₁ + sin(u₀))` on
`EuclideanSpace ℝ (Fin 2)`. -/
def ukiWitnessNonlinearModel (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 0 + u 1 ^ 2, u 1 + Real.sin (u 0)]

/-- Positive definiteness of `Optimization.ukiWitnessPriorCov`. -/
theorem posDef_ukiWitnessPriorCov : ukiWitnessPriorCov.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ukiWitnessPriorCov]
  · have hquad : star x ⬝ᵥ (ukiWitnessPriorCov *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, ukiWitnessPriorCov,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hquad]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
      have hx1sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      positivity
    · have hx0sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
      positivity

/-- Positive definiteness of `Optimization.ukiWitnessObsNoise`. -/
theorem posDef_ukiWitnessObsNoise : ukiWitnessObsNoise.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ukiWitnessObsNoise]
  · have hquad : star x ⬝ᵥ (ukiWitnessObsNoise *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, ukiWitnessObsNoise,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hquad]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
      have hx1sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      positivity
    · have hx0sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
      positivity

/-- Joint intended-domain witness in dimension `p = 2, k = 2`: `ukiWitnessNonlinearModel` is
genuinely non-affine (no matrix `A` and shift `b` represent it), `ukiWitnessPriorCov` and
`ukiWitnessObsNoise` are non-diagonal positive-definite matrices, `α = 1 / 2 ∈ Set.Ioc 0 1` yields
positive-definite canonical process and observation noise matrices, and Nesterov-accelerated UKI
(`nesterovUkiAlgorithm` as well as `recursiveMomentum`) satisfies all-step Cholesky nondegeneracy,
exact sigma-point moment recovery, and nudge center-mean coincidence for every iteration `j : ℕ`. -/
theorem uki_witness_fin2_joint_satisfaction :
    let m₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let α : ℝ := 1 / 2
    let Sω := ukiCanonicalProcessNoise α ukiWitnessPriorCov
    let Sν := ukiCanonicalObsNoise ukiWitnessObsNoise
    0 < 2 ∧
      α ∈ Ioc (0 : ℝ) 1 ∧
      ukiSpread 2 = Real.sqrt 2 ∧
      ukiWitnessPriorCov 0 1 ≠ 0 ∧
      ukiWitnessPriorCov.PosDef ∧
      ukiWitnessObsNoise.PosDef ∧
      Sω.PosDef ∧
      Sν.PosDef ∧
      (¬ ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
          ∀ u, ukiWitnessNonlinearModel u = A.toEuclideanLin u + b) ∧
      ∀ j : ℕ,
        ((nesterovUkiAlgorithm ukiWitnessNonlinearModel y m₀ α Sω Sν m₀
            ukiWitnessPriorCov j).2).PosSemidef ∧
        (ukiPredCov α Sω
          (nesterovUkiAlgorithm ukiWitnessNonlinearModel y m₀ α Sω Sν m₀
            ukiWitnessPriorCov j).2).PosDef ∧
        (ukiPredCov α Sω
          (nesterovUkiMeanCov ukiWitnessNonlinearModel y m₀ α Sω Sν recursiveMomentum m₀
            ukiWitnessPriorCov j).2).PosDef ∧
        nesterovUkiNudged ukiWitnessNonlinearModel y m₀ α Sω Sν originalMomentum m₀
            ukiWitnessPriorCov j 0 =
          ensembleMean (nesterovUkiNudged ukiWitnessNonlinearModel y m₀ α Sω Sν originalMomentum
            m₀ ukiWitnessPriorCov j) := by
  intro m₀ y α Sω Sν
  have hα : α ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hSω : Sω.PosDef := posDef_ukiCanonicalProcessNoise hα posDef_ukiWitnessPriorCov
  have hSν : Sν.PosDef := posDef_ukiCanonicalObsNoise posDef_ukiWitnessObsNoise
  refine ⟨by decide, hα, ?_, ?_, posDef_ukiWitnessPriorCov, posDef_ukiWitnessObsNoise,
    hSω, hSν, ?_, fun j ↦ ?_⟩
  · simpa using ukiSpread_eq_sqrt_of_le_four (p := 2) (by decide)
  · norm_num [ukiWitnessPriorCov]
  · rintro ⟨A, b, hAb⟩
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hAb 0)
    have hpos := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hAb e₁)
    have hneg := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hAb (-e₁))
    simp only [ukiWitnessNonlinearModel, map_zero, map_neg, zero_add, PiLp.add_apply,
      PiLp.neg_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      e₁] at h0 hpos hneg
    have hzero0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have hzero1 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    rw [hzero0, hzero1] at h0
    norm_num at h0 hpos hneg
    linarith
  · have hOrig := posDef_ukiPredCov_nesterovUkiMeanCov ukiWitnessNonlinearModel y m₀ α hSω hSν
      originalMomentum m₀ posDef_ukiWitnessPriorCov.posSemidef j
    have hRec := posDef_ukiPredCov_nesterovUkiMeanCov ukiWitnessNonlinearModel y m₀ α hSω hSν
      recursiveMomentum m₀ posDef_ukiWitnessPriorCov.posSemidef j
    exact ⟨hOrig.1, hOrig.2, hRec.2,
      ensembleMean_nesterovUkiNudged ukiWitnessNonlinearModel y m₀ α Sω Sν originalMomentum
        m₀ ukiWitnessPriorCov j⟩

end NonlinearWitness

end Papers.arxiv_2501_08779
