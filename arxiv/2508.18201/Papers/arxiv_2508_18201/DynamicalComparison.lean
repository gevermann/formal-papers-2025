module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braghadeesh Lakshminarayanan, Cristian R.
   Rojas, "On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
   Estimation", arXiv:2508.18201 (v1), https://arxiv.org/abs/2508.18201. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Controlled Nonlinear Dynamical System, EKF Augmented Model, and PEM Objective

This module formalizes Appendix B (`Comparative experiment: TS vs. EKF and PEM`,
`\label{app:comparison}`) of Braghadeesh Lakshminarayanan and Cristian R. Rojas, *"On Asymptotic
Analysis of the Two-Stage Approach: Towards Data-Driven Parameter Estimation"*
(`arXiv:2508.18201v1`), under standard Lean axioms:

1. **Controlled 2-State Nonlinear Dynamical System**: `controlledSystemStep`,
   `controlledSystemOutput`, and `controlledSystemTrajectory`.
2. **3-State Extended Kalman Filter (EKF) Augmented State-Space Model**: `ekfAugmentedStep`,
   `ekfAugmentedTrajectory`, `ekfAugmentedStep_proj_eq_controlledSystemStep`, and multi-step
   projection compatibility `ekfAugmentedTrajectory_proj_eq_controlledSystemTrajectory`.
3. **EKF Initial Error Covariances and Prediction Error Method (PEM) Objective**:
   `ekfLargeInitCov`, `ekfSmallInitCov`, symmetry and positive definiteness
   (`posDef_ekfLargeInitCov`, `posDef_ekfSmallInitCov`), determinants, parameter-variance ordering
   `ekfSmallInitCov_lt_ekfLargeInitCov_param`, `pemOneStepPredictor`, and `pemObjective`.

## Main declarations

- `Papers.«arxiv-2508.18201».controlledSystemStep`,
  `Papers.«arxiv-2508.18201».controlledSystemOutput`,
  `Papers.«arxiv-2508.18201».controlledSystemTrajectory`
- `Papers.«arxiv-2508.18201».ekfAugmentedStep`,
  `Papers.«arxiv-2508.18201».ekfAugmentedTrajectory`,
  `Papers.«arxiv-2508.18201».ekfAugmentedStep_proj_eq_controlledSystemStep`,
  `Papers.«arxiv-2508.18201».ekfAugmentedTrajectory_proj_eq_controlledSystemTrajectory`
- `Papers.«arxiv-2508.18201».ekfLargeInitCov`, `Papers.«arxiv-2508.18201».ekfSmallInitCov`,
  `Papers.«arxiv-2508.18201».posDef_ekfLargeInitCov`,
  `Papers.«arxiv-2508.18201».posDef_ekfSmallInitCov`,
  `Papers.«arxiv-2508.18201».pemOneStepPredictor`, `Papers.«arxiv-2508.18201».pemObjective`

## Source correspondence

- Appendix B (`\label{app:comparison}`, `\label{eq: ekf}`, `main_rough.tex` lines 1661–1690).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2508_18201

/-! ### 3. Appendix B: Controlled Nonlinear System, EKF Augmented Model, and PEM Objective -/

section ControlledSystemAndEkf

/-- One-step state update of the 2-state controlled nonlinear dynamical system
$\mathcal{M}(\theta_0)$:
$x^{(1)}_{k+1} = \frac{1}{2} x^{(1)}_k + u_k + v^{(11)}_k$ and
$x^{(2)}_{k+1} = (1 - \theta_0^2) \sin(50 \theta_0^2) x^{(2)}_k - \theta_0 x^{(2)}_k +
\frac{\theta_0}{1 + \theta_0^2} u_k + v^{(12)}_k$. -/
noncomputable def controlledSystemStep (θ₀ x₁ x₂ u v₁₁ v₁₂ : ℝ) : ℝ × ℝ :=
  (2⁻¹ * x₁ + u + v₁₁,
   (1 - θ₀ ^ 2) * Real.sin (50 * θ₀ ^ 2) * x₂ - θ₀ * x₂ + θ₀ / (1 + θ₀ ^ 2) * u + v₁₂)

lemma controlledSystemStep_def (θ₀ x₁ x₂ u v₁₁ v₁₂ : ℝ) :
    controlledSystemStep θ₀ x₁ x₂ u v₁₁ v₁₂ =
      (2⁻¹ * x₁ + u + v₁₁,
       (1 - θ₀ ^ 2) * Real.sin (50 * θ₀ ^ 2) * x₂ - θ₀ * x₂ +
         θ₀ / (1 + θ₀ ^ 2) * u + v₁₂) := rfl

@[simp, grind =] lemma controlledSystemStep_fst (θ₀ x₁ x₂ u v₁₁ v₁₂ : ℝ) :
    (controlledSystemStep θ₀ x₁ x₂ u v₁₁ v₁₂).1 = 2⁻¹ * x₁ + u + v₁₁ := rfl

@[simp, grind =] lemma controlledSystemStep_snd (θ₀ x₁ x₂ u v₁₁ v₁₂ : ℝ) :
    (controlledSystemStep θ₀ x₁ x₂ u v₁₁ v₁₂).2 =
      (1 - θ₀ ^ 2) * Real.sin (50 * θ₀ ^ 2) * x₂ - θ₀ * x₂ + θ₀ / (1 + θ₀ ^ 2) * u + v₁₂ := rfl

/-- Output equation $y_k = x^{(2)}_k + v^{(2)}_k$ of the controlled dynamical system. -/
def controlledSystemOutput (x₂ v₂ : ℝ) : ℝ := x₂ + v₂

lemma controlledSystemOutput_def (x₂ v₂ : ℝ) : controlledSystemOutput x₂ v₂ = x₂ + v₂ := rfl

@[simp, grind =] lemma controlledSystemOutput_apply (x₂ v₂ : ℝ) :
    controlledSystemOutput x₂ v₂ = x₂ + v₂ := rfl

/-- Multi-step state trajectory $(x^{(1)}_k, x^{(2)}_k)_{k \in \mathbb{N}}$ of the controlled
nonlinear system $\mathcal{M}(\theta_0)$ from initial state `x₀ : ℝ × ℝ`. -/
noncomputable def controlledSystemTrajectory (θ₀ : ℝ) (x₀ : ℝ × ℝ)
    (u v₁₁ v₁₂ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => x₀
  | k + 1 =>
    let xk := controlledSystemTrajectory θ₀ x₀ u v₁₁ v₁₂ k
    controlledSystemStep θ₀ xk.1 xk.2 (u k) (v₁₁ k) (v₁₂ k)

@[simp, grind =] lemma controlledSystemTrajectory_zero (θ₀ : ℝ) (x₀ : ℝ × ℝ) (u v₁₁ v₁₂ : ℕ → ℝ) :
    controlledSystemTrajectory θ₀ x₀ u v₁₁ v₁₂ 0 = x₀ := rfl

@[simp, grind =] lemma controlledSystemTrajectory_succ (θ₀ : ℝ) (x₀ : ℝ × ℝ)
    (u v₁₁ v₁₂ : ℕ → ℝ) (k : ℕ) :
    controlledSystemTrajectory θ₀ x₀ u v₁₁ v₁₂ (k + 1) =
      controlledSystemStep θ₀ (controlledSystemTrajectory θ₀ x₀ u v₁₁ v₁₂ k).1
        (controlledSystemTrajectory θ₀ x₀ u v₁₁ v₁₂ k).2 (u k) (v₁₁ k) (v₁₂ k) := rfl

/-- One-step state update of the 3-state Extended Kalman Filter (EKF) augmented state-space model
with third state $x^{(3)}_k = \theta$. -/
noncomputable def ekfAugmentedStep (x₁ x₂ x₃ u v₁₁ v₁₂ w : ℝ) : ℝ × ℝ × ℝ :=
  (2⁻¹ * x₁ + u + v₁₁,
   (1 - x₃ ^ 2) * Real.sin (50 * x₃ ^ 2) * x₂ - x₃ * x₂ + x₃ / (1 + x₃ ^ 2) * u + v₁₂, x₃ + w)

lemma ekfAugmentedStep_def (x₁ x₂ x₃ u v₁₁ v₁₂ w : ℝ) :
    ekfAugmentedStep x₁ x₂ x₃ u v₁₁ v₁₂ w =
      (2⁻¹ * x₁ + u + v₁₁,
       (1 - x₃ ^ 2) * Real.sin (50 * x₃ ^ 2) * x₂ - x₃ * x₂ + x₃ / (1 + x₃ ^ 2) * u + v₁₂,
       x₃ + w) := rfl

@[simp, grind =] lemma ekfAugmentedStep_fst (x₁ x₂ x₃ u v₁₁ v₁₂ w : ℝ) :
    (ekfAugmentedStep x₁ x₂ x₃ u v₁₁ v₁₂ w).1 = 2⁻¹ * x₁ + u + v₁₁ := rfl

@[simp, grind =] lemma ekfAugmentedStep_snd_fst (x₁ x₂ x₃ u v₁₁ v₁₂ w : ℝ) :
    (ekfAugmentedStep x₁ x₂ x₃ u v₁₁ v₁₂ w).2.1 =
      (1 - x₃ ^ 2) * Real.sin (50 * x₃ ^ 2) * x₂ - x₃ * x₂ + x₃ / (1 + x₃ ^ 2) * u + v₁₂ := rfl

@[simp, grind =] lemma ekfAugmentedStep_snd_snd (x₁ x₂ x₃ u v₁₁ v₁₂ w : ℝ) :
    (ekfAugmentedStep x₁ x₂ x₃ u v₁₁ v₁₂ w).2.2 = x₃ + w := rfl

/-- The first two coordinates of `ekfAugmentedStep` at parameter state $x_3 = \theta_0$ coincide
with `controlledSystemStep θ₀`. -/
theorem ekfAugmentedStep_eq_controlledSystemStep (θ₀ x₁ x₂ u v₁₁ v₁₂ w : ℝ) :
    ekfAugmentedStep x₁ x₂ θ₀ u v₁₁ v₁₂ w =
      ((controlledSystemStep θ₀ x₁ x₂ u v₁₁ v₁₂).1,
       (controlledSystemStep θ₀ x₁ x₂ u v₁₁ v₁₂).2, θ₀ + w) := rfl

/-- When $x_3 = \theta_0$ and $w = 0$, `ekfAugmentedStep` preserves $\theta_0$ and evolves
$(x^{(1)}, x^{(2)})$ identically to `controlledSystemStep θ₀`. -/
@[simp, grind =] theorem ekfAugmentedStep_proj_eq_controlledSystemStep (θ₀ x₁ x₂ u v₁₁ v₁₂ : ℝ) :
    ekfAugmentedStep x₁ x₂ θ₀ u v₁₁ v₁₂ 0 =
      ((controlledSystemStep θ₀ x₁ x₂ u v₁₁ v₁₂).1,
       (controlledSystemStep θ₀ x₁ x₂ u v₁₁ v₁₂).2, θ₀) := by
  simp [ekfAugmentedStep_def, controlledSystemStep_def]

/-- Multi-step state trajectory $(x^{(1)}_k, x^{(2)}_k, x^{(3)}_k)_{k \in \mathbb{N}}$ of the
3-state EKF augmented system. -/
noncomputable def ekfAugmentedTrajectory (x₀ : ℝ × ℝ × ℝ)
    (u v₁₁ v₁₂ w : ℕ → ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => x₀
  | k + 1 =>
    let xk := ekfAugmentedTrajectory x₀ u v₁₁ v₁₂ w k
    ekfAugmentedStep xk.1 xk.2.1 xk.2.2 (u k) (v₁₁ k) (v₁₂ k) (w k)

@[simp, grind =] lemma ekfAugmentedTrajectory_zero (x₀ : ℝ × ℝ × ℝ) (u v₁₁ v₁₂ w : ℕ → ℝ) :
    ekfAugmentedTrajectory x₀ u v₁₁ v₁₂ w 0 = x₀ := rfl

@[simp, grind =] lemma ekfAugmentedTrajectory_succ (x₀ : ℝ × ℝ × ℝ) (u v₁₁ v₁₂ w : ℕ → ℝ) (k : ℕ) :
    ekfAugmentedTrajectory x₀ u v₁₁ v₁₂ w (k + 1) =
      ekfAugmentedStep (ekfAugmentedTrajectory x₀ u v₁₁ v₁₂ w k).1
        (ekfAugmentedTrajectory x₀ u v₁₁ v₁₂ w k).2.1
        (ekfAugmentedTrajectory x₀ u v₁₁ v₁₂ w k).2.2 (u k) (v₁₁ k) (v₁₂ k) (w k) := rfl

/-- Multi-step trajectory consistency between the 3-state EKF augmented model and the 2-state
controlled nonlinear system $\mathcal{M}(\theta_0)$ when initialized at $x_0^{(3)} = \theta_0$ with
zero parameter drift ($w \equiv 0$). -/
theorem ekfAugmentedTrajectory_proj_eq_controlledSystemTrajectory
    (θ₀ : ℝ) (x₀ : ℝ × ℝ) (u v₁₁ v₁₂ : ℕ → ℝ) (k : ℕ) :
    ekfAugmentedTrajectory (x₀.1, x₀.2, θ₀) u v₁₁ v₁₂ (fun _ ↦ 0) k =
      ((controlledSystemTrajectory θ₀ x₀ u v₁₁ v₁₂ k).1,
       (controlledSystemTrajectory θ₀ x₀ u v₁₁ v₁₂ k).2, θ₀) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ekfAugmentedTrajectory_succ, ih, controlledSystemTrajectory_succ,
      ekfAugmentedStep_proj_eq_controlledSystemStep]

end ControlledSystemAndEkf

section EkfInitialCovariancesAndPem

/-- Diagonal vector `![0.1, 0.1, 0.5]` of the `EKF_LARGE` initial error covariance matrix. -/
noncomputable def ekfLargeInitDiag : Fin 3 → ℝ := ![0.1, 0.1, 0.5]

/-- The `EKF_LARGE` initial error covariance matrix
$P_{\mathrm{large}}(0) = \mathrm{diag}(0.1, 0.1, 0.5) \in \mathbb{R}^{3 \times 3}$. -/
noncomputable def ekfLargeInitCov : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ekfLargeInitDiag

lemma ekfLargeInitCov_def : ekfLargeInitCov = Matrix.diagonal ekfLargeInitDiag := rfl

/-- Diagonal vector `![0.1, 0.1, 0.01]` of the `EKF_SMALL` initial error covariance matrix. -/
noncomputable def ekfSmallInitDiag : Fin 3 → ℝ := ![0.1, 0.1, 0.01]

/-- The `EKF_SMALL` initial error covariance matrix
$P_{\mathrm{small}}(0) = \mathrm{diag}(0.1, 0.1, 0.01) \in \mathbb{R}^{3 \times 3}$. -/
noncomputable def ekfSmallInitCov : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ekfSmallInitDiag

lemma ekfSmallInitCov_def : ekfSmallInitCov = Matrix.diagonal ekfSmallInitDiag := rfl

private lemma ekfLargeInitDiag_pos (i : Fin 3) : 0 < ekfLargeInitDiag i := by
  fin_cases i <;> norm_num [ekfLargeInitDiag]

private lemma ekfSmallInitDiag_pos (i : Fin 3) : 0 < ekfSmallInitDiag i := by
  fin_cases i <;> norm_num [ekfSmallInitDiag]

/-- `ekfLargeInitCov` is symmetric. -/
theorem isSymm_ekfLargeInitCov : ekfLargeInitCov.IsSymm := Matrix.isSymm_diagonal ekfLargeInitDiag

/-- `ekfSmallInitCov` is symmetric. -/
theorem isSymm_ekfSmallInitCov : ekfSmallInitCov.IsSymm := Matrix.isSymm_diagonal ekfSmallInitDiag

/-- `ekfLargeInitCov` is positive definite. -/
theorem posDef_ekfLargeInitCov : ekfLargeInitCov.PosDef :=
  Matrix.PosDef.diagonal ekfLargeInitDiag_pos

/-- `ekfSmallInitCov` is positive definite. -/
theorem posDef_ekfSmallInitCov : ekfSmallInitCov.PosDef :=
  Matrix.PosDef.diagonal ekfSmallInitDiag_pos

/-- Determinant of `ekfLargeInitCov`: $\det P_{\mathrm{large}}(0) = 0.005$. -/
theorem det_ekfLargeInitCov : ekfLargeInitCov.det = 0.005 := by
  rw [ekfLargeInitCov_def, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num [ekfLargeInitDiag]

/-- Determinant of `ekfSmallInitCov`: $\det P_{\mathrm{small}}(0) = 0.0001$. -/
theorem det_ekfSmallInitCov : ekfSmallInitCov.det = 0.0001 := by
  rw [ekfSmallInitCov_def, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num [ekfSmallInitDiag]

/-- `ekfLargeInitCov` assigns strictly larger initial parameter-uncertainty variance at index
$(2, 2)$ than `ekfSmallInitCov` ($0.5 > 0.01$), while matching on the physical state variances. -/
theorem ekfSmallInitCov_lt_ekfLargeInitCov_param :
    ekfSmallInitCov 0 0 = ekfLargeInitCov 0 0 ∧
    ekfSmallInitCov 1 1 = ekfLargeInitCov 1 1 ∧
    ekfSmallInitCov 2 2 < ekfLargeInitCov 2 2 := by
  refine ⟨rfl, rfl, ?_⟩
  norm_num [ekfSmallInitCov_def, ekfLargeInitCov_def, ekfSmallInitDiag, ekfLargeInitDiag]

/-- One-step-ahead output predictor $\hat{y}_{k-1|k;\theta} = x^{(2)}_{k-1}$ used by the Prediction
Error Method (PEM). -/
def pemOneStepPredictor (x₂_prev : ℝ) : ℝ := x₂_prev

lemma pemOneStepPredictor_def (x₂_prev : ℝ) : pemOneStepPredictor x₂_prev = x₂_prev := rfl

@[simp, grind =] lemma pemOneStepPredictor_apply (x₂_prev : ℝ) :
    pemOneStepPredictor x₂_prev = x₂_prev := rfl

/-- Prediction Error Method (PEM) sum-of-squared prediction errors objective
$\sum_{k \in \mathrm{Fin}\ N} (y_k - \hat{y}_{k-1|k;\theta})^2$. -/
def pemObjective {N : ℕ} (y x₂_prev : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, (y k - pemOneStepPredictor (x₂_prev k)) ^ 2

lemma pemObjective_def {N : ℕ} (y x₂_prev : Fin N → ℝ) :
    pemObjective y x₂_prev = ∑ k : Fin N, (y k - pemOneStepPredictor (x₂_prev k)) ^ 2 := rfl

@[simp, grind =] lemma pemObjective_apply {N : ℕ} (y x₂_prev : Fin N → ℝ) :
    pemObjective y x₂_prev = ∑ k : Fin N, (y k - x₂_prev k) ^ 2 := rfl

/-- Unconditional nonnegativity of the PEM prediction-error objective. -/
lemma pemObjective_nonneg {N : ℕ} (y x₂_prev : Fin N → ℝ) : 0 ≤ pemObjective y x₂_prev :=
  Finset.sum_nonneg fun k _ ↦ sq_nonneg (y k - pemOneStepPredictor (x₂_prev k))

/-- `pemObjective y x₂_prev = 0` holds if and only if the one-step predictions match the
observations at every time step $k \in \mathrm{Fin}\ N$. -/
theorem pemObjective_eq_zero_iff {N : ℕ} (y x₂_prev : Fin N → ℝ) :
    pemObjective y x₂_prev = 0 ↔ y = x₂_prev := by
  rw [pemObjective_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (y k - x₂_prev k))]
  refine ⟨fun h ↦ funext fun k ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k))),
    fun h k _ ↦ by rw [h, sub_self, sq_eq_zero_iff]⟩

end EkfInitialCovariancesAndPem

end Papers.arxiv_2508_18201
