module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingjian Li, Kelvin Kan, Deepanshu Verma,
   Krishna Kumar, Stanley Osher, and Ján Drgoňa, "Zero-Shot Transferable Solution Method for
   Parametric Optimal Control Problems", arXiv:2509.18404 (2026-03-11),
   https://arxiv.org/abs/2509.18404. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18404.FunctionEncoder
public import Papers.arxiv_2509_18404.ParametricControl
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Offline–Online Function Encoder Control Pipeline and End-to-End Error Bounds (Section 3)

This module formalizes the offline–online algorithmic pipeline and policy approximation error
guarantees from Section 3 (*Transferable Solution Method for Parametric Optimal Control Problems*)
of *Zero-Shot Transferable Solution Method for Parametric Optimal Control Problems*
(`arXiv:2509.18404` (`2026-03-11`)), building on the parametric optimal control formulation and
Function Encoder universal approximation (`Theorem 1`, `\Cref{thm:UAT}`) in Section 2 and the
finite-sample least-squares concentration bound (`Theorem 2`, `\Cref{thm:LS_Error}`) in Section 3:

1. **Offline Function Encoder training (`Algorithm 1`, L251-269)**:
   `FunctionEncoder.feTrainingLoss` and `FunctionEncoder.feBasisGradientStep` formalize the
   imitation-learning objective across `N` task datasets with basis norm regularization
   `lam * ∑ j, ‖φ j‖ ^ 2` and first-order parameter updates, together with zero-loss
   characterizations (`feTrainingLoss_eq_zero_iff`, `feTrainingLoss_zero_reg_eq_zero_iff`).
2. **Optional offline operator network training (`Algorithm 2`,
   L271-285)**:
   `FunctionEncoder.operatorTrainingLoss`, `FunctionEncoder.operatorTrainingLoss_eq_zero_iff`, and
   `FunctionEncoder.operatorGradientStep` formalize the supervised regression objective
   `∑ k, ‖c_k - ψ(η_k)‖ ^ 2` mapping task specifications `η` to basis coefficients `c(η)`.
3. **End-to-end Algorithm 1 & Algorithm 2 with inner least-squares and Mathlib `gradient` (`∇`)**:
   `FunctionEncoder.feInnerLSCoeffs` wires `c_k = argmin_c C(c, 𝒟_{S_k})` via
   `zeroShotLSCoeffs`, `FunctionEncoder.algo1Loss`, `FunctionEncoder.algo1EmpiricalLoss`, and
   `FunctionEncoder.algo2Loss` couple the inner least-squares minimizers to the outer objectives,
   and `FunctionEncoder.algo1GradientStep` / `FunctionEncoder.algo2GradientStep` perform updates
   using Mathlib `gradient` (`∇`), with stationarity at local minima / zero loss, strict descent
   guarantees, and exact analytical gradients (`gradient_algo2Loss_linear`) for linear operator
   parameterizations.
4. **Online zero-shot adaptation (`Zero-shot LS` and `Zero-shot operator`, L287-293)**:
   `FunctionEncoder.zeroShotLSCoeffs`, `FunctionEncoder.zeroShotLSPolicy`,
   `FunctionEncoder.zeroShotOperatorCoeffs`, and `FunctionEncoder.zeroShotOperatorPolicy`.
5. **End-to-end policy and Bolza objective error bounds (L297-312) and 2D witness**:
   `FunctionEncoder.norm_linearComb_sub_le`, `FunctionEncoder.hilbert_fePolicy_error_le`,
   `FunctionEncoder.pointwise_controlFE_error_le`,
   `FunctionEncoder.abs_objectiveFunctional_fePolicy_sub_le`, and
   `FunctionEncoder.exists_pipeline_endToEnd_witness` (connecting `Section 2`, `Section 3`, and
   the 2D benchmark structure of `Section 5`).

## Main declarations

- `FunctionEncoder.feTrainingLoss`, `FunctionEncoder.feTrainingLoss_nonneg`,
  `FunctionEncoder.feTrainingLoss_eq_zero_iff`,
  `FunctionEncoder.feTrainingLoss_zero_reg_eq_zero_iff`, `FunctionEncoder.feBasisGradientStep`
- `FunctionEncoder.operatorTrainingLoss`, `FunctionEncoder.operatorTrainingLoss_nonneg`,
  `FunctionEncoder.operatorTrainingLoss_eq_zero_iff`, `FunctionEncoder.operatorGradientStep`
- `FunctionEncoder.feInnerLSCoeffs`,
  `FunctionEncoder.isMinOn_empiricalControlLSLoss_feInnerLSCoeffs`,
  `FunctionEncoder.existsUnique_isMinOn_empiricalControlLSLoss_feInnerLSCoeffs`,
  `FunctionEncoder.algo1Loss`, `FunctionEncoder.algo1EmpiricalLoss`,
  `FunctionEncoder.algo1GradientStep`, `FunctionEncoder.algo2Loss`,
  `FunctionEncoder.algo2GradientStep`, `FunctionEncoder.hasGradientAt_algo2Loss_linear`,
  `FunctionEncoder.gradient_algo2Loss_linear`
- `FunctionEncoder.zeroShotLSCoeffs`, `FunctionEncoder.zeroShotLSPolicy`,
  `FunctionEncoder.zeroShotOperatorCoeffs`, `FunctionEncoder.zeroShotOperatorPolicy`
- `FunctionEncoder.norm_linearComb_sub_le`, `FunctionEncoder.hilbert_fePolicy_error_le`,
  `FunctionEncoder.pointwise_controlFE_error_le`,
  `FunctionEncoder.abs_objectiveFunctional_fePolicy_sub_le`,
  `FunctionEncoder.exists_pipeline_endToEnd_witness`

## Source correspondence

From `arxiv-ver.tex`:
- Section 2 (`Background`, L133-206): parametric optimal control problem
  `\eqref{eq:control_obj_parameterized}`, least-squares projection `\eqref{eq:ls_problem}`, and
  `Theorem 1` (`\Cref{thm:UAT}`).
- Section 3 (`\label{sec:method}`, L213-312):
  - `Algorithm 1` (`\label{algo:FE_training}`, L251-269): `FunctionEncoder.feTrainingLoss`,
    `FunctionEncoder.feBasisGradientStep`, `FunctionEncoder.feInnerLSCoeffs`,
    `FunctionEncoder.algo1Loss`, `FunctionEncoder.algo1EmpiricalLoss`,
    `FunctionEncoder.algo1GradientStep`.
  - `Algorithm 2` (`\label{algo:operator_training}`, L271-285):
    `FunctionEncoder.operatorTrainingLoss`, `FunctionEncoder.operatorGradientStep`,
    `FunctionEncoder.algo2Loss`, `FunctionEncoder.algo2GradientStep`.
  - Online Phase (`Zero-shot LS` and `Zero-shot operator`, L287-293):
    `FunctionEncoder.zeroShotLSCoeffs`, `FunctionEncoder.zeroShotLSPolicy`,
    `FunctionEncoder.zeroShotOperatorCoeffs`, `FunctionEncoder.zeroShotOperatorPolicy`.
  - Policy and objective convergence synthesis (`Theorem 2` / `\Cref{thm:LS_Error}`, L297-312):
    `FunctionEncoder.hilbert_fePolicy_error_le`, `FunctionEncoder.pointwise_controlFE_error_le`,
    `FunctionEncoder.abs_objectiveFunctional_fePolicy_sub_le`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Gradient

namespace Papers.arxiv_2509_18404

namespace FunctionEncoder

/-! ### Offline Phase: FE Basis Training (`Algorithm 1`) and Operator Training (`Algorithm 2`) -/

section OfflineTraining

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] {p N : ℕ}

/-- **Offline Function Encoder training loss (`Algorithm 1`)**:
given `N` task target functions `uTask : Fin N → ℋ`, task-specific least-squares coefficient
vectors `cTask : Fin N → Fin p → ℝ`, basis functions `φ : Fin p → ℋ`, and regularization weight
`lam : ℝ`, returns
`∑ k : Fin N, ‖uTask k - linearComb φ (cTask k)‖ ^ 2 + lam * ∑ j : Fin p, ‖φ j‖ ^ 2`. -/
noncomputable def feTrainingLoss (uTask : Fin N → ℋ) (cTask : Fin N → Fin p → ℝ)
    (φ : Fin p → ℋ) (lam : ℝ) : ℝ :=
  (∑ k : Fin N, hilbertLSLoss φ (uTask k) (cTask k)) + lam * ∑ j : Fin p, ‖φ j‖ ^ 2

/-- Definitional expansion of `FunctionEncoder.feTrainingLoss`. -/
lemma feTrainingLoss_def (uTask : Fin N → ℋ) (cTask : Fin N → Fin p → ℝ)
    (φ : Fin p → ℋ) (lam : ℝ) :
    feTrainingLoss uTask cTask φ lam =
      (∑ k : Fin N, hilbertLSLoss φ (uTask k) (cTask k)) + lam * ∑ j : Fin p, ‖φ j‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `FunctionEncoder.feTrainingLoss`. -/
@[simp, grind =]
lemma feTrainingLoss_apply (uTask : Fin N → ℋ) (cTask : Fin N → Fin p → ℝ)
    (φ : Fin p → ℋ) (lam : ℝ) :
    feTrainingLoss uTask cTask φ lam =
      (∑ k : Fin N, ‖uTask k - linearComb φ (cTask k)‖ ^ 2) + lam * ∑ j : Fin p, ‖φ j‖ ^ 2 :=
  rfl

/-- Nonnegativity of `feTrainingLoss` whenever `0 ≤ lam`. -/
theorem feTrainingLoss_nonneg (uTask : Fin N → ℋ) (cTask : Fin N → Fin p → ℝ)
    (φ : Fin p → ℋ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ feTrainingLoss uTask cTask φ lam := by
  rw [feTrainingLoss_apply]
  have h1 : 0 ≤ ∑ k : Fin N, ‖uTask k - linearComb φ (cTask k)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ lam * ∑ j : Fin p, ‖φ j‖ ^ 2 :=
    mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- For positive regularization `0 < lam`, `feTrainingLoss uTask cTask φ lam = 0` iff every basis
function `φ j` and every task target `uTask k` vanishes. -/
theorem feTrainingLoss_eq_zero_iff (uTask : Fin N → ℋ) (cTask : Fin N → Fin p → ℝ)
    (φ : Fin p → ℋ) {lam : ℝ} (hlam : 0 < lam) :
    feTrainingLoss uTask cTask φ lam = 0 ↔ (∀ j, φ j = 0) ∧ (∀ k, uTask k = 0) := by
  rw [feTrainingLoss_apply]
  have h1 : 0 ≤ ∑ k : Fin N, ‖uTask k - linearComb φ (cTask k)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ lam * ∑ j : Fin p, ‖φ j‖ ^ 2 :=
    mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, or_iff_right hlam.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · rintro ⟨hu, hφ⟩
    refine ⟨hφ, fun k ↦ ?_⟩
    have hlc : ∑ j : Fin p, cTask k j • φ j = 0 := by simp [hφ]
    simpa [hlc] using hu k
  · rintro ⟨hφ, hu⟩
    refine ⟨fun k ↦ ?_, hφ⟩
    simp [hφ, hu]

/-- With zero regularization (`lam = 0`), `feTrainingLoss uTask cTask φ 0 = 0` iff every task
target `uTask k` equals `linearComb φ (cTask k)`. -/
theorem feTrainingLoss_zero_reg_eq_zero_iff (uTask : Fin N → ℋ) (cTask : Fin N → Fin p → ℝ)
    (φ : Fin p → ℋ) :
    feTrainingLoss uTask cTask φ 0 = 0 ↔ ∀ k, linearComb φ (cTask k) = uTask k := by
  rw [feTrainingLoss_apply, zero_mul, add_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun k ↦ ?_
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- One gradient-descent parameter update `θ ← θ - α • grad` in `Algorithm 1`. -/
def feBasisGradientStep {Pθ : Type*} [Sub Pθ] [SMul ℝ Pθ]
    (θ : Pθ) (α : ℝ) (grad : Pθ) : Pθ :=
  θ - α • grad

/-- Definitional expansion of `FunctionEncoder.feBasisGradientStep`. -/
lemma feBasisGradientStep_def {Pθ : Type*} [Sub Pθ] [SMul ℝ Pθ]
    (θ : Pθ) (α : ℝ) (grad : Pθ) :
    feBasisGradientStep θ α grad = θ - α • grad := rfl

@[simp, grind =]
lemma feBasisGradientStep_apply {Pθ : Type*} [Sub Pθ] [SMul ℝ Pθ]
    (θ : Pθ) (α : ℝ) (grad : Pθ) :
    feBasisGradientStep θ α grad = θ - α • grad := rfl

end OfflineTraining

section OperatorTraining

variable {Θ : Type*} {p N : ℕ}

/-- **Offline operator network training loss (`Algorithm 2`)**:
given `N` task specifications `ηTask : Fin N → Θ`, their empirical least-squares target
coefficients `cTask : Fin N → Fin p → ℝ`, and an operator network `ψ : Θ → Fin p → ℝ`, returns
`∑ k : Fin N, ∑ j : Fin p, (cTask k j - ψ (ηTask k) j) ^ 2`. -/
def operatorTrainingLoss (ηTask : Fin N → Θ) (cTask : Fin N → Fin p → ℝ)
    (ψ : Θ → Fin p → ℝ) : ℝ :=
  ∑ k : Fin N, ∑ j : Fin p, (cTask k j - ψ (ηTask k) j) ^ 2

/-- Definitional expansion of `FunctionEncoder.operatorTrainingLoss`. -/
lemma operatorTrainingLoss_def (ηTask : Fin N → Θ) (cTask : Fin N → Fin p → ℝ)
    (ψ : Θ → Fin p → ℝ) :
    operatorTrainingLoss ηTask cTask ψ =
      ∑ k : Fin N, ∑ j : Fin p, (cTask k j - ψ (ηTask k) j) ^ 2 := rfl

/-- Pointwise evaluation of `FunctionEncoder.operatorTrainingLoss`. -/
@[simp, grind =]
lemma operatorTrainingLoss_apply (ηTask : Fin N → Θ) (cTask : Fin N → Fin p → ℝ)
    (ψ : Θ → Fin p → ℝ) :
    operatorTrainingLoss ηTask cTask ψ =
      ∑ k : Fin N, ∑ j : Fin p, (cTask k j - ψ (ηTask k) j) ^ 2 := rfl

/-- Nonnegativity of `operatorTrainingLoss`. -/
theorem operatorTrainingLoss_nonneg (ηTask : Fin N → Θ) (cTask : Fin N → Fin p → ℝ)
    (ψ : Θ → Fin p → ℝ) :
    0 ≤ operatorTrainingLoss ηTask cTask ψ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `operatorTrainingLoss ηTask cTask ψ = 0` iff the operator map `ψ` matches `cTask` on every
training task `k : Fin N`. -/
theorem operatorTrainingLoss_eq_zero_iff (ηTask : Fin N → Θ) (cTask : Fin N → Fin p → ℝ)
    (ψ : Θ → Fin p → ℝ) :
    operatorTrainingLoss ηTask cTask ψ = 0 ↔ ∀ k, ψ (ηTask k) = cTask k := by
  rw [operatorTrainingLoss_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun k ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero, eq_comm]
  exact funext_iff.symm

/-- One gradient-descent parameter update `γ ← γ - β • grad` in `Algorithm 2`. -/
def operatorGradientStep {Pγ : Type*} [Sub Pγ] [SMul ℝ Pγ]
    (γ : Pγ) (β : ℝ) (grad : Pγ) : Pγ :=
  γ - β • grad

/-- Definitional expansion of `FunctionEncoder.operatorGradientStep`. -/
lemma operatorGradientStep_def {Pγ : Type*} [Sub Pγ] [SMul ℝ Pγ]
    (γ : Pγ) (β : ℝ) (grad : Pγ) :
    operatorGradientStep γ β grad = γ - β • grad := rfl

@[simp, grind =]
lemma operatorGradientStep_apply {Pγ : Type*} [Sub Pγ] [SMul ℝ Pγ]
    (γ : Pγ) (β : ℝ) (grad : Pγ) :
    operatorGradientStep γ β grad = γ - β • grad := rfl

end OperatorTraining

/-! ### Online Phase: Zero-Shot LS and Zero-Shot Operator Adaptation -/

section OnlineAdaptation

variable {p n m M : ℕ}

/-- **Online Zero-Shot Least-Squares (LS) coefficient estimator**: given fixed basis functions
`φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)` and `M` state-time-control
observations `(x_i, t_i, u_i)`, computes `(empiricalGram φ z)⁻¹ *ᵥ empiricalRHS φ z u` where
`z i = OptimalControl.packStateTime (x i) (t i)`. -/
noncomputable def zeroShotLSCoeffs
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) : Fin p → ℝ :=
  (empiricalGram φ (fun i ↦ OptimalControl.packStateTime (x i) (t i)))⁻¹ *ᵥ
    empiricalRHS φ (fun i ↦ OptimalControl.packStateTime (x i) (t i)) u

/-- Definitional expansion of `FunctionEncoder.zeroShotLSCoeffs`. -/
lemma zeroShotLSCoeffs_def
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    zeroShotLSCoeffs φ x t u =
      (empiricalGram φ (fun i ↦ OptimalControl.packStateTime (x i) (t i)))⁻¹ *ᵥ
        empiricalRHS φ (fun i ↦ OptimalControl.packStateTime (x i) (t i)) u := rfl

/-- **Online Zero-Shot LS feedback policy**: evaluates `controlFE` with `zeroShotLSCoeffs`. -/
noncomputable def zeroShotLSPolicy
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m) :=
  controlFE (fun j x' t' ↦ φ j (OptimalControl.packStateTime x' t')) (zeroShotLSCoeffs φ x t u)

/-- Definitional expansion of `FunctionEncoder.zeroShotLSPolicy`. -/
lemma zeroShotLSPolicy_def
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    zeroShotLSPolicy φ x t u =
      controlFE (fun j x' t' ↦ φ j (OptimalControl.packStateTime x' t'))
        (zeroShotLSCoeffs φ x t u) := rfl

@[simp, grind =]
lemma zeroShotLSPolicy_apply
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (u : Fin M → EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin n)) (t' : ℝ) :
    zeroShotLSPolicy φ x t u x' t' =
      ∑ j : Fin p, zeroShotLSCoeffs φ x t u j • φ j (OptimalControl.packStateTime x' t') := rfl

/-- When `0 < M` and the sample Gram matrix is positive definite, `zeroShotLSCoeffs` is the unique
global minimizer of `empiricalControlLSLoss`. -/
theorem isMinOn_empiricalControlLSLoss_zeroShotLSCoeffs (hM : 0 < M)
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (t : Fin M → ℝ)
    (hPD : (empiricalGram φ (fun i ↦ OptimalControl.packStateTime (x i) (t i))).PosDef)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    IsMinOn (empiricalControlLSLoss φ x t u) Set.univ (zeroShotLSCoeffs φ x t u) :=
  (isMinOn_empiricalControlLSLoss_iff_eq_inv_mulVec hM φ x t hPD u _).mpr rfl

/-- **Online Zero-Shot Operator coefficient inference**: evaluates the trained operator network
`ψ : Θ → Fin p → ℝ` at a new task specification `η : Θ`. -/
def zeroShotOperatorCoeffs {Θ : Type*} (ψ : Θ → Fin p → ℝ) (η : Θ) : Fin p → ℝ :=
  ψ η

/-- Definitional expansion of `FunctionEncoder.zeroShotOperatorCoeffs`. -/
lemma zeroShotOperatorCoeffs_def {Θ : Type*} (ψ : Θ → Fin p → ℝ) (η : Θ) :
    zeroShotOperatorCoeffs ψ η = ψ η := rfl

@[simp, grind =]
lemma zeroShotOperatorCoeffs_apply {Θ : Type*} (ψ : Θ → Fin p → ℝ) (η : Θ) :
    zeroShotOperatorCoeffs ψ η = ψ η := rfl

/-- **Online Zero-Shot Operator feedback policy**: data-free policy adaptation
`(x', t') ↦ ∑ j, ψ(η)_j • φ_j(packStateTime x' t')`. -/
def zeroShotOperatorPolicy {Θ : Type*}
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ψ : Θ → Fin p → ℝ) (η : Θ) :
    EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m) :=
  controlFE (fun j x' t' ↦ φ j (OptimalControl.packStateTime x' t')) (zeroShotOperatorCoeffs ψ η)

/-- Definitional expansion of `FunctionEncoder.zeroShotOperatorPolicy`. -/
lemma zeroShotOperatorPolicy_def {Θ : Type*}
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ψ : Θ → Fin p → ℝ) (η : Θ) :
    zeroShotOperatorPolicy φ ψ η =
      controlFE (fun j x' t' ↦ φ j (OptimalControl.packStateTime x' t'))
        (zeroShotOperatorCoeffs ψ η) := rfl

@[simp, grind =]
lemma zeroShotOperatorPolicy_apply {Θ : Type*}
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ψ : Θ → Fin p → ℝ) (η : Θ)
    (x' : EuclideanSpace ℝ (Fin n)) (t' : ℝ) :
    zeroShotOperatorPolicy φ ψ η x' t' =
      ∑ j : Fin p, ψ η j • φ j (OptimalControl.packStateTime x' t') := rfl

end OnlineAdaptation

/-! ### End-to-End Algorithm 1 & Algorithm 2 with Inner Least Squares and Mathlib `gradient` -/

section EndToEndAlgorithms

private lemma exists_strict_descent_gradientStep
    {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    {L : P → ℝ} {x : P} (hdiff : DifferentiableAt ℝ L x) (hg : ∇ L x ≠ 0) :
    ∃ α₀ > 0, ∀ α ∈ Set.Ioo (0 : ℝ) α₀, L (x - α • ∇ L x) < L x := by
  set g := ∇ L x
  have hfderiv : HasFDerivAt L (InnerProductSpace.toDual ℝ P g) (x - (0 : ℝ) • g) := by
    simpa only [zero_smul, sub_zero] using
      (hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt)
  have hline : HasDerivAt (fun α : ℝ ↦ x - α • g) (-g) 0 := by
    have h1 : HasDerivAt (fun α : ℝ ↦ x + (-α) • g) ((-1 : ℝ) • g) 0 :=
      ((hasDerivAt_id (0 : ℝ)).neg.smul_const g).const_add x
    simpa [sub_eq_add_neg] using h1
  have hcomp : HasDerivAt (fun α : ℝ ↦ L (x - α • g)) (-‖g‖ ^ 2) 0 := by
    have hraw := hfderiv.comp_hasDerivAt 0 hline
    have hval : (InnerProductSpace.toDual ℝ P g) (-g) = -‖g‖ ^ 2 := by
      rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
    simpa [Function.comp_def, hval] using hraw
  have hslope := hcomp.tendsto_slope_zero_right
  have hneg : -‖g‖ ^ 2 < 0 := neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hg))
  have hev : ∀ᶠ α in nhds (0 : ℝ), α ∈ Set.Ioi (0 : ℝ) →
      α⁻¹ * (L (x - α • g) - L x) < 0 := by
    rw [← eventually_nhdsWithin_iff]
    simpa [zero_add, smul_eq_mul] using hslope.eventually (Iio_mem_nhds hneg)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨α₀, hα₀, hball⟩
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  have hdist : dist α 0 < α₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα.1]
    exact hα.2
  have hprod : α⁻¹ * (L (x - α • g) - L x) < 0 := hball hdist hα.1
  have hsub : L (x - α • g) - L x < 0 := by
    nlinarith [inv_pos.mpr hα.1]
  linarith

private lemma hasGradientAt_sum {ι P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [CompleteSpace P] (s : Finset ι) (f : ι → P → ℝ) (f' : ι → P) (x : P)
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  simpa only [Finset.sum_fn] using
    HasFDerivAt.sum fun i hi ↦ hasGradientAt_iff_hasFDerivAt.mp (hf i hi)

private lemma hasGradientAt_sub_inner_sq {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] (c : ℝ) (v x : P) :
    HasGradientAt (fun y : P ↦ (c - ⟪y, v⟫_ℝ) ^ 2) ((2 * (⟪x, v⟫_ℝ - c)) • v) x := by
  let L : P →L[ℝ] ℝ := InnerProductSpace.toDual ℝ P v
  have hL : HasFDerivAt (fun y : P ↦ ⟪y, v⟫_ℝ) L x := by
    have heq : (fun y : P ↦ ⟪y, v⟫_ℝ) = L :=
      funext fun y ↦ (real_inner_comm y v).symm
    simpa only [heq] using L.hasFDerivAt
  have hsq : HasFDerivAt (fun y : P ↦ (⟪y, v⟫_ℝ - c) ^ 2)
      ((2 • (⟪x, v⟫_ℝ - c) ^ (2 - 1)) • L) x :=
    (hL.sub_const c).pow 2
  have hdual : (2 • (⟪x, v⟫_ℝ - c) ^ (2 - 1)) • L =
      InnerProductSpace.toDual ℝ P ((2 * (⟪x, v⟫_ℝ - c)) • v) := by
    simp [L, map_smul, two_mul]
  have heq : (fun y : P ↦ (c - ⟪y, v⟫_ℝ) ^ 2) = fun y : P ↦ (⟪y, v⟫_ℝ - c) ^ 2 :=
    funext fun y ↦ by ring
  rw [heq, hasGradientAt_iff_hasFDerivAt, ← hdual]
  exact hsq

variable {p n m M N : ℕ}

/-- **Inner empirical least-squares coefficient step (`Algorithm 1` L258 & `Algorithm 2` L279)**:
given basis functions `φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)` and
`N` task datasets `(xData k, tData k, uData k)`, computes
`c_k = argmin_c C(c, 𝒟_{S_k}) = zeroShotLSCoeffs φ (xData k) (tData k) (uData k)` for every
task `k : Fin N`. -/
noncomputable def feInnerLSCoeffs
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m)) : Fin N → Fin p → ℝ :=
  fun k ↦ zeroShotLSCoeffs φ (xData k) (tData k) (uData k)

/-- Definitional expansion of `FunctionEncoder.feInnerLSCoeffs`. -/
lemma feInnerLSCoeffs_def
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m)) :
    feInnerLSCoeffs φ xData tData uData =
      fun k ↦ zeroShotLSCoeffs φ (xData k) (tData k) (uData k) := rfl

/-- Pointwise evaluation of `FunctionEncoder.feInnerLSCoeffs`. -/
@[simp, grind =]
lemma feInnerLSCoeffs_apply
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (k : Fin N) :
    feInnerLSCoeffs φ xData tData uData k =
      zeroShotLSCoeffs φ (xData k) (tData k) (uData k) := rfl

/-- For every task `k : Fin N`, when `0 < M` and the task sample Gram matrix is positive definite,
`feInnerLSCoeffs φ xData tData uData k` minimizes `C(·, 𝒟_{S_k}) = empiricalControlLSLoss`. -/
theorem isMinOn_empiricalControlLSLoss_feInnerLSCoeffs (hM : 0 < M)
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (k : Fin N)
    (hPD : (empiricalGram φ
      (fun i ↦ OptimalControl.packStateTime (xData k i) (tData k i))).PosDef) :
    IsMinOn (empiricalControlLSLoss φ (xData k) (tData k) (uData k)) Set.univ
      (feInnerLSCoeffs φ xData tData uData k) :=
  isMinOn_empiricalControlLSLoss_zeroShotLSCoeffs hM φ (xData k) (tData k) hPD (uData k)

/-- Existence and uniqueness of the inner least-squares minimizer `feInnerLSCoeffs` for task `k`
when `0 < M` and the sample Gram matrix is positive definite. -/
theorem existsUnique_isMinOn_empiricalControlLSLoss_feInnerLSCoeffs (hM : 0 < M)
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (k : Fin N)
    (hPD : (empiricalGram φ
      (fun i ↦ OptimalControl.packStateTime (xData k i) (tData k i))).PosDef) :
    ∃! c : Fin p → ℝ,
      IsMinOn (empiricalControlLSLoss φ (xData k) (tData k) (uData k)) Set.univ c ∧
        c = feInnerLSCoeffs φ xData tData uData k := by
  refine ⟨feInnerLSCoeffs φ xData tData uData k,
    ⟨isMinOn_empiricalControlLSLoss_feInnerLSCoeffs hM φ xData tData uData k hPD, rfl⟩, ?_⟩
  rintro c ⟨_, rfl⟩
  rfl

/-- **End-to-end Algorithm 1 objective (`\label{algo:FE_training}`, L256-263)**: wires
`feTrainingLoss` with the inner empirical least-squares minimizers `feInnerLSCoeffs`:
`∑ k : Fin N, ‖uTask k - linearComb φHilb (c_k)‖ ^ 2 + lam * ∑ j : Fin p, ‖φHilb j‖ ^ 2`
where `c_k = feInnerLSCoeffs φEval xData tData uData k`. -/
noncomputable def algo1Loss {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (uTask : Fin N → ℋ) (φHilb : Fin p → ℋ)
    (φEval : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (lam : ℝ) : ℝ :=
  feTrainingLoss uTask (feInnerLSCoeffs φEval xData tData uData) φHilb lam

/-- Definitional expansion of `FunctionEncoder.algo1Loss`. -/
lemma algo1Loss_def {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (uTask : Fin N → ℋ) (φHilb : Fin p → ℋ)
    (φEval : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (lam : ℝ) :
    algo1Loss uTask φHilb φEval xData tData uData lam =
      feTrainingLoss uTask (feInnerLSCoeffs φEval xData tData uData) φHilb lam := rfl

/-- Pointwise evaluation of `FunctionEncoder.algo1Loss`. -/
@[simp, grind =]
lemma algo1Loss_apply {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (uTask : Fin N → ℋ) (φHilb : Fin p → ℋ)
    (φEval : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (lam : ℝ) :
    algo1Loss uTask φHilb φEval xData tData uData lam =
      (∑ k : Fin N, ‖uTask k - linearComb φHilb (feInnerLSCoeffs φEval xData tData uData k)‖ ^ 2) +
        lam * ∑ j : Fin p, ‖φHilb j‖ ^ 2 := rfl

/-- Nonnegativity of `algo1Loss` whenever `0 ≤ lam`. -/
theorem algo1Loss_nonneg {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (uTask : Fin N → ℋ) (φHilb : Fin p → ℋ)
    (φEval : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ algo1Loss uTask φHilb φEval xData tData uData lam :=
  feTrainingLoss_nonneg uTask _ φHilb hlam

/-- For `0 < lam`, `algo1Loss = 0` iff every `φHilb j = 0` and every `uTask k = 0`. -/
theorem algo1Loss_eq_zero_iff {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (uTask : Fin N → ℋ) (φHilb : Fin p → ℋ)
    (φEval : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 < lam) :
    algo1Loss uTask φHilb φEval xData tData uData lam = 0 ↔
      (∀ j, φHilb j = 0) ∧ (∀ k, uTask k = 0) :=
  feTrainingLoss_eq_zero_iff uTask _ φHilb hlam

/-- With zero regularization (`lam = 0`), `algo1Loss = 0` iff `linearComb φHilb (c_k) = uTask k`
for every task `k`, where `c_k = feInnerLSCoeffs φEval xData tData uData k`. -/
theorem algo1Loss_zero_reg_eq_zero_iff {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (uTask : Fin N → ℋ) (φHilb : Fin p → ℋ)
    (φEval : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m)) :
    algo1Loss uTask φHilb φEval xData tData uData 0 = 0 ↔
      ∀ k, linearComb φHilb (feInnerLSCoeffs φEval xData tData uData k) = uTask k :=
  feTrainingLoss_zero_reg_eq_zero_iff uTask _ φHilb

/-- **Data-driven empirical Algorithm 1 objective** on common collocation nodes `(xGrid, tGrid)`:
instantiates `algo1Loss` in the empirical `L²` space
`PiLp 2 (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin m))` directly from `φEval` and `uData`. -/
noncomputable def algo1EmpiricalLoss
    (φEval : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xGrid : Fin M → EuclideanSpace ℝ (Fin n))
    (tGrid : Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (lam : ℝ) : ℝ :=
  algo1Loss
    (fun k ↦ WithLp.toLp 2 (uData k))
    (fun j ↦ WithLp.toLp 2 (fun i ↦ φEval j (OptimalControl.packStateTime (xGrid i) (tGrid i))))
    φEval (fun _ ↦ xGrid) (fun _ ↦ tGrid) uData lam

/-- Definitional expansion of `FunctionEncoder.algo1EmpiricalLoss`. -/
lemma algo1EmpiricalLoss_def
    (φEval : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xGrid : Fin M → EuclideanSpace ℝ (Fin n))
    (tGrid : Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (lam : ℝ) :
    algo1EmpiricalLoss φEval xGrid tGrid uData lam =
      algo1Loss
        (fun k ↦ WithLp.toLp 2 (uData k))
        (fun j ↦ WithLp.toLp 2
          (fun i ↦ φEval j (OptimalControl.packStateTime (xGrid i) (tGrid i))))
        φEval (fun _ ↦ xGrid) (fun _ ↦ tGrid) uData lam := rfl

/-- Nonnegativity of `algo1EmpiricalLoss` whenever `0 ≤ lam`. -/
theorem algo1EmpiricalLoss_nonneg
    (φEval : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xGrid : Fin M → EuclideanSpace ℝ (Fin n))
    (tGrid : Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ algo1EmpiricalLoss φEval xGrid tGrid uData lam :=
  algo1Loss_nonneg _ _ _ _ _ _ hlam

/-- Expresses `algo1EmpiricalLoss` explicitly in terms of the minimum empirical least-squares losses
`empiricalControlLSLoss` and the empirical basis norms. -/
theorem algo1EmpiricalLoss_eq_sum_empiricalControlLSLoss
    (φEval : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xGrid : Fin M → EuclideanSpace ℝ (Fin n))
    (tGrid : Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (lam : ℝ) :
    algo1EmpiricalLoss φEval xGrid tGrid uData lam =
      (M : ℝ) * (∑ k : Fin N, empiricalControlLSLoss φEval xGrid tGrid (uData k)
        (zeroShotLSCoeffs φEval xGrid tGrid (uData k))) +
        lam * ∑ j : Fin p, ∑ i : Fin M,
          ‖φEval j (OptimalControl.packStateTime (xGrid i) (tGrid i))‖ ^ 2 := by
  rw [algo1EmpiricalLoss_def, algo1Loss_apply]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, empiricalControlLSLoss_apply, feInnerLSCoeffs_apply]
    by_cases hM : M = 0
    · subst hM
      simp
    · have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
      have hterm : ∑ i : Fin M,
          ‖(WithLp.toLp 2 (uData k) - linearComb
            (fun j ↦ WithLp.toLp 2
              (fun i' ↦ φEval j (OptimalControl.packStateTime (xGrid i') (tGrid i'))))
            (zeroShotLSCoeffs φEval xGrid tGrid (uData k))).ofLp i‖ ^ 2 =
          ∑ i : Fin M, ‖uData k i - ∑ j : Fin p,
            zeroShotLSCoeffs φEval xGrid tGrid (uData k) j •
              φEval j (OptimalControl.packStateTime (xGrid i) (tGrid i))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.sub_apply, WithLp.ofLp_toLp, linearComb_apply]
        change ‖uData k i - ((WithLp.linearEquiv 2 ℝ (Fin M → EuclideanSpace ℝ (Fin m)))
          (∑ j : Fin p, zeroShotLSCoeffs φEval xGrid tGrid (uData k) j •
            WithLp.toLp 2
              (fun i' ↦ φEval j (OptimalControl.packStateTime (xGrid i') (tGrid i'))))) i‖ ^ 2 = _
        simp_rw [map_sum, Finset.sum_apply, map_smul]
        rfl
      rw [hterm, ← mul_assoc, mul_inv_cancel₀ hMpos, one_mul]
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]

/-- **End-to-end Algorithm 1 gradient update (`\label{algo:FE_training}`, L265)** using Mathlib
`gradient` (`∇`):
`θ ← θ - α • ∇ (fun θ' ↦ algo1Loss uTask (φHilb θ') (φEval θ') xData tData uData lam) θ`. -/
noncomputable def algo1GradientStep
    {Pθ ℋ : Type*} [NormedAddCommGroup Pθ] [InnerProductSpace ℝ Pθ] [CompleteSpace Pθ]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (uTask : Fin N → ℋ)
    (φHilb : Pθ → Fin p → ℋ)
    (φEval : Pθ → Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (lam α : ℝ) (θ : Pθ) : Pθ :=
  feBasisGradientStep θ α
    (∇ (fun θ' ↦ algo1Loss uTask (φHilb θ') (φEval θ') xData tData uData lam) θ)

/-- Definitional expansion of `FunctionEncoder.algo1GradientStep`. -/
lemma algo1GradientStep_def
    {Pθ ℋ : Type*} [NormedAddCommGroup Pθ] [InnerProductSpace ℝ Pθ] [CompleteSpace Pθ]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (uTask : Fin N → ℋ)
    (φHilb : Pθ → Fin p → ℋ)
    (φEval : Pθ → Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (lam α : ℝ) (θ : Pθ) :
    algo1GradientStep uTask φHilb φEval xData tData uData lam α θ =
      feBasisGradientStep θ α
        (∇ (fun θ' ↦ algo1Loss uTask (φHilb θ') (φEval θ') xData tData uData lam) θ) := rfl

@[simp, grind =]
lemma algo1GradientStep_apply
    {Pθ ℋ : Type*} [NormedAddCommGroup Pθ] [InnerProductSpace ℝ Pθ] [CompleteSpace Pθ]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (uTask : Fin N → ℋ)
    (φHilb : Pθ → Fin p → ℋ)
    (φEval : Pθ → Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (lam α : ℝ) (θ : Pθ) :
    algo1GradientStep uTask φHilb φEval xData tData uData lam α θ =
      θ - α • ∇ (fun θ' ↦ algo1Loss uTask (φHilb θ') (φEval θ') xData tData uData lam) θ := rfl

/-- When the Algorithm 1 objective has gradient `g` at `θ`, `algo1GradientStep` reduces to
`feBasisGradientStep θ α g`. -/
theorem algo1GradientStep_eq_of_hasGradientAt
    {Pθ ℋ : Type*} [NormedAddCommGroup Pθ] [InnerProductSpace ℝ Pθ] [CompleteSpace Pθ]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    {uTask : Fin N → ℋ}
    {φHilb : Pθ → Fin p → ℋ}
    {φEval : Pθ → Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)}
    {xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n)}
    {tData : Fin N → Fin M → ℝ}
    {uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m)}
    {lam : ℝ} {θ g : Pθ}
    (hg : HasGradientAt
      (fun θ' ↦ algo1Loss uTask (φHilb θ') (φEval θ') xData tData uData lam) g θ)
    (α : ℝ) :
    algo1GradientStep uTask φHilb φEval xData tData uData lam α θ =
      feBasisGradientStep θ α g := by
  rw [algo1GradientStep_def, hg.gradient]

/-- **Stationarity at local minima in Algorithm 1**: at any local minimizer `θ` of the Algorithm 1
objective, its gradient vanishes and `algo1GradientStep` leaves `θ` invariant. -/
theorem algo1GradientStep_eq_self_of_isLocalMin
    {Pθ ℋ : Type*} [NormedAddCommGroup Pθ] [InnerProductSpace ℝ Pθ] [CompleteSpace Pθ]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    {uTask : Fin N → ℋ}
    {φHilb : Pθ → Fin p → ℋ}
    {φEval : Pθ → Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)}
    {xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n)}
    {tData : Fin N → Fin M → ℝ}
    {uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m)}
    {lam : ℝ} {θ : Pθ}
    (hmin : IsLocalMin
      (fun θ' ↦ algo1Loss uTask (φHilb θ') (φEval θ') xData tData uData lam) θ)
    (α : ℝ) :
    algo1GradientStep uTask φHilb φEval xData tData uData lam α θ = θ := by
  have hg : ∇ (fun θ' ↦ algo1Loss uTask (φHilb θ') (φEval θ') xData tData uData lam) θ = 0 :=
    TauCeti.gradient_eq_zero_iff.mpr hmin.fderiv_eq_zero
  rw [algo1GradientStep_apply, hg, smul_zero, sub_zero]

/-- **Strict first-order descent for Algorithm 1**: whenever the Algorithm 1 objective `L` is
differentiable at `θ` with nonzero gradient `∇ L θ ≠ 0`, sufficiently small positive learning
rates `α ∈ (0, α₀)` strictly decrease `L`. -/
theorem exists_strict_descent_algo1GradientStep
    {Pθ ℋ : Type*} [NormedAddCommGroup Pθ] [InnerProductSpace ℝ Pθ] [CompleteSpace Pθ]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (uTask : Fin N → ℋ)
    (φHilb : Pθ → Fin p → ℋ)
    (φEval : Pθ → Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (lam : ℝ) (θ : Pθ)
    (hdiff : DifferentiableAt ℝ
      (fun θ' ↦ algo1Loss uTask (φHilb θ') (φEval θ') xData tData uData lam) θ)
    (hg : ∇ (fun θ' ↦ algo1Loss uTask (φHilb θ') (φEval θ') xData tData uData lam) θ ≠ 0) :
    ∃ α₀ > 0, ∀ α ∈ Set.Ioo (0 : ℝ) α₀,
      algo1Loss uTask
          (φHilb (algo1GradientStep uTask φHilb φEval xData tData uData lam α θ))
          (φEval (algo1GradientStep uTask φHilb φEval xData tData uData lam α θ))
          xData tData uData lam <
        algo1Loss uTask (φHilb θ) (φEval θ) xData tData uData lam :=
  exists_strict_descent_gradientStep hdiff hg

/-- **End-to-end Algorithm 2 objective (`\label{algo:operator_training}`, L277-281)**: computes
`c_k = argmin_c C(c, 𝒟_{S_k})` via `feInnerLSCoeffs φ xData tData uData` and evaluates
`operatorTrainingLoss ηTask (feInnerLSCoeffs φ xData tData uData) ψ`. -/
noncomputable def algo2Loss {Θ : Type*}
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ηTask : Fin N → Θ)
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (ψ : Θ → Fin p → ℝ) : ℝ :=
  operatorTrainingLoss ηTask (feInnerLSCoeffs φ xData tData uData) ψ

/-- Definitional expansion of `FunctionEncoder.algo2Loss`. -/
lemma algo2Loss_def {Θ : Type*}
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ηTask : Fin N → Θ)
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (ψ : Θ → Fin p → ℝ) :
    algo2Loss φ ηTask xData tData uData ψ =
      operatorTrainingLoss ηTask (feInnerLSCoeffs φ xData tData uData) ψ := rfl

/-- Pointwise evaluation of `FunctionEncoder.algo2Loss`. -/
@[simp, grind =]
lemma algo2Loss_apply {Θ : Type*}
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ηTask : Fin N → Θ)
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (ψ : Θ → Fin p → ℝ) :
    algo2Loss φ ηTask xData tData uData ψ =
      ∑ k : Fin N, ∑ j : Fin p,
        (feInnerLSCoeffs φ xData tData uData k j - ψ (ηTask k) j) ^ 2 := rfl

/-- Nonnegativity of `algo2Loss`. -/
theorem algo2Loss_nonneg {Θ : Type*}
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ηTask : Fin N → Θ)
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (ψ : Θ → Fin p → ℝ) :
    0 ≤ algo2Loss φ ηTask xData tData uData ψ :=
  operatorTrainingLoss_nonneg ηTask _ ψ

/-- `algo2Loss` vanishes iff `ψ(η_k) = c_k` for every training task `k`, where
`c_k = feInnerLSCoeffs φ xData tData uData k`. -/
theorem algo2Loss_eq_zero_iff {Θ : Type*}
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ηTask : Fin N → Θ)
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (ψ : Θ → Fin p → ℝ) :
    algo2Loss φ ηTask xData tData uData ψ = 0 ↔
      ∀ k, ψ (ηTask k) = feInnerLSCoeffs φ xData tData uData k :=
  operatorTrainingLoss_eq_zero_iff ηTask _ ψ

/-- **End-to-end Algorithm 2 gradient update (`\label{algo:operator_training}`, L282)** using
Mathlib `gradient` (`∇`):
`γ ← γ - β • ∇ (fun γ' ↦ algo2Loss φ ηTask xData tData uData (ψParam γ')) γ`. -/
noncomputable def algo2GradientStep
    {Pγ Θ : Type*} [NormedAddCommGroup Pγ] [InnerProductSpace ℝ Pγ] [CompleteSpace Pγ]
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ηTask : Fin N → Θ)
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (ψParam : Pγ → Θ → Fin p → ℝ)
    (β : ℝ) (γ : Pγ) : Pγ :=
  operatorGradientStep γ β
    (∇ (fun γ' ↦ algo2Loss φ ηTask xData tData uData (ψParam γ')) γ)

/-- Definitional expansion of `FunctionEncoder.algo2GradientStep`. -/
lemma algo2GradientStep_def
    {Pγ Θ : Type*} [NormedAddCommGroup Pγ] [InnerProductSpace ℝ Pγ] [CompleteSpace Pγ]
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ηTask : Fin N → Θ)
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (ψParam : Pγ → Θ → Fin p → ℝ)
    (β : ℝ) (γ : Pγ) :
    algo2GradientStep φ ηTask xData tData uData ψParam β γ =
      operatorGradientStep γ β
        (∇ (fun γ' ↦ algo2Loss φ ηTask xData tData uData (ψParam γ')) γ) := rfl

@[simp, grind =]
lemma algo2GradientStep_apply
    {Pγ Θ : Type*} [NormedAddCommGroup Pγ] [InnerProductSpace ℝ Pγ] [CompleteSpace Pγ]
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ηTask : Fin N → Θ)
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (ψParam : Pγ → Θ → Fin p → ℝ)
    (β : ℝ) (γ : Pγ) :
    algo2GradientStep φ ηTask xData tData uData ψParam β γ =
      γ - β • ∇ (fun γ' ↦ algo2Loss φ ηTask xData tData uData (ψParam γ')) γ := rfl

/-- When the Algorithm 2 objective has gradient `g` at `γ`, `algo2GradientStep` reduces to
`operatorGradientStep γ β g`. -/
theorem algo2GradientStep_eq_of_hasGradientAt
    {Pγ Θ : Type*} [NormedAddCommGroup Pγ] [InnerProductSpace ℝ Pγ] [CompleteSpace Pγ]
    {φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)}
    {ηTask : Fin N → Θ}
    {xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n)}
    {tData : Fin N → Fin M → ℝ}
    {uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m)}
    {ψParam : Pγ → Θ → Fin p → ℝ} {γ g : Pγ}
    (hg : HasGradientAt
      (fun γ' ↦ algo2Loss φ ηTask xData tData uData (ψParam γ')) g γ)
    (β : ℝ) :
    algo2GradientStep φ ηTask xData tData uData ψParam β γ =
      operatorGradientStep γ β g := by
  rw [algo2GradientStep_def, hg.gradient]

/-- **Stationarity at local minima in Algorithm 2**: at any local minimizer `γ` of the Algorithm 2
objective, its gradient vanishes and `algo2GradientStep` leaves `γ` invariant. -/
theorem algo2GradientStep_eq_self_of_isLocalMin
    {Pγ Θ : Type*} [NormedAddCommGroup Pγ] [InnerProductSpace ℝ Pγ] [CompleteSpace Pγ]
    {φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)}
    {ηTask : Fin N → Θ}
    {xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n)}
    {tData : Fin N → Fin M → ℝ}
    {uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m)}
    {ψParam : Pγ → Θ → Fin p → ℝ} {γ : Pγ}
    (hmin : IsLocalMin
      (fun γ' ↦ algo2Loss φ ηTask xData tData uData (ψParam γ')) γ)
    (β : ℝ) :
    algo2GradientStep φ ηTask xData tData uData ψParam β γ = γ := by
  have hg : ∇ (fun γ' ↦ algo2Loss φ ηTask xData tData uData (ψParam γ')) γ = 0 :=
    TauCeti.gradient_eq_zero_iff.mpr hmin.fderiv_eq_zero
  rw [algo2GradientStep_apply, hg, smul_zero, sub_zero]

/-- **Stationarity at exact interpolation in Algorithm 2**: whenever `ψParam γ` attains zero
`algo2Loss`, `γ` is a global minimizer and `algo2GradientStep` leaves `γ` invariant for every `β`.
-/
theorem algo2GradientStep_eq_self_of_algo2Loss_eq_zero
    {Pγ Θ : Type*} [NormedAddCommGroup Pγ] [InnerProductSpace ℝ Pγ] [CompleteSpace Pγ]
    {φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m)}
    {ηTask : Fin N → Θ}
    {xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n)}
    {tData : Fin N → Fin M → ℝ}
    {uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m)}
    {ψParam : Pγ → Θ → Fin p → ℝ} {γ : Pγ}
    (hzero : algo2Loss φ ηTask xData tData uData (ψParam γ) = 0)
    (β : ℝ) :
    algo2GradientStep φ ηTask xData tData uData ψParam β γ = γ := by
  have hmin : IsLocalMin
      (fun γ' ↦ algo2Loss φ ηTask xData tData uData (ψParam γ')) γ :=
    IsMinOn.isLocalMin
      (fun γ' _ ↦ hzero.le.trans (algo2Loss_nonneg φ ηTask xData tData uData (ψParam γ')))
      Filter.univ_mem
  exact algo2GradientStep_eq_self_of_isLocalMin hmin β

/-- **Strict first-order descent for Algorithm 2**: whenever the Algorithm 2 objective `L` is
differentiable at `γ` with nonzero gradient `∇ L γ ≠ 0`, sufficiently small positive learning
rates `β ∈ (0, β₀)` strictly decrease `L`. -/
theorem exists_strict_descent_algo2GradientStep
    {Pγ Θ : Type*} [NormedAddCommGroup Pγ] [InnerProductSpace ℝ Pγ] [CompleteSpace Pγ]
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ηTask : Fin N → Θ)
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (ψParam : Pγ → Θ → Fin p → ℝ)
    (γ : Pγ)
    (hdiff : DifferentiableAt ℝ
      (fun γ' ↦ algo2Loss φ ηTask xData tData uData (ψParam γ')) γ)
    (hg : ∇ (fun γ' ↦ algo2Loss φ ηTask xData tData uData (ψParam γ')) γ ≠ 0) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo (0 : ℝ) β₀,
      algo2Loss φ ηTask xData tData uData
          (ψParam (algo2GradientStep φ ηTask xData tData uData ψParam β γ)) <
        algo2Loss φ ηTask xData tData uData (ψParam γ) :=
  exists_strict_descent_gradientStep hdiff hg

/-- **Exact `HasGradientAt` for linear-in-parameters operator models in Algorithm 2**: when
`ψParam γ η j = ⟪γ, feat η j⟫_ℝ` in a real Hilbert space `Pγ`, `algo2Loss` has exact gradient
`∑ k : Fin N, ∑ j : Fin p, (2 * (⟪γ, feat (ηTask k) j⟫_ℝ - c_k j)) • feat (ηTask k) j` where
`c_k = feInnerLSCoeffs φ xData tData uData k`. -/
theorem hasGradientAt_algo2Loss_linear
    {Pγ Θ : Type*} [NormedAddCommGroup Pγ] [InnerProductSpace ℝ Pγ] [CompleteSpace Pγ]
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ηTask : Fin N → Θ)
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (feat : Θ → Fin p → Pγ) (γ : Pγ) :
    HasGradientAt
      (fun γ' ↦ algo2Loss φ ηTask xData tData uData (fun η j ↦ ⟪γ', feat η j⟫_ℝ))
      (∑ k : Fin N, ∑ j : Fin p,
        (2 * (⟪γ, feat (ηTask k) j⟫_ℝ - feInnerLSCoeffs φ xData tData uData k j)) •
          feat (ηTask k) j)
      γ := by
  simp_rw [algo2Loss_apply]
  refine hasGradientAt_sum Finset.univ _ _ γ fun k _ ↦ ?_
  exact hasGradientAt_sum Finset.univ _ _ γ fun j _ ↦
    hasGradientAt_sub_inner_sq (feInnerLSCoeffs φ xData tData uData k j) (feat (ηTask k) j) γ

/-- **Closed-form Mathlib `gradient` identity for linear-in-parameters operator models in
Algorithm 2**. -/
theorem gradient_algo2Loss_linear
    {Pγ Θ : Type*} [NormedAddCommGroup Pγ] [InnerProductSpace ℝ Pγ] [CompleteSpace Pγ]
    (φ : Fin p → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m))
    (ηTask : Fin N → Θ)
    (xData : Fin N → Fin M → EuclideanSpace ℝ (Fin n))
    (tData : Fin N → Fin M → ℝ)
    (uData : Fin N → Fin M → EuclideanSpace ℝ (Fin m))
    (feat : Θ → Fin p → Pγ) (γ : Pγ) :
    ∇ (fun γ' ↦ algo2Loss φ ηTask xData tData uData (fun η j ↦ ⟪γ', feat η j⟫_ℝ)) γ =
      ∑ k : Fin N, ∑ j : Fin p,
        (2 * (⟪γ, feat (ηTask k) j⟫_ℝ - feInnerLSCoeffs φ xData tData uData k j)) •
          feat (ηTask k) j :=
  (hasGradientAt_algo2Loss_linear φ ηTask xData tData uData feat γ).gradient

end EndToEndAlgorithms

/-! ### End-to-End Policy Approximation and Bolza Objective Error Bounds -/

section EndToEndError

/-- **Cauchy–Schwarz perturbation bound for linear basis combinations**: in any normed real vector
space `ℋ`,
`‖linearComb φ c₁ - linearComb φ c₂‖ ≤ √(∑ j, ‖φ j‖ ^ 2) * ‖WithLp.toLp 2 (c₁ - c₂)‖`. -/
theorem norm_linearComb_sub_le {ℋ : Type*} [NormedAddCommGroup ℋ] [Module ℝ ℋ]
    [NormSMulClass ℝ ℋ] {p : ℕ} (φ : Fin p → ℋ) (c₁ c₂ : Fin p → ℝ) :
    ‖linearComb φ c₁ - linearComb φ c₂‖ ≤
      Real.sqrt (∑ j : Fin p, ‖φ j‖ ^ 2) * ‖WithLp.toLp 2 (c₁ - c₂)‖ := by
  rw [← linearComb_sub, linearComb_apply]
  have htri : ‖∑ j : Fin p, (c₁ - c₂) j • φ j‖ ≤ ∑ j : Fin p, |(c₁ - c₂) j| * ‖φ j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin p))
    (fun j ↦ |(c₁ - c₂) j|) (fun j ↦ ‖φ j‖)
  have hsq1 : ∑ j : Fin p, |(c₁ - c₂) j| ^ 2 = ‖WithLp.toLp 2 (c₁ - c₂)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hsqrt1 : Real.sqrt (∑ j : Fin p, |(c₁ - c₂) j| ^ 2) = ‖WithLp.toLp 2 (c₁ - c₂)‖ := by
    rw [hsq1, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt1, mul_comm] at hcs
  exact htri.trans hcs

/-- **Hilbert-space Function Encoder policy approximation bound**: combines the basis span bias
`‖h - linearComb φ cStar‖` with the coefficient estimation error `‖WithLp.toLp 2 (cHat - cStar)‖`.
-/
theorem hilbert_fePolicy_error_le {ℋ : Type*} [NormedAddCommGroup ℋ] [Module ℝ ℋ]
    [NormSMulClass ℝ ℋ] {p : ℕ} (φ : Fin p → ℋ) (h : ℋ) (cStar cHat : Fin p → ℝ) :
    ‖h - linearComb φ cHat‖ ≤
      ‖h - linearComb φ cStar‖ +
        Real.sqrt (∑ j : Fin p, ‖φ j‖ ^ 2) * ‖WithLp.toLp 2 (cHat - cStar)‖ := by
  have hsplit : h - linearComb φ cHat =
      (h - linearComb φ cStar) + (linearComb φ cStar - linearComb φ cHat) := by abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_sub_rev]
  exact norm_linearComb_sub_le φ cHat cStar

/-- **Pointwise control policy approximation bound**: at every state-time pair `(x, t)`, bounds
`‖u x t - controlFE φ cHat x t‖` by the oracle-coefficient error `‖u x t - controlFE φ cStar x t‖`
plus `Real.sqrt (∑ j, ‖φ j x t‖ ^ 2) * ‖WithLp.toLp 2 (cHat - cStar)‖`. -/
theorem pointwise_controlFE_error_le {X T U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    [NormSMulClass ℝ U] {p : ℕ} (φ : Fin p → X → T → U)
    (u : X → T → U) (cStar cHat : Fin p → ℝ) (x : X) (t : T) :
    ‖u x t - controlFE φ cHat x t‖ ≤
      ‖u x t - controlFE φ cStar x t‖ +
        Real.sqrt (∑ j : Fin p, ‖φ j x t‖ ^ 2) * ‖WithLp.toLp 2 (cHat - cStar)‖ := by
  simpa only [controlFE_apply, linearComb_apply] using
    hilbert_fePolicy_error_le (fun j ↦ φ j x t) (u x t) cStar cHat

/-- **End-to-end Bolza objective gap for a Function Encoder policy**: on `[0, P.horizon]`
(`0 ≤ P.horizon`), if a state-dependent running-cost bound
`|L(x₁, u₁, t; η) - L(x₂, u₂, t; η)| ≤ δL` holds along `(x_star, u_star)` and
`(x_fe, closedLoopControl (controlFE φ cHat) x_fe)` and the terminal costs differ by at most `δG`,
then the Bolza objectives differ by at most `P.horizon * δL + δG`. -/
theorem abs_objectiveFunctional_fePolicy_sub_le {n m p : ℕ} {Θ : Type*}
    (P : OptimalControl.ParametricControlProblem n m Θ) (η : Θ)
    (hT : 0 ≤ P.horizon)
    (φ : Fin p → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (cHat : Fin p → ℝ)
    {x_star x_fe : ℝ → EuclideanSpace ℝ (Fin n)}
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)} {δL δG : ℝ}
    (hInt₁ : IntervalIntegrable (fun t ↦ P.runningCost η (x_star t) (u_star t) t)
      MeasureTheory.volume 0 P.horizon)
    (hInt₂ : IntervalIntegrable
      (fun t ↦
        P.runningCost η (x_fe t) (OptimalControl.closedLoopControl (controlFE φ cHat) x_fe t) t)
      MeasureTheory.volume 0 P.horizon)
    (hL : ∀ t ∈ Set.Icc 0 P.horizon,
      |P.runningCost η (x_star t) (u_star t) t -
        P.runningCost η (x_fe t)
          (OptimalControl.closedLoopControl (controlFE φ cHat) x_fe t) t| ≤ δL)
    (hG : |P.terminalCost η (x_star P.horizon) - P.terminalCost η (x_fe P.horizon)| ≤ δG) :
    |P.objectiveFunctional η x_star u_star -
        P.objectiveFunctional η x_fe (OptimalControl.closedLoopControl (controlFE φ cHat) x_fe)| ≤
      P.horizon * δL + δG :=
  P.abs_objectiveFunctional_sub_le η hT hInt₁ hInt₂ hL hG

/-- Concrete 2D end-to-end non-vacuity witness exercising `algo1Loss` (`algo1EmpiricalLoss`),
`algo2Loss`, `algo2GradientStep`, `zeroShotLSCoeffs`, `zeroShotLSPolicy`,
`zeroShotOperatorCoeffs`, `zeroShotOperatorPolicy`, and `abs_objectiveFunctional_fePolicy_sub_le`
on an unseen target task `ηTest = !₂[4, -2]`. -/
theorem exists_pipeline_endToEnd_witness :
    ∃ (P : OptimalControl.ParametricControlProblem 2 2 (EuclideanSpace ℝ (Fin 2)))
      (φ : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (ηTask : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (xData : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (tData : Fin 2 → Fin 2 → ℝ)
      (uData : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (ψParam : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (γStar ηTest : EuclideanSpace ℝ (Fin 2))
      (xTest : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (tTest : Fin 2 → ℝ)
      (uTest : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (x_star x_fe : ℝ → EuclideanSpace ℝ (Fin 2))
      (u_star : ℝ → EuclideanSpace ℝ (Fin 2)),
      algo1EmpiricalLoss φ (xData 0) (tData 0) uData 0 = 0 ∧
      algo2Loss φ ηTask xData tData uData (ψParam γStar) = 0 ∧
      (∀ β : ℝ, algo2GradientStep φ ηTask xData tData uData ψParam β γStar = γStar) ∧
      zeroShotOperatorCoeffs (ψParam γStar) ηTest = ![2, -1] ∧
      zeroShotLSCoeffs φ xTest tTest uTest = ![2, -1] ∧
      (∀ x t,
        zeroShotOperatorPolicy φ (ψParam γStar) ηTest x t =
          zeroShotLSPolicy φ xTest tTest uTest x t) ∧
      P.IsClosedLoopTrajectory (zeroShotOperatorPolicy φ (ψParam γStar) ηTest) 0 x_fe ∧
      P.IsOptimalProcess ηTest 0 x_star u_star ∧
      |P.objectiveFunctional ηTest x_star u_star -
          P.objectiveFunctional ηTest x_fe
            (OptimalControl.closedLoopControl
              (controlFE (fun j x' t' ↦ φ j (OptimalControl.packStateTime x' t'))
                (zeroShotOperatorCoeffs (ψParam γStar) ηTest))
              x_fe)| ≤
        P.horizon * 0 + 0 := by
  let P : OptimalControl.ParametricControlProblem 2 2 (EuclideanSpace ℝ (Fin 2)) :=
    { horizon := 1
      dynamics := fun _ u _ ↦ u
      controlConstraint := Set.univ
      runningCost := fun _ _ u _ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
      terminalCost := fun y x ↦ (1 / 2 : ℝ) * ‖x - y‖ ^ 2 }
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun j _ ↦ ![!₂[1, 0], !₂[0, 1]] j
  let ηTask : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[2, 0], !₂[0, 2]]
  let xData : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun _ i ↦ ![!₂[0, 0], !₂[1, 0]] i
  let tData : Fin 2 → Fin 2 → ℝ := fun _ i ↦ ![0, 1] i
  let uData : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun k _ ↦ ![!₂[1, 0], !₂[0, 1]] k
  let ψParam : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
    fun γ η j ↦ γ.ofLp j * η.ofLp j
  let γStar : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
  let ηTest : EuclideanSpace ℝ (Fin 2) := !₂[4, -2]
  let xTest : Fin 2 → EuclideanSpace ℝ (Fin 2) := xData 0
  let tTest : Fin 2 → ℝ := tData 0
  let uTest : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[2, -1]
  let x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ 0 + (t / 2) • (ηTest - 0)
  let x_fe : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t / 2) • ηTest
  let u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 / (2 - t)) • (ηTest - x_star t)
  have hGram : ∀ z : Fin 2 → EuclideanSpace ℝ (Fin 3), empiricalGram φ z = 1 := by
    intro z
    ext j r
    fin_cases j <;> fin_cases r <;>
      · simp only [empiricalGram_apply, φ, PiLp.inner_apply, Fin.sum_univ_two,
          RCLike.inner_apply, conj_trivial, Matrix.one_apply]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hLSCoeffs : ∀ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (t : Fin 2 → ℝ)
      (v : EuclideanSpace ℝ (Fin 2)),
      zeroShotLSCoeffs φ x t (fun _ ↦ v) = v.ofLp := by
    intro x t v
    rw [zeroShotLSCoeffs_def, hGram, inv_one, Matrix.one_mulVec]
    ext j
    fin_cases j <;>
      · simp only [empiricalRHS_apply, φ, PiLp.inner_apply, Fin.sum_univ_two,
          RCLike.inner_apply, conj_trivial]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
  have hInner0 : feInnerLSCoeffs φ xData tData uData 0 = ![1, 0] := by
    rw [feInnerLSCoeffs_apply]
    change zeroShotLSCoeffs φ (xData 0) (tData 0) (fun _ ↦ !₂[1, 0]) = ![1, 0]
    rw [hLSCoeffs]
  have hInner1 : feInnerLSCoeffs φ xData tData uData 1 = ![0, 1] := by
    rw [feInnerLSCoeffs_apply]
    change zeroShotLSCoeffs φ (xData 1) (tData 1) (fun _ ↦ !₂[0, 1]) = ![0, 1]
    rw [hLSCoeffs]
  have hInner : ∀ k : Fin 2, feInnerLSCoeffs φ xData tData uData k = ![![1, 0], ![0, 1]] k :=
    fun k ↦ by fin_cases k <;> [exact hInner0; exact hInner1]
  have hTestCoeffs : zeroShotLSCoeffs φ xTest tTest uTest = ![2, -1] := by
    change zeroShotLSCoeffs φ xTest tTest (fun _ ↦ !₂[2, -1]) = ![2, -1]
    rw [hLSCoeffs]
  have hOpCoeffs : zeroShotOperatorCoeffs (ψParam γStar) ηTest = ![2, -1] := by
    ext j
    fin_cases j <;>
      · simp only [zeroShotOperatorCoeffs_apply, ψParam, γStar, ηTest]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hAlgo1 : algo1EmpiricalLoss φ (xData 0) (tData 0) uData 0 = 0 := by
    rw [algo1EmpiricalLoss_def, algo1Loss_zero_reg_eq_zero_iff]
    intro k
    refine PiLp.ext fun i ↦ ?_
    change ((WithLp.linearEquiv 2 ℝ (Fin 2 → EuclideanSpace ℝ (Fin 2)))
      (∑ j : Fin 2, feInnerLSCoeffs φ xData tData uData k j •
        WithLp.toLp 2 (fun i' ↦ φ j (OptimalControl.packStateTime (xData 0 i') (tData 0 i')))))
        i = uData k i
    rw [map_sum, Finset.sum_apply]
    simp_rw [hInner]
    fin_cases k <;>
      · rw [Fin.sum_univ_two]
        simp [uData, φ]
  have hAlgo2 : algo2Loss φ ηTask xData tData uData (ψParam γStar) = 0 := by
    rw [algo2Loss_eq_zero_iff]
    intro k
    rw [hInner]
    ext j
    fin_cases k <;> fin_cases j <;>
      · simp only [ψParam, γStar, ηTask]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hPolEq : ∀ x t,
      zeroShotOperatorPolicy φ (ψParam γStar) ηTest x t =
        zeroShotLSPolicy φ xTest tTest uTest x t := by
    intro x t
    rw [zeroShotOperatorPolicy_def, zeroShotLSPolicy_def, hOpCoeffs, hTestCoeffs]
  have hOpVal : ∀ x t,
      zeroShotOperatorPolicy φ (ψParam γStar) ηTest x t = (1 / 2 : ℝ) • ηTest := by
    intro x t
    rw [zeroShotOperatorPolicy_def, hOpCoeffs, controlFE_apply, Fin.sum_univ_two]
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;>
      · simp only [φ, ηTest, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hCL : P.IsClosedLoopTrajectory (zeroShotOperatorPolicy φ (ψParam γStar) ηTest) 0 x_fe := by
    rw [OptimalControl.ParametricControlProblem.isClosedLoopTrajectory_iff]
    refine ⟨by simp [x_fe], ?_, ∅, fun t _ ↦ ?_⟩
    · exact ((continuousOn_id.div_const 2).smul continuousOn_const)
    · change HasDerivAt x_fe (zeroShotOperatorPolicy φ (ψParam γStar) ηTest (x_fe t) t) t
      rw [hOpVal]
      simpa only [x_fe, one_div, id_eq] using
        (((hasDerivAt_id t).div_const 2).smul_const ηTest)
  have hOpt : P.IsOptimalProcess ηTest 0 x_star u_star :=
    ((OptimalControl.witness_quadraticSteering_optimalFeedback_and_zoh ηTest).1 0
      (Set.mem_univ 0)).2
  have huStar_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, u_star t = (1 / 2 : ℝ) • ηTest := by
    intro t ht
    have h2t : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hsub : ηTest - x_star t = ((2 - t) / 2) • ηTest := by
      dsimp only [x_star]
      module
    dsimp only [u_star]
    rw [hsub, smul_smul]
    congr 1
    field_simp [h2t]
  have hx_eq : ∀ t : ℝ, x_star t = x_fe t := fun t ↦ by
    simp [x_star, x_fe]
  have hGap :
      |P.objectiveFunctional ηTest x_star u_star -
          P.objectiveFunctional ηTest x_fe
            (OptimalControl.closedLoopControl
              (controlFE (fun j x' t' ↦ φ j (OptimalControl.packStateTime x' t'))
                (zeroShotOperatorCoeffs (ψParam γStar) ηTest))
              x_fe)| ≤
        P.horizon * 0 + 0 := by
    refine abs_objectiveFunctional_fePolicy_sub_le P ηTest zero_le_one
      (fun j x' t' ↦ φ j (OptimalControl.packStateTime x' t'))
      (zeroShotOperatorCoeffs (ψParam γStar) ηTest) ?_ ?_ (fun t ht ↦ ?_) ?_
    · refine (continuousOn_const (c := (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • ηTest‖ ^ 2)).congr
        (fun t ht ↦ ?_) |>.intervalIntegrable_of_Icc zero_le_one
      change (1 / 2 : ℝ) * ‖u_star t‖ ^ 2 = (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • ηTest‖ ^ 2
      rw [huStar_eq t ht]
    · refine (continuousOn_const (c := (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • ηTest‖ ^ 2)).congr
        (fun t _ ↦ ?_) |>.intervalIntegrable_of_Icc zero_le_one
      change (1 / 2 : ℝ) * ‖zeroShotOperatorPolicy φ (ψParam γStar) ηTest (x_fe t) t‖ ^ 2 =
        (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • ηTest‖ ^ 2
      rw [hOpVal]
    · change |(1 / 2 : ℝ) * ‖u_star t‖ ^ 2 -
        (1 / 2 : ℝ) * ‖zeroShotOperatorPolicy φ (ψParam γStar) ηTest (x_fe t) t‖ ^ 2| ≤ 0
      rw [huStar_eq t ht, hOpVal, sub_self, abs_zero]
    · change |(1 / 2 : ℝ) * ‖x_star 1 - ηTest‖ ^ 2 -
        (1 / 2 : ℝ) * ‖x_fe 1 - ηTest‖ ^ 2| ≤ 0
      rw [hx_eq 1, sub_self, abs_zero]
  exact ⟨P, φ, ηTask, xData, tData, uData, ψParam, γStar, ηTest, xTest, tTest, uTest,
    x_star, x_fe, u_star, hAlgo1, hAlgo2,
    fun β ↦ algo2GradientStep_eq_self_of_algo2Loss_eq_zero hAlgo2 β,
    hOpCoeffs, hTestCoeffs, hPolEq, hCL, hOpt, hGap⟩

end EndToEndError

end FunctionEncoder

end Papers.arxiv_2509_18404
