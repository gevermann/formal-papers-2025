module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Varner, Vivak Patel, "A Novel
   First-order Method with Event-driven Objective Evaluations", arXiv:2503.03526 (v1),
   https://arxiv.org/abs/2503.03526v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03526.Formulation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENat.Basic

import TauCeti.Analysis.Calculus.Gradient

/-!
# Event-Driven First-Order Method and Loop Invariants

Formalization of Algorithms 1, 2, and 3, the adaptive step-size bounds (Lemma 3), outer/inner
loop invariants, the accepted iterate subsequence in `ℕ∞`, and a concrete `Fin 2` Euclidean
instantiation under standard Lean axioms.

## Main declarations

- **Algorithm 3 & inner loop**: `alphaLower`, `alphaUpper`, `triggerRadius`, `maxInnerIters`,
  `updateLipEst`, `stepSizeC1`, `stepSizeC2`, `innerStepSize`, `result_bounded_step_size`,
  `isTriggered`, `InnerIterate`, `innerLoopStep`, `innerLoop`, `exitIndex`.
- **Outer loop & invariants**: `OuterIterate`, `initOuterIterate`, `outerStep`, `outerSeq`,
  `thetaSeq`, `deltaSeq`, `tauLowerSeq`, `tauUpperSeq`, `lipInitSeq`, `exitIndexSeq`,
  `innerPsiSeq`, `innerAlphaSeq`, `innerLipSeq`, `deltaSeq_bounds`, `innerAlphaSeq_bounds`,
  `tauSeq_bounds`, `exitIndexSeq_bounds`, `antitone_objective_outerSeq`.
- **Accepted subsequence & witness**: `acceptedSubseq`, `acceptedSubseq_plateau_const`,
  `acceptedSubseq_succ_eq_natCast`, `concreteQuadraticRun_witness`.

## Source correspondence

Read against `algorithm/*.tex` and
`sections/theory.tex` (`arXiv:2503.03526v1`):
`\label{alg:update}`, and `\label{eqn-iterate-subsequence}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_03526

open Filter Set
open scoped Gradient RealInnerProductSpace Topology

/-! ### 1. Constants and local Lipschitz approximation (Algorithm 3) -/

section ConstantsAndLipEst

/-- Lower step-size floor `10^{-16}`. -/
noncomputable def alphaLower : ℝ := (10 : ℝ) ^ (-16 : ℤ)

theorem alphaLower_def : alphaLower = (10 : ℝ) ^ (-16 : ℤ) := by delta alphaLower; rfl

/-- Upper step-size ceiling `10^{-16} + 10^{16}`. -/
noncomputable def alphaUpper : ℝ := (10 : ℝ) ^ (-16 : ℤ) + (10 : ℝ) ^ (16 : ℤ)

theorem alphaUpper_def : alphaUpper = (10 : ℝ) ^ (-16 : ℤ) + (10 : ℝ) ^ (16 : ℤ) := by
  delta alphaUpper; rfl

/-- Radius `10` of the inner-loop displacement triggering ball. -/
def triggerRadius : ℝ := 10

theorem triggerRadius_def : triggerRadius = 10 := by delta triggerRadius; rfl

/-- Maximum inner-loop iteration cap `100` before forced triggering. -/
def maxInnerIters : ℕ := 100

theorem maxInnerIters_def : maxInnerIters = 100 := by delta maxInnerIters; rfl

/-- `alphaLower` is strictly positive. -/
theorem alphaLower_pos : 0 < alphaLower := by rw [alphaLower_def]; positivity

/-- `alphaUpper` is strictly positive. -/
theorem alphaUpper_pos : 0 < alphaUpper := by rw [alphaUpper_def]; positivity

/-- `alphaLower` does not exceed `alphaUpper`. -/
theorem alphaLower_le_alphaUpper : alphaLower ≤ alphaUpper := by
  rw [alphaLower_def, alphaUpper_def]; exact le_add_of_nonneg_right (by positivity)

/-- `alphaLower` is strictly less than `alphaUpper`. -/
theorem alphaLower_lt_alphaUpper : alphaLower < alphaUpper := by
  rw [alphaLower_def, alphaUpper_def]; exact lt_add_of_pos_right _ (by positivity)

/-- The reciprocal of `alphaLower` equals `10^{16}`. -/
theorem inv_alphaLower_eq : alphaLower⁻¹ = (10 : ℝ) ^ (16 : ℤ) := by
  rw [alphaLower_def, ← zpow_neg]; norm_num

section LipEst

variable {E : Type*} [NormedAddCommGroup E]

/-- Secant-quotient update for the local Lipschitz estimate, resetting to the current secant ratio
when `aggressive = true` and taking `max` with `lipPrev` otherwise. -/
noncomputable def updateLipEst (g : E → E) (aggressive : Bool) (ψNext ψCur : E)
    (lipPrev : ℝ) : ℝ :=
  if aggressive then ‖g ψNext - g ψCur‖ / ‖ψNext - ψCur‖
  else max (‖g ψNext - g ψCur‖ / ‖ψNext - ψCur‖) lipPrev

theorem updateLipEst_def (g : E → E) (aggressive : Bool) (ψNext ψCur : E) (lipPrev : ℝ) :
    updateLipEst g aggressive ψNext ψCur lipPrev =
      if aggressive then ‖g ψNext - g ψCur‖ / ‖ψNext - ψCur‖
      else max (‖g ψNext - g ψCur‖ / ‖ψNext - ψCur‖) lipPrev := by
  delta updateLipEst; rfl

theorem updateLipEst_apply (g : E → E) (aggressive : Bool) (ψNext ψCur : E) (lipPrev : ℝ) :
    updateLipEst g aggressive ψNext ψCur lipPrev =
      if aggressive = true then ‖g ψNext - g ψCur‖ / ‖ψNext - ψCur‖
      else max (‖g ψNext - g ψCur‖ / ‖ψNext - ψCur‖) lipPrev := by
  delta updateLipEst; rfl

@[simp] theorem updateLipEst_true (g : E → E) (ψNext ψCur : E) (lipPrev : ℝ) :
    updateLipEst g true ψNext ψCur lipPrev = ‖g ψNext - g ψCur‖ / ‖ψNext - ψCur‖ := by
  delta updateLipEst; rfl

@[simp] theorem updateLipEst_false (g : E → E) (ψNext ψCur : E) (lipPrev : ℝ) :
    updateLipEst g false ψNext ψCur lipPrev =
      max (‖g ψNext - g ψCur‖ / ‖ψNext - ψCur‖) lipPrev := by
  delta updateLipEst; rfl

/-- The aggressive secant Lipschitz estimate is always nonnegative. -/
theorem updateLipEst_true_nonneg (g : E → E) (ψNext ψCur : E) (lipPrev : ℝ) :
    0 ≤ updateLipEst g true ψNext ψCur lipPrev := by
  rw [updateLipEst_true]; positivity

/-- `updateLipEst` preserves nonnegativity whenever `0 ≤ lipPrev`. -/
theorem updateLipEst_nonneg (g : E → E) (aggressive : Bool) (ψNext ψCur : E)
    {lipPrev : ℝ} (hlip : 0 ≤ lipPrev) : 0 ≤ updateLipEst g aggressive ψNext ψCur lipPrev := by
  cases aggressive
  · simp [le_max_of_le_right hlip]
  · exact updateLipEst_true_nonneg g ψNext ψCur lipPrev

/-- Non-aggressive Lipschitz updates are monotone nondecreasing in `lipPrev`. -/
theorem le_updateLipEst_false (g : E → E) (ψNext ψCur : E) (lipPrev : ℝ) :
    lipPrev ≤ updateLipEst g false ψNext ψCur lipPrev := by
  simp

end LipEst

end ConstantsAndLipEst

/-! ### 2. Adaptive step size, Lemma 3, and inner loop (Algorithms 1–2) -/

section InnerLoop

variable {E : Type*} [NormedAddCommGroup E]

/-- Cubic-gradient denominator `‖g ψ‖^3 + (1 / 2) * ‖g ψ‖^2 * lipEst + alphaLower` of the adaptive
inner step size. -/
noncomputable def stepSizeC1 (g : E → E) (ψ : E) (lipEst : ℝ) : ℝ :=
  ‖g ψ‖ ^ 3 + (1 / 2 : ℝ) * ‖g ψ‖ ^ 2 * lipEst + alphaLower

theorem stepSizeC1_def (g : E → E) (ψ : E) (lipEst : ℝ) :
    stepSizeC1 g ψ lipEst = ‖g ψ‖ ^ 3 + (1 / 2 : ℝ) * ‖g ψ‖ ^ 2 * lipEst + alphaLower := by
  delta stepSizeC1; rfl

theorem stepSizeC1_apply (g : E → E) (ψ : E) (lipEst : ℝ) :
    stepSizeC1 g ψ lipEst = ‖g ψ‖ ^ 3 + (2 : ℝ)⁻¹ * ‖g ψ‖ ^ 2 * lipEst + alphaLower := by
  rw [stepSizeC1_def, one_div]

/-- Linear-gradient denominator `‖g ψ‖ + (1 / 2) * lipEst + alphaLower` of the adaptive inner step
size. -/
noncomputable def stepSizeC2 (g : E → E) (ψ : E) (lipEst : ℝ) : ℝ :=
  ‖g ψ‖ + (1 / 2 : ℝ) * lipEst + alphaLower

theorem stepSizeC2_def (g : E → E) (ψ : E) (lipEst : ℝ) :
    stepSizeC2 g ψ lipEst = ‖g ψ‖ + (1 / 2 : ℝ) * lipEst + alphaLower := by
  delta stepSizeC2; rfl

theorem stepSizeC2_apply (g : E → E) (ψ : E) (lipEst : ℝ) :
    stepSizeC2 g ψ lipEst = ‖g ψ‖ + (2 : ℝ)⁻¹ * lipEst + alphaLower := by
  rw [stepSizeC2_def, one_div]

/-- Adaptive inner-loop step size
`\alpha_j^k = min(\tau_{\mathrm{grad,lower}}^2 / C_{j,1}^k, 1 / C_{j,2}^k) + 10^{-16}`. -/
noncomputable def innerStepSize (g : E → E) (τLower : ℝ) (ψ : E) (lipEst : ℝ) : ℝ :=
  min (τLower ^ 2 / stepSizeC1 g ψ lipEst) (1 / stepSizeC2 g ψ lipEst) + alphaLower

theorem innerStepSize_def (g : E → E) (τLower : ℝ) (ψ : E) (lipEst : ℝ) :
    innerStepSize g τLower ψ lipEst =
      min (τLower ^ 2 / stepSizeC1 g ψ lipEst) (1 / stepSizeC2 g ψ lipEst) + alphaLower := by
  delta innerStepSize; rfl

theorem innerStepSize_apply (g : E → E) (τLower : ℝ) (ψ : E) (lipEst : ℝ) :
    innerStepSize g τLower ψ lipEst =
      min (τLower ^ 2 / stepSizeC1 g ψ lipEst) (stepSizeC2 g ψ lipEst)⁻¹ + alphaLower := by
  rw [innerStepSize_def, one_div]

/-- Whenever `0 ≤ lipEst`, `stepSizeC1 g ψ lipEst` is bounded below by `alphaLower`. -/
theorem alphaLower_le_stepSizeC1 (g : E → E) (ψ : E) {lipEst : ℝ} (hlip : 0 ≤ lipEst) :
    alphaLower ≤ stepSizeC1 g ψ lipEst := by
  rw [stepSizeC1_def]
  have h1 : 0 ≤ ‖g ψ‖ ^ 3 + (1 / 2 : ℝ) * ‖g ψ‖ ^ 2 * lipEst := by positivity
  linarith

/-- Whenever `0 ≤ lipEst`, `stepSizeC2 g ψ lipEst` is bounded below by `alphaLower`. -/
theorem alphaLower_le_stepSizeC2 (g : E → E) (ψ : E) {lipEst : ℝ} (hlip : 0 ≤ lipEst) :
    alphaLower ≤ stepSizeC2 g ψ lipEst := by
  rw [stepSizeC2_def]
  have h1 : 0 ≤ ‖g ψ‖ + (1 / 2 : ℝ) * lipEst := by positivity
  linarith

/-- Whenever `0 ≤ lipEst`, the adaptive step size satisfies
`alphaLower ≤ innerStepSize g τLower ψ lipEst ≤ alphaUpper`. -/
theorem result_bounded_step_size (g : E → E) (τLower : ℝ) (ψ : E)
    {lipEst : ℝ} (hlip : 0 ≤ lipEst) :
    alphaLower ≤ innerStepSize g τLower ψ lipEst ∧
      innerStepSize g τLower ψ lipEst ≤ alphaUpper := by
  have hC1 : 0 < stepSizeC1 g ψ lipEst :=
    alphaLower_pos.trans_le (alphaLower_le_stepSizeC1 g ψ hlip)
  have hC2_ge : alphaLower ≤ stepSizeC2 g ψ lipEst := alphaLower_le_stepSizeC2 g ψ hlip
  have hC2 : 0 < stepSizeC2 g ψ lipEst := alphaLower_pos.trans_le hC2_ge
  rw [innerStepSize_def]
  refine ⟨?_, ?_⟩
  · have hmin : 0 ≤ min (τLower ^ 2 / stepSizeC1 g ψ lipEst) (1 / stepSizeC2 g ψ lipEst) :=
      le_min (div_nonneg (sq_nonneg _) hC1.le) (div_nonneg zero_le_one hC2.le)
    linarith
  · have hinv : 1 / stepSizeC2 g ψ lipEst ≤ (10 : ℝ) ^ (16 : ℤ) := by
      calc 1 / stepSizeC2 g ψ lipEst ≤ 1 / alphaLower :=
            one_div_le_one_div_of_le alphaLower_pos hC2_ge
        _ = alphaLower⁻¹ := one_div _
        _ = (10 : ℝ) ^ (16 : ℤ) := inv_alphaLower_eq
    have hmin_le : min (τLower ^ 2 / stepSizeC1 g ψ lipEst) (1 / stepSizeC2 g ψ lipEst) ≤
        (10 : ℝ) ^ (16 : ℤ) := (min_le_right _ _).trans hinv
    rw [alphaUpper_def, ← alphaLower_def]; linarith

/-- Whenever `0 ≤ lipEst`, `innerStepSize g τLower ψ lipEst` is strictly positive. -/
theorem innerStepSize_pos (g : E → E) (τLower : ℝ) (ψ : E) {lipEst : ℝ} (hlip : 0 ≤ lipEst) :
    0 < innerStepSize g τLower ψ lipEst :=
  alphaLower_pos.trans_le (result_bounded_step_size g τLower ψ hlip).1

/-- Disjunctive inner-loop exit predicate testing displacement beyond `triggerRadius`, gradient
norm outside `(τLower, τUpper)`, or reaching `maxInnerIters`. -/
def isTriggered (g : E → E) (θ : E) (τLower τUpper : ℝ) (j : ℕ) (ψ : E) : Prop :=
  triggerRadius < ‖ψ - θ‖ ∨ ‖g ψ‖ ≤ τLower ∨ τUpper ≤ ‖g ψ‖ ∨ j = maxInnerIters

theorem isTriggered_def (g : E → E) (θ : E) (τLower τUpper : ℝ) (j : ℕ) (ψ : E) :
    isTriggered g θ τLower τUpper j ψ =
      (triggerRadius < ‖ψ - θ‖ ∨ ‖g ψ‖ ≤ τLower ∨ τUpper ≤ ‖g ψ‖ ∨ j = maxInnerIters) := by
  delta isTriggered; rfl

@[simp] theorem isTriggered_iff (g : E → E) (θ : E) (τLower τUpper : ℝ) (j : ℕ) (ψ : E) :
    isTriggered g θ τLower τUpper j ψ ↔
      10 < ‖ψ - θ‖ ∨ ‖g ψ‖ ≤ τLower ∨ τUpper ≤ ‖g ψ‖ ∨ j = 100 := by
  rw [isTriggered_def, triggerRadius_def, maxInnerIters_def]

theorem not_isTriggered_iff {g : E → E} {θ : E} {τLower τUpper : ℝ} {j : ℕ} {ψ : E} :
    ¬ isTriggered g θ τLower τUpper j ψ ↔
      ‖ψ - θ‖ ≤ 10 ∧ τLower < ‖g ψ‖ ∧ ‖g ψ‖ < τUpper ∧ j ≠ 100 := by
  rw [isTriggered_iff]; simp only [not_or, not_lt, not_le]

/-- The triggering event holds unconditionally at `j = 100`. -/
theorem isTriggered_maxInnerIters (g : E → E) (θ : E) (τLower τUpper : ℝ) (ψ : E) :
    isTriggered g θ τLower τUpper 100 ψ :=
  (isTriggered_iff _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr rfl)))

/-- Inner loop iterate holding the trial point `psi` and local Lipschitz estimate `lip`. -/
@[ext]
structure InnerIterate (E : Type*) where
  /-- Current inner-loop trial point `\psi_j^k`. -/
  psi : E
  /-- Current local Lipschitz constant estimate `\hat{L}_j^k`. -/
  lip : ℝ

section InnerLoopTrajectory

variable [NormedSpace ℝ E]

/-- Single inner-loop transition taking a scaled gradient step and updating the local Lipschitz
estimate. -/
noncomputable def innerLoopStep (g : E → E) (δ τLower : ℝ) (aggressive : Bool)
    (cur : InnerIterate E) : InnerIterate E :=
  let α := innerStepSize g τLower cur.psi cur.lip
  let ψNext := cur.psi - (δ * α) • g cur.psi
  ⟨ψNext, updateLipEst g aggressive ψNext cur.psi cur.lip⟩

theorem innerLoopStep_def (g : E → E) (δ τLower : ℝ) (aggressive : Bool)
    (cur : InnerIterate E) :
    innerLoopStep g δ τLower aggressive cur =
      let α := innerStepSize g τLower cur.psi cur.lip
      let ψNext := cur.psi - (δ * α) • g cur.psi
      ⟨ψNext, updateLipEst g aggressive ψNext cur.psi cur.lip⟩ := by
  delta innerLoopStep; rfl

@[simp] theorem innerLoopStep_psi (g : E → E) (δ τLower : ℝ) (aggressive : Bool)
    (cur : InnerIterate E) :
    (innerLoopStep g δ τLower aggressive cur).psi =
      cur.psi - (δ * innerStepSize g τLower cur.psi cur.lip) • g cur.psi := by
  delta innerLoopStep; rfl

@[simp] theorem innerLoopStep_lip (g : E → E) (δ τLower : ℝ) (aggressive : Bool)
    (cur : InnerIterate E) :
    (innerLoopStep g δ τLower aggressive cur).lip =
      updateLipEst g aggressive
        (cur.psi - (δ * innerStepSize g τLower cur.psi cur.lip) • g cur.psi)
        cur.psi cur.lip := by
  delta innerLoopStep; rfl

/-- Unbounded inner-loop trajectory `j ↦ (\psi_j^k, \hat{L}_j^k)` from `(ψ₀, lipInit)`. -/
noncomputable def innerLoop (g : E → E) (δ τLower : ℝ) (aggressive : Bool) (ψ₀ : E)
    (lipInit : ℝ) : ℕ → InnerIterate E
  | 0 => ⟨ψ₀, lipInit⟩
  | j + 1 => innerLoopStep g δ τLower aggressive (innerLoop g δ τLower aggressive ψ₀ lipInit j)

@[simp] theorem innerLoop_zero (g : E → E) (δ τLower : ℝ) (aggressive : Bool) (ψ₀ : E)
    (lipInit : ℝ) : innerLoop g δ τLower aggressive ψ₀ lipInit 0 = ⟨ψ₀, lipInit⟩ := by
  delta innerLoop; rfl

@[simp] theorem innerLoop_succ (g : E → E) (δ τLower : ℝ) (aggressive : Bool) (ψ₀ : E)
    (lipInit : ℝ) (j : ℕ) :
    innerLoop g δ τLower aggressive ψ₀ lipInit (j + 1) =
      innerLoopStep g δ τLower aggressive (innerLoop g δ τLower aggressive ψ₀ lipInit j) := by
  delta innerLoop; rfl

theorem innerLoop_def (g : E → E) (δ τLower : ℝ) (aggressive : Bool) (ψ₀ : E)
    (lipInit : ℝ) :
    innerLoop g δ τLower aggressive ψ₀ lipInit =
      Nat.rec ⟨ψ₀, lipInit⟩ (fun _ rec ↦ innerLoopStep g δ τLower aggressive rec) := by
  funext j
  induction j with
  | zero => rw [innerLoop_zero]; rfl
  | succ j ih => rw [innerLoop_succ, ih]

/-- Every local Lipschitz estimate along `innerLoop` is nonnegative when `0 ≤ lipInit`. -/
theorem innerLoop_lip_nonneg (g : E → E) (δ τLower : ℝ) (aggressive : Bool) (ψ₀ : E)
    {lipInit : ℝ} (hlip : 0 ≤ lipInit) (j : ℕ) :
    0 ≤ (innerLoop g δ τLower aggressive ψ₀ lipInit j).lip := by
  induction j with
  | zero => simpa using hlip
  | succ j ih => rw [innerLoop_succ, innerLoopStep_lip]; exact updateLipEst_nonneg _ _ _ _ ih

/-- Some inner-loop index triggers `isTriggered` (at latest `j = 100`). -/
theorem exists_isTriggered_innerLoop (g : E → E) (θ : E) (δ τLower τUpper lipInit : ℝ)
    (aggressive : Bool) :
    ∃ j : ℕ, isTriggered g θ τLower τUpper j
      (innerLoop g δ τLower aggressive θ lipInit j).psi :=
  ⟨100, isTriggered_maxInnerIters g θ τLower τUpper _⟩

/-- First inner-loop iteration index `j_k ≤ 100` at which a triggering event occurs. -/
noncomputable def exitIndex (g : E → E) (θ : E) (δ τLower τUpper lipInit : ℝ)
    (aggressive : Bool) : ℕ := by
  classical
  exact Nat.find (exists_isTriggered_innerLoop g θ δ τLower τUpper lipInit aggressive)

theorem exitIndex_def (g : E → E) (θ : E) (δ τLower τUpper lipInit : ℝ) (aggressive : Bool) :
    exitIndex g θ δ τLower τUpper lipInit aggressive =
      @Nat.find _ (Classical.decPred _)
        (exists_isTriggered_innerLoop g θ δ τLower τUpper lipInit aggressive) := by
  delta exitIndex; rfl

/-- `isTriggered` holds at `exitIndex`. -/
theorem exitIndex_isTriggered (g : E → E) (θ : E) (δ τLower τUpper lipInit : ℝ)
    (aggressive : Bool) :
    isTriggered g θ τLower τUpper (exitIndex g θ δ τLower τUpper lipInit aggressive)
      (innerLoop g δ τLower aggressive θ lipInit
        (exitIndex g θ δ τLower τUpper lipInit aggressive)).psi := by
  classical
  delta exitIndex
  exact Nat.find_spec (exists_isTriggered_innerLoop g θ δ τLower τUpper lipInit aggressive)

/-- No triggering event occurs strictly before `exitIndex`. -/
theorem not_isTriggered_lt_exitIndex {g : E → E} {θ : E} {δ τLower τUpper lipInit : ℝ}
    {aggressive : Bool} {j : ℕ}
    (hj : j < exitIndex g θ δ τLower τUpper lipInit aggressive) :
    ¬ isTriggered g θ τLower τUpper j (innerLoop g δ τLower aggressive θ lipInit j).psi := by
  classical
  delta exitIndex at hj
  exact Nat.find_min (exists_isTriggered_innerLoop g θ δ τLower τUpper lipInit aggressive) hj

/-- `exitIndex` never exceeds `100`. -/
theorem exitIndex_le_maxInnerIters (g : E → E) (θ : E) (δ τLower τUpper lipInit : ℝ)
    (aggressive : Bool) : exitIndex g θ δ τLower τUpper lipInit aggressive ≤ 100 := by
  classical
  delta exitIndex
  exact Nat.find_le (isTriggered_maxInnerIters g θ τLower τUpper _)

theorem exitIndex_eq_iff {g : E → E} {θ : E} {δ τLower τUpper lipInit : ℝ}
    {aggressive : Bool} {m : ℕ} :
    exitIndex g θ δ τLower τUpper lipInit aggressive = m ↔
      isTriggered g θ τLower τUpper m (innerLoop g δ τLower aggressive θ lipInit m).psi ∧
        ∀ j < m, ¬ isTriggered g θ τLower τUpper j
          (innerLoop g δ τLower aggressive θ lipInit j).psi := by
  classical
  delta exitIndex
  exact Nat.find_eq_iff (exists_isTriggered_innerLoop g θ δ τLower τUpper lipInit aggressive)

/-- Whenever `τLower < ‖g θ‖ < τUpper`, the inner loop executes at least one step
(`1 ≤ exitIndex`). -/
theorem one_le_exitIndex {g : E → E} {θ : E} {δ τLower τUpper lipInit : ℝ}
    {aggressive : Bool} (hlo : τLower < ‖g θ‖) (hhi : ‖g θ‖ < τUpper) :
    1 ≤ exitIndex g θ δ τLower τUpper lipInit aggressive := by
  by_contra hlt
  have hzero : exitIndex g θ δ τLower τUpper lipInit aggressive = 0 := by omega
  have htrig := exitIndex_isTriggered g θ δ τLower τUpper lipInit aggressive
  rw [hzero, innerLoop_zero, isTriggered_iff] at htrig
  rcases htrig with hball | h1 | h2 | h100
  · simp only [sub_self, norm_zero] at hball; linarith
  · linarith
  · linarith
  · omega

end InnerLoopTrajectory

end InnerLoop

/-! ### 3. Outer loop, projections, and loop invariants (Algorithms 1–2) -/

section OuterLoop

/-- Outer-loop iterate holding `\theta_k`, `\delta_k`, thresholds `\tau_{\mathrm{grad,lower}}^k`,
`\tau_{\mathrm{grad,upper}}^k`, initial Lipschitz estimate `\hat{L}_0^k`, and `\theta_{k-1}`. -/
@[ext]
structure OuterIterate (E : Type*) where
  /-- Current outer iterate `\theta_k`. -/
  theta : E
  /-- Current scaling parameter `\delta_k`. -/
  delta : ℝ
  /-- Lower gradient-norm threshold `\tau_{\mathrm{grad,lower}}^k`. -/
  tauLower : ℝ
  /-- Upper gradient-norm threshold `\tau_{\mathrm{grad,upper}}^k`. -/
  tauUpper : ℝ
  /-- Initial local Lipschitz estimate `\hat{L}_0^k` for the inner loop. -/
  lipInit : ℝ
  /-- Previous outer iterate (`none` at `k = 0`, `some \theta_{k-1}` for `k > 0`). -/
  prevTheta : Option E

/-- Whether the inner loop at `cur` uses the aggressive Lipschitz update (`k = 0` or
`\theta_k ≠ \theta_{k-1}`). -/
noncomputable def isAggressive {E : Type*} (cur : OuterIterate E) : Bool :=
  @ite Bool (cur.prevTheta = some cur.theta) (Classical.propDecidable _) false true

theorem isAggressive_def {E : Type*} (cur : OuterIterate E) :
    isAggressive cur =
      @ite Bool (cur.prevTheta = some cur.theta) (Classical.propDecidable _) false true := by
  delta isAggressive; rfl

theorem isAggressive_eq_true_iff {E : Type*} {cur : OuterIterate E} :
    isAggressive cur = true ↔ cur.prevTheta ≠ some cur.theta := by
  classical
  rw [isAggressive_def]; split_ifs with h <;> simp [h]

theorem isAggressive_eq_false_iff {E : Type*} {cur : OuterIterate E} :
    isAggressive cur = false ↔ cur.prevTheta = some cur.theta := by
  classical
  rw [isAggressive_def]; split_ifs with h <;> simp [h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Initial outer iterate `(θ₀, δ₀, ‖∇ F θ₀‖ / √2, √10 * ‖∇ F θ₀‖, 1, none)` at `k = 0`. -/
noncomputable def initOuterIterate (F : E → ℝ) (θ₀ : E) (δ₀ : ℝ) : OuterIterate E :=
  ⟨θ₀, δ₀, ‖∇ F θ₀‖ / √2, √10 * ‖∇ F θ₀‖, 1, none⟩

theorem initOuterIterate_def (F : E → ℝ) (θ₀ : E) (δ₀ : ℝ) :
    initOuterIterate F θ₀ δ₀ = ⟨θ₀, δ₀, ‖∇ F θ₀‖ / √2, √10 * ‖∇ F θ₀‖, 1, none⟩ := by
  delta initOuterIterate; rfl

@[simp] theorem initOuterIterate_theta (F : E → ℝ) (θ₀ : E) (δ₀ : ℝ) :
    (initOuterIterate F θ₀ δ₀).theta = θ₀ := by delta initOuterIterate; rfl

@[simp] theorem initOuterIterate_delta (F : E → ℝ) (θ₀ : E) (δ₀ : ℝ) :
    (initOuterIterate F θ₀ δ₀).delta = δ₀ := by delta initOuterIterate; rfl

@[simp] theorem initOuterIterate_tauLower (F : E → ℝ) (θ₀ : E) (δ₀ : ℝ) :
    (initOuterIterate F θ₀ δ₀).tauLower = ‖∇ F θ₀‖ / √2 := by delta initOuterIterate; rfl

@[simp] theorem initOuterIterate_tauUpper (F : E → ℝ) (θ₀ : E) (δ₀ : ℝ) :
    (initOuterIterate F θ₀ δ₀).tauUpper = √10 * ‖∇ F θ₀‖ := by delta initOuterIterate; rfl

@[simp] theorem initOuterIterate_lipInit (F : E → ℝ) (θ₀ : E) (δ₀ : ℝ) :
    (initOuterIterate F θ₀ δ₀).lipInit = 1 := by delta initOuterIterate; rfl

@[simp] theorem initOuterIterate_prevTheta (F : E → ℝ) (θ₀ : E) (δ₀ : ℝ) :
    (initOuterIterate F θ₀ δ₀).prevTheta = none := by delta initOuterIterate; rfl

/-- Terminal inner iterate `innerLoop ... j_k` produced from `cur`. -/
noncomputable def outerExitIterate (F : E → ℝ) (cur : OuterIterate E) : InnerIterate E :=
  let aggr := isAggressive cur
  let jExit := exitIndex (∇ F) cur.theta cur.delta cur.tauLower cur.tauUpper cur.lipInit aggr
  innerLoop (∇ F) cur.delta cur.tauLower aggr cur.theta cur.lipInit jExit

theorem outerExitIterate_def (F : E → ℝ) (cur : OuterIterate E) :
    outerExitIterate F cur =
      let aggr := isAggressive cur
      let jExit := exitIndex (∇ F) cur.theta cur.delta cur.tauLower cur.tauUpper cur.lipInit aggr
      innerLoop (∇ F) cur.delta cur.tauLower aggr cur.theta cur.lipInit jExit := by
  delta outerExitIterate; rfl

/-- Initial inner step size `\alpha_0^k` at `cur`. -/
noncomputable def outerAlphaInit (F : E → ℝ) (cur : OuterIterate E) : ℝ :=
  innerStepSize (∇ F) cur.tauLower cur.theta cur.lipInit

theorem outerAlphaInit_def (F : E → ℝ) (cur : OuterIterate E) :
    outerAlphaInit F cur = innerStepSize (∇ F) cur.tauLower cur.theta cur.lipInit := by
  delta outerAlphaInit; rfl

/-- Single outer-loop transition testing the non-sequential Armijo condition at the triggered
inner iterate (`cur` is fixed when `‖∇ F cur.theta‖ ≤ ε`). -/
noncomputable def outerStep (F : E → ℝ) (ρ δBar ε : ℝ) (cur : OuterIterate E) :
    OuterIterate E :=
  if ‖∇ F cur.theta‖ ≤ ε then cur
  else
    let ex := outerExitIterate F cur
    let α₀ := outerAlphaInit F cur
    if F ex.psi ≥ F cur.theta - ρ * cur.delta * α₀ * ‖∇ F cur.theta‖ ^ 2 then
      ⟨cur.theta, (1 / 2 : ℝ) * cur.delta, cur.tauLower, cur.tauUpper, ex.lip, some cur.theta⟩
    else if ‖∇ F ex.psi‖ ≤ cur.tauLower then
      let τL := ‖∇ F ex.psi‖ / √2
      ⟨ex.psi, cur.delta, τL, √20 * τL, ex.lip, some cur.theta⟩
    else if cur.tauUpper ≤ ‖∇ F ex.psi‖ then
      let τL := ‖∇ F ex.psi‖ / √2
      ⟨ex.psi, min ((3 / 2 : ℝ) * cur.delta) δBar, τL, √20 * τL, ex.lip, some cur.theta⟩
    else
      ⟨ex.psi, min ((3 / 2 : ℝ) * cur.delta) δBar, cur.tauLower, cur.tauUpper, ex.lip,
        some cur.theta⟩

theorem outerStep_def (F : E → ℝ) (ρ δBar ε : ℝ) (cur : OuterIterate E) :
    outerStep F ρ δBar ε cur =
      if ‖∇ F cur.theta‖ ≤ ε then cur
      else
        let ex := outerExitIterate F cur
        let α₀ := outerAlphaInit F cur
        if F ex.psi ≥ F cur.theta - ρ * cur.delta * α₀ * ‖∇ F cur.theta‖ ^ 2 then
          ⟨cur.theta, (1 / 2 : ℝ) * cur.delta, cur.tauLower, cur.tauUpper, ex.lip,
            some cur.theta⟩
        else if ‖∇ F ex.psi‖ ≤ cur.tauLower then
          let τL := ‖∇ F ex.psi‖ / √2
          ⟨ex.psi, cur.delta, τL, √20 * τL, ex.lip, some cur.theta⟩
        else if cur.tauUpper ≤ ‖∇ F ex.psi‖ then
          let τL := ‖∇ F ex.psi‖ / √2
          ⟨ex.psi, min ((3 / 2 : ℝ) * cur.delta) δBar, τL, √20 * τL, ex.lip, some cur.theta⟩
        else
          ⟨ex.psi, min ((3 / 2 : ℝ) * cur.delta) δBar, cur.tauLower, cur.tauUpper, ex.lip,
            some cur.theta⟩ := by
  delta outerStep; rfl

/-- `outerStep` fixes `cur` whenever `‖∇ F cur.theta‖ ≤ ε`. -/
theorem outerStep_of_norm_grad_le {F : E → ℝ} {ρ δBar ε : ℝ} {cur : OuterIterate E}
    (h : ‖∇ F cur.theta‖ ≤ ε) : outerStep F ρ δBar ε cur = cur := by
  rw [outerStep_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Rejected outer-loop step: retains `cur.theta` and halves `cur.delta`. -/
theorem outerStep_reject {F : E → ℝ} {ρ δBar ε : ℝ} {cur : OuterIterate E}
    (hact : ε < ‖∇ F cur.theta‖)
    (hrej : F (outerExitIterate F cur).psi ≥
      F cur.theta - ρ * cur.delta * outerAlphaInit F cur * ‖∇ F cur.theta‖ ^ 2) :
    outerStep F ρ δBar ε cur =
      ⟨cur.theta, (1 / 2 : ℝ) * cur.delta, cur.tauLower, cur.tauUpper,
        (outerExitIterate F cur).lip, some cur.theta⟩ := by
  rw [outerStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hact)]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hrej hn

/-- Accepted outer-loop step when `‖∇ F ex.psi‖ ≤ cur.tauLower`: keeps `cur.delta` and resets
gradient thresholds. -/
theorem outerStep_accept_low {F : E → ℝ} {ρ δBar ε : ℝ} {cur : OuterIterate E}
    (hact : ε < ‖∇ F cur.theta‖)
    (hacc : F (outerExitIterate F cur).psi <
      F cur.theta - ρ * cur.delta * outerAlphaInit F cur * ‖∇ F cur.theta‖ ^ 2)
    (hlow : ‖∇ F (outerExitIterate F cur).psi‖ ≤ cur.tauLower) :
    let ex := outerExitIterate F cur
    let τL := ‖∇ F ex.psi‖ / √2
    outerStep F ρ δBar ε cur = ⟨ex.psi, cur.delta, τL, √20 * τL, ex.lip, some cur.theta⟩ := by
  rw [outerStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hact),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hacc)]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hlow hn

/-- Accepted outer-loop step when `cur.tauUpper ≤ ‖∇ F ex.psi‖`: scales `cur.delta` by `3 / 2`
(capped at `δBar`) and resets gradient thresholds. -/
theorem outerStep_accept_high {F : E → ℝ} {ρ δBar ε : ℝ} {cur : OuterIterate E}
    (hact : ε < ‖∇ F cur.theta‖)
    (hacc : F (outerExitIterate F cur).psi <
      F cur.theta - ρ * cur.delta * outerAlphaInit F cur * ‖∇ F cur.theta‖ ^ 2)
    (hnlow : cur.tauLower < ‖∇ F (outerExitIterate F cur).psi‖)
    (hhigh : cur.tauUpper ≤ ‖∇ F (outerExitIterate F cur).psi‖) :
    let ex := outerExitIterate F cur
    let τL := ‖∇ F ex.psi‖ / √2
    outerStep F ρ δBar ε cur =
      ⟨ex.psi, min ((3 / 2 : ℝ) * cur.delta) δBar, τL, √20 * τL, ex.lip, some cur.theta⟩ := by
  rw [outerStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hact),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hacc),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hnlow)]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd hhigh hn

/-- Accepted outer-loop step when `cur.tauLower < ‖∇ F ex.psi‖ < cur.tauUpper`: scales `cur.delta`
by `3 / 2` (capped at `δBar`) while preserving gradient thresholds. -/
theorem outerStep_accept_mid {F : E → ℝ} {ρ δBar ε : ℝ} {cur : OuterIterate E}
    (hact : ε < ‖∇ F cur.theta‖)
    (hacc : F (outerExitIterate F cur).psi <
      F cur.theta - ρ * cur.delta * outerAlphaInit F cur * ‖∇ F cur.theta‖ ^ 2)
    (hnlow : cur.tauLower < ‖∇ F (outerExitIterate F cur).psi‖)
    (hnhigh : ‖∇ F (outerExitIterate F cur).psi‖ < cur.tauUpper) :
    let ex := outerExitIterate F cur
    outerStep F ρ δBar ε cur =
      ⟨ex.psi, min ((3 / 2 : ℝ) * cur.delta) δBar, cur.tauLower, cur.tauUpper, ex.lip,
        some cur.theta⟩ := by
  rw [outerStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hact),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hacc),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hnlow)]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hnhigh)

/-- Full outer-loop iterate sequence `k ↦ OuterIterate E` generated from `(θ₀, δ₀)`. -/
noncomputable def outerSeq (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) : ℕ → OuterIterate E
  | 0 => initOuterIterate F θ₀ δ₀
  | k + 1 => outerStep F ρ δBar ε (outerSeq F θ₀ δ₀ ρ δBar ε k)

@[simp] theorem outerSeq_zero (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) :
    outerSeq F θ₀ δ₀ ρ δBar ε 0 = initOuterIterate F θ₀ δ₀ := by delta outerSeq; rfl

@[simp] theorem outerSeq_succ (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) (k : ℕ) :
    outerSeq F θ₀ δ₀ ρ δBar ε (k + 1) =
      outerStep F ρ δBar ε (outerSeq F θ₀ δ₀ ρ δBar ε k) := by delta outerSeq; rfl

theorem outerSeq_def (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) :
    outerSeq F θ₀ δ₀ ρ δBar ε =
      Nat.rec (initOuterIterate F θ₀ δ₀) (fun _ rec ↦ outerStep F ρ δBar ε rec) := by
  funext k; induction k with
  | zero => rw [outerSeq_zero]; rfl
  | succ k ih => rw [outerSeq_succ, ih]

section Projections

variable (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ)

/-- Outer iterate sequence `\theta_k`. -/
noncomputable def thetaSeq (k : ℕ) : E := (outerSeq F θ₀ δ₀ ρ δBar ε k).theta

theorem thetaSeq_def :
    thetaSeq F θ₀ δ₀ ρ δBar ε = fun k ↦ (outerSeq F θ₀ δ₀ ρ δBar ε k).theta := by
  funext k; delta thetaSeq; rfl

@[simp] theorem thetaSeq_apply (k : ℕ) :
    thetaSeq F θ₀ δ₀ ρ δBar ε k = (outerSeq F θ₀ δ₀ ρ δBar ε k).theta := by
  delta thetaSeq; rfl

theorem thetaSeq_zero : thetaSeq F θ₀ δ₀ ρ δBar ε 0 = θ₀ := by simp

/-- Outer scaling parameter sequence `\delta_k`. -/
noncomputable def deltaSeq (k : ℕ) : ℝ := (outerSeq F θ₀ δ₀ ρ δBar ε k).delta

theorem deltaSeq_def :
    deltaSeq F θ₀ δ₀ ρ δBar ε = fun k ↦ (outerSeq F θ₀ δ₀ ρ δBar ε k).delta := by
  funext k; delta deltaSeq; rfl

@[simp] theorem deltaSeq_apply (k : ℕ) :
    deltaSeq F θ₀ δ₀ ρ δBar ε k = (outerSeq F θ₀ δ₀ ρ δBar ε k).delta := by
  delta deltaSeq; rfl

theorem deltaSeq_zero : deltaSeq F θ₀ δ₀ ρ δBar ε 0 = δ₀ := by simp

/-- Lower gradient threshold sequence `\tau_{\mathrm{grad,lower}}^k`. -/
noncomputable def tauLowerSeq (k : ℕ) : ℝ := (outerSeq F θ₀ δ₀ ρ δBar ε k).tauLower

theorem tauLowerSeq_def :
    tauLowerSeq F θ₀ δ₀ ρ δBar ε = fun k ↦ (outerSeq F θ₀ δ₀ ρ δBar ε k).tauLower := by
  funext k; delta tauLowerSeq; rfl

@[simp] theorem tauLowerSeq_apply (k : ℕ) :
    tauLowerSeq F θ₀ δ₀ ρ δBar ε k = (outerSeq F θ₀ δ₀ ρ δBar ε k).tauLower := by
  delta tauLowerSeq; rfl

/-- Upper gradient threshold sequence `\tau_{\mathrm{grad,upper}}^k`. -/
noncomputable def tauUpperSeq (k : ℕ) : ℝ := (outerSeq F θ₀ δ₀ ρ δBar ε k).tauUpper

theorem tauUpperSeq_def :
    tauUpperSeq F θ₀ δ₀ ρ δBar ε = fun k ↦ (outerSeq F θ₀ δ₀ ρ δBar ε k).tauUpper := by
  funext k; delta tauUpperSeq; rfl

@[simp] theorem tauUpperSeq_apply (k : ℕ) :
    tauUpperSeq F θ₀ δ₀ ρ δBar ε k = (outerSeq F θ₀ δ₀ ρ δBar ε k).tauUpper := by
  delta tauUpperSeq; rfl

/-- Initial inner-loop Lipschitz estimate `\hat{L}_0^k` at outer iteration `k`. -/
noncomputable def lipInitSeq (k : ℕ) : ℝ := (outerSeq F θ₀ δ₀ ρ δBar ε k).lipInit

theorem lipInitSeq_def :
    lipInitSeq F θ₀ δ₀ ρ δBar ε = fun k ↦ (outerSeq F θ₀ δ₀ ρ δBar ε k).lipInit := by
  funext k; delta lipInitSeq; rfl

@[simp] theorem lipInitSeq_apply (k : ℕ) :
    lipInitSeq F θ₀ δ₀ ρ δBar ε k = (outerSeq F θ₀ δ₀ ρ δBar ε k).lipInit := by
  delta lipInitSeq; rfl

theorem lipInitSeq_zero : lipInitSeq F θ₀ δ₀ ρ δBar ε 0 = 1 := by simp

/-- Terminal inner-loop index `j_k` at outer iteration `k`. -/
noncomputable def exitIndexSeq (k : ℕ) : ℕ :=
  let cur := outerSeq F θ₀ δ₀ ρ δBar ε k
  exitIndex (∇ F) cur.theta cur.delta cur.tauLower cur.tauUpper cur.lipInit (isAggressive cur)

theorem exitIndexSeq_def :
    exitIndexSeq F θ₀ δ₀ ρ δBar ε = fun k ↦
      let cur := outerSeq F θ₀ δ₀ ρ δBar ε k
      exitIndex (∇ F) cur.theta cur.delta cur.tauLower cur.tauUpper cur.lipInit
        (isAggressive cur) := by
  funext k; delta exitIndexSeq; rfl

@[simp] theorem exitIndexSeq_apply (k : ℕ) :
    exitIndexSeq F θ₀ δ₀ ρ δBar ε k =
      exitIndex (∇ F) (outerSeq F θ₀ δ₀ ρ δBar ε k).theta
        (outerSeq F θ₀ δ₀ ρ δBar ε k).delta (outerSeq F θ₀ δ₀ ρ δBar ε k).tauLower
        (outerSeq F θ₀ δ₀ ρ δBar ε k).tauUpper (outerSeq F θ₀ δ₀ ρ δBar ε k).lipInit
        (isAggressive (outerSeq F θ₀ δ₀ ρ δBar ε k)) := by
  delta exitIndexSeq; rfl

/-- Inner-loop trial point `\psi_j^k` at outer iteration `k` and inner step `j`. -/
noncomputable def innerPsiSeq (k j : ℕ) : E :=
  let cur := outerSeq F θ₀ δ₀ ρ δBar ε k
  (innerLoop (∇ F) cur.delta cur.tauLower (isAggressive cur) cur.theta cur.lipInit j).psi

theorem innerPsiSeq_def :
    innerPsiSeq F θ₀ δ₀ ρ δBar ε = fun k j ↦
      let cur := outerSeq F θ₀ δ₀ ρ δBar ε k
      (innerLoop (∇ F) cur.delta cur.tauLower (isAggressive cur) cur.theta
        cur.lipInit j).psi := by
  funext k j; delta innerPsiSeq; rfl

@[simp] theorem innerPsiSeq_apply (k j : ℕ) :
    innerPsiSeq F θ₀ δ₀ ρ δBar ε k j =
      (innerLoop (∇ F) (outerSeq F θ₀ δ₀ ρ δBar ε k).delta
        (outerSeq F θ₀ δ₀ ρ δBar ε k).tauLower (isAggressive (outerSeq F θ₀ δ₀ ρ δBar ε k))
        (outerSeq F θ₀ δ₀ ρ δBar ε k).theta (outerSeq F θ₀ δ₀ ρ δBar ε k).lipInit j).psi := by
  delta innerPsiSeq; rfl

theorem innerPsiSeq_zero (k : ℕ) :
    innerPsiSeq F θ₀ δ₀ ρ δBar ε k 0 = thetaSeq F θ₀ δ₀ ρ δBar ε k := by simp

/-- Inner-loop local Lipschitz estimate `\hat{L}_j^k` at outer iteration `k` and step `j`. -/
noncomputable def innerLipSeq (k j : ℕ) : ℝ :=
  let cur := outerSeq F θ₀ δ₀ ρ δBar ε k
  (innerLoop (∇ F) cur.delta cur.tauLower (isAggressive cur) cur.theta cur.lipInit j).lip

theorem innerLipSeq_def :
    innerLipSeq F θ₀ δ₀ ρ δBar ε = fun k j ↦
      let cur := outerSeq F θ₀ δ₀ ρ δBar ε k
      (innerLoop (∇ F) cur.delta cur.tauLower (isAggressive cur) cur.theta
        cur.lipInit j).lip := by
  funext k j; delta innerLipSeq; rfl

@[simp] theorem innerLipSeq_apply (k j : ℕ) :
    innerLipSeq F θ₀ δ₀ ρ δBar ε k j =
      (innerLoop (∇ F) (outerSeq F θ₀ δ₀ ρ δBar ε k).delta
        (outerSeq F θ₀ δ₀ ρ δBar ε k).tauLower (isAggressive (outerSeq F θ₀ δ₀ ρ δBar ε k))
        (outerSeq F θ₀ δ₀ ρ δBar ε k).theta (outerSeq F θ₀ δ₀ ρ δBar ε k).lipInit j).lip := by
  delta innerLipSeq; rfl

theorem innerLipSeq_zero (k : ℕ) :
    innerLipSeq F θ₀ δ₀ ρ δBar ε k 0 = lipInitSeq F θ₀ δ₀ ρ δBar ε k := by simp

/-- Adaptive inner-loop step size `\alpha_j^k` at outer iteration `k` and step `j`. -/
noncomputable def innerAlphaSeq (k j : ℕ) : ℝ :=
  innerStepSize (∇ F) (tauLowerSeq F θ₀ δ₀ ρ δBar ε k)
    (innerPsiSeq F θ₀ δ₀ ρ δBar ε k j) (innerLipSeq F θ₀ δ₀ ρ δBar ε k j)

theorem innerAlphaSeq_def :
    innerAlphaSeq F θ₀ δ₀ ρ δBar ε = fun k j ↦
      innerStepSize (∇ F) (tauLowerSeq F θ₀ δ₀ ρ δBar ε k)
        (innerPsiSeq F θ₀ δ₀ ρ δBar ε k j) (innerLipSeq F θ₀ δ₀ ρ δBar ε k j) := by
  funext k j; delta innerAlphaSeq; rfl

/-- Expresses `innerAlphaSeq` in terms of `innerStepSize`, `tauLowerSeq`, `innerPsiSeq`, and
`innerLipSeq`. -/
theorem innerAlphaSeq_eq (k j : ℕ) :
    innerAlphaSeq F θ₀ δ₀ ρ δBar ε k j =
      innerStepSize (∇ F) (tauLowerSeq F θ₀ δ₀ ρ δBar ε k)
        (innerPsiSeq F θ₀ δ₀ ρ δBar ε k j) (innerLipSeq F θ₀ δ₀ ρ δBar ε k j) := by
  delta innerAlphaSeq; rfl

@[simp] theorem innerAlphaSeq_apply (k j : ℕ) :
    innerAlphaSeq F θ₀ δ₀ ρ δBar ε k j =
      innerStepSize (∇ F) (outerSeq F θ₀ δ₀ ρ δBar ε k).tauLower
        (innerLoop (∇ F) (outerSeq F θ₀ δ₀ ρ δBar ε k).delta
          (outerSeq F θ₀ δ₀ ρ δBar ε k).tauLower
          (isAggressive (outerSeq F θ₀ δ₀ ρ δBar ε k))
          (outerSeq F θ₀ δ₀ ρ δBar ε k).theta
          (outerSeq F θ₀ δ₀ ρ δBar ε k).lipInit j).psi
        (innerLoop (∇ F) (outerSeq F θ₀ δ₀ ρ δBar ε k).delta
          (outerSeq F θ₀ δ₀ ρ δBar ε k).tauLower
          (isAggressive (outerSeq F θ₀ δ₀ ρ δBar ε k))
          (outerSeq F θ₀ δ₀ ρ δBar ε k).theta
          (outerSeq F θ₀ δ₀ ρ δBar ε k).lipInit j).lip := by
  delta innerAlphaSeq; simp only [tauLowerSeq_apply, innerPsiSeq_apply, innerLipSeq_apply]

theorem innerPsiSeq_succ (k j : ℕ) :
    innerPsiSeq F θ₀ δ₀ ρ δBar ε k (j + 1) =
      innerPsiSeq F θ₀ δ₀ ρ δBar ε k j -
        (deltaSeq F θ₀ δ₀ ρ δBar ε k * innerAlphaSeq F θ₀ δ₀ ρ δBar ε k j) •
          ∇ F (innerPsiSeq F θ₀ δ₀ ρ δBar ε k j) := by
  simp only [innerPsiSeq_apply, innerLoop_succ, innerLoopStep_psi, innerAlphaSeq_apply,
    deltaSeq_apply]

end Projections

private lemma outerExitIterate_psi_eq (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) (k : ℕ) :
    (outerExitIterate F (outerSeq F θ₀ δ₀ ρ δBar ε k)).psi =
      innerPsiSeq F θ₀ δ₀ ρ δBar ε k (exitIndexSeq F θ₀ δ₀ ρ δBar ε k) := by
  rw [outerExitIterate_def, exitIndexSeq_apply, innerPsiSeq_apply]

private lemma outerAlphaInit_eq (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) (k : ℕ) :
    outerAlphaInit F (outerSeq F θ₀ δ₀ ρ δBar ε k) =
      innerAlphaSeq F θ₀ δ₀ ρ δBar ε k 0 := by
  simp [outerAlphaInit_def, innerAlphaSeq_apply]

private lemma outerStep_accept_theta {F : E → ℝ} {ρ δBar ε : ℝ} {cur : OuterIterate E}
    (hact : ε < ‖∇ F cur.theta‖)
    (hacc : F (outerExitIterate F cur).psi <
      F cur.theta - ρ * cur.delta * outerAlphaInit F cur * ‖∇ F cur.theta‖ ^ 2) :
    (outerStep F ρ δBar ε cur).theta = (outerExitIterate F cur).psi := by
  rcases le_or_gt ‖∇ F (outerExitIterate F cur).psi‖ cur.tauLower with hlow | hnlow
  · rw [outerStep_accept_low hact hacc hlow]
  · rcases le_or_gt cur.tauUpper ‖∇ F (outerExitIterate F cur).psi‖ with hhigh | hnhigh
    · rw [outerStep_accept_high hact hacc hnlow hhigh]
    · rw [outerStep_accept_mid hact hacc hnlow hnhigh]

private lemma outerStep_active_fields {F : E → ℝ} {ρ δBar ε : ℝ} {cur : OuterIterate E}
    (hact : ε < ‖∇ F cur.theta‖) :
    (outerStep F ρ δBar ε cur).lipInit = (outerExitIterate F cur).lip ∧
      (outerStep F ρ δBar ε cur).prevTheta = some cur.theta := by
  rcases le_or_gt _ (F (outerExitIterate F cur).psi) with hrej | hacc
  · rw [outerStep_reject hact hrej]; exact ⟨rfl, rfl⟩
  · rcases le_or_gt ‖∇ F (outerExitIterate F cur).psi‖ cur.tauLower with hlow | hnlow
    · rw [outerStep_accept_low hact hacc hlow]; exact ⟨rfl, rfl⟩
    · rcases le_or_gt cur.tauUpper ‖∇ F (outerExitIterate F cur).psi‖ with hhigh | hnhigh
      · rw [outerStep_accept_high hact hacc hnlow hhigh]; exact ⟨rfl, rfl⟩
      · rw [outerStep_accept_mid hact hacc hnlow hnhigh]; exact ⟨rfl, rfl⟩

private lemma outerStep_delta_bounds {F : E → ℝ} {ρ δBar ε : ℝ} (hδBar : 0 < δBar)
    {cur : OuterIterate E} (hcur : 0 < cur.delta ∧ cur.delta ≤ δBar) :
    0 < (outerStep F ρ δBar ε cur).delta ∧ (outerStep F ρ δBar ε cur).delta ≤ δBar := by
  rcases le_or_gt ‖∇ F cur.theta‖ ε with hstop | hact
  · rw [outerStep_of_norm_grad_le hstop]; exact hcur
  · rcases le_or_gt _ (F (outerExitIterate F cur).psi) with hrej | hacc
    · rw [outerStep_reject hact hrej]; dsimp only
      exact ⟨by linarith [hcur.1], by linarith [hcur.1, hcur.2]⟩
    · rcases le_or_gt ‖∇ F (outerExitIterate F cur).psi‖ cur.tauLower with hlow | hnlow
      · rw [outerStep_accept_low hact hacc hlow]; exact hcur
      · rcases le_or_gt cur.tauUpper ‖∇ F (outerExitIterate F cur).psi‖ with hhigh | hnhigh
        · rw [outerStep_accept_high hact hacc hnlow hhigh]
          exact ⟨lt_min (by linarith [hcur.1]) hδBar, min_le_right _ _⟩
        · rw [outerStep_accept_mid hact hacc hnlow hnhigh]
          exact ⟨lt_min (by linarith [hcur.1]) hδBar, min_le_right _ _⟩

/-- Every outer adjustment parameter `deltaSeq ... k` lies in `(0, δBar]`. -/
theorem deltaSeq_bounds (F : E → ℝ) (θ₀ : E) {δ₀ ρ δBar ε : ℝ}
    (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) (k : ℕ) :
    0 < deltaSeq F θ₀ δ₀ ρ δBar ε k ∧ deltaSeq F θ₀ δ₀ ρ δBar ε k ≤ δBar := by
  induction k with
  | zero => exact ⟨hδ₀_pos, hδ₀_le⟩
  | succ k ih => rw [deltaSeq_apply, outerSeq_succ]; exact outerStep_delta_bounds hδBar ih

private lemma outerStep_lipInit_nonneg {F : E → ℝ} {ρ δBar ε : ℝ} {cur : OuterIterate E}
    (hcur : 0 ≤ cur.lipInit) : 0 ≤ (outerStep F ρ δBar ε cur).lipInit := by
  rcases le_or_gt ‖∇ F cur.theta‖ ε with hstop | hact
  · rw [outerStep_of_norm_grad_le hstop]; exact hcur
  · rw [(outerStep_active_fields hact).1, outerExitIterate_def]
    exact innerLoop_lip_nonneg _ _ _ _ _ hcur _

/-- Every initial inner Lipschitz estimate `lipInitSeq ... k` is nonnegative. -/
theorem lipInitSeq_nonneg (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) (k : ℕ) :
    0 ≤ lipInitSeq F θ₀ δ₀ ρ δBar ε k := by
  induction k with
  | zero => norm_num [lipInitSeq_zero]
  | succ k ih => rw [lipInitSeq_apply, outerSeq_succ]; exact outerStep_lipInit_nonneg ih

/-- Every inner Lipschitz estimate `innerLipSeq ... k j` is nonnegative. -/
theorem innerLipSeq_nonneg (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) (k j : ℕ) :
    0 ≤ innerLipSeq F θ₀ δ₀ ρ δBar ε k j :=
  innerLoop_lip_nonneg _ _ _ _ _ (lipInitSeq_nonneg F θ₀ δ₀ ρ δBar ε k) j

/-- Every inner step size `innerAlphaSeq ... k j` lies in `[alphaLower, alphaUpper]`. -/
theorem innerAlphaSeq_bounds (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) (k j : ℕ) :
    alphaLower ≤ innerAlphaSeq F θ₀ δ₀ ρ δBar ε k j ∧
      innerAlphaSeq F θ₀ δ₀ ρ δBar ε k j ≤ alphaUpper := by
  rw [innerAlphaSeq_eq]
  exact result_bounded_step_size _ _ _ (innerLipSeq_nonneg F θ₀ δ₀ ρ δBar ε k j)

/-- Every inner step size `innerAlphaSeq ... k j` is strictly positive. -/
theorem innerAlphaSeq_pos (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) (k j : ℕ) :
    0 < innerAlphaSeq F θ₀ δ₀ ρ δBar ε k j :=
  alphaLower_pos.trans_le (innerAlphaSeq_bounds F θ₀ δ₀ ρ δBar ε k j).1

private lemma sqrt_twenty_mul_div_sqrt_two (x : ℝ) : √20 * (x / √2) = √10 * x := by
  have h20 : √20 = √10 * √2 := by
    rw [show (20 : ℝ) = 10 * 2 by norm_num, Real.sqrt_mul (by norm_num) 2]
  have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [h20]; field_simp [hsq2]

private lemma threshold_sandwich_of_pos {x : ℝ} (hx : 0 < x) :
    0 < x / √2 ∧ x / √2 < x ∧ x < √10 * x := by
  have hsq2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨div_pos hx hsq2_pos, ?_,
    lt_mul_of_one_lt_left hx ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))⟩
  rw [div_lt_iff₀ hsq2_pos]
  exact lt_mul_of_one_lt_right hx Real.one_lt_sqrt_two

private lemma outerStep_tau_bounds {F : E → ℝ} {ρ δBar ε : ℝ} (hε : 0 ≤ ε)
    {cur : OuterIterate E}
    (hcur : ε < ‖∇ F cur.theta‖ →
      0 < cur.tauLower ∧ cur.tauLower < ‖∇ F cur.theta‖ ∧ ‖∇ F cur.theta‖ < cur.tauUpper)
    (hnext : ε < ‖∇ F (outerStep F ρ δBar ε cur).theta‖) :
    0 < (outerStep F ρ δBar ε cur).tauLower ∧
      (outerStep F ρ δBar ε cur).tauLower < ‖∇ F (outerStep F ρ δBar ε cur).theta‖ ∧
      ‖∇ F (outerStep F ρ δBar ε cur).theta‖ < (outerStep F ρ δBar ε cur).tauUpper := by
  rcases le_or_gt ‖∇ F cur.theta‖ ε with hk | hact
  · rw [outerStep_of_norm_grad_le hk] at hnext; linarith
  · have ihk := hcur hact
    have hpos1 : 0 < ‖∇ F (outerStep F ρ δBar ε cur).theta‖ := hε.trans_lt hnext
    rcases le_or_gt _ (F (outerExitIterate F cur).psi) with hrej | hacc
    · rw [outerStep_reject hact hrej]; exact ihk
    · rcases le_or_gt ‖∇ F (outerExitIterate F cur).psi‖ cur.tauLower with hlow | hnlow
      · rw [outerStep_accept_low hact hacc hlow] at hpos1 ⊢
        simpa [sqrt_twenty_mul_div_sqrt_two] using threshold_sandwich_of_pos hpos1
      · rcases le_or_gt cur.tauUpper ‖∇ F (outerExitIterate F cur).psi‖ with hhigh | hnhigh
        · rw [outerStep_accept_high hact hacc hnlow hhigh] at hpos1 ⊢
          simpa [sqrt_twenty_mul_div_sqrt_two] using threshold_sandwich_of_pos hpos1
        · rw [outerStep_accept_mid hact hacc hnlow hnhigh]; exact ⟨ihk.1, hnlow, hnhigh⟩

/-- Active outer iterations satisfy `0 < tauLowerSeq ... k < ‖∇ F θ_k‖ < tauUpperSeq ... k`. -/
theorem tauSeq_bounds (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    ε < ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖ →
      0 < tauLowerSeq F θ₀ δ₀ ρ δBar ε k ∧
        tauLowerSeq F θ₀ δ₀ ρ δBar ε k < ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖ ∧
        ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖ < tauUpperSeq F θ₀ δ₀ ρ δBar ε k := by
  induction k with
  | zero => intro hpos; simpa [thetaSeq_zero] using threshold_sandwich_of_pos (hε.trans_lt hpos)
  | succ k ih =>
    intro hk1
    simpa only [thetaSeq_apply, tauLowerSeq_apply, tauUpperSeq_apply, outerSeq_succ] using
      outerStep_tau_bounds hε ih (by simpa only [thetaSeq_apply, outerSeq_succ] using hk1)

/-- Every outer exit index `exitIndexSeq ... k` is at most `100`. -/
theorem exitIndexSeq_le_maxInnerIters (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) (k : ℕ) :
    exitIndexSeq F θ₀ δ₀ ρ δBar ε k ≤ 100 :=
  exitIndex_le_maxInnerIters _ _ _ _ _ _ _

/-- On active outer iterations, `1 ≤ exitIndexSeq ... k ≤ 100`. -/
theorem exitIndexSeq_bounds (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ)
    (hk : ε < ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖) :
    1 ≤ exitIndexSeq F θ₀ δ₀ ρ δBar ε k ∧ exitIndexSeq F θ₀ δ₀ ρ δBar ε k ≤ 100 := by
  have hτ := tauSeq_bounds F θ₀ δ₀ ρ δBar hε k hk
  exact ⟨one_le_exitIndex hτ.2.1 hτ.2.2, exitIndexSeq_le_maxInnerIters _ _ _ _ _ _ _⟩

/-- `isTriggered` holds at `exitIndexSeq ... k`. -/
theorem exitIndexSeq_isTriggered (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) (k : ℕ) :
    isTriggered (∇ F) (thetaSeq F θ₀ δ₀ ρ δBar ε k) (tauLowerSeq F θ₀ δ₀ ρ δBar ε k)
      (tauUpperSeq F θ₀ δ₀ ρ δBar ε k) (exitIndexSeq F θ₀ δ₀ ρ δBar ε k)
      (innerPsiSeq F θ₀ δ₀ ρ δBar ε k (exitIndexSeq F θ₀ δ₀ ρ δBar ε k)) :=
  exitIndex_isTriggered _ _ _ _ _ _ _

/-- No triggering event occurs strictly before `exitIndexSeq ... k`. -/
theorem not_isTriggered_lt_exitIndexSeq (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) {k j : ℕ}
    (hj : j < exitIndexSeq F θ₀ δ₀ ρ δBar ε k) :
    ¬ isTriggered (∇ F) (thetaSeq F θ₀ δ₀ ρ δBar ε k) (tauLowerSeq F θ₀ δ₀ ρ δBar ε k)
      (tauUpperSeq F θ₀ δ₀ ρ δBar ε k) j (innerPsiSeq F θ₀ δ₀ ρ δBar ε k j) :=
  not_isTriggered_lt_exitIndex hj

/-- Inner iterates prior to `exitIndexSeq ... k` stay within distance `10` of `thetaSeq ... k`. -/
theorem norm_innerPsiSeq_sub_thetaSeq_le (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) {k j : ℕ}
    (hj : j < exitIndexSeq F θ₀ δ₀ ρ δBar ε k) :
    ‖innerPsiSeq F θ₀ δ₀ ρ δBar ε k j - thetaSeq F θ₀ δ₀ ρ δBar ε k‖ ≤ 10 :=
  (not_isTriggered_iff.mp (not_isTriggered_lt_exitIndexSeq F θ₀ δ₀ ρ δBar ε hj)).1

/-- Once `‖∇ F (thetaSeq ... m)‖ ≤ ε`, `outerSeq` remains constant from `m` onwards. -/
theorem outerSeq_eq_of_norm_grad_le (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) {m : ℕ}
    (hm : ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε m)‖ ≤ ε) :
    ∀ k, m ≤ k → outerSeq F θ₀ δ₀ ρ δBar ε k = outerSeq F θ₀ δ₀ ρ δBar ε m := by
  intro k hmk
  induction k with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · rfl
    · rw [outerSeq_succ, ih (Nat.lt_succ_iff.mp hlt), outerStep_of_norm_grad_le hm]

/-- On active steps, `prevTheta` at `k + 1` records `some (thetaSeq ... k)`. -/
theorem outerSeq_prevTheta_succ (F : E → ℝ) (θ₀ : E) (δ₀ ρ δBar ε : ℝ) {k : ℕ}
    (hk : ε < ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖) :
    (outerSeq F θ₀ δ₀ ρ δBar ε (k + 1)).prevTheta = some (thetaSeq F θ₀ δ₀ ρ δBar ε k) := by
  rw [outerSeq_succ, (outerStep_active_fields hk).2, thetaSeq_apply]

/-- Objective values `F (thetaSeq ... k)` are nonincreasing across each outer step. -/
theorem objective_succ_le (F : E → ℝ) (θ₀ : E) {δ₀ ρ δBar ε : ℝ}
    (hρ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) (k : ℕ) :
    F (thetaSeq F θ₀ δ₀ ρ δBar ε (k + 1)) ≤ F (thetaSeq F θ₀ δ₀ ρ δBar ε k) := by
  have hδ_pos := (deltaSeq_bounds F θ₀ hδBar hδ₀_pos hδ₀_le (ρ := ρ) (ε := ε) k).1
  have hα_pos := innerAlphaSeq_pos F θ₀ δ₀ ρ δBar ε k 0
  rw [thetaSeq_apply, outerSeq_succ]
  rcases le_or_gt ‖∇ F (outerSeq F θ₀ δ₀ ρ δBar ε k).theta‖ ε with hstop | hact
  · rw [outerStep_of_norm_grad_le hstop, ← thetaSeq_apply]
  · rcases le_or_gt _ (F (outerExitIterate F (outerSeq F θ₀ δ₀ ρ δBar ε k)).psi)
        with hrej | hacc
    · rw [outerStep_reject hact hrej]; dsimp only; rw [← thetaSeq_apply]
    · rw [outerStep_accept_theta hact hacc]
      have hdrop : 0 ≤ ρ * (outerSeq F θ₀ δ₀ ρ δBar ε k).delta *
          outerAlphaInit F (outerSeq F θ₀ δ₀ ρ δBar ε k) *
          ‖∇ F (outerSeq F θ₀ δ₀ ρ δBar ε k).theta‖ ^ 2 := by
        rw [outerAlphaInit_eq]
        exact mul_nonneg (mul_nonneg (mul_nonneg hρ.le hδ_pos.le) hα_pos.le) (sq_nonneg _)
      exact (sub_le_self _ hdrop).trans' hacc.le

/-- `k ↦ F (thetaSeq ... k)` is antitone on `ℕ`. -/
theorem antitone_objective_outerSeq (F : E → ℝ) (θ₀ : E) {δ₀ ρ δBar ε : ℝ}
    (hρ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) :
    Antitone (fun k ↦ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)) :=
  antitone_nat_of_succ_le (objective_succ_le F θ₀ hρ hδBar hδ₀_pos hδ₀_le)

/-- Whenever `thetaSeq ... (k + 1) ≠ thetaSeq ... k`, step `k` was active and satisfied the strict
non-sequential Armijo decrease condition. -/
theorem thetaSeq_succ_ne_armijo (F : E → ℝ) (θ₀ : E) {δ₀ ρ δBar ε : ℝ} {k : ℕ}
    (hne : thetaSeq F θ₀ δ₀ ρ δBar ε (k + 1) ≠ thetaSeq F θ₀ δ₀ ρ δBar ε k) :
    ε < ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖ ∧
      thetaSeq F θ₀ δ₀ ρ δBar ε (k + 1) =
        innerPsiSeq F θ₀ δ₀ ρ δBar ε k (exitIndexSeq F θ₀ δ₀ ρ δBar ε k) ∧
      F (innerPsiSeq F θ₀ δ₀ ρ δBar ε k (exitIndexSeq F θ₀ δ₀ ρ δBar ε k)) <
        F (thetaSeq F θ₀ δ₀ ρ δBar ε k) -
          ρ * deltaSeq F θ₀ δ₀ ρ δBar ε k * innerAlphaSeq F θ₀ δ₀ ρ δBar ε k 0 *
            ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖ ^ 2 := by
  rcases le_or_gt ‖∇ F (outerSeq F θ₀ δ₀ ρ δBar ε k).theta‖ ε with hstop | hact
  · exfalso; apply hne; rw [thetaSeq_apply, outerSeq_succ, outerStep_of_norm_grad_le hstop]; rfl
  · rcases le_or_gt _ (F (outerExitIterate F (outerSeq F θ₀ δ₀ ρ δBar ε k)).psi)
        with hrej | hacc
    · exfalso; apply hne; rw [thetaSeq_apply, outerSeq_succ, outerStep_reject hact hrej]; rfl
    · refine ⟨hact, ?_, ?_⟩
      · rw [thetaSeq_apply, outerSeq_succ, ← outerExitIterate_psi_eq]
        exact outerStep_accept_theta hact hacc
      · rwa [← outerExitIterate_psi_eq, ← outerAlphaInit_eq]

theorem thetaSeq_succ_ne_iff (F : E → ℝ) (θ₀ : E) {δ₀ ρ δBar ε : ℝ}
    (hρ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) (hε : 0 ≤ ε)
    (k : ℕ) :
    thetaSeq F θ₀ δ₀ ρ δBar ε (k + 1) ≠ thetaSeq F θ₀ δ₀ ρ δBar ε k ↔
      ε < ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖ ∧
        F (innerPsiSeq F θ₀ δ₀ ρ δBar ε k (exitIndexSeq F θ₀ δ₀ ρ δBar ε k)) <
          F (thetaSeq F θ₀ δ₀ ρ δBar ε k) -
            ρ * deltaSeq F θ₀ δ₀ ρ δBar ε k * innerAlphaSeq F θ₀ δ₀ ρ δBar ε k 0 *
              ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖ ^ 2 := by
  constructor
  · intro hne; have h := thetaSeq_succ_ne_armijo F θ₀ hne; exact ⟨h.1, h.2.2⟩
  · rintro ⟨hact, hacc⟩
    have hδ_pos := (deltaSeq_bounds F θ₀ hδBar hδ₀_pos hδ₀_le (ρ := ρ) (ε := ε) k).1
    have hα_pos := innerAlphaSeq_pos F θ₀ δ₀ ρ δBar ε k 0
    have hgrad_pos : 0 < ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖ := hε.trans_lt hact
    have hdrop : 0 < ρ * deltaSeq F θ₀ δ₀ ρ δBar ε k * innerAlphaSeq F θ₀ δ₀ ρ δBar ε k 0 *
        ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖ ^ 2 := by positivity
    have hlt : F (innerPsiSeq F θ₀ δ₀ ρ δBar ε k (exitIndexSeq F θ₀ δ₀ ρ δBar ε k)) <
        F (thetaSeq F θ₀ δ₀ ρ δBar ε k) := by linarith
    rw [← outerExitIterate_psi_eq, ← outerAlphaInit_eq] at hacc
    rw [thetaSeq_apply, outerSeq_succ, outerStep_accept_theta hact hacc, outerExitIterate_psi_eq]
    intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt

/-- At `ε = 0`, `thetaSeq ... (k + 1) ≠ thetaSeq ... k` iff `∇ F θ_k ≠ 0` and strict Armijo descent
holds. -/
theorem thetaSeq_succ_ne_iff_zero (F : E → ℝ) (θ₀ : E) {δ₀ ρ δBar : ℝ}
    (hρ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) (k : ℕ) :
    thetaSeq F θ₀ δ₀ ρ δBar 0 (k + 1) ≠ thetaSeq F θ₀ δ₀ ρ δBar 0 k ↔
      ∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ≠ 0 ∧
        F (innerPsiSeq F θ₀ δ₀ ρ δBar 0 k (exitIndexSeq F θ₀ δ₀ ρ δBar 0 k)) <
          F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) -
            ρ * deltaSeq F θ₀ δ₀ ρ δBar 0 k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k 0 *
              ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k)‖ ^ 2 := by
  simpa [norm_pos_iff] using
    thetaSeq_succ_ne_iff F θ₀ hρ hδBar hδ₀_pos hδ₀_le (le_rfl : (0 : ℝ) ≤ 0) k

/-- If `thetaSeq ... (k + 1) = thetaSeq ... k` on an active step, the strict Armijo decrease
condition failed. -/
theorem armijo_fail_of_thetaSeq_succ_eq (F : E → ℝ) (θ₀ : E) {δ₀ ρ δBar ε : ℝ}
    (hρ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) (hε : 0 ≤ ε)
    {k : ℕ} (heq : thetaSeq F θ₀ δ₀ ρ δBar ε (k + 1) = thetaSeq F θ₀ δ₀ ρ δBar ε k)
    (hact : ε < ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖) :
    F (thetaSeq F θ₀ δ₀ ρ δBar ε k) -
      ρ * deltaSeq F θ₀ δ₀ ρ δBar ε k * innerAlphaSeq F θ₀ δ₀ ρ δBar ε k 0 *
        ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖ ^ 2 ≤
      F (innerPsiSeq F θ₀ δ₀ ρ δBar ε k (exitIndexSeq F θ₀ δ₀ ρ δBar ε k)) := by
  by_contra hlt
  exact heq |> (thetaSeq_succ_ne_iff F θ₀ hρ hδBar hδ₀_pos hδ₀_le hε k).mpr ⟨hact, not_le.mp hlt⟩

/-- On an active rejected step (`thetaSeq ... (k + 1) = thetaSeq ... k`), `deltaSeq` halves. -/
theorem thetaSeq_succ_eq_deltaSeq (F : E → ℝ) (θ₀ : E) {δ₀ ρ δBar ε : ℝ}
    (hρ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) (hε : 0 ≤ ε)
    {k : ℕ} (heq : thetaSeq F θ₀ δ₀ ρ δBar ε (k + 1) = thetaSeq F θ₀ δ₀ ρ δBar ε k)
    (hact : ε < ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε k)‖) :
    deltaSeq F θ₀ δ₀ ρ δBar ε (k + 1) = (1 / 2 : ℝ) * deltaSeq F θ₀ δ₀ ρ δBar ε k := by
  have hrej := armijo_fail_of_thetaSeq_succ_eq F θ₀ hρ hδBar hδ₀_pos hδ₀_le hε heq hact
  rw [← outerExitIterate_psi_eq, ← outerAlphaInit_eq] at hrej
  rw [deltaSeq_apply, outerSeq_succ, outerStep_reject hact hrej]; rfl

/-- At `ε = 0` with `∇ F θ_k ≠ 0`, `thetaSeq ... (k + 1) = thetaSeq ... k` implies
`δ_{k+1} = (1 / 2) * δ_k`. -/
theorem thetaSeq_succ_eq_deltaSeq_zero (F : E → ℝ) (θ₀ : E) {δ₀ ρ δBar : ℝ}
    (hρ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ δBar) {k : ℕ}
    (heq : thetaSeq F θ₀ δ₀ ρ δBar 0 (k + 1) = thetaSeq F θ₀ δ₀ ρ δBar 0 k)
    (hgrad : ∇ F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ≠ 0) :
    deltaSeq F θ₀ δ₀ ρ δBar 0 (k + 1) = (1 / 2 : ℝ) * deltaSeq F θ₀ δ₀ ρ δBar 0 k :=
  thetaSeq_succ_eq_deltaSeq F θ₀ hρ hδBar hδ₀_pos hδ₀_le le_rfl heq (norm_pos_iff.mpr hgrad)

end OuterLoop

/-! ### 4. Accepted iterate subsequence (`eqn-iterate-subsequence`) -/

section AcceptedSubsequence

variable {E : Type*}

/-- One-step index transition mapping `n : ℕ` to the least `k > n` with `θ k ≠ θ n` (or `⊤` if none
exists, and fixing `⊤`). -/
noncomputable def acceptedSubseqStep (θ : ℕ → E) (prev : ℕ∞) : ℕ∞ := by
  classical
  exact match prev with
    | ⊤ => ⊤
    | (n : ℕ) => if h : ∃ k : ℕ, n < k ∧ θ k ≠ θ n then (Nat.find h : ℕ∞) else ⊤

/-- `acceptedSubseqStep` fixes `⊤`. -/
theorem acceptedSubseqStep_top (θ : ℕ → E) : acceptedSubseqStep θ ⊤ = ⊤ := by
  classical
  delta acceptedSubseqStep; rfl

/-- When a distinct later iterate exists after `n`, `acceptedSubseqStep θ n` selects the least such
index `m > n`. -/
theorem acceptedSubseqStep_natCast_of_exists {θ : ℕ → E} {n : ℕ}
    (h : ∃ k : ℕ, n < k ∧ θ k ≠ θ n) :
    ∃ m : ℕ, acceptedSubseqStep θ n = m ∧ n < m ∧ θ m ≠ θ n ∧
      ∀ k, n < k → k < m → θ k = θ n := by
  classical
  have heq : acceptedSubseqStep θ n = (Nat.find h : ℕ∞) := by
    delta acceptedSubseqStep; dsimp only; split_ifs; rfl
  have hspec := Nat.find_spec h
  refine ⟨Nat.find h, heq, hspec.1, hspec.2, fun k hnk hkm ↦ ?_⟩
  by_contra hne
  exact Nat.find_min h hkm ⟨hnk, hne⟩

/-- When `θ k = θ n` for all `k > n`, `acceptedSubseqStep θ n = ⊤`. -/
theorem acceptedSubseqStep_natCast_of_not_exists {θ : ℕ → E} {n : ℕ}
    (h : ¬ ∃ k : ℕ, n < k ∧ θ k ≠ θ n) : acceptedSubseqStep θ n = ⊤ := by
  classical
  delta acceptedSubseqStep; dsimp only; split_ifs; rfl

/-- Accepted iterate index sequence `t ↦ ℓ_t ∈ ℕ∞` starting at `0` and advancing to each newly
accepted outer iterate (or `⊤` once `θ` stabilizes). -/
noncomputable def acceptedSubseq (θ : ℕ → E) : ℕ → ℕ∞
  | 0 => 0
  | t + 1 => acceptedSubseqStep θ (acceptedSubseq θ t)

@[simp] theorem acceptedSubseq_zero (θ : ℕ → E) : acceptedSubseq θ 0 = 0 := by
  delta acceptedSubseq; rfl

@[simp] theorem acceptedSubseq_succ (θ : ℕ → E) (t : ℕ) :
    acceptedSubseq θ (t + 1) = acceptedSubseqStep θ (acceptedSubseq θ t) := by
  delta acceptedSubseq; rfl

theorem acceptedSubseq_def (θ : ℕ → E) :
    acceptedSubseq θ = Nat.rec (0 : ℕ∞) (fun _ prev ↦ acceptedSubseqStep θ prev) := by
  funext t; induction t with
  | zero => rw [acceptedSubseq_zero]; rfl
  | succ t ih => rw [acceptedSubseq_succ, ih]

/-- Once `acceptedSubseq θ t = ⊤`, `acceptedSubseq θ (t + 1) = ⊤`. -/
theorem acceptedSubseq_succ_of_top {θ : ℕ → E} {t : ℕ} (ht : acceptedSubseq θ t = ⊤) :
    acceptedSubseq θ (t + 1) = ⊤ := by
  rw [acceptedSubseq_succ, ht, acceptedSubseqStep_top]

/-- Finiteness of `acceptedSubseq θ (t + 1)` implies finiteness of `acceptedSubseq θ t`. -/
theorem acceptedSubseq_lt_top_of_succ_lt_top {θ : ℕ → E} {t : ℕ}
    (ht1 : acceptedSubseq θ (t + 1) < ⊤) : acceptedSubseq θ t < ⊤ := by
  by_contra htop
  rw [not_lt_top_iff] at htop
  rw [acceptedSubseq_succ_of_top htop] at ht1
  exact lt_irrefl _ ht1

/-- Whenever `acceptedSubseq θ (t + 1) < ⊤`, `acceptedSubseq θ t < acceptedSubseq θ (t + 1)`. -/
theorem acceptedSubseq_lt_succ {θ : ℕ → E} {t : ℕ} (ht1 : acceptedSubseq θ (t + 1) < ⊤) :
    acceptedSubseq θ t < acceptedSubseq θ (t + 1) := by
  have ht := acceptedSubseq_lt_top_of_succ_lt_top ht1
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht.ne
  rw [← hn]
  by_cases h : ∃ k : ℕ, n < k ∧ θ k ≠ θ n
  · obtain ⟨m, hm, hnm, _, _⟩ := acceptedSubseqStep_natCast_of_exists h
    rw [acceptedSubseq_succ, ← hn, hm]
    exact ENat.natCast_lt_natCast.mpr hnm
  · have htop : acceptedSubseq θ (t + 1) = ⊤ := by
      rw [acceptedSubseq_succ, ← hn, acceptedSubseqStep_natCast_of_not_exists h]
    rw [htop] at ht1
    exact absurd ht1 (lt_irrefl _)

/-- `acceptedSubseq θ` is monotone on `ℕ`. -/
theorem acceptedSubseq_monotone (θ : ℕ → E) : Monotone (acceptedSubseq θ) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  by_cases ht1 : acceptedSubseq θ (t + 1) = ⊤
  · rw [ht1]; exact le_top
  · exact (acceptedSubseq_lt_succ (lt_top_iff_ne_top.mpr ht1)).le

/-- `acceptedSubseq θ` is strictly increasing across finite entries (`acceptedSubseq θ t < ⊤`). -/
theorem acceptedSubseq_strictMonoOn_lt_top {θ : ℕ → E} {s t : ℕ} (hst : s < t)
    (ht : acceptedSubseq θ t < ⊤) : acceptedSubseq θ s < acceptedSubseq θ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    have hlt_t := acceptedSubseq_lt_succ ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp hst with hlt | rfl
    · exact (ih hlt (acceptedSubseq_lt_top_of_succ_lt_top ht)).trans hlt_t
    · exact hlt_t

/-- Every index `t` satisfies `(t : ℕ∞) ≤ acceptedSubseq θ t`. -/
theorem coe_le_acceptedSubseq (θ : ℕ → E) (t : ℕ) : (t : ℕ∞) ≤ acceptedSubseq θ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht1 : acceptedSubseq θ (t + 1) = ⊤
    · rw [ht1]; exact le_top
    · have ht1_lt : acceptedSubseq θ (t + 1) < ⊤ := lt_top_iff_ne_top.mpr ht1
      have ht_lt := acceptedSubseq_lt_top_of_succ_lt_top ht1_lt
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht_lt.ne
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ht1_lt.ne
      have hnm : n < m := ENat.natCast_lt_natCast.mp <|
        by rw [hn, hm]; exact acceptedSubseq_lt_succ ht1_lt
      have htn : t ≤ n := ENat.natCast_le_natCast.mp (ih.trans_eq hn.symm)
      rw [← hm]; exact ENat.natCast_le_natCast.mpr (by omega)

/-- Between `acceptedSubseq θ t = n` and `acceptedSubseq θ (t + 1)`, `θ` stays constant at `θ n`. -/
theorem acceptedSubseq_plateau_const {θ : ℕ → E} {t k n : ℕ} (ht : acceptedSubseq θ t = n)
    (hnk : n ≤ k) (hk : (k : ℕ∞) < acceptedSubseq θ (t + 1)) : θ k = θ n := by
  rcases eq_or_lt_of_le hnk with rfl | hlt
  · rfl
  · by_cases h : ∃ k' : ℕ, n < k' ∧ θ k' ≠ θ n
    · obtain ⟨m, hm, _, _, hmin⟩ := acceptedSubseqStep_natCast_of_exists h
      rw [acceptedSubseq_succ, ht, hm] at hk
      exact hmin k hlt (ENat.natCast_lt_natCast.mp hk)
    · by_contra hne; exact h ⟨k, hlt, hne⟩

/-- If `acceptedSubseq θ t = n` and `acceptedSubseq θ (t + 1) = ⊤`, then `θ k = θ n` for all
`k ≥ n`. -/
theorem acceptedSubseq_eq_top_const {θ : ℕ → E} {t k n : ℕ} (ht : acceptedSubseq θ t = n)
    (ht1 : acceptedSubseq θ (t + 1) = ⊤) (hnk : n ≤ k) : θ k = θ n :=
  acceptedSubseq_plateau_const ht hnk (by rw [ht1]; exact ENat.natCast_lt_top k)

/-- If `acceptedSubseq θ (t + 1) = m`, then `0 < m`, `acceptedSubseq θ t < m`, `θ m ≠ θ (m - 1)`,
and `θ (m - 1) = θ (acceptedSubseq θ t).toNat`. -/
theorem acceptedSubseq_succ_eq_natCast {θ : ℕ → E} {t m : ℕ}
    (hm : acceptedSubseq θ (t + 1) = m) :
    0 < m ∧ acceptedSubseq θ t < m ∧ θ m ≠ θ (m - 1) ∧
      θ (m - 1) = θ (acceptedSubseq θ t).toNat := by
  have hm_lt : acceptedSubseq θ (t + 1) < ⊤ := by rw [hm]; exact ENat.natCast_lt_top m
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (acceptedSubseq_lt_top_of_succ_lt_top hm_lt).ne
  have hn_toNat : (acceptedSubseq θ t).toNat = n := by rw [← hn, ENat.toNat_natCast]
  by_cases h : ∃ k : ℕ, n < k ∧ θ k ≠ θ n
  · obtain ⟨m', hm', hnm', hne', _⟩ := acceptedSubseqStep_natCast_of_exists h
    have hm_eq : acceptedSubseq θ (t + 1) = m' := by rw [acceptedSubseq_succ, ← hn, hm']
    obtain rfl : m' = m := ENat.natCast_inj.mp (hm_eq.symm.trans hm)
    have hpred_eq : θ (m' - 1) = θ n :=
      acceptedSubseq_plateau_const hn.symm (by omega)
        (by rw [hm]; exact ENat.natCast_lt_natCast.mpr (by omega))
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [← hn]; exact ENat.natCast_lt_natCast.mpr hnm'
    · rw [hpred_eq]; exact hne'
    · rw [hn_toNat]; exact hpred_eq
  · have htop : acceptedSubseq θ (t + 1) = ⊤ := by
      rw [acceptedSubseq_succ, ← hn, acceptedSubseqStep_natCast_of_not_exists h]
    exact absurd (htop.symm.trans hm) (ENat.top_ne_natCast m)

/-- If `acceptedSubseq θ t = n` and `θ` is constant from `n` onwards, then
`acceptedSubseq θ (t + 1) = ⊤`. -/
theorem acceptedSubseq_succ_eq_top_of_const {θ : ℕ → E} {t n : ℕ} (ht : acceptedSubseq θ t = n)
    (hconst : ∀ k, n ≤ k → θ k = θ n) : acceptedSubseq θ (t + 1) = ⊤ := by
  by_cases h : ∃ k : ℕ, n < k ∧ θ k ≠ θ n
  · obtain ⟨k, hlt, hne⟩ := h; exact absurd (hconst k hlt.le) hne
  · rw [acceptedSubseq_succ, ht, acceptedSubseqStep_natCast_of_not_exists h]

end AcceptedSubsequence

/-! ### 5. Concrete non-degenerate `EuclideanSpace ℝ (Fin 2)` instantiation -/

section ConcreteWitness

/-- Positive non-degenerate instantiation of `initOuterIterate`, `outerSeq`, and `acceptedSubseq`
on `E = EuclideanSpace ℝ (Fin 2)` with `F θ = ‖θ‖^2`, verifying problem assumptions, invariants,
`exitIndexSeq ... 0 = 1`, strict objective decrease, and `acceptedSubseq ... 1 = 1`. -/
theorem concreteQuadraticRun_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let F : E → ℝ := fun θ ↦ ‖θ‖ ^ 2
    let θ₀ : E := EuclideanSpace.single 0 1
    let δ₀ : ℝ := 2
    let ρ : ℝ := 1 / 2
    let δBar : ℝ := 4
    let ε : ℝ := 0
    IsLocallyLipSmooth F ∧
      IsLowerBounded F 0 ∧
      (∀ k, 0 < deltaSeq F θ₀ δ₀ ρ δBar ε k ∧ deltaSeq F θ₀ δ₀ ρ δBar ε k ≤ δBar) ∧
      (∀ k j, alphaLower ≤ innerAlphaSeq F θ₀ δ₀ ρ δBar ε k j ∧
        innerAlphaSeq F θ₀ δ₀ ρ δBar ε k j ≤ alphaUpper) ∧
      exitIndexSeq F θ₀ δ₀ ρ δBar ε 0 = 1 ∧
      thetaSeq F θ₀ δ₀ ρ δBar ε 1 ≠ thetaSeq F θ₀ δ₀ ρ δBar ε 0 ∧
      F (thetaSeq F θ₀ δ₀ ρ δBar ε 1) < F (thetaSeq F θ₀ δ₀ ρ δBar ε 0) ∧
      acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar ε) 1 = 1 := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let F : E → ℝ := fun θ ↦ ‖θ‖ ^ 2
  let θ₀ : E := EuclideanSpace.single 0 1
  let δ₀ : ℝ := 2; let ρ : ℝ := 1 / 2; let δBar : ℝ := 4; let ε : ℝ := 0
  have hgrad : ∀ θ : E, ∇ F θ = (2 : ℝ) • θ := fun θ ↦ by
    simpa [F] using TauCeti.gradient_norm_sq_sub (0 : E) θ
  have hdiff : Differentiable ℝ F := fun θ ↦ by
    simpa [F] using (TauCeti.hasGradientAt_norm_sq_sub (0 : E) θ).differentiableAt
  have hlip : LocallyLipschitz (∇ F) := by
    have hL : LipschitzWith 2 (∇ F) := LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, hgrad u, hgrad v, ← smul_sub, norm_smul]; simp
    exact hL.locallyLipschitz
  have hθ₀_norm : ‖θ₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [θ₀]
  have hFθ₀ : F θ₀ = 1 := by simp [F, hθ₀_norm]
  have hngθ₀ : ‖∇ F θ₀‖ = 2 := by
    rw [hgrad θ₀, norm_smul, Real.norm_of_nonneg (by norm_num), hθ₀_norm, mul_one]
  have hτL0 : tauLowerSeq F θ₀ δ₀ ρ δBar ε 0 = √2 := by
    rw [tauLowerSeq_apply, outerSeq_zero, initOuterIterate_tauLower, hngθ₀]
    have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc 2 / √2 = (√2 * √2) / √2 := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = √2 := mul_div_cancel_right₀ _ hsq2
  have hτU0 : tauUpperSeq F θ₀ δ₀ ρ δBar ε 0 = 2 * √10 := by
    rw [tauUpperSeq_apply, outerSeq_zero, initOuterIterate_tauUpper, hngθ₀]; ring
  have hC1 : stepSizeC1 (∇ F) θ₀ 1 = 10 + alphaLower := by rw [stepSizeC1_def, hngθ₀]; ring
  have hC2 : stepSizeC2 (∇ F) θ₀ 1 = 5 / 2 + alphaLower := by rw [stepSizeC2_def, hngθ₀]; ring
  have hαL_pos := alphaLower_pos
  have hαL_small : alphaLower < 1 / 100 := by
    rw [alphaLower_def, show (-16 : ℤ) = -(16 : ℕ) by rfl, zpow_neg, zpow_natCast]; norm_num
  have hmin_eq : min (2 / (10 + alphaLower)) (1 / (5 / 2 + alphaLower)) =
      2 / (10 + alphaLower) := by
    refine min_eq_left ?_; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hα0_val : innerAlphaSeq F θ₀ δ₀ ρ δBar ε 0 0 = 2 / (10 + alphaLower) + alphaLower := by
    rw [innerAlphaSeq_eq, innerStepSize_def, innerPsiSeq_zero, thetaSeq_zero,
      innerLipSeq_zero, lipInitSeq_zero, hτL0, hC1, hC2, Real.sq_sqrt (by norm_num), hmin_eq]
  have h4α0_lo : 2 / 3 < 4 * innerAlphaSeq F θ₀ δ₀ ρ δBar ε 0 0 := by
    rw [hα0_val]
    have h1 : 2 / 3 < 8 / (10 + alphaLower) := by rw [lt_div_iff₀ (by linarith)]; nlinarith
    linarith [show 4 * (2 / (10 + alphaLower)) = 8 / (10 + alphaLower) by ring]
  have h4α0_hi : 4 * innerAlphaSeq F θ₀ δ₀ ρ δBar ε 0 0 < 1 := by
    rw [hα0_val]
    have h1 : 8 / (10 + alphaLower) ≤ 4 / 5 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [show 4 * (2 / (10 + alphaLower)) = 8 / (10 + alphaLower) by ring]
  have hψ1_eq : innerPsiSeq F θ₀ δ₀ ρ δBar ε 0 1 =
      (1 - 4 * innerAlphaSeq F θ₀ δ₀ ρ δBar ε 0 0) • θ₀ := by
    rw [innerPsiSeq_succ, innerPsiSeq_zero, thetaSeq_zero, hgrad θ₀]
    change θ₀ - (δ₀ * innerAlphaSeq F θ₀ δ₀ ρ δBar ε 0 0) • ((2 : ℝ) • θ₀) = _
    rw [smul_smul, sub_smul, one_smul]; congr 1; dsimp [δ₀]; ring_nf
  have hc_pos : 0 < 1 - 4 * innerAlphaSeq F θ₀ δ₀ ρ δBar ε 0 0 := by linarith
  have htrig1 : isTriggered (∇ F) (thetaSeq F θ₀ δ₀ ρ δBar ε 0)
      (tauLowerSeq F θ₀ δ₀ ρ δBar ε 0) (tauUpperSeq F θ₀ δ₀ ρ δBar ε 0) 1
      (innerPsiSeq F θ₀ δ₀ ρ δBar ε 0 1) := by
    rw [isTriggered_iff]; refine Or.inr (Or.inl ?_)
    rw [hψ1_eq, hgrad, smul_smul, norm_smul, Real.norm_of_nonneg (by linarith), hθ₀_norm,
      mul_one, hτL0]
    have h23_lt_sq2 : (2 / 3 : ℝ) < √2 := lt_trans (by norm_num) Real.one_lt_sqrt_two
    linarith
  have hntrig0 : ¬ isTriggered (∇ F) (thetaSeq F θ₀ δ₀ ρ δBar ε 0)
      (tauLowerSeq F θ₀ δ₀ ρ δBar ε 0) (tauUpperSeq F θ₀ δ₀ ρ δBar ε 0) 0
      (innerPsiSeq F θ₀ δ₀ ρ δBar ε 0 0) := by
    rw [not_isTriggered_iff, innerPsiSeq_zero, sub_self, norm_zero, thetaSeq_zero, hngθ₀,
      hτL0, hτU0]
    have h1_lt_sq10 : 1 < √10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    exact ⟨by norm_num, (Real.sqrt_lt' (by norm_num)).mpr (by norm_num), by linarith, by omega⟩
  have hexit0 : exitIndexSeq F θ₀ δ₀ ρ δBar ε 0 = 1 := by
    rw [exitIndexSeq_apply, exitIndex_eq_iff]
    refine ⟨htrig1, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    exact hntrig0
  have hFψ1 : F (innerPsiSeq F θ₀ δ₀ ρ δBar ε 0 1) =
      (1 - 4 * innerAlphaSeq F θ₀ δ₀ ρ δBar ε 0 0) ^ 2 := by
    rw [show F (innerPsiSeq F θ₀ δ₀ ρ δBar ε 0 1) = ‖innerPsiSeq F θ₀ δ₀ ρ δBar ε 0 1‖ ^ 2
      from rfl, hψ1_eq, norm_smul, Real.norm_of_nonneg hc_pos.le, hθ₀_norm, mul_one]
  have harm0 : F (innerPsiSeq F θ₀ δ₀ ρ δBar ε 0 (exitIndexSeq F θ₀ δ₀ ρ δBar ε 0)) <
      F (thetaSeq F θ₀ δ₀ ρ δBar ε 0) -
        ρ * deltaSeq F θ₀ δ₀ ρ δBar ε 0 * innerAlphaSeq F θ₀ δ₀ ρ δBar ε 0 0 *
          ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε 0)‖ ^ 2 := by
    rw [hexit0, hFψ1, thetaSeq_zero, hFθ₀, deltaSeq_zero, hngθ₀]; dsimp [ρ, δ₀]
    nlinarith [show (1 - 4 * innerAlphaSeq F θ₀ δ₀ ρ δBar ε 0 0) ^ 2 -
      (1 - 4 * innerAlphaSeq F θ₀ δ₀ ρ δBar ε 0 0) < 0 by nlinarith]
  have hne10 : thetaSeq F θ₀ δ₀ ρ δBar ε 1 ≠ thetaSeq F θ₀ δ₀ ρ δBar ε 0 := by
    refine (thetaSeq_succ_ne_iff F θ₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (le_rfl : 0 ≤ ε) 0).mpr ⟨?_, harm0⟩
    rw [thetaSeq_zero, hngθ₀]; norm_num [ε]
  have hF1_lt : F (thetaSeq F θ₀ δ₀ ρ δBar ε 1) < F (thetaSeq F θ₀ δ₀ ρ δBar ε 0) := by
    rw [(thetaSeq_succ_ne_armijo F θ₀ hne10).2.1]
    have hα0_pos := innerAlphaSeq_pos F θ₀ δ₀ ρ δBar ε 0 0
    have hdrop : 0 < ρ * deltaSeq F θ₀ δ₀ ρ δBar ε 0 * innerAlphaSeq F θ₀ δ₀ ρ δBar ε 0 0 *
        ‖∇ F (thetaSeq F θ₀ δ₀ ρ δBar ε 0)‖ ^ 2 := by
      rw [deltaSeq_zero, thetaSeq_zero, hngθ₀]; dsimp [ρ, δ₀]; positivity
    linarith [harm0]
  have hsub1 : acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar ε) 1 = 1 := by
    obtain ⟨m, hm, _, _, hmin⟩ := acceptedSubseqStep_natCast_of_exists
      ⟨1, Nat.one_pos, hne10⟩
    have hm1 : m = 1 := by by_contra hne; exact hne10 (hmin 1 Nat.one_pos (by omega))
    rw [acceptedSubseq_succ, acceptedSubseq_zero, ← Nat.cast_zero, hm, hm1]; rfl
  exact ⟨isLocallyLipSmooth_iff.mpr ⟨hdiff, hlip⟩,
    isLowerBounded_iff.mpr ⟨by fun_prop, fun θ ↦ sq_nonneg _⟩,
    fun k ↦ deltaSeq_bounds F θ₀ (by norm_num) (by norm_num) (by norm_num) k,
    fun k j ↦ innerAlphaSeq_bounds F θ₀ δ₀ ρ δBar ε k j,
    hexit0, hne10, hF1_lt, hsub1⟩

end ConcreteWitness

end Papers.arxiv_2503_03526
