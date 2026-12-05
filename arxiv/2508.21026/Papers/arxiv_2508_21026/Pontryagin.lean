module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, David
   González-Sánchez, "A first-order condition for discrete-time distribution steering",
   arXiv:2508.21026, https://arxiv.org/abs/2508.21026. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21026.Model
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Bases

/-!
# Discrete-Time Stochastic Pontryagin Principle

This module formalizes the variational first-order optimality conditions
(Theorem `\label{Pontryagin}` and its unconstrained corollary) for the discrete-time distribution
steering problem of Corella and González-Sánchez (arXiv:2508.21026).

## Main declarations

- `Papers.arxiv_2508_21026.closedLoopDeriv`: Jacobian of the closed-loop transition
  `y ↦ f y (φ y)`.
- `Papers.arxiv_2508_21026.forwardTransition`,
  `Papers.arxiv_2508_21026.adjointTransition`: ordered operator products along `[a, b)` and
  their Hilbert-space adjoints.
- `Papers.arxiv_2508_21026.adjointVar`: discrete-time adjoint process `{p_t}_{t=1}^T`.
- `Papers.arxiv_2508_21026.adjoint_terminal_ae`: terminal adjoint identity at `t = T`.
- `Papers.arxiv_2508_21026.pontryagin_control_normalCone`,
  `Papers.arxiv_2508_21026.pontryagin_unconstrained_corollary`,
  `Papers.arxiv_2508_21026.adjoint_orthogonal_policy`: control normal-cone optimality,
  unconstrained stationary condition, and policy-Jacobian orthogonality.
- `Papers.arxiv_2508_21026.pontryagin_adjoint_recurrence_of_integrable`,
  `Papers.arxiv_2508_21026.integrable_adjointVar_of_bdd`,
  `Papers.arxiv_2508_21026.pontryagin_of_bdd`: adjoint recurrence under integrability,
  integrability under bounded derivatives, and full repaired variational principle.
- `Papers.arxiv_2508_21026.exists_nontrivial_pontryagin_witness`: non-degenerate nonlinear
  `T = 2`, `n = 2`, `m = 1` witness with boundary-active optimal control.

## Source correspondence

- Section 2.2, equation `\label{adjoint}`: `adjointVar`.
- Section 2.2, Theorem `\label{Pontryagin}`(a) terminal identity: `adjoint_terminal_ae`.
- Section 2.2, Theorem `\label{Pontryagin}`(b) & Section 3.2 Steps 1–3:
  `pontryagin_control_normalCone` (proved via compactly localized control perturbations without
  uniform continuity of partials or linear growth).
- Section 2.2, Corollary (`U = \mathbb{R}^m`): `pontryagin_unconstrained_corollary`.
- Section 3.2, Step 4: `adjoint_orthogonal_policy`.
- Section 2.2, Theorem `\label{Pontryagin}`(a) & Section 3.2 Step 4:
  `pontryagin_adjoint_recurrence_of_integrable`, `integrable_adjointVar_of_bdd`,
  `pontryagin_of_bdd`.

## Formalization Notes

- In Theorem `\label{Pontryagin}`(a), the stated hypotheses (differentiability
  with uniformly continuous partials and linear growth of `f_t`) do not ensure that `p_t` is
  integrable (`Integrable (adjointVar ... t) P`), because `partialX (f t)` and `fderiv ℝ (φ t)`
  may grow unboundedly; we isolate the conditional recurrence under explicit `Integrable`
  (`pontryagin_adjoint_recurrence_of_integrable`) and prove integrability under bounded partial
  derivatives (`integrable_adjointVar_of_bdd`, `pontryagin_of_bdd`).
- In Section 3.2 Step 2, the global uniform modulus estimate requires boundedness
  of partials; `pontryagin_control_normalCone` avoids this via compactly localized perturbations,
  weakening uniform continuity of partials to continuity and dropping linear growth for part (b).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Pointwise

namespace Papers.arxiv_2508_21026

/-! ### Closed-Loop Derivative and Ordered Transition Operators -/

section Transitions

/-- Closed-loop Jacobian `D_y [f(y, φ(y))](x) = ∂_x f(x, φ(x)) + ∂_u f(x, φ(x)) ∘ Dφ(x)`. -/
noncomputable def closedLoopDeriv {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  partialX f x (φ x) + (partialU f x (φ x)).comp (fderiv ℝ φ x)

/-- Definitional unfolding of `closedLoopDeriv`. -/
theorem closedLoopDeriv_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopDeriv f φ x =
      partialX f x (φ x) + (partialU f x (φ x)).comp (fderiv ℝ φ x) :=
  rfl

/-- Under differentiability of `f` and `φ`, `closedLoopDeriv f φ x` equals
`fderiv ℝ (fun y ↦ f y (φ y)) x`. -/
theorem closedLoopDeriv_eq_fderiv {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, φ x))
    (hφ : DifferentiableAt ℝ φ x) :
    closedLoopDeriv f φ x = fderiv ℝ (fun y ↦ f y (φ y)) x :=
  (fderiv_comp_policy hf hφ).symm

/-- Continuity of `closedLoopDeriv f φ` when `φ`, `fderiv ℝ φ`, and the partial derivatives
of `f` are continuous. -/
theorem continuous_closedLoopDeriv {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hfX : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX f p.1 p.2))
    (hfU : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU f p.1 p.2))
    (hφ : Continuous φ) (hφ' : Continuous (fderiv ℝ φ)) :
    Continuous (closedLoopDeriv f φ) :=
  (hfX.comp (continuous_id.prodMk hφ)).add ((hfU.comp (continuous_id.prodMk hφ)).clm_comp hφ')

/-- Measurability of `closedLoopDeriv f φ` from measurable partial derivatives of `f` and
measurable `φ`. -/
theorem measurable_closedLoopDeriv {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hfX : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX f p.1 p.2))
    (hfU : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU f p.1 p.2))
    (hφ : Measurable φ) :
    Measurable (closedLoopDeriv f φ) :=
  (hfX.comp (measurable_id.prodMk hφ)).add ((continuous_fst.clm_comp (continuous_snd : Continuous
    (fun p : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦ p.2))).measurable.comp
        ((hfU.comp (measurable_id.prodMk hφ)).prodMk (measurable_fderiv ℝ φ)))

private lemma measurable_partialX_of_differentiable {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : Differentiable ℝ (Function.uncurry f)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX f p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ partialX f p.1 p.2) =
      fun p ↦ (fderiv ℝ (Function.uncurry f) p).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) from
      funext fun p ↦ ContinuousLinearMap.ext fun v ↦ by
        rw [partialX_def]
        exact DFunLike.congr_fun ((hf p).hasFDerivAt.comp p.1 ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk
          (hasFDerivAt_const p.2 p.1) : HasFDerivAt (fun y ↦ (y, p.2))
            (ContinuousLinearMap.inl ℝ _ _) p.1)).fderiv v]
  exact ((continuous_id : Continuous (fun L : (EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L)).clm_comp
      continuous_const).measurable.comp (measurable_fderiv ℝ (Function.uncurry f))

private lemma measurable_partialU_of_differentiable {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : Differentiable ℝ (Function.uncurry f)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU f p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ partialU f p.1 p.2) =
      fun p ↦ (fderiv ℝ (Function.uncurry f) p).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) from
      funext fun p ↦ ContinuousLinearMap.ext fun v ↦ by
        rw [partialU_def]
        exact DFunLike.congr_fun ((hf p).hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk
          (hasFDerivAt_id (𝕜 := ℝ) p.2) : HasFDerivAt (fun w ↦ (p.1, w))
            (ContinuousLinearMap.inr ℝ _ _) p.2)).fderiv v]
  exact ((continuous_id : Continuous (fun L : (EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L)).clm_comp
      continuous_const).measurable.comp (measurable_fderiv ℝ (Function.uncurry f))

/-- Ordered forward transition operator `Q (b - 1) ∘ ... ∘ Q a` for `a ≤ b` and `id` for
`b ≤ a`. -/
def forwardTransition {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : ℕ → H →L[ℝ] H) (a b : ℕ) : H →L[ℝ] H :=
  Nat.rec (ContinuousLinearMap.id ℝ H)
    (fun k acc ↦ if a ≤ k then (Q k).comp acc else ContinuousLinearMap.id ℝ H) b

/-- Definitional unfolding of `forwardTransition`. -/
theorem forwardTransition_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : ℕ → H →L[ℝ] H) (a b : ℕ) :
    forwardTransition Q a b = Nat.rec (ContinuousLinearMap.id ℝ H)
      (fun k acc ↦ if a ≤ k then (Q k).comp acc else ContinuousLinearMap.id ℝ H) b := rfl

/-- When `b ≤ a`, `forwardTransition Q a b` is the identity operator. -/
theorem forwardTransition_of_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : ℕ → H →L[ℝ] H) {a b : ℕ} (h : b ≤ a) :
    forwardTransition Q a b = ContinuousLinearMap.id ℝ H := by
  induction b with
  | zero => rfl
  | succ k _ =>
    change (if a ≤ k then (Q k).comp (forwardTransition Q a k)
      else ContinuousLinearMap.id ℝ H) = _
    split_ifs with hle <;> [exact absurd hle (not_le.mpr h); rfl]

/-- `forwardTransition Q a a` is the identity operator. -/
@[simp, grind =]
theorem forwardTransition_self {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : ℕ → H →L[ℝ] H) (a : ℕ) :
    forwardTransition Q a a = ContinuousLinearMap.id ℝ H :=
  forwardTransition_of_le Q le_rfl

/-- Right-step recursion: for `a ≤ b`,
`forwardTransition Q a (b + 1) = (Q b) ∘ forwardTransition Q a b`. -/
theorem forwardTransition_succ_right {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : ℕ → H →L[ℝ] H) {a b : ℕ} (h : a ≤ b) :
    forwardTransition Q a (b + 1) = (Q b).comp (forwardTransition Q a b) := by
  change (if a ≤ b then (Q b).comp (forwardTransition Q a b)
    else ContinuousLinearMap.id ℝ H) = _; split_ifs; rfl

/-- Left-step recursion: for `a < b`,
`forwardTransition Q a b = (forwardTransition Q (a + 1) b) ∘ Q a`. -/
theorem forwardTransition_succ_left {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : ℕ → H →L[ℝ] H) {a b : ℕ} (h : a < b) :
    forwardTransition Q a b = (forwardTransition Q (a + 1) b).comp (Q a) := by
  induction b with
  | zero => exact absurd h (Nat.not_lt_zero a)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hk | rfl
    · rw [forwardTransition_succ_right Q hk.le, forwardTransition_succ_right Q hk,
        ih hk, ContinuousLinearMap.comp_assoc]
    · rw [forwardTransition_succ_right Q le_rfl, forwardTransition_self,
        forwardTransition_self, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

private lemma forwardTransition_congr {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q₁ Q₂ : ℕ → H →L[ℝ] H} {a b : ℕ} (hQ : ∀ s, a ≤ s → s < b → Q₁ s = Q₂ s) :
    forwardTransition Q₁ a b = forwardTransition Q₂ a b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    by_cases hak : a ≤ k
    · rw [forwardTransition_succ_right Q₁ hak, forwardTransition_succ_right Q₂ hak,
        hQ k hak (Nat.lt_succ_self k), ih (fun s hs₁ hs₂ ↦ hQ s hs₁ (Nat.lt_succ_of_lt hs₂))]
    · rw [forwardTransition_of_le Q₁ (not_le.mp hak), forwardTransition_of_le Q₂ (not_le.mp hak)]

private lemma forwardTransition_norm_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : ℕ → H →L[ℝ] H} {a b : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ s, a ≤ s → s < b → ‖Q s‖ ≤ C) :
    ‖forwardTransition Q a b‖ ≤ C ^ (b - a) := by
  induction b with
  | zero =>
    rw [forwardTransition_of_le Q (Nat.zero_le a), Nat.zero_sub, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    by_cases hak : a ≤ k
    · rw [forwardTransition_succ_right Q hak, Nat.succ_sub hak, pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hQ k hak
        (Nat.lt_succ_self k)) (ih fun s hs₁ hs₂ ↦ hQ s hs₁ (Nat.lt_succ_of_lt hs₂))
        (norm_nonneg _) hC)
    · have hk : k + 1 ≤ a := not_le.mp hak
      rw [forwardTransition_of_le Q hk, Nat.sub_eq_zero_of_le hk, pow_zero]
      exact ContinuousLinearMap.norm_id_le

/-- Ordered adjoint transition operator `(forwardTransition Q a b).adjoint`, representing
`Q a* ∘ ... ∘ Q (b - 1)*` for `a ≤ b` and `id` for `b ≤ a`. -/
noncomputable def adjointTransition {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Q : ℕ → H →L[ℝ] H) (a b : ℕ) : H →L[ℝ] H := (forwardTransition Q a b).adjoint

/-- Definitional unfolding of `adjointTransition`. -/
theorem adjointTransition_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Q : ℕ → H →L[ℝ] H) (a b : ℕ) :
    adjointTransition Q a b = (forwardTransition Q a b).adjoint := rfl

/-- Explicit adjoint identity `adjointTransition Q a b = (forwardTransition Q a b).adjoint`. -/
theorem adjointTransition_eq_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Q : ℕ → H →L[ℝ] H) (a b : ℕ) :
    adjointTransition Q a b = (forwardTransition Q a b).adjoint := rfl

/-- When `b ≤ a`, `adjointTransition Q a b` is the identity operator. -/
theorem adjointTransition_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Q : ℕ → H →L[ℝ] H) {a b : ℕ} (h : b ≤ a) :
    adjointTransition Q a b = ContinuousLinearMap.id ℝ H := by
  rw [adjointTransition_def, forwardTransition_of_le Q h, ContinuousLinearMap.adjoint_id]

/-- `adjointTransition Q a a` is the identity operator. -/
@[simp, grind =]
theorem adjointTransition_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Q : ℕ → H →L[ℝ] H) (a : ℕ) :
    adjointTransition Q a a = ContinuousLinearMap.id ℝ H := adjointTransition_of_le Q le_rfl

/-- Right-step recursion for `adjointTransition`: for `a ≤ b`,
`adjointTransition Q a (b + 1) = (adjointTransition Q a b) ∘ (Q b).adjoint`. -/
theorem adjointTransition_succ_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Q : ℕ → H →L[ℝ] H) {a b : ℕ} (h : a ≤ b) :
    adjointTransition Q a (b + 1) = (adjointTransition Q a b).comp (Q b).adjoint := by
  rw [adjointTransition_def, forwardTransition_succ_right Q h, ContinuousLinearMap.adjoint_comp,
    adjointTransition_def]

/-- Left-step recursion for `adjointTransition`: for `a < b`,
`adjointTransition Q a b = (Q a).adjoint ∘ adjointTransition Q (a + 1) b`. -/
theorem adjointTransition_succ_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Q : ℕ → H →L[ℝ] H) {a b : ℕ} (h : a < b) :
    adjointTransition Q a b = (Q a).adjoint.comp (adjointTransition Q (a + 1) b) := by
  rw [adjointTransition_def, forwardTransition_succ_left Q h, ContinuousLinearMap.adjoint_comp,
    adjointTransition_def]

end Transitions

/-! ### Adjoint Process and Terminal Identity -/

section AdjointProcess

/-- Discrete-time adjoint random variable `p_t` defined by backward ordered adjoint transition
acting on the conditional terminal residual `E[x_T^φ - tgt(x_0) | x_{t-1}^φ]`. -/
noncomputable def adjointVar {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  adjointTransition
    (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t T
    (P[fun ω' ↦ closedLoopState f φ (x₀ ω') T - tgt (x₀ ω') |
      MeasurableSpace.comap (fun ω' ↦ closedLoopState f φ (x₀ ω') (t - 1)) inferInstance] ω)

/-- Definitional unfolding of `adjointVar`. -/
theorem adjointVar_def {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (t : ℕ) (ω : Ω) :
    adjointVar P T f x₀ tgt φ t ω =
      adjointTransition (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t T
        (P[fun ω' ↦ closedLoopState f φ (x₀ ω') T - tgt (x₀ ω') |
          MeasurableSpace.comap (fun ω' ↦ closedLoopState f φ (x₀ ω') (t - 1)) inferInstance] ω) :=
  rfl

/-- At `t = T`, `adjointVar` simplifies to the conditional terminal residual given `x_{T-1}`. -/
@[simp, grind =]
theorem adjointVar_T {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ω : Ω) :
    adjointVar P T f x₀ tgt φ T ω =
      P[fun ω' ↦ closedLoopState f φ (x₀ ω') T - tgt (x₀ ω') |
        MeasurableSpace.comap (fun ω' ↦ closedLoopState f φ (x₀ ω') (T - 1)) inferInstance] ω := by
  rw [adjointVar_def, adjointTransition_self, ContinuousLinearMap.id_apply]

private abbrev stateComap {Ω : Type*} {n m : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (t : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ closedLoopState f φ (x₀ ω) t) inferInstance

/-- Terminal adjoint identity: for `0 < T`, since `x_T` is a measurable function of `x_{T-1}`,
`p_T = x_T - E[tgt(x_0) | x_{T-1}]` `P`-almost surely. -/
theorem adjoint_terminal_ae {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ} (hT : 0 < T)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt) (htgt_memLp : MemLp tgt 2 (P.map x₀))
    (hf_meas : ∀ t < T, Measurable (Function.uncurry (f t)))
    (hφ_pol : IsMarkovPolicy T U φ) (hcost : steeringCost P T f x₀ tgt φ < ⊤) :
    ∀ᵐ ω ∂P, adjointVar P T f x₀ tgt φ T ω =
      closedLoopState f φ (x₀ ω) T -
        P[fun ω' ↦ tgt (x₀ ω') |
          MeasurableSpace.comap (fun ω' ↦ closedLoopState f φ (x₀ ω') (T - 1))
            inferInstance] ω := by
  have hT_sub : T - 1 < T := Nat.sub_lt hT zero_lt_one
  have hx_T_meas : Measurable (fun ω ↦ closedLoopState f φ (x₀ ω) T) :=
    (measurable_closedLoopState (t := T) hf_meas (fun s hs ↦ hφ_pol.measurable hs)).comp hx₀_meas
  have hmPrev_le : stateComap f φ x₀ (T - 1) ≤ ‹MeasurableSpace Ω› :=
    ((measurable_closedLoopState (t := T - 1) (fun s hs ↦ hf_meas s (hs.trans hT_sub))
      (fun s hs ↦ hφ_pol.measurable (hs.trans hT_sub))).comp hx₀_meas).comap_le
  have hres_memLp : MemLp (fun ω ↦ closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)) 2 P :=
    (steeringCost_lt_top_iff_memLp
      (hx_T_meas.sub (htgt_meas.comp hx₀_meas)).aestronglyMeasurable).mp hcost
  have htgt_memLp_P : MemLp (fun ω ↦ tgt (x₀ ω)) 2 P :=
    (memLp_map_measure_iff htgt_meas.aestronglyMeasurable hx₀_meas.aemeasurable).mp htgt_memLp
  have hx_T_int : Integrable (fun ω ↦ closedLoopState f φ (x₀ ω) T) P :=
    (by convert hres_memLp.add htgt_memLp_P using 1; funext ω; exact (sub_add_cancel _ _).symm :
      MemLp (fun ω ↦ closedLoopState f φ (x₀ ω) T) 2 P).integrable one_le_two
  have hx_T_sm_prev : StronglyMeasurable[stateComap f φ x₀ (T - 1)]
      (fun ω ↦ closedLoopState f φ (x₀ ω) T) := by
    rw [show (fun ω ↦ closedLoopState f φ (x₀ ω) T) = fun ω ↦ f (T - 1)
      (closedLoopState f φ (x₀ ω) (T - 1)) (φ (T - 1) (closedLoopState f φ (x₀ ω) (T - 1))) from
        funext fun ω ↦ by conv_lhs => rw [← Nat.sub_add_cancel hT, closedLoopState_succ]]
    exact ((hf_meas (T - 1) hT_sub).comp (measurable_id.prodMk
      (hφ_pol.measurable hT_sub))).stronglyMeasurable.comp_measurable (comap_measurable _)
  have hid := condExp_of_stronglyMeasurable hmPrev_le hx_T_sm_prev hx_T_int
  filter_upwards [condExp_sub hx_T_int (htgt_memLp_P.integrable one_le_two)
    (stateComap f φ x₀ (T - 1))] with ω hω
  rw [adjointVar_T]; change P[(fun ω' ↦ closedLoopState f φ (x₀ ω') T) -
    (fun ω' ↦ tgt (x₀ ω')) | stateComap f φ x₀ (T - 1)] ω = _
  rw [hω, Pi.sub_apply, hid]

end AdjointProcess

/-! ### Localized Control Perturbations and Control Normal-Cone Condition -/

section NormalConeCondition

private def pertPolicy {n m : ℕ} (τ : ℕ)
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n) → Prop) [DecidablePred p]
    (ε : ℝ) (t : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  if t = τ ∧ p x then (1 - ε) • φ τ x + ε • u else φ t x

private lemma isMarkovPolicy_pertPolicy {T n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : Convex ℝ U) {τ : ℕ} {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : IsMarkovPolicy T U φ) {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ U)
    {p : EuclideanSpace ℝ (Fin n) → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsMarkovPolicy T U (pertPolicy τ φ u p ε) := by
  intro t ht; by_cases htτ : t = τ
  · subst htτ
    rw [show pertPolicy t φ u p ε t = fun x ↦ if p x then (1 - ε) • φ t x + ε • u else φ t x
      from by funext x; simp [pertPolicy]]
    refine ⟨Measurable.ite hp (((hφ.measurable ht).const_smul (1 - ε)).add measurable_const)
      (hφ.measurable ht), fun x ↦ ?_⟩
    dsimp only; split_ifs
    · exact hU (hφ.mem ht x) hu (sub_nonneg.mpr hε1) hε0 (sub_add_cancel 1 ε)
    · exact hφ.mem ht x
  · rw [show pertPolicy τ φ u p ε t = φ t from by funext x; simp [pertPolicy, htτ]]; exact hφ t ht

private noncomputable def rolloutPert {n m : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x
  | 1 => f τ x ((1 - ε) • φ τ x + ε • u)
  | k + 2 => f (τ + k + 1) (rolloutPert f φ τ u x ε (k + 1))
      (φ (τ + k + 1) (rolloutPert f φ τ u x ε (k + 1)))

private noncomputable def rolloutDeriv {n m : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | 1 => partialU (f τ) x ((1 - ε) • φ τ x + ε • u) (u - φ τ x)
  | k + 2 => closedLoopDeriv (f (τ + k + 1)) (φ (τ + k + 1))
      (rolloutPert f φ τ u x ε (k + 1)) (rolloutDeriv f φ τ u x ε (k + 1))

private lemma closedLoopState_pertPolicy_le {n m : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n) → Prop) [DecidablePred p]
    (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {s : ℕ} (hs : s ≤ τ) :
    closedLoopState f (pertPolicy τ φ u p ε) x₀ s = closedLoopState f φ x₀ s :=
  closedLoopState_congr x₀ fun k hk ↦ by funext y; simp [pertPolicy, (lt_of_lt_of_le hk hs).ne]

private lemma closedLoopState_pertPolicy_notMem {n m : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n) → Prop) [DecidablePred p]
    (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (hx : ¬ p (closedLoopState f φ x₀ τ)) (k : ℕ) :
    closedLoopState f (pertPolicy τ φ u p ε) x₀ (τ + k) = closedLoopState f φ x₀ (τ + k) := by
  induction k with
  | zero => exact closedLoopState_pertPolicy_le f φ τ u p ε x₀ le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, closedLoopState_succ, closedLoopState_succ, ih]
    rcases k with _ | k <;> simp [pertPolicy, hx]

private lemma closedLoopState_pertPolicy_mem {n m : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin n) → Prop) [DecidablePred p]
    (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (hx : p (closedLoopState f φ x₀ τ)) (k : ℕ) :
    closedLoopState f (pertPolicy τ φ u p ε) x₀ (τ + k) =
      rolloutPert f φ τ u (closedLoopState f φ x₀ τ) ε k := by
  induction k with
  | zero => exact closedLoopState_pertPolicy_le f φ τ u p ε x₀ le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, closedLoopState_succ, ih]
    rcases k with _ | k
    · simp [rolloutPert, pertPolicy, hx]
    · have hsucc : rolloutPert f φ τ u (closedLoopState f φ x₀ τ) ε (k + 2) =
          f (τ + k + 1) (rolloutPert f φ τ u (closedLoopState f φ x₀ τ) ε (k + 1))
            (φ (τ + k + 1) (rolloutPert f φ τ u (closedLoopState f φ x₀ τ) ε (k + 1))) := rfl
      rw [show τ + (k + 1) = τ + k + 1 by omega, hsucc, pertPolicy]
      split_ifs with h <;> [exact absurd h.1 (by omega); rfl]

private lemma rolloutPert_zero {n m : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    rolloutPert f φ τ u (closedLoopState f φ x₀ τ) 0 k = closedLoopState f φ x₀ (τ + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, closedLoopState_succ, ← ih]
    rcases k with _ | k <;> simp [rolloutPert, Nat.add_assoc]

private lemma rolloutDeriv_zero {n m : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (τ : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    rolloutDeriv f φ τ u (closedLoopState f φ x₀ τ) 0 (j + 1) =
      forwardTransition (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ x₀ s))
        (τ + 1) (τ + 1 + j)
        (partialU (f τ) (closedLoopState f φ x₀ τ) (φ τ (closedLoopState f φ x₀ τ))
          (u - φ τ (closedLoopState f φ x₀ τ))) := by
  induction j with
  | zero => simp [rolloutDeriv]
  | succ j ih =>
    rw [show τ + 1 + (j + 1) = (τ + 1 + j) + 1 by omega,
      forwardTransition_succ_right _ (Nat.le_add_right _ _), ContinuousLinearMap.comp_apply, ← ih]
    have hrhs : rolloutDeriv f φ τ u (closedLoopState f φ x₀ τ) 0 (j + 2) =
        closedLoopDeriv (f (τ + j + 1)) (φ (τ + j + 1))
          (rolloutPert f φ τ u (closedLoopState f φ x₀ τ) 0 (j + 1))
          (rolloutDeriv f φ τ u (closedLoopState f φ x₀ τ) 0 (j + 1)) := rfl
    rw [hrhs, rolloutPert_zero, show τ + j + 1 = τ + 1 + j by omega,
      show τ + (j + 1) = τ + 1 + j by omega]

private lemma hasDerivAt_rolloutPert {T n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) {τ : ℕ}
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (k : ℕ) (hk : τ + k ≤ T) :
    HasDerivAt (fun e ↦ rolloutPert f φ τ u x e k) (rolloutDeriv f φ τ u x ε k) ε := by
  induction k generalizing ε with
  | zero => simpa [rolloutPert, rolloutDeriv] using hasDerivAt_const ε x
  | succ k ih =>
    rcases k with _ | k
    · have hτ : τ < T := by omega
      have hlin : HasDerivAt (fun e : ℝ ↦ (1 - e) • φ τ x + e • u) (u - φ τ x) ε := by
        have h0 : HasDerivAt (fun e : ℝ ↦ φ τ x + e • (u - φ τ x)) (u - φ τ x) ε := by
          convert (hasDerivAt_const ε (φ τ x)).add ((hasDerivAt_id ε).smul_const (u - φ τ x))
            using 1
          · funext e; rfl
          · simp
        exact h0.congr_of_eventuallyEq (Eventually.of_forall fun e ↦ by
          simp only [sub_smul, one_smul, smul_sub]; abel)
      exact ((hf_diff τ hτ _).comp _
        ((differentiableAt_const x).prodMk differentiableAt_id)).hasFDerivAt.comp_hasDerivAt ε hlin
    · have hk1 : τ + (k + 1) ≤ T := by omega
      have hs : τ + k + 1 < T := by omega
      set s : ℕ := τ + k + 1
      set y : EuclideanSpace ℝ (Fin n) := rolloutPert f φ τ u x ε (k + 1)
      have hdiff_cl : DifferentiableAt ℝ (fun z ↦ f s z (φ s z)) y :=
        (hf_diff s hs _).comp y (differentiableAt_id.prodMk (hφ_diff s hs y))
      have hfderiv_eq : fderiv ℝ (fun z ↦ f s z (φ s z)) y = closedLoopDeriv (f s) (φ s) y :=
        (closedLoopDeriv_eq_fderiv (hf_diff s hs (y, φ s y)) (hφ_diff s hs y)).symm
      change HasDerivAt ((fun z ↦ f s z (φ s z)) ∘ fun e ↦ rolloutPert f φ τ u x e (k + 1))
        (closedLoopDeriv (f s) (φ s) y (rolloutDeriv f φ τ u x ε (k + 1))) ε
      exact (hfderiv_eq ▸ hdiff_cl.hasFDerivAt).comp_hasDerivAt ε (ih ε hk1)

private lemma continuous_rolloutPert_and_deriv {T n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    {τ : ℕ} (u : EuclideanSpace ℝ (Fin m)) (k : ℕ) (hk : τ + k ≤ T) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ rolloutPert f φ τ u p.1 p.2 k) ∧
      Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ rolloutDeriv f φ τ u p.1 p.2 k) := by
  induction k with
  | zero => exact ⟨continuous_fst, continuous_const⟩
  | succ k ih =>
    rcases k with _ | k
    · have hτ : τ < T := by omega
      have hφτ := (hφ_diff τ hτ).continuous
      have hctrl : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (1 - p.2) • φ τ p.1 + p.2 • u) :=
        ((continuous_const.sub continuous_snd).smul (hφτ.comp continuous_fst)).add
          (continuous_snd.smul continuous_const)
      exact ⟨(hf_diff τ hτ).continuous.comp (continuous_fst.prodMk hctrl),
        ((hf_contU τ hτ).comp (continuous_fst.prodMk hctrl)).clm_apply
          (continuous_const.sub (hφτ.comp continuous_fst))⟩
    · have hs : τ + k + 1 < T := by omega
      obtain ⟨ihp, ihd⟩ := ih (by omega); set s := τ + k + 1; have hφs := (hφ_diff s hs).continuous
      exact ⟨(hf_diff s hs).continuous.comp (ihp.prodMk (hφs.comp ihp)),
        ((continuous_closedLoopDeriv (hf_contX s hs) (hf_contU s hs) hφs (hφ_cont s hs)).comp
          ihp).clm_apply ihd⟩

private lemma exists_rolloutPert_lipschitz_bound {T n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    {τ : ℕ} (hτ : τ ≤ T) (u : EuclideanSpace ℝ (Fin m)) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
        ‖rolloutDeriv f φ τ u x ε (T - τ)‖ ≤ K) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
        ‖rolloutPert f φ τ u x ε (T - τ) - rolloutPert f φ τ u x 0 (T - τ)‖ ≤ K * ε) := by
  have hk : τ + (T - τ) ≤ T := (Nat.add_sub_of_le hτ).le
  let N : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ ‖rolloutDeriv f φ τ u p.1 p.2 (T - τ)‖
  obtain ⟨p₀, _, hp₀_max⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).prod
    isCompact_Icc).exists_isMaxOn ⟨(0, 0), Metric.mem_closedBall_self hR, left_mem_Icc.mpr
      zero_le_one⟩ (continuous_rolloutPert_and_deriv hf_diff hf_contX hf_contU hφ_diff hφ_cont u
        (T - τ) hk).2.norm.continuousOn
  have hbound : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, ‖rolloutDeriv f φ τ u x ε (T - τ)‖ ≤ N p₀ :=
    fun x hx ε hε ↦ isMaxOn_iff.mp hp₀_max (x, ε) ⟨hx, hε⟩
  refine ⟨N p₀, norm_nonneg _, hbound, fun x hx ε hε ↦ ?_⟩
  simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun e ↦ rolloutPert f φ τ u x e (T - τ))
    (f' := fun e ↦ rolloutDeriv f φ τ u x e (T - τ))
    (fun e _ ↦ (hasDerivAt_rolloutPert hf_diff hφ_diff u x e (T - τ) hk).hasDerivWithinAt)
    (fun e he ↦ hbound x hx e ⟨he.1, he.2.le.trans hε.2⟩) ε (right_mem_Icc.mpr hε.1)

private lemma continuous_closedLoopState_from {n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {a k : ℕ} (hf_cont : ∀ s, a ≤ s → s < a + k → Continuous (Function.uncurry (f s)))
    (hφ_cont : ∀ s, a ≤ s → s < a + k → Continuous (φ s)) :
    Continuous (fun x ↦ closedLoopState (fun s ↦ f (a + s)) (fun s ↦ φ (a + s)) x k) := by
  induction k with
  | zero => simp_rw [closedLoopState_zero]; exact continuous_id
  | succ k ih =>
    have ih' := ih (fun s h₁ h₂ ↦ hf_cont s h₁ (by omega)) (fun s h₁ h₂ ↦ hφ_cont s h₁ (by omega))
    simp_rw [closedLoopState_succ]; exact (hf_cont (a + k) (Nat.le_add_right a k) (by omega)).comp
      (ih'.prodMk ((hφ_cont (a + k) (Nat.le_add_right a k) (by omega)).comp ih'))

private lemma continuous_adjointTransition_from {n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {τ a b : ℕ} (hτa : τ ≤ a)
    (hf_cont : ∀ s, τ ≤ s → s < b → Continuous (Function.uncurry (f s)))
    (hf_contX : ∀ s, τ ≤ s → s < b →
      Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        partialX (f s) p.1 p.2))
    (hf_contU : ∀ s, τ ≤ s → s < b →
      Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        partialU (f s) p.1 p.2))
    (hφ_cont : ∀ s, τ ≤ s → s < b → Continuous (φ s))
    (hφ_cont' : ∀ s, τ ≤ s → s < b → Continuous (fderiv ℝ (φ s))) :
    Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      adjointTransition (fun s ↦ closedLoopDeriv (f s) (φ s)
        (closedLoopState (fun r ↦ f (τ + r)) (fun r ↦ φ (τ + r)) y (s - τ))) a b) := by
  have hfwd : ∀ k ≤ b, Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      forwardTransition (fun s ↦ closedLoopDeriv (f s) (φ s)
        (closedLoopState (fun r ↦ f (τ + r)) (fun r ↦ φ (τ + r)) y (s - τ))) a k) := by
    intro k hk; induction k with
    | zero => simp_rw [forwardTransition_of_le _ (Nat.zero_le a)]; exact continuous_const
    | succ k ih =>
      by_cases hak : a ≤ k
      · simp_rw [forwardTransition_succ_right _ hak]; have hτk := hτa.trans hak
        exact ((continuous_closedLoopDeriv (hf_contX k hτk hk) (hf_contU k hτk hk)
          (hφ_cont k hτk hk) (hφ_cont' k hτk hk)).comp (continuous_closedLoopState_from (a := τ)
            (k := k - τ) (fun s h₁ h₂ ↦ hf_cont s h₁ (by omega))
            (fun s h₁ h₂ ↦ hφ_cont s h₁ (by omega)))).clm_comp (ih (Nat.le_of_succ_le hk))
      · simp_rw [forwardTransition_of_le _ (not_le.mp hak)]; exact continuous_const
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
    (F := EuclideanSpace ℝ (Fin n))).continuous.comp (hfwd b le_rfl)

private lemma stronglyMeasurable_adjointTransition_stateComap {Ω : Type*}
    {T n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    {τ a : ℕ} (hτa : τ ≤ a) :
    StronglyMeasurable[stateComap f φ x₀ τ] (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) a T) := by
  have heq : (fun ω ↦ adjointTransition (fun s ↦ closedLoopDeriv (f s) (φ s)
      (closedLoopState f φ (x₀ ω) s)) a T) = fun ω ↦ adjointTransition (fun s ↦
        closedLoopDeriv (f s) (φ s) (closedLoopState (fun r ↦ f (τ + r)) (fun r ↦ φ (τ + r))
          (closedLoopState f φ (x₀ ω) τ) (s - τ))) a T := by
    funext ω; rw [adjointTransition_def, adjointTransition_def]; congr 1
    refine forwardTransition_congr fun s hs₁ _ ↦ ?_
    rw [← Nat.add_sub_of_le (hτa.trans hs₁), closedLoopState_add]; simp
  rw [heq]; exact (continuous_adjointTransition_from (f := f) (φ := φ) (b := T) hτa
    (fun s _ h₂ ↦ (hf_diff s h₂).continuous) (fun s _ h₂ ↦ hf_contX s h₂)
    (fun s _ h₂ ↦ hf_contU s h₂) (fun s _ h₂ ↦ (hφ_diff s h₂).continuous)
    (fun s _ h₂ ↦ hφ_cont s h₂)).stronglyMeasurable.comp_measurable (comap_measurable _)

private lemma pontryagin_control_setIntegral_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    (hopt : IsOptimalPolicy P T U f x₀ tgt φ) {τ : ℕ} (hτ : τ < T)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ U) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_meas : MeasurableSet A) {R : ℝ} (hR : 0 ≤ R) (hA_sub : A ⊆ Metric.closedBall 0 R) :
    0 ≤ ∫ ω in (fun ω ↦ closedLoopState f φ (x₀ ω) τ) ⁻¹' A,
      ⟪(partialU (f τ) (closedLoopState f φ (x₀ ω) τ)
        (φ τ (closedLoopState f φ (x₀ ω) τ))).adjoint
          (adjointVar P T f x₀ tgt φ (τ + 1) ω),
        u - φ τ (closedLoopState f φ (x₀ ω) τ)⟫ ∂P := by
  classical
  have hφ_pol := hopt.1; have hcost := hopt.2.1
  obtain ⟨K, hK0, hderiv_bd, hdiff_bd⟩ := exists_rolloutPert_lipschitz_bound hf_diff hf_contX
    hf_contU hφ_diff hφ_cont hτ.le u R hR
  let E : Set Ω := (fun ω ↦ closedLoopState f φ (x₀ ω) τ) ⁻¹' A
  have hmτ_le : stateComap f φ x₀ τ ≤ ‹MeasurableSpace Ω› :=
    ((measurable_closedLoopState (t := τ)
      (fun s hs ↦ (hf_diff s (hs.trans hτ)).continuous.measurable)
      (fun s hs ↦ hφ_pol.measurable (hs.trans hτ))).comp hx₀_meas).comap_le
  have hE_comap : MeasurableSet[stateComap f φ x₀ τ] E := hA_meas.preimage (comap_measurable _)
  have hE_meas : MeasurableSet E := hmτ_le E hE_comap
  let g₀ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)
  have hg₀_meas : Measurable g₀ :=
    ((measurable_closedLoopState (t := T) (fun s hs ↦ (hf_diff s hs).continuous.measurable)
      (fun s hs ↦ hφ_pol.measurable hs)).comp hx₀_meas).sub (htgt_meas.comp hx₀_meas)
  have hg₀_memLp := (steeringCost_lt_top_iff_memLp hg₀_meas.aestronglyMeasurable).mp hcost
  have hg₀_sq_int := (memLp_two_iff_integrable_sq_norm hg₀_meas.aestronglyMeasurable).mp hg₀_memLp
  have hg₀_int : Integrable g₀ P := hg₀_memLp.integrable one_le_two
  let pA : EuclideanSpace ℝ (Fin n) → Prop := fun x ↦ x ∈ A
  let gEps : ℝ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun ε ω ↦ closedLoopState f (pertPolicy τ φ u pA ε) (x₀ ω) T - tgt (x₀ ω)
  have hdiff_bound : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ ω, ‖gEps ε ω - g₀ ω‖ ≤ K * ε := fun ε hε ω ↦ by
    rw [show gEps ε ω - g₀ ω = closedLoopState f (pertPolicy τ φ u pA ε) (x₀ ω) T -
      closedLoopState f φ (x₀ ω) T by simp only [gEps, g₀]; abel, ← Nat.add_sub_of_le hτ.le]
    by_cases hωE : ω ∈ E
    · rw [closedLoopState_pertPolicy_mem f φ τ u pA ε (x₀ ω) hωE (T - τ),
        ← rolloutPert_zero f φ τ u (x₀ ω) (T - τ)]; exact hdiff_bd _ (hA_sub hωE) ε hε
    · rw [closedLoopState_pertPolicy_notMem f φ τ u pA ε (x₀ ω) hωE (T - τ), sub_self, norm_zero]
      exact mul_nonneg hK0 hε.1
  have hsq_diff : ∀ ε ω, ‖gEps ε ω‖ ^ 2 - ‖g₀ ω‖ ^ 2 =
      2 * ⟪g₀ ω, gEps ε ω - g₀ ω⟫ + ‖gEps ε ω - g₀ ω‖ ^ 2 := fun ε ω ↦ by
    have hadd : gEps ε ω = g₀ ω + (gEps ε ω - g₀ ω) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hadd, norm_add_sq_real]
    ring
  have hcost_nonneg : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ ∫ ω, ((‖gEps ε ω‖ ^ 2 - ‖g₀ ω‖ ^ 2) / ε) ∂P := fun ε hε ↦ by
    have hpol_ε := isMarkovPolicy_pertPolicy (τ := τ) hU_conv hφ_pol hu hA_meas hε.1.le hε.2
    have hgε_meas : Measurable (gEps ε) :=
      ((measurable_closedLoopState (t := T) (fun s hs ↦ (hf_diff s hs).continuous.measurable)
        (fun s hs ↦ hpol_ε.measurable hs)).comp hx₀_meas).sub (htgt_meas.comp hx₀_meas)
    have hgε_memLp : MemLp (gEps ε) 2 P :=
      (hg₀_memLp.norm.add (memLp_const (K * ε))).mono' hgε_meas.aestronglyMeasurable
        (ae_of_all P fun ω ↦ by
          have htri : ‖gEps ε ω‖ ≤ ‖g₀ ω‖ + ‖gEps ε ω - g₀ ω‖ := by
            simpa only [add_sub_cancel] using norm_add_le (g₀ ω) (gEps ε ω - g₀ ω)
          change ‖gEps ε ω‖ ≤ ‖g₀ ω‖ + K * ε; linarith [hdiff_bound ε ⟨hε.1.le, hε.2⟩ ω])
    have hfin_ε := (steeringCost_lt_top_iff_memLp hgε_meas.aestronglyMeasurable).mpr hgε_memLp
    have hle := ENNReal.toReal_mono hfin_ε.ne (hopt.2.2 _ hpol_ε)
    rw [steeringCost_toReal_eq hg₀_meas.aestronglyMeasurable hcost,
      steeringCost_toReal_eq hgε_meas.aestronglyMeasurable hfin_ε] at hle
    have hsub_nn : 0 ≤ ∫ ω, (‖gEps ε ω‖ ^ 2 - ‖g₀ ω‖ ^ 2) ∂P := by
      rw [integral_sub ((memLp_two_iff_integrable_sq_norm
        hgε_meas.aestronglyMeasurable).mp hgε_memLp) hg₀_sq_int]; linarith
    rw [show ∫ ω, ((‖gEps ε ω‖ ^ 2 - ‖g₀ ω‖ ^ 2) / ε) ∂P =
        (∫ ω, (‖gEps ε ω‖ ^ 2 - ‖g₀ ω‖ ^ 2) ∂P) / ε by
      simp_rw [div_eq_mul_inv]; exact integral_mul_const ε⁻¹ _]
    exact div_nonneg hsub_nn hε.1.le
  let eps : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have heps_pos : ∀ k, 0 < eps k := fun k ↦ by positivity
  have heps_le : ∀ k, eps k ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have heps_tendsto : Tendsto eps atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall heps_pos)
  let W : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ rolloutDeriv f φ τ u (closedLoopState f φ (x₀ ω) τ) 0 (T - τ)
  let F : ℕ → Ω → ℝ := fun k ω ↦ (‖gEps (eps k) ω‖ ^ 2 - ‖g₀ ω‖ ^ 2) / eps k
  let Flim : Ω → ℝ := E.indicator (fun ω ↦ 2 * ⟪g₀ ω, W ω⟫)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) P := fun k ↦ by
    have hpol_k := isMarkovPolicy_pertPolicy (τ := τ) hU_conv hφ_pol hu hA_meas
      (heps_pos k).le (heps_le k)
    exact ((((measurable_closedLoopState (t := T) (fun s hs ↦ (hf_diff s hs).continuous.measurable)
      (fun s hs ↦ hpol_k.measurable hs)).comp hx₀_meas).sub
        (htgt_meas.comp hx₀_meas) |>.norm.pow_const 2 |>.sub
          (hg₀_meas.norm.pow_const 2)).div_const (eps k)).aestronglyMeasurable
  have hF_bound : ∀ k, ∀ᵐ ω ∂P, ‖F k ω‖ ≤ 2 * K * ‖g₀ ω‖ + K ^ 2 := fun k ↦
    ae_of_all P fun ω ↦ by
      have hd_bd := hdiff_bound (eps k) ⟨(heps_pos k).le, heps_le k⟩ ω
      have hinner_bd := (abs_real_inner_le_norm (g₀ ω) _).trans
        (mul_le_mul_of_nonneg_left hd_bd (norm_nonneg _))
      have hsq_bd : ‖gEps (eps k) ω - g₀ ω‖ ^ 2 ≤ (K * eps k) ^ 2 := by
        nlinarith [norm_nonneg (gEps (eps k) ω - g₀ ω), mul_nonneg hK0 (heps_pos k).le]
      have hnum : |‖gEps (eps k) ω‖ ^ 2 - ‖g₀ ω‖ ^ 2| ≤
          2 * ‖g₀ ω‖ * (K * eps k) + (K * eps k) ^ 2 := by
        rw [hsq_diff]; refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg ‖gEps (eps k) ω - g₀ ω‖)]; nlinarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (heps_pos k), div_le_iff₀ (heps_pos k)]
      have h1 : (K * eps k) ^ 2 ≤ K ^ 2 * eps k := by
        rw [show (K * eps k) ^ 2 = K ^ 2 * eps k * eps k by ring]
        exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg K) (heps_pos k).le) (heps_le k)
      nlinarith
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ F k ω) atTop (𝓝 (Flim ω)) :=
    ae_of_all P fun ω ↦ by
      by_cases hωE : ω ∈ E
      · have hder0 := hasDerivAt_rolloutPert hf_diff hφ_diff u
          (closedLoopState f φ (x₀ ω) τ) 0 (T - τ) (Nat.add_sub_of_le hτ.le).le
        have hslope : Tendsto (fun k ↦ (eps k)⁻¹ • (gEps (eps k) ω - g₀ ω)) atTop (𝓝 (W ω)) := by
          refine (hder0.tendsto_slope_zero_right.comp heps_tendsto).congr fun k ↦ ?_
          dsimp only [Function.comp_def]
          have hm := closedLoopState_pertPolicy_mem f φ τ u pA (eps k) (x₀ ω) hωE (T - τ)
          have hz := rolloutPert_zero f φ τ u (x₀ ω) (T - τ)
          rw [Nat.add_sub_of_le hτ.le] at hm hz; rw [zero_add, hz]
          simp only [gEps, g₀, hm, sub_sub_sub_cancel_right]
        have hF_eq : (fun k ↦ F k ω) = fun k ↦
            2 * ⟪g₀ ω, (eps k)⁻¹ • (gEps (eps k) ω - g₀ ω)⟫ +
              eps k * ‖(eps k)⁻¹ • (gEps (eps k) ω - g₀ ω)‖ ^ 2 := by
          funext k; have hε_ne : eps k ≠ 0 := (heps_pos k).ne'
          simp only [F]; rw [hsq_diff, inner_smul_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (heps_pos k).le), mul_pow, inv_pow]
          field_simp [hε_ne]
        rw [hF_eq]
        have hlim_inner : Tendsto (fun k ↦ 2 * ⟪g₀ ω, (eps k)⁻¹ • (gEps (eps k) ω - g₀ ω)⟫)
            atTop (𝓝 (2 * ⟪g₀ ω, W ω⟫)) :=
          tendsto_const_nhds.mul ((continuous_const.inner continuous_id).tendsto _ |>.comp hslope)
        have hlim_rem : Tendsto (fun k ↦ eps k * ‖(eps k)⁻¹ • (gEps (eps k) ω - g₀ ω)‖ ^ 2)
            atTop (𝓝 0) := by
          have h1 : Tendsto eps atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp heps_tendsto).1
          have h2 : Tendsto (fun k ↦ ‖(eps k)⁻¹ • (gEps (eps k) ω - g₀ ω)‖ ^ 2)
              atTop (𝓝 (‖W ω‖ ^ 2)) := ((continuous_norm.pow 2).tendsto _).comp hslope
          simpa only [zero_mul] using h1.mul h2
        simpa only [Flim, Set.indicator_of_mem hωE, add_zero] using hlim_inner.add hlim_rem
      · have hzero : ∀ k, F k ω = Flim ω := fun k ↦ by
          simp only [F, gEps, g₀, Flim, Set.indicator_of_notMem hωE]
          have hn := closedLoopState_pertPolicy_notMem f φ τ u pA (eps k) (x₀ ω) hωE (T - τ)
          rw [Nat.add_sub_of_le hτ.le] at hn; rw [hn, sub_self, zero_div]
        simp_rw [hzero]; exact tendsto_const_nhds
  have hlim_nn : 0 ≤ ∫ ω, Flim ω ∂P :=
    ge_of_tendsto (tendsto_integral_of_dominated_convergence _ hF_meas
      ((hg₀_int.norm.const_mul (2 * K)).add (integrable_const (K ^ 2))) hF_bound hF_lim)
      (Eventually.of_forall fun k ↦ hcost_nonneg (eps k) ⟨heps_pos k, heps_le k⟩)
  let W_E : Ω → EuclideanSpace ℝ (Fin n) := E.indicator W
  have hWE_sm : StronglyMeasurable[stateComap f φ x₀ τ] W_E :=
    (((continuous_rolloutPert_and_deriv hf_diff hf_contX hf_contU hφ_diff hφ_cont u (T - τ)
      (Nat.add_sub_of_le hτ.le).le).2.comp (continuous_id.prodMk
        continuous_const)).stronglyMeasurable.comp_measurable
      (comap_measurable _)).indicator hE_comap
  have hinner_int : Integrable (fun ω ↦ ⟪g₀ ω, W_E ω⟫) P := by
    refine (hg₀_int.norm.const_mul K).mono'
      (hg₀_meas.stronglyMeasurable.inner (hWE_sm.mono hmτ_le)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    have hWE_bd : ‖W_E ω‖ ≤ K := by
      dsimp only [W_E]; by_cases hωE : ω ∈ E
      · rw [Set.indicator_of_mem hωE]
        exact hderiv_bd _ (hA_sub hωE) 0 (left_mem_Icc.mpr zero_le_one)
      · rw [Set.indicator_of_notMem hωE, norm_zero]; exact hK0
    rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hWE_bd (norm_nonneg _))
  have hint_eq : ∫ ω, ⟪g₀ ω, W_E ω⟫ ∂P = ∫ ω, ⟪P[g₀ | stateComap f φ x₀ τ] ω, W_E ω⟫ ∂P :=
    (integral_condExp hmτ_le).symm.trans (integral_congr_ae
      (condExp_bilin_of_stronglyMeasurable_right
        (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (m := stateComap f φ x₀ τ) hWE_sm hinner_int hg₀_int))
  rw [show ∫ ω, Flim ω ∂P = 2 * ∫ ω, ⟪g₀ ω, W_E ω⟫ ∂P from by
    rw [show Flim = fun ω ↦ 2 * ⟪g₀ ω, W_E ω⟫ from funext fun ω ↦ by
      by_cases hωE : ω ∈ E <;> simp [Flim, W_E, hωE], integral_const_mul], hint_eq] at hlim_nn
  have hcond_nn : 0 ≤ ∫ ω, ⟪P[g₀ | stateComap f φ x₀ τ] ω, W_E ω⟫ ∂P := by linarith
  have hset_eq : (fun ω ↦ ⟪P[g₀ | stateComap f φ x₀ τ] ω, W_E ω⟫) =
      E.indicator (fun ω ↦ ⟪(partialU (f τ) (closedLoopState f φ (x₀ ω) τ)
        (φ τ (closedLoopState f φ (x₀ ω) τ))).adjoint (adjointVar P T f x₀ tgt φ (τ + 1) ω),
        u - φ τ (closedLoopState f φ (x₀ ω) τ)⟫) := by
    funext ω; by_cases hωE : ω ∈ E
    · dsimp only [W_E]; rw [Set.indicator_of_mem hωE, Set.indicator_of_mem hωE]
      have hW_eq : W ω = forwardTransition
          (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) (τ + 1) T
          (partialU (f τ) (closedLoopState f φ (x₀ ω) τ) (φ τ (closedLoopState f φ (x₀ ω) τ))
            (u - φ τ (closedLoopState f φ (x₀ ω) τ))) := by
        dsimp only [W]; rw [show T - τ = (T - τ - 1) + 1 by omega, rolloutDeriv_zero,
          show τ + 1 + (T - τ - 1) = T by omega]
      rw [hW_eq, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.adjoint_inner_left]; congr 1
    · simp [W_E, hωE]
  rw [hset_eq, integral_indicator hE_meas] at hcond_nn; exact hcond_nn

private lemma pontryagin_control_inner_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    (hopt : IsOptimalPolicy P T U f x₀ tgt φ) {τ : ℕ} (hτ : τ < T)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ U) :
    ∀ᵐ ω ∂P, 0 ≤ ⟪(partialU (f τ) (closedLoopState f φ (x₀ ω) τ)
      (φ τ (closedLoopState f φ (x₀ ω) τ))).adjoint
        (adjointVar P T f x₀ tgt φ (τ + 1) ω),
      u - φ τ (closedLoopState f φ (x₀ ω) τ)⟫ := by
  classical
  let h : Ω → ℝ := fun ω ↦ ⟪(partialU (f τ) (closedLoopState f φ (x₀ ω) τ)
    (φ τ (closedLoopState f φ (x₀ ω) τ))).adjoint (adjointVar P T f x₀ tgt φ (τ + 1) ω),
    u - φ τ (closedLoopState f φ (x₀ ω) τ)⟫
  have hmτ_le : stateComap f φ x₀ τ ≤ ‹MeasurableSpace Ω› :=
    ((measurable_closedLoopState (t := τ)
      (fun s hs ↦ (hf_diff s (hs.trans hτ)).continuous.measurable)
      (fun s hs ↦ hopt.1.measurable (hs.trans hτ))).comp hx₀_meas).comap_le
  have hadjVar_sm : StronglyMeasurable[stateComap f φ x₀ τ]
      (adjointVar P T f x₀ tgt φ (τ + 1)) :=
    (continuous_fst.clm_apply (continuous_snd : Continuous (fun p :
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin n) ↦ p.2))).comp_stronglyMeasurable
      ((stronglyMeasurable_adjointTransition_stateComap (x₀ := x₀) hf_diff hf_contX hf_contU
        hφ_diff hφ_cont (Nat.le_succ τ)).prodMk stronglyMeasurable_condExp)
  have hh_sm : StronglyMeasurable[stateComap f φ x₀ τ] h :=
    ((continuous_fst.clm_apply (continuous_snd : Continuous (fun p :
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          EuclideanSpace ℝ (Fin n) ↦ p.2))).comp_stronglyMeasurable
      ((((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
        (F := EuclideanSpace ℝ (Fin n))).continuous.comp ((hf_contU τ hτ).comp
          (continuous_id.prodMk (hφ_diff τ hτ).continuous))).stronglyMeasurable.comp_measurable
            (comap_measurable _)).prodMk hadjVar_sm)).inner
      ((continuous_const.sub (hφ_diff τ hτ).continuous).stronglyMeasurable.comp_measurable
        (comap_measurable _))
  have hS_null : ∀ k : ℕ, P ({ω | closedLoopState f φ (x₀ ω) τ ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)} ∩ {ω | h ω < 0}) = 0 := fun k ↦ by
    let S : Set Ω := {ω | closedLoopState f φ (x₀ ω) τ ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)} ∩ {ω | h ω < 0}
    have hS_comap : MeasurableSet[stateComap f φ x₀ τ] S :=
      (measurableSet_closedBall.preimage (comap_measurable _)).inter
        (hh_sm.measurable measurableSet_Iio)
    obtain ⟨A', hA'_meas, hA'_eq⟩ := MeasurableSpace.measurableSet_comap.mp hS_comap
    have hpre_eq : (fun ω ↦ closedLoopState f φ (x₀ ω) τ) ⁻¹'
        (A' ∩ Metric.closedBall 0 (k : ℝ)) = S := by
      rw [Set.preimage_inter, hA'_eq]; ext ω
      simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h1⟩⟩
    have hint_nn : 0 ≤ ∫ ω in S, h ω ∂P := by
      rw [← hpre_eq]
      exact pontryagin_control_setIntegral_nonneg hU_conv hx₀_meas htgt_meas hf_diff hf_contX
        hf_contU hφ_diff hφ_cont hopt hτ hu (hA'_meas.inter measurableSet_closedBall)
        (Nat.cast_nonneg k) Set.inter_subset_right
    obtain ⟨K, _, hderiv_bd, _⟩ := exists_rolloutPert_lipschitz_bound hf_diff hf_contX hf_contU
      hφ_diff hφ_cont hτ.le u (k : ℝ) (Nat.cast_nonneg k)
    have hS_meas : MeasurableSet S := hmτ_le S hS_comap
    have h_intOn : IntegrableOn h S P := by
      refine ((integrable_condExp : Integrable P[fun ω' ↦ closedLoopState f φ (x₀ ω') T -
          tgt (x₀ ω') | stateComap f φ x₀ τ] P).norm.const_mul K).integrableOn.mono'
        ((hh_sm.mono hmτ_le).aestronglyMeasurable.restrict)
        (ae_restrict_of_forall_mem hS_meas fun ω hωS ↦ ?_)
      have hh_eq : h ω = ⟪P[fun ω' ↦ closedLoopState f φ (x₀ ω') T - tgt (x₀ ω') |
            stateComap f φ x₀ τ] ω,
          rolloutDeriv f φ τ u (closedLoopState f φ (x₀ ω) τ) 0 (T - τ)⟫ := by
        dsimp only [h]; rw [show T - τ = (T - τ - 1) + 1 by omega, rolloutDeriv_zero,
          show τ + 1 + (T - τ - 1) = T by omega, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.adjoint_inner_left]; rfl
      rw [hh_eq, Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right
          (hderiv_bd _ hωS.1 0 (left_mem_Icc.mpr zero_le_one)) (norm_nonneg _))
    have h_neg_int_eq : ∫ ω in S, (-h ω) ∂P = 0 := by
      have hle : 0 ≤ ∫ ω in S, (-h ω) ∂P :=
        setIntegral_nonneg hS_meas fun _ hωS ↦ neg_nonneg.mpr hωS.2.le
      rw [integral_neg] at hle ⊢; linarith
    have hae_false : (P.restrict S) Set.univ = 0 := by
      simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using
        show ∀ᵐ ω ∂(P.restrict S), False by
          filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
            (ae_restrict_of_forall_mem hS_meas fun _ hωS ↦ neg_nonneg.mpr hωS.2.le)
            h_intOn.neg).mp h_neg_int_eq, ae_restrict_mem hS_meas] with ω h0 hωS
          exact hωS.2.ne (neg_eq_zero.mp h0)
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hae_false; exact hae_false
  have hunion : {ω | h ω < 0} = ⋃ k : ℕ,
      ({ω | closedLoopState f φ (x₀ ω) τ ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)} ∩ {ω | h ω < 0}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right]
    exact ⟨fun hlt ↦ let ⟨k, hk⟩ := exists_nat_ge ‖closedLoopState f φ (x₀ ω) τ‖; ⟨k, hk, hlt⟩,
      fun ⟨_, _, hlt⟩ ↦ hlt⟩
  rw [ae_iff]; convert (by rw [hunion]; exact measure_iUnion_null hS_null : P {ω | h ω < 0} = 0)
    using 2; ext ω; simp only [h, not_le]

/-- First-order control optimality condition in convex normal-cone form: for every optimal
Markov policy `φ` and `t < T`, `0 ∈ {(∂_u f_t(x_t^φ, φ_t(x_t^φ)))* p_{t+1}} + N_U(φ_t(x_t^φ))`
almost surely, proved via compactly localized control perturbations without linear growth or
uniform continuity of partial derivatives. -/
theorem pontryagin_control_normalCone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    (hopt : IsOptimalPolicy P T U f x₀ tgt φ) :
    ∀ t < T, ∀ᵐ ω ∂P,
      (0 : EuclideanSpace ℝ (Fin m)) ∈
        {(partialU (f t) (closedLoopState f φ (x₀ ω) t)
          (φ t (closedLoopState f φ (x₀ ω) t))).adjoint
            (adjointVar P T f x₀ tgt φ (t + 1) ω)} +
          VariationalAnalysis.convexNormalCone U (φ t (closedLoopState f φ (x₀ ω) t)) := by
  intro t ht
  obtain ⟨D, hD_count, hD_sub, hU_sub_clos⟩ := TopologicalSpace.exists_countable_dense_subset U
  filter_upwards [(ae_ball_iff hD_count).mpr fun u hu ↦
    pontryagin_control_inner_nonneg hU_conv hx₀_meas htgt_meas hf_diff hf_contX hf_contU
      hφ_diff hφ_cont hopt ht (hD_sub hu)] with ω hω
  set v := (partialU (f t) (closedLoopState f φ (x₀ ω) t)
    (φ t (closedLoopState f φ (x₀ ω) t))).adjoint (adjointVar P T f x₀ tgt φ (t + 1) ω)
  refine Set.mem_add.mpr ⟨v, Set.mem_singleton v, -v, ⟨hopt.1.mem ht _, fun u hu ↦ ?_⟩,
    add_neg_cancel v⟩
  rw [inner_neg_left, neg_nonpos]
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp (hU_sub_clos hu)
  exact ge_of_tendsto ((continuous_const.inner (continuous_id.sub continuous_const)).tendsto u
    |>.comp hseq_lim) (Eventually.of_forall fun k ↦ hω (seq k) (hseq_mem k))

/-- Unconstrained specialization of the control optimality condition: when `U = Set.univ`,
`(∂_u f_t(x_t^φ, φ_t(x_t^φ)))* p_{t+1} = 0` almost surely for all `t < T`. -/
theorem pontryagin_unconstrained_corollary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    (hopt : IsOptimalPolicy P T Set.univ f x₀ tgt φ) :
    ∀ t < T, ∀ᵐ ω ∂P,
      (partialU (f t) (closedLoopState f φ (x₀ ω) t)
        (φ t (closedLoopState f φ (x₀ ω) t))).adjoint
          (adjointVar P T f x₀ tgt φ (t + 1) ω) = 0 := by
  intro t ht
  filter_upwards [pontryagin_control_normalCone convex_univ hx₀_meas htgt_meas hf_diff hf_contX
    hf_contU hφ_diff hφ_cont hopt t ht] with ω hω
  rw [VariationalAnalysis.convexNormalCone_univ, Set.singleton_add_singleton, add_zero,
    Set.mem_singleton_iff] at hω; exact hω.symm

/-- Policy-Jacobian orthogonality along an optimal policy:
`(Dφ_t(x_t^φ))* (∂_u f_t(x_t^φ, φ_t(x_t^φ)))* p_{t+1} = 0` almost surely for all `t < T`. -/
theorem adjoint_orthogonal_policy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    (hopt : IsOptimalPolicy P T U f x₀ tgt φ) :
    ∀ t < T, ∀ᵐ ω ∂P,
      (fderiv ℝ (φ t) (closedLoopState f φ (x₀ ω) t)).adjoint
        ((partialU (f t) (closedLoopState f φ (x₀ ω) t)
          (φ t (closedLoopState f φ (x₀ ω) t))).adjoint
            (adjointVar P T f x₀ tgt φ (t + 1) ω)) = 0 := by
  intro t ht
  filter_upwards [pontryagin_control_normalCone hU_conv hx₀_meas htgt_meas hf_diff hf_contX
    hf_contU hφ_diff hφ_cont hopt t ht] with ω hω
  set x := closedLoopState f φ (x₀ ω) t
  set v := (partialU (f t) x (φ t x)).adjoint (adjointVar P T f x₀ tgt φ (t + 1) ω)
  obtain ⟨_, hv_eq, w, hw, hsum⟩ := Set.mem_add.mp hω
  rw [Set.mem_singleton_iff] at hv_eq; subst hv_eq
  rw [eq_neg_of_add_eq_zero_right hsum, VariationalAnalysis.mem_convexNormalCone_iff] at hw
  have hdir : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪v, fderiv ℝ (φ t) x z⟫ := fun z ↦ by
    have harg : HasDerivAt (fun e : ℝ ↦ x + e • z) z 0 := by
      convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const z) using 1 <;>
        [funext e; simp]
      rfl
    have hcurve : HasDerivAt (fun e : ℝ ↦ φ t (x + e • z)) (fderiv ℝ (φ t) x z) 0 :=
      (by simpa only [zero_smul, add_zero] using (hφ_diff t ht x).hasFDerivAt :
        HasFDerivAt (φ t) (fderiv ℝ (φ t) x) (x + (0 : ℝ) • z)).comp_hasDerivAt 0 harg
    have hslope : Tendsto (fun e : ℝ ↦ e⁻¹ • (φ t (x + e • z) - φ t x))
        (𝓝[>] 0) (𝓝 (fderiv ℝ (φ t) x z)) := by
      simpa only [zero_add, zero_smul, add_zero] using hcurve.tendsto_slope_zero_right
    refine ge_of_tendsto ((continuous_const.inner continuous_id).tendsto _ |>.comp hslope) ?_
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    have h1 := hw.2 (φ t (x + e • z)) (hopt.1.mem ht (x + e • z))
    rw [inner_neg_left, neg_nonpos] at h1
    change 0 ≤ ⟪v, e⁻¹ • (φ t (x + e • z) - φ t x)⟫
    rw [inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr he.le) h1
  have hneg_norm : 0 ≤ -‖(fderiv ℝ (φ t) x).adjoint v‖ ^ 2 := by
    have h1 := hdir (-((fderiv ℝ (φ t) x).adjoint v))
    rwa [← ContinuousLinearMap.adjoint_inner_left, inner_neg_right,
      real_inner_self_eq_norm_sq] at h1
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖(fderiv ℝ (φ t) x).adjoint v‖]))

end NormalConeCondition

/-! ### Adjoint Recurrence, Integrability, and Repaired Pontryagin Principle -/

section AdjointRecurrence

/-- Conditional adjoint recurrence under explicit integrability of `adjointVar ... t`:
for `t ∈ [1, T)`, `E[p_t | x_t] = (∂_x f_t(x_t, φ_t(x_t)))* p_{t+1}` almost surely. -/
theorem pontryagin_adjoint_recurrence_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    (hopt : IsOptimalPolicy P T U f x₀ tgt φ) {t : ℕ} (ht : t ∈ Set.Ico 1 T)
    (hint : Integrable (adjointVar P T f x₀ tgt φ t) P) :
    ∀ᵐ ω ∂P,
      P[adjointVar P T f x₀ tgt φ t |
        MeasurableSpace.comap (fun ω' ↦ closedLoopState f φ (x₀ ω') t) inferInstance] ω =
        (partialX (f t) (closedLoopState f φ (x₀ ω) t)
          (φ t (closedLoopState f φ (x₀ ω) t))).adjoint
            (adjointVar P T f x₀ tgt φ (t + 1) ω) := by
  have ht1 : 1 ≤ t := ht.1; have htT : t < T := ht.2
  have hmPrev_le : stateComap f φ x₀ (t - 1) ≤ ‹MeasurableSpace Ω› :=
    ((measurable_closedLoopState (t := t - 1)
      (fun s hs ↦ (hf_diff s (by omega)).continuous.measurable)
      (fun s hs ↦ hopt.1.measurable (by omega))).comp hx₀_meas).comap_le
  have hmCurr_le_prev : stateComap f φ x₀ t ≤ stateComap f φ x₀ (t - 1) := by
    refine (show @Measurable Ω _ (stateComap f φ x₀ (t - 1)) _
      (fun ω ↦ closedLoopState f φ (x₀ ω) t) from by
        rw [show (fun ω ↦ closedLoopState f φ (x₀ ω) t) = fun ω ↦ f (t - 1) (closedLoopState f φ
          (x₀ ω) (t - 1)) (φ (t - 1) (closedLoopState f φ (x₀ ω) (t - 1))) from funext fun ω ↦ by
            conv_lhs => rw [← Nat.sub_add_cancel ht1, closedLoopState_succ]]
        exact ((hf_diff (t - 1) (by omega)).continuous.measurable.comp (measurable_id.prodMk
          (hφ_diff (t - 1) (by omega)).continuous.measurable)).comp (comap_measurable _)).comap_le
  let B : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.id ℝ _
  have hpull := condExp_bilin_of_stronglyMeasurable_left B (m := stateComap f φ x₀ t)
    (stronglyMeasurable_adjointTransition_stateComap (x₀ := x₀) hf_diff hf_contX hf_contU
      hφ_diff hφ_cont (le_refl t)) hint integrable_condExp
  have htower := condExp_condExp_of_le (μ := P)
    (f := fun ω' ↦ closedLoopState f φ (x₀ ω') T - tgt (x₀ ω')) hmCurr_le_prev hmPrev_le
  have horth := adjoint_orthogonal_policy hU_conv hx₀_meas htgt_meas hf_diff hf_contX hf_contU
    hφ_diff hφ_cont hopt t htT
  filter_upwards [hpull, htower, horth] with ω h1 h2 h3
  change P[fun ω ↦ (B (adjointTransition (fun s ↦ closedLoopDeriv (f s) (φ s)
    (closedLoopState f φ (x₀ ω) s)) t T)) (P[fun ω' ↦ closedLoopState f φ (x₀ ω') T -
      tgt (x₀ ω') | stateComap f φ x₀ (t - 1)] ω) | stateComap f φ x₀ t] ω = _
  rw [h1]; dsimp only [B, ContinuousLinearMap.id_apply]
  rw [h2, adjointTransition_succ_left _ htT, ContinuousLinearMap.comp_apply]
  change (partialX (f t) (closedLoopState f φ (x₀ ω) t) (φ t (closedLoopState f φ (x₀ ω) t)) +
    (partialU (f t) (closedLoopState f φ (x₀ ω) t) (φ t (closedLoopState f φ (x₀ ω) t))).comp
      (fderiv ℝ (φ t) (closedLoopState f φ (x₀ ω) t))).adjoint
        (adjointVar P T f x₀ tgt φ (t + 1) ω) = _
  rw [map_add, ContinuousLinearMap.adjoint_comp, add_apply, ContinuousLinearMap.comp_apply,
    h3, add_zero]

private lemma measurable_adjointTransition_comp {T n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hφ_meas : ∀ t < T, Measurable (φ t)) {Ω : Type*} [MeasurableSpace Ω]
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} (hx₀_meas : Measurable x₀) (t : ℕ) :
    Measurable (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t T) := by
  have hfwd : ∀ k ≤ T, Measurable (fun ω ↦ forwardTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t k) := by
    intro k hk; induction k with
    | zero => simp_rw [forwardTransition_of_le _ (Nat.zero_le t)]; exact measurable_const
    | succ k ih =>
      by_cases htk : t ≤ k
      · simp_rw [forwardTransition_succ_right _ htk]
        have hxk := (measurable_closedLoopState (t := k) (fun s hs ↦ (hf_diff s
          (hs.trans hk)).continuous.measurable) (fun s hs ↦ hφ_meas s (hs.trans hk))).comp hx₀_meas
        have hd := measurable_closedLoopDeriv (measurable_partialX_of_differentiable (hf_diff k hk))
          (measurable_partialU_of_differentiable (hf_diff k hk)) (hφ_meas k hk)
        exact (continuous_fst.clm_comp (continuous_snd : Continuous (fun p :
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
              (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦
            p.2))).measurable.comp ((hd.comp hxk).prodMk (ih (Nat.le_of_succ_le hk)))
      · simp_rw [forwardTransition_of_le _ (not_le.mp htk)]; exact measurable_const
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
    (F := EuclideanSpace ℝ (Fin n))).continuous.measurable.comp (hfwd T le_rfl)

/-- Integrability of `adjointVar ... t` whenever `closedLoopDeriv (f s) (φ s)` is uniformly
norm-bounded on `s < T` and `steeringCost` is finite. -/
theorem integrable_adjointVar_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hφ_meas : ∀ t < T, Measurable (φ t)) (hcost : steeringCost P T f x₀ tgt φ < ⊤)
    {C : ℝ} (hq_bdd : ∀ s < T, ∀ x, ‖closedLoopDeriv (f s) (φ s) x‖ ≤ C)
    {t : ℕ} (ht : t ≤ T) :
    Integrable (adjointVar P T f x₀ tgt φ t) P := by
  let g₀ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)
  have hg₀_meas : Measurable g₀ :=
    ((measurable_closedLoopState (t := T) (fun s hs ↦ (hf_diff s hs).continuous.measurable)
      hφ_meas).comp hx₀_meas).sub (htgt_meas.comp hx₀_meas)
  have hcond_memLp : MemLp (P[g₀ | stateComap f φ x₀ (t - 1)]) 2 P :=
    ((steeringCost_lt_top_iff_memLp hg₀_meas.aestronglyMeasurable).mp hcost).condExp one_le_two
  have hmPrev_le : stateComap f φ x₀ (t - 1) ≤ ‹MeasurableSpace Ω› :=
    ((measurable_closedLoopState (t := t - 1)
      (fun s hs ↦ (hf_diff s (by omega)).continuous.measurable)
      (fun s hs ↦ hφ_meas s (by omega))).comp hx₀_meas).comap_le
  have hadjVar_meas : Measurable (adjointVar P T f x₀ tgt φ t) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      ((measurable_adjointTransition_comp hf_diff hφ_meas hx₀_meas t).prodMk
        ((stronglyMeasurable_condExp : StronglyMeasurable[stateComap f φ x₀ (t - 1)]
          (P[g₀ | stateComap f φ x₀ (t - 1)])).mono hmPrev_le).measurable)
  refine ((hcond_memLp.norm.const_mul ((max C 0) ^ (T - t))).mono'
    hadjVar_meas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)).integrable one_le_two
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [adjointTransition_def, ContinuousLinearMap.adjoint.norm_map]
  exact forwardTransition_norm_le (le_max_right C 0)
    (fun s _ hsT ↦ (hq_bdd s hsT _).trans (le_max_left C 0))

private lemma closedLoopDeriv_bound_of_partial_bdd {T n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf_bddX : ∀ t < T, ∃ C : ℝ, ∀ x u, ‖partialX (f t) x u‖ ≤ C)
    (hf_bddU : ∀ t < T, ∃ C : ℝ, ∀ x u, ‖partialU (f t) x u‖ ≤ C)
    (hφ_bdd : ∀ t < T, ∃ C : ℝ, ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ C) :
    ∃ C : ℝ, ∀ s < T, ∀ x, ‖closedLoopDeriv (f s) (φ s) x‖ ≤ C := by
  induction T with
  | zero => exact ⟨0, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨C₀, hC₀⟩ := ih (fun t ht ↦ hf_bddX t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hf_bddU t (Nat.lt_succ_of_lt ht)) (fun t ht ↦ hφ_bdd t (Nat.lt_succ_of_lt ht))
    obtain ⟨CX, hCX⟩ := hf_bddX k (Nat.lt_succ_self k)
    obtain ⟨CU, hCU⟩ := hf_bddU k (Nat.lt_succ_self k)
    obtain ⟨Cφ, hCφ⟩ := hφ_bdd k (Nat.lt_succ_self k)
    refine ⟨max C₀ (CX + max CU 0 * max Cφ 0), fun s hs x ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hsk | rfl
    · exact (hC₀ s hsk x).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right C₀ _); rw [closedLoopDeriv_def]
      refine (norm_add_le _ _).trans (add_le_add (hCX x (φ s x)) ?_)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        ((hCU x (φ s x)).trans (le_max_left _ _)) ((hCφ x).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))

/-- Repaired discrete-time stochastic Pontryagin principle under uniform boundedness of
partial derivatives of `f_t` and `φ_t`: terminal identity, backward conditional adjoint recurrence,
and control normal-cone optimality all hold almost surely. -/
theorem pontryagin_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T n m : ℕ} (hT : 0 < T)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt) (htgt_memLp : MemLp tgt 2 (P.map x₀))
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hf_bddX : ∀ t < T, ∃ C : ℝ, ∀ x u, ‖partialX (f t) x u‖ ≤ C)
    (hf_bddU : ∀ t < T, ∃ C : ℝ, ∀ x u, ‖partialU (f t) x u‖ ≤ C)
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    (hφ_bdd : ∀ t < T, ∃ C : ℝ, ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ C)
    (hopt : IsOptimalPolicy P T U f x₀ tgt φ) :
    (∀ᵐ ω ∂P, adjointVar P T f x₀ tgt φ T ω =
      closedLoopState f φ (x₀ ω) T -
        P[fun ω' ↦ tgt (x₀ ω') |
          MeasurableSpace.comap (fun ω' ↦ closedLoopState f φ (x₀ ω') (T - 1))
            inferInstance] ω) ∧
    (∀ t ∈ Set.Ico 1 T, ∀ᵐ ω ∂P,
      P[adjointVar P T f x₀ tgt φ t |
        MeasurableSpace.comap (fun ω' ↦ closedLoopState f φ (x₀ ω') t) inferInstance] ω =
        (partialX (f t) (closedLoopState f φ (x₀ ω) t)
          (φ t (closedLoopState f φ (x₀ ω) t))).adjoint
            (adjointVar P T f x₀ tgt φ (t + 1) ω)) ∧
    (∀ t < T, ∀ᵐ ω ∂P,
      (0 : EuclideanSpace ℝ (Fin m)) ∈
        {(partialU (f t) (closedLoopState f φ (x₀ ω) t)
          (φ t (closedLoopState f φ (x₀ ω) t))).adjoint
            (adjointVar P T f x₀ tgt φ (t + 1) ω)} +
          VariationalAnalysis.convexNormalCone U (φ t (closedLoopState f φ (x₀ ω) t))) := by
  obtain ⟨C, hq_bdd⟩ := closedLoopDeriv_bound_of_partial_bdd hf_bddX hf_bddU hφ_bdd
  refine ⟨adjoint_terminal_ae hT hx₀_meas htgt_meas htgt_memLp
      (fun t ht ↦ (hf_diff t ht).continuous.measurable) hopt.1 hopt.2.1,
    fun t ht ↦ pontryagin_adjoint_recurrence_of_integrable hU_conv hx₀_meas htgt_meas
      hf_diff hf_contX hf_contU hφ_diff hφ_cont hopt ht
      (integrable_adjointVar_of_bdd hx₀_meas htgt_meas hf_diff
        (fun s hs ↦ hopt.1.measurable hs) hopt.2.1 hq_bdd ht.2.le),
    pontryagin_control_normalCone hU_conv hx₀_meas htgt_meas hf_diff hf_contX hf_contU
      hφ_diff hφ_cont hopt⟩

end AdjointRecurrence

/-! ### Non-Degenerate Concrete Witness -/

section Witness

/-- Concrete non-degenerate `T = 2, n = 2, m = 1` witness verifying all hypotheses of
`pontryagin_of_bdd` with `U = {u | |u 0| ≤ 1}`, nonlinear dynamics `f₀, f₁`, non-Dirac probability
measure `P`, and explicit optimal policy `φ 0 _ = 0`, `φ 1 _ = basisFun 0`. -/
theorem exists_nontrivial_pontryagin_witness :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (x₀ tgt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (φ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)),
      let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | |u 0| ≤ 1}
      IsProbabilityMeasure P ∧ (∀ a, P ≠ Measure.dirac a) ∧ Convex ℝ U ∧
      Measurable x₀ ∧ Measurable tgt ∧ MemLp tgt 2 (P.map x₀) ∧
      (∀ t < 2, Differentiable ℝ (Function.uncurry (f t))) ∧
      (∀ t < 2, Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
        partialX (f t) p.1 p.2)) ∧
      (∀ t < 2, Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
        partialU (f t) p.1 p.2)) ∧
      (∀ t < 2, ∃ C : ℝ, ∀ x u, ‖partialX (f t) x u‖ ≤ C) ∧
      (∀ t < 2, ∃ C : ℝ, ∀ x u, ‖partialU (f t) x u‖ ≤ C) ∧
      (∀ t < 2, Differentiable ℝ (φ t)) ∧
      (∀ t < 2, Continuous (fderiv ℝ (φ t))) ∧
      (∀ t < 2, ∃ C : ℝ, ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ C) ∧
      IsOptimalPolicy P 2 U f x₀ tgt φ ∧
      φ 0 = (fun _ ↦ 0) ∧ φ 1 = (fun _ ↦ EuclideanSpace.basisFun (Fin 1) ℝ 0) := by
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0; let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let b0 := EuclideanSpace.basisFun (Fin 1) ℝ 0; let c0 := innerSL ℝ e0; let c1 := innerSL ℝ e1
  let cu := innerSL ℝ b0
  have hc0 (x) : c0 x = x 0 := EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0
  have hc1 (x) : c1 x = x 1 := EuclideanSpace.basisFun_inner (Fin 2) ℝ x 1
  have hcu (u) : cu u = u 0 := EuclideanSpace.basisFun_inner (Fin 1) ℝ u 0
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | |u 0| ≤ 1}
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac e0
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun t x u ↦ match t with
      | 0 => Real.sin (c0 x) • e0 + Real.sin (cu u) • e1
      | 1 => (Real.sin (c0 x) + cu u) • e0 + c1 x • e1 | _ + 2 => 0
  let tgt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ (Real.sin (Real.sin (c0 x)) + 2) • e0
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun t _ ↦ if t = 1 then b0 else 0
  refine ⟨P, id, tgt, f, φ, ?_⟩; dsimp only
  have hprob : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hne : ∀ a, P ≠ Measure.dirac a := fun a h ↦ by
    have hdir : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → (Measure.dirac z) {0} = 0 := fun z hz ↦ by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton 0),
        Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hz)]
    have h0 : (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) {0} = 1 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton 0),
        Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply]
    have hP0 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ {0}) h
    simp only [P, add_apply, smul_apply, smul_eq_mul, h0, hdir e0 (fun h0 ↦ by
      simpa [e0] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0), mul_one, mul_zero,
      add_zero] at hP0
    by_cases ha : a = 0 <;>
      [rw [ha, h0] at hP0; rw [hdir a ha] at hP0] <;> exact absurd hP0 (by norm_num)
  have hU : Convex ℝ U := convex_iff_add_mem.mpr fun u hu v hv a b ha hb hab ↦ by
    change |u 0| ≤ 1 at hu; change |v 0| ≤ 1 at hv; change |(a • u + b • v) 0| ≤ 1
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    calc |a * u 0 + b * v 0| ≤ a * |u 0| + b * |v 0| := (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ ≤ 1 := by nlinarith
  have htgt_cont : Continuous tgt :=
    ((Real.continuous_sin.comp (Real.continuous_sin.comp c0.continuous)).add
      continuous_const).smul continuous_const
  have htgt_mem : MemLp tgt 2 (P.map id) := by
    rw [Measure.map_id]; refine (memLp_const (3 * ‖e0‖)).mono'
      htgt_cont.measurable.aestronglyMeasurable (ae_of_all P fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    linarith [abs_add_le (Real.sin (Real.sin (c0 x))) 2, Real.abs_sin_le_one (Real.sin (c0 x))]
  have hpX0 (x) (u) : partialX (f 0) x u = (Real.cos (c0 x) • c0).smulRight e0 :=
    ((((Real.hasDerivAt_sin (c0 x)).comp_hasFDerivAt x c0.hasFDerivAt).smul_const e0).add_const
      (Real.sin (cu u) • e1)).fderiv
  have hpU0 (x) (u) : partialU (f 0) x u = (Real.cos (cu u) • cu).smulRight e1 :=
    ((((Real.hasDerivAt_sin (cu u)).comp_hasFDerivAt u cu.hasFDerivAt).smul_const e1).const_add
      (Real.sin (c0 x) • e0)).fderiv
  have hpX1 (x) (u) : partialX (f 1) x u = (Real.cos (c0 x) • c0).smulRight e0 + c1.smulRight e1 :=
    (((((Real.hasDerivAt_sin (c0 x)).comp_hasFDerivAt x c0.hasFDerivAt).add_const
      (cu u)).smul_const e0).add (c1.hasFDerivAt.smul_const e1)).fderiv
  have hpU1 (x) (u) : partialU (f 1) x u = cu.smulRight e0 :=
    (((cu.hasFDerivAt.const_add (Real.sin (c0 x))).smul_const e0).add_const (c1 x • e1)).fderiv
  have hsmCont : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      {g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → StrongDual ℝ E},
      Continuous g → ∀ v : EuclideanSpace ℝ (Fin 2), Continuous (fun p ↦ (g p).smulRight v) :=
    fun E _ _ _ hg v ↦ ((ContinuousLinearMap.smulRightL ℝ E
      (EuclideanSpace ℝ (Fin 2))).continuous.comp hg).clm_apply continuous_const
  have hf_diff : ∀ t < 2, Differentiable ℝ (Function.uncurry (f t)) := fun t ht ↦ by
    rcases t with _ | _ | _
    · exact ((Real.differentiable_sin.comp (c0.differentiable.comp differentiable_fst)).smul_const
        e0).add ((Real.differentiable_sin.comp (cu.differentiable.comp
          differentiable_snd)).smul_const e1)
    · exact (((Real.differentiable_sin.comp (c0.differentiable.comp differentiable_fst)).add
        (cu.differentiable.comp differentiable_snd)).smul_const e0).add
        ((c1.differentiable.comp differentiable_fst).smul_const e1)
    · omega
  have hf_cX : ∀ t < 2, Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      partialX (f t) p.1 p.2) := fun t ht ↦ by
    rcases t with _ | _ | _
    · simp_rw [hpX0]; exact hsmCont (EuclideanSpace ℝ (Fin 2))
        ((Real.continuous_cos.comp (c0.continuous.comp continuous_fst)).smul continuous_const) e0
    · simp_rw [show ∀ x u, partialX (f (0 + 1)) x u =
          (Real.cos (c0 x) • c0).smulRight e0 + c1.smulRight e1 from hpX1]
      exact (hsmCont (EuclideanSpace ℝ (Fin 2)) ((Real.continuous_cos.comp
        (c0.continuous.comp continuous_fst)).smul continuous_const) e0).add continuous_const
    · omega
  have hf_cU : ∀ t < 2, Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      partialU (f t) p.1 p.2) := fun t ht ↦ by
    rcases t with _ | _ | _
    · simp_rw [hpU0]; exact hsmCont (EuclideanSpace ℝ (Fin 1))
        ((Real.continuous_cos.comp (cu.continuous.comp continuous_snd)).smul continuous_const) e1
    · simp_rw [show ∀ x u, partialU (f (0 + 1)) x u = cu.smulRight e0 from hpU1]
      exact continuous_const
    · omega
  have hcos : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] ℝ)
      (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ), ‖(Real.cos s • L).smulRight v‖ ≤ ‖L‖ * ‖v‖ :=
    fun L v s ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) (norm_nonneg _)
  have hf_bX : ∀ t < 2, ∃ C : ℝ, ∀ x u, ‖partialX (f t) x u‖ ≤ C := fun t ht ↦ by
    rcases t with _ | _ | _ <;> [exact ⟨‖c0‖ * ‖e0‖, fun x u ↦ by rw [hpX0]; exact hcos c0 e0 _⟩;
      exact ⟨‖c0‖ * ‖e0‖ + ‖c1.smulRight e1‖, fun x u ↦ by
        rw [show partialX (f (0 + 1)) x u = (Real.cos (c0 x) • c0).smulRight e0 +
          c1.smulRight e1 from hpX1 x u]
        exact (norm_add_le _ _).trans (add_le_add (hcos c0 e0 _) le_rfl)⟩; omega]
  have hf_bU : ∀ t < 2, ∃ C : ℝ, ∀ x u, ‖partialU (f t) x u‖ ≤ C := fun t ht ↦ by
    rcases t with _ | _ | _ <;> [exact ⟨‖cu‖ * ‖e1‖, fun x u ↦ by rw [hpU0]; exact hcos cu e1 _⟩;
      exact ⟨‖cu.smulRight e0‖, fun x u ↦ by
        rw [show partialU (f (0 + 1)) x u = cu.smulRight e0 from hpU1 x u]⟩; omega]
  have hb00 : b0 0 = 1 := by simp [b0, EuclideanSpace.basisFun_apply]
  have hφ_pol : IsMarkovPolicy 2 U φ := fun t ht ↦ ⟨measurable_const, fun x ↦ by
    rcases t with _ | _ | _ <;> [simp [U, φ]; simp [U, φ, hb00]; omega]⟩
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0
  have hres_φ : ∀ x, closedLoopState f φ x 2 - tgt x = (-1 : ℝ) • e0 := fun x ↦ by
    have hx1 : closedLoopState f φ x 1 = Real.sin (c0 x) • e0 := by
      simp [closedLoopState_succ, f, φ, hcu]
    rw [closedLoopState_succ, hx1]
    simp [f, φ, hc0, hc1, hcu, hb00, e0, e1, tgt, EuclideanSpace.basisFun_apply]; module
  have hcost_φ : steeringCost P 2 f id tgt φ < ⊤ := by
    rw [steeringCost_def]; refine ENNReal.mul_lt_top (by norm_num) ?_
    rw [show (fun ω ↦ (‖closedLoopState f φ (id ω) 2 - tgt (id ω)‖ₑ) ^ (2 : ℕ)) = fun _ ↦ 1 from
      funext fun ω ↦ by rw [id_eq, hres_φ ω, ← ofReal_norm, norm_smul, norm_neg, norm_one,
        he0_norm, mul_one, ENNReal.ofReal_one, one_pow], lintegral_const, measure_univ, mul_one]
    exact ENNReal.one_lt_top
  have hopt_φ : ∀ ψ, IsMarkovPolicy 2 U ψ →
      steeringCost P 2 f id tgt φ ≤ steeringCost P 2 f id tgt ψ := fun ψ hψ ↦ by
    rw [steeringCost_def, steeringCost_def]
    refine mul_le_mul_of_nonneg_left (lintegral_mono fun x ↦ ?_) (by positivity)
    let x₁ := closedLoopState f ψ x 1
    have hx₁0 : x₁ 0 = Real.sin (c0 x) := by
      simp [x₁, closedLoopState_succ, f, e0, e1, EuclideanSpace.basisFun_apply]
    have hcoord0 : (closedLoopState f ψ x 2 - tgt x) 0 = (ψ 1 x₁) 0 - 2 := by
      have hx2 : closedLoopState f ψ x 2 = (Real.sin (c0 x₁) + cu (ψ 1 x₁)) • e0 + c1 x₁ • e1 := rfl
      rw [PiLp.sub_apply, hx2, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, hc0, hx₁0, hcu]; simp [tgt, e0, e1, EuclideanSpace.basisFun_apply]
    have hψ1 : (ψ 1 x₁) 0 ≤ 1 := (abs_le.mp (hψ.mem (by omega) x₁)).2
    have hsq1 : (1 : ℝ) ≤ ((closedLoopState f ψ x 2 - tgt x) 0) ^ 2 := by rw [hcoord0]; nlinarith
    have hsq_le :
        ‖closedLoopState f φ x 2 - tgt x‖ ^ 2 ≤ ‖closedLoopState f ψ x 2 - tgt x‖ ^ 2 := by
      rw [hres_φ x, norm_smul, norm_neg, norm_one, he0_norm, mul_one, one_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      linarith [sq_nonneg ((closedLoopState f ψ x 2 - tgt x) 1)]
    refine pow_le_pow_left' ?_ 2; rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le)
  have hfderiv0 : ∀ t, fderiv ℝ (φ t) = 0 := fun t ↦ funext fun x ↦ by
    change fderiv ℝ (fun _ ↦ if t = 1 then b0 else 0) x = 0; exact fderiv_const_apply _
  refine ⟨hprob, hne, hU, measurable_id, htgt_cont.measurable, htgt_mem, hf_diff, hf_cX, hf_cU,
    hf_bX, hf_bU, fun _ _ ↦ differentiable_const _, fun t _ ↦ by rw [hfderiv0 t]; exact
      continuous_const, fun t _ ↦ ⟨0, fun x ↦ by rw [hfderiv0 t]; simp⟩,
    ⟨hφ_pol, hcost_φ, hopt_φ⟩, rfl, rfl⟩
end Witness

end Papers.arxiv_2508_21026
