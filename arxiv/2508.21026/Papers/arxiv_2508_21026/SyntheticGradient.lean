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

public import Papers.arxiv_2508_21026.Pontryagin
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Basic

/-!
# Synthetic Gradient and Projected Gradient Descent for Distribution Steering

This module formalizes the conditional adjoint function, the synthetic gradient, pointwise policy
projection onto closed convex control sets, and the projected synthetic gradient descent iteration
from Section 2.3 of Corella and González-Sánchez (arXiv:2508.21026).

## Main declarations

- `Papers.arxiv_2508_21026.condAdjointFun`: conditional expectation function
  $\lambda_t^\varphi(x)$ of the backward-weighted terminal residual given $x_{t-1}^\varphi = x$,
  with `stronglyMeasurable_condAdjointFun`, `measurable_condAdjointFun`,
  `condAdjointFun_horizon_one_ae`, `adjointVar_ae_eq_condAdjointFun_prev`, and
  `integrable_weightedResidual_of_bdd`.
- `Papers.arxiv_2508_21026.syntheticGradient`: synthetic policy gradient
  $[\nabla \mathcal{J}(\varphi)]_t(x) = (\partial_u f_t(x, \varphi_t(x)))^*
  \lambda_{t+1}^\varphi(x)$, with `measurable_syntheticGradient`,
  `syntheticGradient_ae_eq_adjoint`, `syntheticGradient_optimal_normalCone`, and
  `syntheticGradient_unconstrained_ae_of_optimal`.
- `Papers.arxiv_2508_21026.projectPolicy`,
  `Papers.arxiv_2508_21026.syntheticGradientStep`,
  `Papers.arxiv_2508_21026.projectedGradientDescent`: pointwise Euclidean projection onto a
  closed convex control set $U$ (`continuous_nearestPointProj_of_isClosed_convex`,
  `measurable_nearestPointProj_of_isClosed_convex`, `isMarkovPolicy_projectPolicy`,
  `projectPolicy_eq_self_of_isMarkovPolicy`), one-step projected synthetic gradient update,
  recursive descent sequence, policy invariance (`isMarkovPolicy_syntheticGradientStep`,
  `isMarkovPolicy_projectedGradientDescent`), and fixed-point optimality equivalence
  (`syntheticGradientStep_fixed_iff_normalCone`, `syntheticGradientStep_fixed_ae_of_optimal`,
  `syntheticGradientStep_fixed_ae_of_optimal_of_bdd`).
- `Papers.arxiv_2508_21026.not_adjointVar_ae_eq_condAdjointFun_curr_exists`,
  `Papers.arxiv_2508_21026.exists_nontrivial_syntheticGradient_witness`: concrete `T = 1`
  boundary-active counterexample and witness.

## Source correspondence

- Section 2.3 (conditional adjoint function $\lambda_t^\varphi$): `condAdjointFun`,
  `stronglyMeasurable_condAdjointFun`, `measurable_condAdjointFun`,
  `condAdjointFun_horizon_one_ae`, `adjointVar_ae_eq_condAdjointFun_prev`,
  `integrable_weightedResidual_of_bdd`.
- Section 2.3 (`\label{sgf}`, synthetic gradient $\nabla \mathcal{J}(\varphi)$):
  `syntheticGradient`, `measurable_syntheticGradient`, `syntheticGradient_ae_eq_adjoint`,
  `syntheticGradient_optimal_normalCone`, `syntheticGradient_unconstrained_ae_of_optimal`.
- Section 2.3 (Algorithm 1, pointwise projection $\Pi_\Phi$ and projected gradient descent):
  `projectPolicy`, `isMarkovPolicy_projectPolicy`, `projectPolicy_eq_self_of_isMarkovPolicy`,
  `syntheticGradientStep`, `projectedGradientDescent`, `isMarkovPolicy_syntheticGradientStep`,
  `isMarkovPolicy_projectedGradientDescent`, `syntheticGradientStep_fixed_iff_normalCone`,
  `syntheticGradientStep_fixed_ae_of_optimal`.

## Formalization Notes

- In Section 2.3 (line 244 of `pafa.tex`), the paper states
  $p_t^\varphi = \lambda_t^\varphi(x_t^\varphi)$ for all $t \in \{1, \dots, T\}$. Because
  $\lambda_t^\varphi(x)$ conditions on $x_{t-1}^\varphi = x$ and the transition product
  $\prod_{s=t}^{T-1} q_s(x_s^\varphi)^\top$ is measurable with respect to $x_{t-1}^\varphi$,
  the almost-sure identity holds at the preceding state $x_{t-1}^\varphi$:
  $p_t^\varphi = \lambda_t^\varphi(x_{t-1}^\varphi)$ (`adjointVar_ae_eq_condAdjointFun_prev`),
  under integrability of the backward-weighted terminal residual. Evaluating at $x_t^\varphi$ fails
  even for smooth optimal policies on a $T = 1$ linear system with two-point initial law
  (`not_adjointVar_ae_eq_condAdjointFun_curr_exists`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Pointwise

namespace Papers.arxiv_2508_21026

/-! ### Auxiliary Measurability and Transition Lemmas -/

section Helpers

private lemma measurable_partialX_of_differentiable {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : Differentiable ℝ (Function.uncurry f)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX f p.1 p.2) := by
  have heq :
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ partialX f p.1 p.2) =
        fun p ↦ (fderiv ℝ (Function.uncurry f) p).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) := by
    funext p
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [partialX_def]
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, p.2))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) p.1 :=
      (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact DFunLike.congr_fun ((hf p).hasFDerivAt.comp p.1 hcomp).fderiv v
  rw [heq]
  exact ((continuous_id : Continuous (fun L : (EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L)).clm_comp
      continuous_const).measurable.comp (measurable_fderiv ℝ (Function.uncurry f))

private lemma measurable_partialU_of_differentiable {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : Differentiable ℝ (Function.uncurry f)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU f p.1 p.2) := by
  have heq :
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ partialU f p.1 p.2) =
        fun p ↦ (fderiv ℝ (Function.uncurry f) p).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) := by
    funext p
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [partialU_def]
    have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ (p.1, w))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
    exact DFunLike.congr_fun ((hf p).hasFDerivAt.comp p.2 hcomp).fderiv v
  rw [heq]
  exact ((continuous_id : Continuous (fun L : (EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L)).clm_comp
      continuous_const).measurable.comp (measurable_fderiv ℝ (Function.uncurry f))

private lemma forwardTransition_congr {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q₁ Q₂ : ℕ → H →L[ℝ] H} {a b : ℕ} (hQ : ∀ s, a ≤ s → s < b → Q₁ s = Q₂ s) :
    forwardTransition Q₁ a b = forwardTransition Q₂ a b := by
  induction b with
  | zero =>
    rw [forwardTransition_of_le Q₁ (Nat.zero_le a), forwardTransition_of_le Q₂ (Nat.zero_le a)]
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
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hQ k hak (Nat.lt_succ_self k))
          (ih fun s hs₁ hs₂ ↦ hQ s hs₁ (Nat.lt_succ_of_lt hs₂)) (norm_nonneg _) hC)
    · have hk : k + 1 ≤ a := not_le.mp hak
      rw [forwardTransition_of_le Q hk, Nat.sub_eq_zero_of_le hk, pow_zero]
      exact ContinuousLinearMap.norm_id_le

private lemma measurable_adjointTransition_comp {T n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf_diff : ∀ s < T, Differentiable ℝ (Function.uncurry (f s)))
    (hφ_meas : ∀ s < T, Measurable (φ s)) {Ω : Type*} [MeasurableSpace Ω]
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} (hx₀_meas : Measurable x₀) (t : ℕ) :
    Measurable (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t T) := by
  have hfwd : ∀ k ≤ T, Measurable (fun ω ↦ forwardTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t k) := by
    intro k hk
    induction k with
    | zero => simp_rw [forwardTransition_of_le _ (Nat.zero_le t)]; exact measurable_const
    | succ k ih =>
      by_cases htk : t ≤ k
      · simp_rw [forwardTransition_succ_right _ htk]
        have hxk : Measurable (fun ω ↦ closedLoopState f φ (x₀ ω) k) :=
          (measurable_closedLoopState (t := k)
            (fun s hs ↦ (hf_diff s (hs.trans hk)).continuous.measurable)
            (fun s hs ↦ hφ_meas s (hs.trans hk))).comp hx₀_meas
        have hd : Measurable (closedLoopDeriv (f k) (φ k)) :=
          measurable_closedLoopDeriv (measurable_partialX_of_differentiable (hf_diff k hk))
            (measurable_partialU_of_differentiable (hf_diff k hk)) (hφ_meas k hk)
        exact (continuous_fst.clm_comp (continuous_snd : Continuous (fun p :
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
              (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦
            p.2))).measurable.comp ((hd.comp hxk).prodMk (ih (Nat.le_of_succ_le hk)))
      · simp_rw [forwardTransition_of_le _ (not_le.mp htk)]; exact measurable_const
  simp_rw [adjointTransition_def]
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
    (F := EuclideanSpace ℝ (Fin n))).continuous.measurable.comp (hfwd T le_rfl)

private lemma stronglyMeasurable_adjointTransition_prev {Ω : Type*} {T t n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (ht1 : 1 ≤ t) (hf_diff : ∀ s < T, Differentiable ℝ (Function.uncurry (f s)))
    (hφ_meas : ∀ s < T, Measurable (φ s)) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ closedLoopState f φ (x₀ ω) (t - 1))
      inferInstance]
      (fun ω ↦ adjointTransition
        (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t T) := by
  let G : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun y ↦ adjointTransition (fun s ↦ closedLoopDeriv (f s) (φ s)
      (closedLoopState (fun r ↦ f (t - 1 + r)) (fun r ↦ φ (t - 1 + r)) y (s - (t - 1)))) t T
  have hfwd : ∀ k ≤ T, Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      forwardTransition (fun s ↦ closedLoopDeriv (f s) (φ s)
        (closedLoopState (fun r ↦ f (t - 1 + r)) (fun r ↦ φ (t - 1 + r)) y
          (s - (t - 1)))) t k) := by
    intro k hk
    induction k with
    | zero => simp_rw [forwardTransition_of_le _ (Nat.zero_le t)]; exact measurable_const
    | succ k ih =>
      by_cases htk : t ≤ k
      · simp_rw [forwardTransition_succ_right _ htk]
        have hx_from : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
            closedLoopState (fun r ↦ f (t - 1 + r)) (fun r ↦ φ (t - 1 + r)) y (k - (t - 1))) :=
          measurable_closedLoopState
            (fun r hr ↦ (hf_diff (t - 1 + r) (by omega)).continuous.measurable)
            (fun r hr ↦ hφ_meas (t - 1 + r) (by omega))
        have hd : Measurable (closedLoopDeriv (f k) (φ k)) :=
          measurable_closedLoopDeriv (measurable_partialX_of_differentiable (hf_diff k hk))
            (measurable_partialU_of_differentiable (hf_diff k hk)) (hφ_meas k hk)
        exact (continuous_fst.clm_comp (continuous_snd : Continuous (fun p :
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
              (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦
            p.2))).measurable.comp ((hd.comp hx_from).prodMk (ih (Nat.le_of_succ_le hk)))
      · simp_rw [forwardTransition_of_le _ (not_le.mp htk)]; exact measurable_const
  have hG_meas : Measurable G := by
    dsimp only [G]
    simp_rw [adjointTransition_def]
    exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n))).continuous.measurable.comp (hfwd T le_rfl)
  have heq :
      (fun ω ↦ adjointTransition
        (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t T) =
        fun ω ↦ G (closedLoopState f φ (x₀ ω) (t - 1)) := by
    funext ω
    dsimp only [G]
    rw [adjointTransition_def, adjointTransition_def]
    congr 1
    refine forwardTransition_congr fun s hts _ ↦ ?_
    have hs_eq : t - 1 + (s - (t - 1)) = s := by omega
    rw [← closedLoopState_add f φ (x₀ ω) (t - 1) (s - (t - 1)), hs_eq]
  rw [heq]
  exact hG_meas.stronglyMeasurable.comp_measurable (comap_measurable _)

end Helpers

/-! ### Conditional Adjoint Function -/

section ConditionalAdjoint

/-- Conditional adjoint function $\lambda_t^\varphi(x)$, defined as the Bochner integral of the
backward-weighted terminal residual against the regular conditional distribution given
$x_{t-1}^\varphi = x$. -/
noncomputable def condAdjointFun {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∫ y, y ∂(ProbabilityTheory.condDistrib
    (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t T
      (closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)))
    (fun ω ↦ closedLoopState f φ (x₀ ω) (t - 1)) P x)

/-- Definitional unfolding of `condAdjointFun`. -/
theorem condAdjointFun_def {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    condAdjointFun P T f x₀ tgt φ t x =
      ∫ y, y ∂(ProbabilityTheory.condDistrib
        (fun ω ↦ adjointTransition
          (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t T
          (closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)))
        (fun ω ↦ closedLoopState f φ (x₀ ω) (t - 1)) P x) :=
  rfl

/-- `condAdjointFun` is unconditionally strongly measurable on `ℝ^n`. -/
theorem stronglyMeasurable_condAdjointFun {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : ℕ) :
    StronglyMeasurable (condAdjointFun P T f x₀ tgt φ t) :=
  (continuous_snd : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    p.2)).stronglyMeasurable.integral_condDistrib

/-- `condAdjointFun` is unconditionally Borel measurable on `ℝ^n`. -/
theorem measurable_condAdjointFun {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : ℕ) :
    Measurable (condAdjointFun P T f x₀ tgt φ t) :=
  (stronglyMeasurable_condAdjointFun P T f x₀ tgt φ t).measurable

/-- At time horizon `T = 1`, `condAdjointFun` at `t = 1` equals `f 0 x (φ 0 x) - tgt x` almost
everywhere under the initial state law `P.map x₀`. -/
theorem condAdjointFun_horizon_one_ae {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P]
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (hf0_meas : Measurable (Function.uncurry (f 0)))
    (hφ0_meas : Measurable (φ 0)) (htgt_meas : Measurable tgt) :
    ∀ᵐ x ∂(P.map x₀),
      condAdjointFun P 1 f x₀ tgt φ 1 x = f 0 x (φ 0 x) - tgt x := by
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ f 0 x (φ 0 x) - tgt x
  have hg_meas : Measurable g :=
    (hf0_meas.comp (measurable_id.prodMk hφ0_meas)).sub htgt_meas
  have hY_eq :
      (fun ω ↦ adjointTransition
        (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) 1 1
        (closedLoopState f φ (x₀ ω) 1 - tgt (x₀ ω))) = g ∘ x₀ := by
    funext ω
    rw [adjointTransition_self, ContinuousLinearMap.id_apply, closedLoopState_succ,
      closedLoopState_zero]
    rfl
  have hX_eq : (fun ω ↦ closedLoopState f φ (x₀ ω) (1 - 1)) = x₀ := by
    funext ω
    exact closedLoopState_zero f φ (x₀ ω)
  filter_upwards [ProbabilityTheory.condDistrib_comp_self hx₀_meas.aemeasurable hg_meas] with x hx
  rw [condAdjointFun_def, hY_eq, hX_eq, hx, ProbabilityTheory.Kernel.deterministic_apply,
    integral_dirac _ (g x)]

/-- Repaired representation of the adjoint variable via `condAdjointFun` evaluated at the
preceding state `x_{t-1}^φ`: for `1 ≤ t ≤ T` and integrable backward-weighted terminal residual,
`adjointVar P T f x₀ tgt φ t =ᵐ[P] fun ω ↦ condAdjointFun P T f x₀ tgt φ t (x_{t-1}^φ ω)`. -/
theorem adjointVar_ae_eq_condAdjointFun_prev {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {T t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ s < T, Differentiable ℝ (Function.uncurry (f s)))
    (hφ_meas : ∀ s < T, Measurable (φ s)) (hcost : steeringCost P T f x₀ tgt φ < ⊤)
    (hint : Integrable (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t T
      (closedLoopState f φ (x₀ ω) T - tgt (x₀ ω))) P) :
    adjointVar P T f x₀ tgt φ t =ᵐ[P]
      fun ω ↦ condAdjointFun P T f x₀ tgt φ t (closedLoopState f φ (x₀ ω) (t - 1)) := by
  let Xprev : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ closedLoopState f φ (x₀ ω) (t - 1)
  have ht_sub : t - 1 < T := by omega
  have hXprev_meas : Measurable Xprev :=
    (measurable_closedLoopState (t := t - 1)
      (fun s hs ↦ (hf_diff s (hs.trans ht_sub)).continuous.measurable)
      (fun s hs ↦ hφ_meas s (hs.trans ht_sub))).comp hx₀_meas
  let g₀ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)
  have hg₀_meas : Measurable g₀ :=
    ((measurable_closedLoopState (t := T)
      (fun s hs ↦ (hf_diff s hs).continuous.measurable) hφ_meas).comp hx₀_meas).sub
      (htgt_meas.comp hx₀_meas)
  have hg₀_int : Integrable g₀ P :=
    ((steeringCost_lt_top_iff_memLp hg₀_meas.aestronglyMeasurable).mp hcost).integrable one_le_two
  let B : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ _
  have hA_sm : StronglyMeasurable[MeasurableSpace.comap Xprev inferInstance]
      (fun ω ↦ adjointTransition
        (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t T) :=
    stronglyMeasurable_adjointTransition_prev ht1 hf_diff hφ_meas
  have hpull := condExp_bilin_of_stronglyMeasurable_left B hA_sm hint hg₀_int
  have hcond := ProbabilityTheory.condExp_ae_eq_integral_condDistrib' hXprev_meas hint
  filter_upwards [hpull, hcond] with ω hω₁ hω₂
  rw [adjointVar_def, condAdjointFun_def, ← hω₂]
  exact hω₁.symm

/-- Integrability of the backward-weighted terminal residual whenever `closedLoopDeriv (f s) (φ s)`
is uniformly bounded for `s < T` and `steeringCost` is finite. -/
theorem integrable_weightedResidual_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {T n m : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ s < T, Differentiable ℝ (Function.uncurry (f s)))
    (hφ_meas : ∀ s < T, Measurable (φ s)) (hcost : steeringCost P T f x₀ tgt φ < ⊤)
    {C : ℝ} (hq_bdd : ∀ s < T, ∀ x, ‖closedLoopDeriv (f s) (φ s) x‖ ≤ C) (t : ℕ) :
    Integrable (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t T
      (closedLoopState f φ (x₀ ω) T - tgt (x₀ ω))) P := by
  let g₀ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)
  have hg₀_meas : Measurable g₀ :=
    ((measurable_closedLoopState (t := T)
      (fun s hs ↦ (hf_diff s hs).continuous.measurable) hφ_meas).comp hx₀_meas).sub
      (htgt_meas.comp hx₀_meas)
  have hg₀_memLp : MemLp g₀ 2 P :=
    (steeringCost_lt_top_iff_memLp hg₀_meas.aestronglyMeasurable).mp hcost
  have hres_meas : Measurable (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) t T (g₀ ω)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      ((measurable_adjointTransition_comp hf_diff hφ_meas hx₀_meas t).prodMk hg₀_meas)
  refine ((hg₀_memLp.norm.const_mul ((max C 0) ^ (T - t))).mono'
    hres_meas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)).integrable one_le_two
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [adjointTransition_def, ContinuousLinearMap.adjoint.norm_map]
  exact forwardTransition_norm_le (le_max_right C 0)
    (fun s _ hsT ↦ (hq_bdd s hsT _).trans (le_max_left C 0))

end ConditionalAdjoint

/-! ### Synthetic Gradient -/

section SyntheticGradient

/-- Synthetic gradient $[\nabla \mathcal{J}(\varphi)]_t(x) =
(\partial_u f_t(x, \varphi_t(x)))^* \lambda_{t+1}^\varphi(x)$. -/
noncomputable def syntheticGradient {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  (partialU (f t) x (φ t x)).adjoint (condAdjointFun P T f x₀ tgt φ (t + 1) x)

/-- Definitional unfolding of `syntheticGradient`. -/
theorem syntheticGradient_def {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    syntheticGradient P T f x₀ tgt φ t x =
      (partialU (f t) x (φ t x)).adjoint (condAdjointFun P T f x₀ tgt φ (t + 1) x) :=
  rfl

/-- Borel measurability of `syntheticGradient ... t` from differentiability of `f t` and
measurability of `φ t`. -/
theorem measurable_syntheticGradient {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {t : ℕ}
    (hf_diff : Differentiable ℝ (Function.uncurry (f t))) (hφ_meas : Measurable (φ t)) :
    Measurable (syntheticGradient P T f x₀ tgt φ t) := by
  have hadj_meas : Measurable (fun x ↦ (partialU (f t) x (φ t x)).adjoint) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
      (F := EuclideanSpace ℝ (Fin n))).continuous.measurable.comp
      ((measurable_partialU_of_differentiable hf_diff).comp (measurable_id.prodMk hφ_meas))
  exact (continuous_fst.clm_apply continuous_snd).measurable.comp
    (hadj_meas.prodMk (measurable_condAdjointFun P T f x₀ tgt φ (t + 1)))

/-- Almost-sure identification of the synthetic gradient evaluated at `x_t^φ` with
`(\partial_u f_t(x_t^φ, φ_t(x_t^φ)))^* p_{t+1}` for `t < T`. -/
theorem syntheticGradient_ae_eq_adjoint {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {T : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ s < T, Differentiable ℝ (Function.uncurry (f s)))
    (hφ_meas : ∀ s < T, Measurable (φ s)) (hcost : steeringCost P T f x₀ tgt φ < ⊤)
    {t : ℕ} (ht : t < T)
    (hint : Integrable (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) (t + 1) T
      (closedLoopState f φ (x₀ ω) T - tgt (x₀ ω))) P) :
    ∀ᵐ ω ∂P,
      syntheticGradient P T f x₀ tgt φ t (closedLoopState f φ (x₀ ω) t) =
        (partialU (f t) (closedLoopState f φ (x₀ ω) t)
          (φ t (closedLoopState f φ (x₀ ω) t))).adjoint
            (adjointVar P T f x₀ tgt φ (t + 1) ω) := by
  have hprev := adjointVar_ae_eq_condAdjointFun_prev (Nat.succ_pos t) ht hx₀_meas htgt_meas
    hf_diff hφ_meas hcost hint
  filter_upwards [hprev] with ω hω
  rw [syntheticGradient_def]
  change (partialU (f t) (closedLoopState f φ (x₀ ω) t)
    (φ t (closedLoopState f φ (x₀ ω) t))).adjoint
      (condAdjointFun P T f x₀ tgt φ (t + 1) (closedLoopState f φ (x₀ ω) ((t + 1) - 1))) = _
  rw [← hω]

/-- First-order normal-cone optimality condition written in terms of the synthetic gradient:
for an optimal policy `φ`, `0 ∈ {[∇ J(φ)]_t(x_t^φ)} + N_U(φ_t(x_t^φ))` almost surely. -/
theorem syntheticGradient_optimal_normalCone {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_conv : Convex ℝ U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    (hopt : IsOptimalPolicy P T U f x₀ tgt φ)
    (hint : ∀ t < T, Integrable (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) (t + 1) T
      (closedLoopState f φ (x₀ ω) T - tgt (x₀ ω))) P) :
    ∀ t < T, ∀ᵐ ω ∂P,
      (0 : EuclideanSpace ℝ (Fin m)) ∈
        {syntheticGradient P T f x₀ tgt φ t (closedLoopState f φ (x₀ ω) t)} +
          VariationalAnalysis.convexNormalCone U (φ t (closedLoopState f φ (x₀ ω) t)) := by
  intro t ht
  have hnc := pontryagin_control_normalCone hU_conv hx₀_meas htgt_meas hf_diff hf_contX hf_contU
    hφ_diff hφ_cont hopt t ht
  have hsg := syntheticGradient_ae_eq_adjoint hx₀_meas htgt_meas hf_diff
    (fun s hs ↦ hopt.1.measurable hs) hopt.2.1 ht (hint t ht)
  filter_upwards [hnc, hsg] with ω hω_nc hω_sg
  simpa only [hω_sg] using hω_nc

/-- Unconstrained specialization: when `U = Set.univ`, the synthetic gradient at an optimal
policy vanishes almost surely along the closed-loop trajectory. -/
theorem syntheticGradient_unconstrained_ae_of_optimal {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    (hopt : IsOptimalPolicy P T Set.univ f x₀ tgt φ)
    (hint : ∀ t < T, Integrable (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) (t + 1) T
      (closedLoopState f φ (x₀ ω) T - tgt (x₀ ω))) P) :
    ∀ t < T, ∀ᵐ ω ∂P,
      syntheticGradient P T f x₀ tgt φ t (closedLoopState f φ (x₀ ω) t) = 0 := by
  intro t ht
  filter_upwards [syntheticGradient_optimal_normalCone convex_univ hx₀_meas htgt_meas hf_diff
    hf_contX hf_contU hφ_diff hφ_cont hopt hint t ht] with ω hω
  rw [VariationalAnalysis.convexNormalCone_univ, Set.singleton_add_singleton, add_zero,
    Set.mem_singleton_iff] at hω
  exact hω.symm

end SyntheticGradient

/-! ### Pointwise Projection and Projected Gradient Descent -/

section ProjectedGradientDescent

/-- Pointwise nearest-point projection of a policy `ψ` onto a control set `U`. -/
noncomputable def projectPolicy {n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
    (ψ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  Metric.nearestPointProj U (ψ t x)

/-- Definitional unfolding of `projectPolicy`. -/
theorem projectPolicy_def {n m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
    (ψ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    projectPolicy U ψ t x = Metric.nearestPointProj U (ψ t x) :=
  rfl

/-- Global continuity of `Metric.nearestPointProj U` onto a nonempty closed convex subset `U` of
a proper real inner product space. -/
theorem continuous_nearestPointProj_of_isClosed_convex {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V] {U : Set V}
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U) :
    Continuous (Metric.nearestPointProj U) :=
  continuous_iff_continuousAt.mpr fun x ↦
    Metric.continuousAt_nearestPointProj hU_ne hU_closed
      (by rw [Metric.unpSet_eq_univ_of_isClosed_convex hU_ne hU_closed hU_conv]; trivial)

/-- Borel measurability of `Metric.nearestPointProj U` onto a nonempty closed convex subset `U` of
a proper real inner product space. -/
theorem measurable_nearestPointProj_of_isClosed_convex {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]
    [MeasurableSpace V] [BorelSpace V] {U : Set V}
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U) :
    Measurable (Metric.nearestPointProj U) :=
  (continuous_nearestPointProj_of_isClosed_convex hU_ne hU_closed hU_conv).measurable

/-- Pointwise projection of measurable policies onto a nonempty closed convex control set `U`
produces a Markov policy. -/
theorem isMarkovPolicy_projectPolicy {T n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {ψ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hψ_meas : ∀ t < T, Measurable (ψ t)) :
    IsMarkovPolicy T U (projectPolicy U ψ) := by
  intro t ht
  have heq : projectPolicy U ψ t = fun x ↦ Metric.nearestPointProj U (ψ t x) :=
    funext (projectPolicy_def U ψ t)
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [heq]
    exact (measurable_nearestPointProj_of_isClosed_convex hU_ne hU_closed hU_conv).comp
      (hψ_meas t ht)
  · rw [projectPolicy_def]
    exact Metric.nearestPointProj_mem_of_mem_unpSet
      (by rw [Metric.unpSet_eq_univ_of_isClosed_convex hU_ne hU_closed hU_conv]; trivial)

/-- Pointwise projection fixes any Markov policy taking values in `U` for all `t < T`. -/
theorem projectPolicy_eq_self_of_isMarkovPolicy {T n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : IsMarkovPolicy T U φ) {t : ℕ} (ht : t < T) (x : EuclideanSpace ℝ (Fin n)) :
    projectPolicy U φ t x = φ t x := by
  rw [projectPolicy_def]
  exact Metric.nearestPointProj_of_mem (hφ.mem ht x)

/-- One step of projected synthetic gradient descent:
$\Pi_U(\varphi_t(x) - \alpha [\nabla \mathcal{J}(\varphi)]_t(x))$. -/
noncomputable def syntheticGradientStep {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ)
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
  projectPolicy U (fun t x ↦ φ t x - α • syntheticGradient P T f x₀ tgt φ t x)

/-- Definitional unfolding of `syntheticGradientStep`. -/
theorem syntheticGradientStep_def {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ)
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    syntheticGradientStep P T U f x₀ tgt α φ =
      projectPolicy U (fun t x ↦ φ t x - α • syntheticGradient P T f x₀ tgt φ t x) :=
  rfl

/-- Pointwise evaluation of `syntheticGradientStep`. -/
@[simp, grind =]
lemma syntheticGradientStep_apply {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ)
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (t : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    syntheticGradientStep P T U f x₀ tgt α φ t x =
      Metric.nearestPointProj U (φ t x - α • syntheticGradient P T f x₀ tgt φ t x) :=
  rfl

/-- Projected synthetic gradient descent sequence $\{\varphi^k\}_{k \ge 0}$ initialized at
$\varphi^0$ and iterated via `syntheticGradientStep`. -/
noncomputable def projectedGradientDescent {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ)
    (φ₀ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℕ) : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
  Nat.rec φ₀ (fun _ prev ↦ syntheticGradientStep P T U f x₀ tgt α prev) k

/-- Definitional unfolding of `projectedGradientDescent`. -/
theorem projectedGradientDescent_def {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ)
    (φ₀ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℕ) :
    projectedGradientDescent P T U f x₀ tgt α φ₀ k =
      Nat.rec φ₀ (fun _ prev ↦ syntheticGradientStep P T U f x₀ tgt α prev) k :=
  rfl

/-- Initial iterate (`k = 0`) of `projectedGradientDescent`. -/
@[simp, grind =]
lemma projectedGradientDescent_zero {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ)
    (φ₀ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    projectedGradientDescent P T U f x₀ tgt α φ₀ 0 = φ₀ :=
  rfl

/-- Inductive step (`k + 1`) of `projectedGradientDescent`. -/
@[simp, grind =]
lemma projectedGradientDescent_succ {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ)
    (φ₀ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℕ) :
    projectedGradientDescent P T U f x₀ tgt α φ₀ (k + 1) =
      syntheticGradientStep P T U f x₀ tgt α
        (projectedGradientDescent P T U f x₀ tgt α φ₀ k) :=
  rfl

/-- One projected synthetic gradient step preserves Markov policy admissibility whenever `U` is
nonempty, closed, and convex, `f t` is differentiable, and `φ t` is measurable for `t < T`. -/
theorem isMarkovPolicy_syntheticGradientStep {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] {T : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ)
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hφ_meas : ∀ t < T, Measurable (φ t)) :
    IsMarkovPolicy T U (syntheticGradientStep P T U f x₀ tgt α φ) := by
  rw [syntheticGradientStep_def]
  refine isMarkovPolicy_projectPolicy hU_ne hU_closed hU_conv fun t ht ↦ ?_
  exact (hφ_meas t ht).sub
    ((measurable_syntheticGradient P T x₀ tgt (hf_diff t ht) (hφ_meas t ht)).const_smul α)

/-- Every iterate of `projectedGradientDescent` starting from a Markov policy `φ₀` is a Markov
policy. -/
theorem isMarkovPolicy_projectedGradientDescent {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] {T : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ)
    {φ₀ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hφ₀ : IsMarkovPolicy T U φ₀) (k : ℕ) :
    IsMarkovPolicy T U (projectedGradientDescent P T U f x₀ tgt α φ₀ k) := by
  induction k with
  | zero => simpa only [projectedGradientDescent_zero] using hφ₀
  | succ k ih =>
    rw [projectedGradientDescent_succ]
    exact isMarkovPolicy_syntheticGradientStep P hU_ne hU_closed hU_conv x₀ tgt α hf_diff
      (fun _ ht ↦ ih.measurable ht)

/-- Pointwise fixed-point characterization of projected synthetic gradient descent: for `α > 0`
and `φ t x ∈ U`, the projected update fixes `φ t x` iff `0 ∈ {[∇ J(φ)]_t(x)} + N_U(φ_t(x))`. -/
theorem syntheticGradientStep_fixed_iff_normalCone {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {α : ℝ} (hα : 0 < α) {t : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hφ_mem : φ t x ∈ U) :
    syntheticGradientStep P T U f x₀ tgt α φ t x = φ t x ↔
      (0 : EuclideanSpace ℝ (Fin m)) ∈
        {syntheticGradient P T f x₀ tgt φ t x} +
          VariationalAnalysis.convexNormalCone U (φ t x) := by
  set g := syntheticGradient P T f x₀ tgt φ t x
  rw [syntheticGradientStep_apply, sub_eq_add_neg,
    ← VariationalAnalysis.mem_convexNormalCone_iff_proj_eq hU_ne hU_closed hU_conv hφ_mem]
  have hcone : -(α • g) ∈ VariationalAnalysis.convexNormalCone U (φ t x) ↔
      -g ∈ VariationalAnalysis.convexNormalCone U (φ t x) := by
    constructor
    · intro h
      have hinv := VariationalAnalysis.smul_mem_convexNormalCone (inv_pos.mpr hα).le h
      simpa only [smul_neg, inv_smul_smul₀ hα.ne'] using hinv
    · intro h
      have hmul := VariationalAnalysis.smul_mem_convexNormalCone hα.le h
      simpa only [smul_neg] using hmul
  rw [hcone, Set.mem_add]
  constructor
  · intro h
    exact ⟨g, Set.mem_singleton g, -g, h, add_neg_cancel g⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    rwa [eq_neg_of_add_eq_zero_right hab] at hb

/-- Every optimal policy `φ` satisfying the variational principle hypotheses and residual
integrability is an almost-sure fixed point of `syntheticGradientStep` along its trajectory. -/
theorem syntheticGradientStep_fixed_ae_of_optimal {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    (hopt : IsOptimalPolicy P T U f x₀ tgt φ)
    (hint : ∀ t < T, Integrable (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (x₀ ω) s)) (t + 1) T
      (closedLoopState f φ (x₀ ω) T - tgt (x₀ ω))) P)
    {α : ℝ} (hα : 0 < α) :
    ∀ t < T, ∀ᵐ ω ∂P,
      syntheticGradientStep P T U f x₀ tgt α φ t (closedLoopState f φ (x₀ ω) t) =
        φ t (closedLoopState f φ (x₀ ω) t) := by
  intro t ht
  filter_upwards [syntheticGradient_optimal_normalCone hU_conv hx₀_meas htgt_meas hf_diff hf_contX
    hf_contU hφ_diff hφ_cont hopt hint t ht] with ω hω
  have hmem : φ t (closedLoopState f φ (x₀ ω) t) ∈ U := hopt.1.mem ht _
  exact (syntheticGradientStep_fixed_iff_normalCone P T f x₀ tgt φ ⟨_, hmem⟩ hU_closed
    hU_conv hα hmem).mpr hω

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
      (fun t ht ↦ hf_bddU t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hφ_bdd t (Nat.lt_succ_of_lt ht))
    obtain ⟨CX, hCX⟩ := hf_bddX k (Nat.lt_succ_self k)
    obtain ⟨CU, hCU⟩ := hf_bddU k (Nat.lt_succ_self k)
    obtain ⟨Cφ, hCφ⟩ := hφ_bdd k (Nat.lt_succ_self k)
    refine ⟨max C₀ (CX + max CU 0 * max Cφ 0), fun s hs x ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hsk | rfl
    · exact (hC₀ s hsk x).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right C₀ _)
      rw [closedLoopDeriv_def]
      refine (norm_add_le _ _).trans (add_le_add (hCX x (φ s x)) ?_)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        ((hCU x (φ s x)).trans (le_max_left _ _)) ((hCφ x).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))

/-- Almost-sure fixed-point optimality of `syntheticGradientStep` under uniform boundedness of
partial derivatives of `f_t` and `φ_t`. -/
theorem syntheticGradientStep_fixed_ae_of_optimal_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    {n m : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hx₀_meas : Measurable x₀) (htgt_meas : Measurable tgt)
    (hf_diff : ∀ t < T, Differentiable ℝ (Function.uncurry (f t)))
    (hf_contX : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialX (f t) p.1 p.2))
    (hf_contU : ∀ t < T, Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      partialU (f t) p.1 p.2))
    (hf_bddX : ∀ t < T, ∃ C : ℝ, ∀ x u, ‖partialX (f t) x u‖ ≤ C)
    (hf_bddU : ∀ t < T, ∃ C : ℝ, ∀ x u, ‖partialU (f t) x u‖ ≤ C)
    (hφ_diff : ∀ t < T, Differentiable ℝ (φ t)) (hφ_cont : ∀ t < T, Continuous (fderiv ℝ (φ t)))
    (hφ_bdd : ∀ t < T, ∃ C : ℝ, ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ C)
    (hopt : IsOptimalPolicy P T U f x₀ tgt φ) {α : ℝ} (hα : 0 < α) :
    ∀ t < T, ∀ᵐ ω ∂P,
      syntheticGradientStep P T U f x₀ tgt α φ t (closedLoopState f φ (x₀ ω) t) =
        φ t (closedLoopState f φ (x₀ ω) t) := by
  obtain ⟨C, hq_bdd⟩ := closedLoopDeriv_bound_of_partial_bdd hf_bddX hf_bddU hφ_bdd
  exact syntheticGradientStep_fixed_ae_of_optimal hU_closed hU_conv hx₀_meas htgt_meas hf_diff
    hf_contX hf_contU hφ_diff hφ_cont hopt
    (fun t _ ↦ integrable_weightedResidual_of_bdd hx₀_meas htgt_meas hf_diff
      (fun s hs ↦ hopt.1.measurable hs) hopt.2.1 hq_bdd (t + 1)) hα

end ProjectedGradientDescent

/-! ### Counterexample and Boundary-Active Witness -/

section Witness

private lemma ae_eval_of_dirac_add_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {a b : X} {Q : X → Prop}
    (h : ∀ᵐ x ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b), Q x) :
    Q a ∧ Q b := by
  have hnull : ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) {x | ¬ Q x} = 0 :=
    ae_iff.mp h
  have hpt : ∀ z, z = a ∨ z = b → Q z := fun z hz ↦ by
    by_contra hnz
    have hsub : ({z} : Set X) ⊆ {x | ¬ Q x} := Set.singleton_subset_iff.mpr hnz
    have hle := (measure_mono hsub).trans_eq hnull
    have hdir : Measure.dirac z {z} = 1 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton z)]; simp
    rcases hz with rfl | rfl
    · have hpos : (2⁻¹ : ℝ≥0∞) ≤ 0 := by
        calc (2⁻¹ : ℝ≥0∞) ≤ (2⁻¹ : ℝ≥0∞) * 1 + (2⁻¹ : ℝ≥0∞) * Measure.dirac b {z} := by simp
          _ = ((2⁻¹ : ℝ≥0∞) • Measure.dirac z + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) {z} := by
            simp [add_apply, smul_apply, hdir]
          _ ≤ 0 := hle
      exact absurd hpos (by norm_num)
    · have hpos : (2⁻¹ : ℝ≥0∞) ≤ 0 := by
        calc (2⁻¹ : ℝ≥0∞) ≤ (2⁻¹ : ℝ≥0∞) * Measure.dirac a {z} + (2⁻¹ : ℝ≥0∞) * 1 := by simp
          _ = ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac z) {z} := by
            simp [add_apply, smul_apply, hdir]
          _ ≤ 0 := hle
      exact absurd hpos (by norm_num)
  exact ⟨hpt a (Or.inl rfl), hpt b (Or.inr rfl)⟩

private lemma witness_setup :
    let e0 := EuclideanSpace.basisFun (Fin 1) ℝ 0
    let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac e0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac ((2 : ℝ) • e0)
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ u ↦ u
    let φ : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e0
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | |u 0| ≤ 1}
    IsProbabilityMeasure P ∧ (∀ a, P ≠ Measure.dirac a) ∧ IsClosed U ∧ Convex ℝ U ∧
      MemLp (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 2 (P.map id) ∧
      (∀ t < 1, Differentiable ℝ (Function.uncurry (f t))) ∧
      (∀ t < 1, Differentiable ℝ (φ t)) ∧
      IsOptimalPolicy P 1 U f id id φ ∧
      (∀ [IsFiniteMeasure P],
        (adjointVar P 1 f id id φ 1 =ᵐ[P]
          fun ω ↦ condAdjointFun P 1 f id id φ 1 (closedLoopState f φ (id ω) 0)) ∧
        ¬ (adjointVar P 1 f id id φ 1 =ᵐ[P]
          fun ω ↦ condAdjointFun P 1 f id id φ 1 (closedLoopState f φ (id ω) 1)) ∧
        (0 < P {ω | syntheticGradient P 1 f id id φ 0 (closedLoopState f φ (id ω) 0) ≠ 0}) ∧
        ∀ α : ℝ, 0 < α → ∀ᵐ ω ∂P,
          syntheticGradientStep P 1 U f id id α φ 0 (closedLoopState f φ (id ω) 0) =
            φ 0 (closedLoopState f φ (id ω) 0)) := by
  let e0 := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let ce := innerSL ℝ e0
  have hce (x : EuclideanSpace ℝ (Fin 1)) : ce x = x 0 :=
    EuclideanSpace.basisFun_inner (Fin 1) ℝ x 0
  have he00 : e0 0 = 1 := by simp [e0, EuclideanSpace.basisFun_apply]
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac e0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac ((2 : ℝ) • e0)
  let f : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ u ↦ u
  let φ : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e0
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | |u 0| ≤ 1}
  have hprob : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hne : ∀ a, P ≠ Measure.dirac a := fun a h ↦ by
    have he0_ne : e0 ≠ (2 : ℝ) • e0 := fun heq ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
      simp only [PiLp.smul_apply, smul_eq_mul, he00] at h0
      linarith
    have hP0 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ {e0}) h
    have hd1 : Measure.dirac e0 {e0} = 1 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton e0)]; simp
    have hd2 : Measure.dirac ((2 : ℝ) • e0) {e0} = 0 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton e0),
        Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using he0_ne.symm)]
    simp only [P, add_apply, smul_apply, smul_eq_mul, hd1, hd2, mul_one, mul_zero,
      add_zero] at hP0
    by_cases ha : a = e0
    · rw [ha, hd1] at hP0; exact absurd hP0 (by norm_num)
    · have hda : Measure.dirac a {e0} = 0 := by
        rw [Measure.dirac_apply' _ (MeasurableSet.singleton e0),
          Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using ha)]
      rw [hda] at hP0; exact absurd hP0 (by norm_num)
  have hU_closed : IsClosed U :=
    isClosed_le (continuous_abs.comp (ce.continuous.congr (fun x ↦ hce x))) continuous_const
  have hU_conv : Convex ℝ U := convex_iff_add_mem.mpr fun u hu v hv a b ha hb hab ↦ by
    change |u 0| ≤ 1 at hu; change |v 0| ≤ 1 at hv; change |(a • u + b • v) 0| ≤ 1
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    calc |a * u 0 + b * v 0| ≤ a * |u 0| + b * |v 0| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ ≤ 1 := by nlinarith
  have hsupp : ∀ᵐ x ∂P, x = e0 ∨ x = (2 : ℝ) • e0 := ae_iff.mpr (by
    simp [P, Measure.dirac_apply])
  have hid_P : MemLp (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ω) 2 P := by
    refine (memLp_const (2 : ℝ)).mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [hsupp] with x hx
    rcases hx with rfl | rfl
    · change ‖e0‖ ≤ 2; rw [he0_norm]; norm_num
    · change ‖(2 : ℝ) • e0‖ ≤ 2
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one]
  have hid_mem : MemLp (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 2 (P.map id) := by
    rw [Measure.map_id]; exact hid_P
  have hid_int : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ω) P := hid_P.integrable one_le_two
  have hf_diff : ∀ t < 1, Differentiable ℝ (Function.uncurry (f t)) := fun _ _ ↦ differentiable_snd
  have hφ_pol : IsMarkovPolicy 1 U φ := fun _ _ ↦ ⟨measurable_const, fun _ ↦ by simp [U, φ, he00]⟩
  have hcost : steeringCost P 1 f id id φ < ⊤ := by
    rw [steeringCost_lt_top_iff_memLp (measurable_const.sub measurable_id).aestronglyMeasurable]
    exact (memLp_const e0).sub hid_P
  have hopt_min : ∀ ψ, IsMarkovPolicy 1 U ψ →
      steeringCost P 1 f id id φ ≤ steeringCost P 1 f id id ψ := fun ψ hψ ↦ by
    rw [steeringCost_def, steeringCost_def]
    refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) (by positivity)
    filter_upwards [hsupp] with x hx
    have hψ1 : (ψ 0 x) 0 ≤ 1 := (abs_le.mp (hψ.mem Nat.zero_lt_one x)).2
    have hnorm_le : ‖closedLoopState f φ x 1 - x‖ ≤ ‖closedLoopState f ψ x 1 - x‖ := by
      rw [closedLoopState_succ, closedLoopState_succ]
      simp only [f, φ, closedLoopState_zero]
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rw [PiLp.sub_apply, PiLp.sub_apply, he00]
      rcases hx with rfl | rfl
      · simp [he00]
      · simp only [PiLp.smul_apply, smul_eq_mul, he00]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    refine pow_le_pow_left' ?_ 2
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  have hopt : IsOptimalPolicy P 1 U f id id φ := ⟨hφ_pol, hcost, hopt_min⟩
  refine ⟨hprob, hne, hU_closed, hU_conv, hid_mem, hf_diff,
    fun _ _ ↦ differentiable_const _, hopt, ?_⟩
  intro _
  have hint : Integrable (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (id ω) s)) 1 1
      (closedLoopState f φ (id ω) 1 - id ω)) P := by
    have hres_eq : (fun ω ↦ adjointTransition
        (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (id ω) s)) 1 1
        (closedLoopState f φ (id ω) 1 - id ω)) = fun ω ↦ e0 - ω := by
      funext ω; rw [adjointTransition_self, ContinuousLinearMap.id_apply, closedLoopState_succ]; rfl
    rw [hres_eq]
    exact (integrable_const e0).sub hid_int
  have hrep : adjointVar P 1 f id id φ 1 =ᵐ[P]
      fun ω ↦ condAdjointFun P 1 f id id φ 1 (closedLoopState f φ (id ω) 0) :=
    adjointVar_ae_eq_condAdjointFun_prev le_rfl le_rfl measurable_id measurable_id hf_diff
      (fun s hs ↦ hopt.1.measurable hs) hcost hint
  have hlam : ∀ᵐ x ∂P, condAdjointFun P 1 f id id φ 1 x = f 0 x (φ 0 x) - id x := by
    have h := condAdjointFun_horizon_one_ae (P := P) (f := f) (φ := φ)
      measurable_id (hf_diff 0 Nat.zero_lt_one).continuous.measurable
      (hφ_pol.measurable Nat.zero_lt_one) measurable_id
    rwa [Measure.map_id] at h
  obtain ⟨hlam_e0, hlam_2e0⟩ := ae_eval_of_dirac_add_dirac hlam
  have hnot : ¬ (adjointVar P 1 f id id φ 1 =ᵐ[P]
      fun ω ↦ condAdjointFun P 1 f id id φ 1 (closedLoopState f φ (id ω) 1)) := by
    intro hcurr
    have hadj_ae : adjointVar P 1 f id id φ 1 =ᵐ[P] fun ω ↦ e0 - ω := by
      have hsm : StronglyMeasurable (fun ω ↦ e0 - ω) :=
        (continuous_const.sub continuous_id).stronglyMeasurable
      have hint_sub : Integrable (fun ω ↦ e0 - ω) P := (integrable_const e0).sub hid_int
      refine ae_of_all P fun ω ↦ ?_
      rw [adjointVar_T]
      change P[fun ω' ↦ e0 - ω' | MeasurableSpace.comap id
        (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin 1)))] ω = e0 - ω
      rw [MeasurableSpace.comap_id, condExp_of_stronglyMeasurable le_rfl hsm hint_sub]
    obtain ⟨_, h2_eq⟩ := ae_eval_of_dirac_add_dirac (hadj_ae.symm.trans hcurr)
    have hx1_e0 : closedLoopState f φ (id ((2 : ℝ) • e0)) 1 = e0 := rfl
    rw [hx1_e0, hlam_e0] at h2_eq
    have h0_eq : (e0 - (2 : ℝ) • e0) 0 = (f 0 e0 (φ 0 e0) - id e0) 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h2_eq
    simp only [f, φ, id_eq, sub_self, PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, he00] at h0_eq
    linarith
  have hpU (x u : EuclideanSpace ℝ (Fin 1)) :
      partialU (f 0) x u = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [partialU_def]
    exact (hasFDerivAt_id u).fderiv
  have hpX (x u : EuclideanSpace ℝ (Fin 1)) : partialX (f 0) x u = 0 := by
    rw [partialX_def]
    exact (hasFDerivAt_const u x).fderiv
  have hsg_nz :
      0 < P {ω | syntheticGradient P 1 f id id φ 0 (closedLoopState f φ (id ω) 0) ≠ 0} := by
    have hmem : (2 : ℝ) • e0 ∈
        {ω | syntheticGradient P 1 f id id φ 0 (closedLoopState f φ (id ω) 0) ≠ 0} := by
      simp only [Set.mem_ofPred_eq, ne_eq]
      rw [syntheticGradient_def, closedLoopState_zero, id_eq, hpU,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hlam_2e0]
      intro h0
      have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0
      simp only [f, φ, id_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        he00] at hc
      linarith
    have hdir_pos : (0 : ℝ≥0∞) < P {(2 : ℝ) • e0} := by
      have hdir : Measure.dirac ((2 : ℝ) • e0) {(2 : ℝ) • e0} = 1 := by
        rw [Measure.dirac_apply' _ (MeasurableSet.singleton _)]; simp
      calc (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) := by norm_num
        _ ≤ (2⁻¹ : ℝ≥0∞) * Measure.dirac e0 {(2 : ℝ) • e0} + (2⁻¹ : ℝ≥0∞) * 1 := by simp
        _ = P {(2 : ℝ) • e0} := by simp [P, add_apply, smul_apply, hdir]
    exact hdir_pos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hmem))
  have hfixed : ∀ α : ℝ, 0 < α → ∀ᵐ ω ∂P,
      syntheticGradientStep P 1 U f id id α φ 0 (closedLoopState f φ (id ω) 0) =
        φ 0 (closedLoopState f φ (id ω) 0) := fun α hα ↦ by
    have hfderiv0 : ∀ t < 1, fderiv ℝ (φ t) = 0 := fun _ _ ↦ funext fun _ ↦ fderiv_const_apply _
    exact syntheticGradientStep_fixed_ae_of_optimal_of_bdd hU_closed hU_conv measurable_id
      measurable_id hf_diff
      (fun t ht ↦ by
        obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
        simp_rw [hpX]; exact continuous_const)
      (fun t ht ↦ by
        obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
        simp_rw [hpU]; exact continuous_const)
      (fun t ht ↦ by
        obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
        exact ⟨0, fun x u ↦ by rw [hpX]; simp⟩)
      (fun t ht ↦ by
        obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
        exact ⟨1, fun x u ↦ by rw [hpU]; exact ContinuousLinearMap.norm_id_le⟩)
      (fun _ _ ↦ differentiable_const _)
      (fun t ht ↦ by rw [hfderiv0 t ht]; exact continuous_const)
      (fun t ht ↦ ⟨0, fun x ↦ by rw [hfderiv0 t ht]; simp⟩)
      hopt hα 0 Nat.zero_lt_one
  exact ⟨hrep, hnot, hsg_nz, hfixed⟩

/-- Counterexample showing that `p_t^φ = λ_t^φ(x_t^φ)` fails on a `T = 1`, `n = m = 1` optimal
steering problem satisfying every standing and local assumption (closed convex control set
`U = [-1, 1]`, smooth linear dynamics with bounded derivatives, smooth optimal policy, non-Dirac
probability law `P`), whereas the repaired identity `p_t^φ = λ_t^φ(x_{t-1}^φ)` holds a.s. -/
theorem not_adjointVar_ae_eq_condAdjointFun_curr_exists :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1)))
      (x₀ tgt : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (φ : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | |u 0| ≤ 1}
      IsProbabilityMeasure P ∧ (∀ a, P ≠ Measure.dirac a) ∧ IsClosed U ∧ Convex ℝ U ∧
      Measurable x₀ ∧ Measurable tgt ∧ MemLp tgt 2 (P.map x₀) ∧
      (∀ t < 1, Differentiable ℝ (Function.uncurry (f t))) ∧
      (∀ t < 1, Differentiable ℝ (φ t)) ∧
      IsOptimalPolicy P 1 U f x₀ tgt φ ∧
      ∀ [IsFiniteMeasure P],
        (adjointVar P 1 f x₀ tgt φ 1 =ᵐ[P]
          fun ω ↦ condAdjointFun P 1 f x₀ tgt φ 1 (closedLoopState f φ (x₀ ω) 0)) ∧
        ¬ (adjointVar P 1 f x₀ tgt φ 1 =ᵐ[P]
          fun ω ↦ condAdjointFun P 1 f x₀ tgt φ 1 (closedLoopState f φ (x₀ ω) 1)) := by
  obtain ⟨hprob, hne, hU_closed, hU_conv, hid_mem, hf_diff, hφ_diff, hopt, hrest⟩ :=
    witness_setup
  refine ⟨_, id, id, _, _, hprob, hne, hU_closed, hU_conv, measurable_id, measurable_id, hid_mem,
    hf_diff, hφ_diff, hopt, ?_⟩
  intro _
  exact ⟨hrest.1, hrest.2.1⟩

/-- Non-degenerate boundary-active `T = 1, n = m = 1` witness for `syntheticGradient`: the
optimal control `φ 0 _ = e0` lies on the boundary of `U = {u | |u 0| ≤ 1}`, has nonzero
synthetic gradient `-e0` on a set of measure `1/2`, and is fixed a.e. by `syntheticGradientStep`.
-/
theorem exists_nontrivial_syntheticGradient_witness :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1)))
      (x₀ tgt : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (φ : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | |u 0| ≤ 1}
      IsProbabilityMeasure P ∧ IsClosed U ∧ Convex ℝ U ∧
      IsOptimalPolicy P 1 U f x₀ tgt φ ∧
      ∀ [IsFiniteMeasure P],
        (0 < P {ω | syntheticGradient P 1 f x₀ tgt φ 0 (closedLoopState f φ (x₀ ω) 0) ≠ 0}) ∧
        ∀ α : ℝ, 0 < α → ∀ᵐ ω ∂P,
          syntheticGradientStep P 1 U f x₀ tgt α φ 0 (closedLoopState f φ (x₀ ω) 0) =
            φ 0 (closedLoopState f φ (x₀ ω) 0) := by
  obtain ⟨hprob, -, hU_closed, hU_conv, -, -, -, hopt, hrest⟩ := witness_setup
  refine ⟨_, id, id, _, _, hprob, hU_closed, hU_conv, hopt, ?_⟩
  intro _
  exact ⟨hrest.2.2.1, hrest.2.2.2⟩

end Witness

end Papers.arxiv_2508_21026
