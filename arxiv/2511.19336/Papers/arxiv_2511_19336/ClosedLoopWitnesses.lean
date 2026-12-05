module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
Giuseppe Notarstefano, "Nonlinear MPC for Feedback-Interconnected Systems: a Suboptimal and
Reduced-Order Model Approach", arXiv:2511.19336 (2026-04-02), https://arxiv.org/abs/2511.19336.
Original paper copyright (c) 2026 Stefano Di Gregorio, Guido Carnevale, Giuseppe Notarstefano,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2511_19336/README.md.
-/

public import Papers.arxiv_2511_19336.ActuatedPendulum
public import Papers.arxiv_2511_19336.ClosedLoopStability

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples and Coupled Intended-Domain Witness (`arXiv:2511.19336`)

Concrete counterexamples demonstrating that global and local exponential stability in Theorem 1
fail without global Lipschitz continuity of the MPC solution map `zStar` or
without convexity of the slow state domain `X`, together with a nontrivial coupled
`n = 2, p = 1, m = 1, T = 2` linearized actuated-pendulum joint non-vacuity witness satisfying
every hypothesis of `th_main` and `IsOptimalMPCSolution`.

## Main declarations

- `Papers.arxiv_2511_19336.ceSlow`, `Papers.arxiv_2511_19336.ceFast`,
  `Papers.arxiv_2511_19336.ceXiEq`, `Papers.arxiv_2511_19336.ceOpt`,
  `Papers.arxiv_2511_19336.ceStageCost`: dynamics and quadratic MPC cost used in the
  non-Lipschitz `zStar` counterexamples.
- `Papers.arxiv_2511_19336.not_th_main_without_zStar_lipschitz_smooth`: concrete smooth `zStar`
  counterexample satisfying all stated Assumptions 1–4 and `IsOptimalMPCSolution` while refuting
  global exponential stability of the closed-loop equilibrium.
- `Papers.arxiv_2511_19336.not_th_main_local_ges_without_zStar_lipschitz`: concrete continuous
  `zStar` counterexample satisfying all Assumptions 1–4 and `IsOptimalMPCSolution` while refuting
  even local exponential stability on every ball around the closed-loop equilibrium.
- `Papers.arxiv_2511_19336.not_th_main_without_convex_X`: concrete non-convex cusp domain `X`
  counterexample satisfying all stated Assumptions 1–4, `IsOptimalMPCSolution`, `gradG 0 = 0`, and
  Lipschitz `zStar` while refuting closed-loop global and local exponential stability.
- `Papers.arxiv_2511_19336.linPendulumSlow`, `Papers.arxiv_2511_19336.linPendulumStageCost`,
  `Papers.arxiv_2511_19336.linPendulumTermCost`, `Papers.arxiv_2511_19336.linPendulumZStar`,
  `Papers.arxiv_2511_19336.linPendulumOpt`, `Papers.arxiv_2511_19336.linPendulumW`,
  `Papers.arxiv_2511_19336.linPendulumGradW`: coupled `n = 2, p = 1, m = 1, T = 2` linearized
  damped-pendulum MPC witness components.
- `Papers.arxiv_2511_19336.coupledPendulumLinearWitness_th_main`: coupled
  `n = 2, p = 1, m = 1, T = 2` linearized damped pendulum + 1-step gradient-descent MPC witness
  jointly satisfying all hypotheses of `th_main` and `IsOptimalMPCSolution`.

## Source correspondence

Corresponds to `final_sbm_arxiv_subopt_mpc_.tex`:
- Section 3.2, Theorem 1, and
  Section 4.3:
  `Papers.arxiv_2511_19336.not_th_main_without_zStar_lipschitz_smooth`,
  `Papers.arxiv_2511_19336.not_th_main_local_ges_without_zStar_lipschitz`,
  `Papers.arxiv_2511_19336.not_th_main_without_convex_X`,
  `Papers.arxiv_2511_19336.coupledPendulumLinearWitness_th_main`.

## Formalization Notes

- Theorem 1 states global exponential stability under Assumptions 1–4 without
  requiring Lipschitz continuity of the MPC solution map `zStar` (mentioned qualitatively in
  Section 4.3) or convexity of the slow state domain `X`. Without global Lipschitz continuity of
  `zStar`, closed-loop global exponential stability fails even for smooth `zStar` solving a
  quadratic MPC problem (`not_th_main_without_zStar_lipschitz_smooth`), and local exponential
  stability fails even for continuous `zStar` (`not_th_main_local_ges_without_zStar_lipschitz`).
  Without convexity of `X`, closed-loop global exponential stability can fail even when `zStar = 0`,
  `gradG 0 = 0`, and `W` is globally smooth on `ℝ^n` (`not_th_main_without_convex_X`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_19336

section ErrataCounterexamples

/-- Slow linear contraction dynamics used in the non-Lipschitz `zStar` counterexamples. -/
noncomputable def ceSlow
    (x : EuclideanSpace ℝ (Fin 1)) (_ : EuclideanSpace ℝ (Fin 1))
    (_ : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (1 - δ) • x

/-- Definitional equality for `Papers.arxiv_2511_19336.ceSlow`. -/
theorem ceSlow_def
    (x ξ u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    ceSlow x ξ u δ = (1 - δ) • x := rfl

/-- Fast contraction dynamics `(1 / 2) • ξ` used in the non-Lipschitz `zStar` counterexamples. -/
noncomputable def ceFast
    (ξ : EuclideanSpace ℝ (Fin 1)) (_ : EuclideanSpace ℝ (Fin 1))
    (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (1 / 2 : ℝ) • ξ

/-- Definitional equality for `Papers.arxiv_2511_19336.ceFast`. -/
theorem ceFast_def
    (ξ x u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    ceFast ξ x u δ = (1 / 2 : ℝ) • ξ := rfl

/-- Zero fast equilibrium map used in the non-Lipschitz `zStar` counterexamples. -/
noncomputable def ceXiEq
    (_ : EuclideanSpace ℝ (Fin 1)) (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  0

/-- Definitional equality for `Papers.arxiv_2511_19336.ceXiEq`. -/
theorem ceXiEq_def
    (x u : EuclideanSpace ℝ (Fin 1)) :
    ceXiEq x u = 0 := rfl

/-- Suboptimal optimizer step contracting half the distance to `zStar x`. -/
noncomputable def ceOpt
    (zStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (1 * 1)))
    (z : EuclideanSpace ℝ (Fin (1 * 1))) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin (1 * 1)) :=
  zStar x + (1 / 2 : ℝ) • (z - zStar x)

/-- Definitional equality for `Papers.arxiv_2511_19336.ceOpt`. -/
theorem ceOpt_def
    (zStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (1 * 1)))
    (z : EuclideanSpace ℝ (Fin (1 * 1))) (x : EuclideanSpace ℝ (Fin 1)) :
    ceOpt zStar z x = zStar x + (1 / 2 : ℝ) • (z - zStar x) := rfl

/-- Quadratic MPC stage cost whose unique minimizer at `x` has first input
`horizonProj (zStar x)`. -/
noncomputable def ceStageCost
    (zStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (1 * 1)))
    (x : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖u - horizonProj (zStar x)‖ ^ 2 + ‖x‖ ^ 2

/-- Definitional equality for `Papers.arxiv_2511_19336.ceStageCost`. -/
theorem ceStageCost_def
    (zStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (1 * 1)))
    (x u : EuclideanSpace ℝ (Fin 1)) :
    ceStageCost zStar x u = ‖u - horizonProj (zStar x)‖ ^ 2 + ‖x‖ ^ 2 := rfl

private lemma ce_norm_sq_assumptions
    (zStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (1 * 1))) :
    IsSlowFastPlant ceSlow ceFast Set.univ Set.univ Set.univ 1 1 (1 / 2) ∧
      HasExpStableFastManifold ceFast ceXiEq (fun ξ ↦ ‖ξ‖ ^ 2) (fun ξ ↦ (2 : ℝ) • ξ)
        Set.univ Set.univ Set.univ 1 1 1 1 (3 / 4) 2 ∧
      HasExpStableSuboptimalOptimizer (ceOpt zStar) zStar (fun z ↦ ‖z‖ ^ 2)
        (fun z ↦ (2 : ℝ) • z) Set.univ Set.univ Set.univ 1 1 (3 / 4) 2 ∧
      HasExpStableReducedSystem ceSlow ceXiEq zStar (fun x ↦ ‖x‖ ^ 2) (fun x ↦ (2 : ℝ) • x)
        Set.univ 0 (1 / 2) 1 1 (1 / 2) 2 1 ∧
      IsOptimalMPCSolution ceSlow ceXiEq (ceStageCost zStar) (fun x ↦ ‖x‖ ^ 2)
        Set.univ Set.univ Set.univ Set.univ Set.univ (1 / 2) zStar := by
  have hsmooth1 : ∀ d : ℕ, TauCeti.HasLipschitzGrad 2
      (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) (fun v ↦ (2 : ℝ) • v) := by
    intro d
    refine ⟨by norm_num, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
    · simpa [two_smul] using (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨zero_lt_one, zero_lt_one, by norm_num, fun _ _ _ _ _ _ _ _ ↦ trivial,
      fun _ _ _ _ _ _ _ _ ↦ trivial, fun δ hδ x _ _ _ _ _ _ _ _ _ ↦ ?_,
      fun δ _ ξ₁ _ ξ₂ _ x _ u₁ _ u₂ _ ↦ ?_⟩
    · simp only [ceSlow, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hδ.1.le zero_le_one)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · simp only [ceFast, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (norm_nonneg _))
  · refine ⟨zero_le_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
      fun _ _ _ _ ↦ trivial, fun x₁ _ x₂ _ u₁ _ u₂ _ ↦ ?_,
      fun _ _ _ _ _ _ ↦ by simp [ceFast, ceXiEq], hsmooth1 1,
      fun _ _ _ _ _ _ ↦ by simp [ceXiEq], fun δ _ ξ _ x _ u _ ↦ ?_⟩
    · simp only [ceXiEq, sub_self, norm_zero, one_mul, norm_nonneg]
    · simp only [ceFast, ceXiEq, sub_zero, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      nlinarith [sq_nonneg ‖ξ‖]
  · refine ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num,
      fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
      fun x _ ↦ by simp [ceOpt], fun z ↦ sq_nonneg _, hsmooth1 (1 * 1),
      fun _ _ _ _ ↦ ⟨by simp, by simp⟩, fun z _ x _ ↦ ?_⟩
    simp only [ceOpt, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    nlinarith [sq_nonneg ‖z - zStar x‖]
  · refine ⟨trivial, by norm_num, zero_lt_one, zero_lt_one, by norm_num, by norm_num, zero_lt_one,
      fun x _ ↦ (hsmooth1 1).hasFDerivAt x, fun x₁ _ x₂ _ ↦ (hsmooth1 1).lipschitz x₁ x₂,
      fun x _ ↦ by simp, fun δ hδ x _ ↦ ?_, fun δ hδ x _ ↦ ?_⟩
    · simp only [reducedMap_def, ceSlow, sub_zero, norm_smul, mul_pow]
      rw [Real.norm_eq_abs, sq_abs]
      have hδ0 : 0 ≤ δ := hδ.1.le
      have hδ1 : δ ≤ 1 / 2 := hδ.2.le
      have hfac : (1 - δ) ^ 2 * ‖x‖ ^ 2 - ‖x‖ ^ 2 = ((1 - δ) ^ 2 - 1) * ‖x‖ ^ 2 := by ring
      have hcoef : (1 - δ) ^ 2 - 1 ≤ -δ * (1 / 2) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖x‖)
      rw [hfac]
      exact hmul
    · simp only [reducedMap_def, ceSlow, sub_zero]
      have hid : (1 - δ) • x - x = (-δ) • x := by
        rw [sub_smul, one_smul, neg_smul]
        abel
      rw [hid, norm_smul, norm_neg, Real.norm_of_nonneg hδ.1.le, mul_one]
  · intro x _
    refine ⟨trivial, ⟨fun _ ↦ ⟨trivial, trivial⟩, trivial⟩, fun z _ _ hne ↦ ?_⟩
    simp only [finiteHorizonMPCCost_def, Fin.sum_univ_one, Fin.val_zero, ceStageCost]
    have hroll0 : ∀ w : EuclideanSpace ℝ (Fin (1 * 1)),
        reducedRollout ceSlow ceXiEq (1 / 2) x w 0 = x := fun _ ↦ rfl
    have hroll : ∀ w : EuclideanSpace ℝ (Fin (1 * 1)),
        reducedRollout ceSlow ceXiEq (1 / 2) x w 1 = (1 - 1 / 2 : ℝ) • x := by
      intro w
      simp [reducedRollout_succ, ceSlow]
    have hhb : ∀ w : EuclideanSpace ℝ (Fin (1 * 1)),
        horizonBlock w 0 = horizonProj w := fun w ↦ by
      rw [horizonProj_eq_horizonBlock_zero]; rfl
    rw [hroll0, hroll0, hroll, hroll, hhb, hhb]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    have hproj_ne : horizonProj z ≠ horizonProj (zStar x) := by
      intro heq
      apply hne
      ext i
      fin_cases i
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      simp only [horizonProj_apply_coord, Fin.val_zero] at h0
      exact h0
    have hpos : 0 < ‖horizonProj z - horizonProj (zStar x)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hproj_ne))
    linarith

/-- Concrete smooth `zStar` counterexample: choosing `zStar x = (‖x‖ ^ 2) • e₀` (`C^∞`, unique
optimal solution of a quadratic MPC problem) satisfies `IsSlowFastPlant`,
`HasExpStableFastManifold`, `HasExpStableSuboptimalOptimizer`, `HasExpStableReducedSystem`,
convexity of `X`, and `gradG 0 = 0`, yet global exponential stability fails for every `δ > 0`. -/
theorem not_th_main_without_zStar_lipschitz_smooth :
    let e₀ : EuclideanSpace ℝ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ 1
    let zStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (1 * 1)) :=
      fun x ↦ (‖x‖ ^ 2) • e₀
    Continuous zStar ∧ Differentiable ℝ zStar ∧
      IsSlowFastPlant ceSlow ceFast Set.univ Set.univ Set.univ 1 1 (1 / 2) ∧
      HasExpStableFastManifold ceFast ceXiEq (fun ξ ↦ ‖ξ‖ ^ 2) (fun ξ ↦ (2 : ℝ) • ξ)
        Set.univ Set.univ Set.univ 1 1 1 1 (3 / 4) 2 ∧
      HasExpStableSuboptimalOptimizer (ceOpt zStar) zStar (fun z ↦ ‖z‖ ^ 2)
        (fun z ↦ (2 : ℝ) • z) Set.univ Set.univ Set.univ 1 1 (3 / 4) 2 ∧
      HasExpStableReducedSystem ceSlow ceXiEq zStar (fun x ↦ ‖x‖ ^ 2) (fun x ↦ (2 : ℝ) • x)
        Set.univ 0 (1 / 2) 1 1 (1 / 2) 2 1 ∧
      IsOptimalMPCSolution ceSlow ceXiEq (ceStageCost zStar) (fun x ↦ ‖x‖ ^ 2)
        Set.univ Set.univ Set.univ Set.univ Set.univ (1 / 2) zStar ∧
      ¬ (∃ δbar ∈ Ioo (0 : ℝ) (min 1 (min 1 (1 / 2))), ∀ δ ∈ Ioo (0 : ℝ) δbar,
          Dynamics.IsDiscreteGloballyExpStableIn (closedLoopStep ceSlow ceFast (ceOpt zStar) δ)
            (closedLoopDomain Set.univ Set.univ Set.univ)
            (closedLoopEquilibrium ceXiEq zStar 0)) := by
  intro e₀ zStar
  have hass := ce_norm_sq_assumptions zStar
  have hdiff : Differentiable ℝ zStar := by
    have hnormsq : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) :=
      fun x ↦ (hasStrictFDerivAt_norm_sq x).differentiableAt
    exact hnormsq.smul_const e₀
  refine ⟨hdiff.continuous, hdiff, hass.1, hass.2.1, hass.2.2.1, hass.2.2.2.1, hass.2.2.2.2, ?_⟩
  rintro ⟨δbar, hδbar, hges⟩
  have hges_δ := hges (δbar / 2) ⟨half_pos hδbar.1, half_lt_self hδbar.1⟩
  obtain ⟨C, hC, ρ, hρ0, hρ1, hbound⟩ := hges_δ
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  have he₁ : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by simp [e₁, EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg e₁]
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by simp [e₀, EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg e₀]
  let k : ℝ := (Nat.ceil (2 * C) : ℝ) + 1
  have hk_pos : 0 < k := by positivity
  have hk_gt : 2 * C < k := by
    have hc := Nat.le_ceil (2 * C)
    linarith
  let x₀ : EuclideanSpace ℝ (Fin 1) := k • e₁
  let w₀ : ClosedLoopState 1 1 1 1 := mkClosedLoopState x₀ 0 0
  have hw_eq : closedLoopEquilibrium ceXiEq zStar 0 = 0 := by
    have hz0 : zStar 0 = 0 := by simp [zStar]
    have hxi0 : ceXiEq 0 (horizonProj (zStar 0)) = 0 := rfl
    rw [closedLoopEquilibrium_def, hxi0, hz0, mkClosedLoopState_zero]
  have hx₀_norm : ‖x₀‖ = k := by
    rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hk_pos.le]
  have hw₀_norm : ‖w₀ - closedLoopEquilibrium ceXiEq zStar 0‖ = k := by
    rw [hw_eq, sub_zero]
    have hsq : ‖w₀‖ ^ 2 = k ^ 2 := by
      rw [norm_sq_closedLoopState, clSlow_mkClosedLoopState, clFast_mkClosedLoopState,
        clOpt_mkClosedLoopState, hx₀_norm]
      simp
    exact le_antisymm (le_of_sq_le_sq hsq.le hk_pos.le) (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hstep1 := hbound w₀ ⟨trivial, trivial, trivial⟩ 1
  rw [Function.iterate_one, hw₀_norm] at hstep1
  have hopt_lb : k ^ 2 / 2 ≤
      ‖closedLoopStep ceSlow ceFast (ceOpt zStar) (δbar / 2) w₀ -
        closedLoopEquilibrium ceXiEq zStar 0‖ := by
    rw [hw_eq, sub_zero]
    have hsq : (k ^ 2 / 2) ^ 2 ≤
        ‖closedLoopStep ceSlow ceFast (ceOpt zStar) (δbar / 2) w₀‖ ^ 2 := by
      rw [norm_sq_closedLoopState, clOpt_closedLoopStep, clOpt_mkClosedLoopState,
        clSlow_mkClosedLoopState]
      have hA : ‖ceOpt zStar 0 x₀‖ = k ^ 2 / 2 := by
        have hval : ceOpt zStar 0 x₀ = (k ^ 2 / 2) • e₀ := by
          simp only [ceOpt, zStar, hx₀_norm, zero_sub, smul_neg]
          module
        rw [hval, norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
      rw [hA]
      linarith [sq_nonneg ‖clSlow (closedLoopStep ceSlow ceFast (ceOpt zStar) (δbar / 2) w₀)‖,
        sq_nonneg ‖clFast (closedLoopStep ceSlow ceFast (ceOpt zStar) (δbar / 2) w₀)‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hpow1 : ρ ^ 1 ≤ 1 := by simpa using hρ1.le
  have hrhs : C * ρ ^ 1 * k ≤ C * k := by
    calc
      C * ρ ^ 1 * k ≤ C * 1 * k := by gcongr
      _ = C * k := by ring
  nlinarith

/-- Concrete continuous `zStar` counterexample: choosing `zStar x = (Real.sqrt ‖x‖) • e₀`
(continuous on `ℝ`, solving a quadratic MPC problem) satisfies `IsSlowFastPlant`,
`HasExpStableFastManifold`, `HasExpStableSuboptimalOptimizer`, `HasExpStableReducedSystem`,
convexity of `X`, and `gradG 0 = 0`, yet local exponential stability on `Metric.closedBall wStar r`
fails for every `δ ∈ Ioo 0 (1 / 2)` and every radius `r > 0`. -/
theorem not_th_main_local_ges_without_zStar_lipschitz :
    let e₀ : EuclideanSpace ℝ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ 1
    let zStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (1 * 1)) :=
      fun x ↦ (Real.sqrt ‖x‖) • e₀
    Continuous zStar ∧
      IsSlowFastPlant ceSlow ceFast Set.univ Set.univ Set.univ 1 1 (1 / 2) ∧
      HasExpStableFastManifold ceFast ceXiEq (fun ξ ↦ ‖ξ‖ ^ 2) (fun ξ ↦ (2 : ℝ) • ξ)
        Set.univ Set.univ Set.univ 1 1 1 1 (3 / 4) 2 ∧
      HasExpStableSuboptimalOptimizer (ceOpt zStar) zStar (fun z ↦ ‖z‖ ^ 2)
        (fun z ↦ (2 : ℝ) • z) Set.univ Set.univ Set.univ 1 1 (3 / 4) 2 ∧
      HasExpStableReducedSystem ceSlow ceXiEq zStar (fun x ↦ ‖x‖ ^ 2) (fun x ↦ (2 : ℝ) • x)
        Set.univ 0 (1 / 2) 1 1 (1 / 2) 2 1 ∧
      IsOptimalMPCSolution ceSlow ceXiEq (ceStageCost zStar) (fun x ↦ ‖x‖ ^ 2)
        Set.univ Set.univ Set.univ Set.univ Set.univ (1 / 2) zStar ∧
      ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ r > (0 : ℝ),
        ¬ Dynamics.IsDiscreteGloballyExpStableIn (closedLoopStep ceSlow ceFast (ceOpt zStar) δ)
            (Metric.closedBall (closedLoopEquilibrium ceXiEq zStar 0) r)
            (closedLoopEquilibrium ceXiEq zStar 0) := by
  intro e₀ zStar
  have hass := ce_norm_sq_assumptions zStar
  have hcont : Continuous zStar := (Real.continuous_sqrt.comp continuous_norm).smul continuous_const
  refine ⟨hcont, hass.1, hass.2.1, hass.2.2.1, hass.2.2.2.1, hass.2.2.2.2, ?_⟩
  intro δ hδ r hr hges
  obtain ⟨C, hC, ρ, hρ0, hρ1, hbound⟩ := hges
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  have he₁ : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by simp [e₁, EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg e₁]
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by simp [e₀, EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg e₀]
  let t : ℝ := min r (1 / (8 * (C + 1) ^ 2))
  have ht_pos : 0 < t := lt_min hr (by positivity)
  have ht_le_r : t ≤ r := min_le_left _ _
  have ht_lt_C : t < 1 / (4 * (C + 1) ^ 2) := by
    have ht_le : t ≤ 1 / (8 * (C + 1) ^ 2) := min_le_right _ _
    have hlt : 1 / (8 * (C + 1) ^ 2) < 1 / (4 * (C + 1) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos (by linarith : 0 < C + 1)]
    exact ht_le.trans_lt hlt
  let x₀ : EuclideanSpace ℝ (Fin 1) := t • e₁
  let w₀ : ClosedLoopState 1 1 1 1 := mkClosedLoopState x₀ 0 0
  have hw_eq : closedLoopEquilibrium ceXiEq zStar 0 = 0 := by
    have hz0 : zStar 0 = 0 := by simp [zStar]
    have hxi0 : ceXiEq 0 (horizonProj (zStar 0)) = 0 := rfl
    rw [closedLoopEquilibrium_def, hxi0, hz0, mkClosedLoopState_zero]
  have hx₀_norm : ‖x₀‖ = t := by
    rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg ht_pos.le]
  have hw₀_norm : ‖w₀ - closedLoopEquilibrium ceXiEq zStar 0‖ = t := by
    rw [hw_eq, sub_zero]
    have hsq : ‖w₀‖ ^ 2 = t ^ 2 := by
      rw [norm_sq_closedLoopState, clSlow_mkClosedLoopState, clFast_mkClosedLoopState,
        clOpt_mkClosedLoopState, hx₀_norm]
      simp
    exact le_antisymm (le_of_sq_le_sq hsq.le ht_pos.le) (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hw₀_mem : w₀ ∈ Metric.closedBall (closedLoopEquilibrium ceXiEq zStar 0) r := by
    rw [Metric.mem_closedBall, dist_eq_norm, hw₀_norm]
    exact ht_le_r
  have hstep1 := hbound w₀ hw₀_mem 1
  rw [Function.iterate_one, hw₀_norm] at hstep1
  have hopt_lb : (1 / 2 : ℝ) * Real.sqrt t ≤
      ‖closedLoopStep ceSlow ceFast (ceOpt zStar) δ w₀ -
        closedLoopEquilibrium ceXiEq zStar 0‖ := by
    rw [hw_eq, sub_zero]
    have hsq : ((1 / 2 : ℝ) * Real.sqrt t) ^ 2 ≤
        ‖closedLoopStep ceSlow ceFast (ceOpt zStar) δ w₀‖ ^ 2 := by
      rw [norm_sq_closedLoopState, clOpt_closedLoopStep, clOpt_mkClosedLoopState,
        clSlow_mkClosedLoopState]
      have hA : ‖ceOpt zStar 0 x₀‖ = (1 / 2 : ℝ) * Real.sqrt t := by
        have hval : ceOpt zStar 0 x₀ = ((1 / 2 : ℝ) * Real.sqrt t) • e₀ := by
          simp only [ceOpt, zStar, hx₀_norm, zero_sub, smul_neg]
          module
        rw [hval, norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
      rw [hA]
      linarith [sq_nonneg ‖clSlow (closedLoopStep ceSlow ceFast (ceOpt zStar) δ w₀)‖,
        sq_nonneg ‖clFast (closedLoopStep ceSlow ceFast (ceOpt zStar) δ w₀)‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hpow1 : ρ ^ 1 ≤ 1 := by simpa using hρ1.le
  have hrhs : C * ρ ^ 1 * t ≤ C * t := by
    calc
      C * ρ ^ 1 * t ≤ C * 1 * t := by gcongr
      _ = C * t := by ring
  have hmul : (1 / 2 : ℝ) * Real.sqrt t ≤ C * t := hopt_lb.trans (hstep1.trans hrhs)
  have hsq_ct : ((1 / 2 : ℝ) * Real.sqrt t) ^ 2 ≤ (C * t) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmul 2
  rw [mul_pow, Real.sq_sqrt ht_pos.le, mul_pow] at hsq_ct
  have hstrict : C ^ 2 * t ^ 2 < (C + 1) ^ 2 * t ^ 2 := by
    nlinarith [sq_pos_of_pos ht_pos]
  have hlt1 : (C + 1) ^ 2 * t < 1 / 4 := by
    have hmul' := (lt_div_iff₀ (show (0 : ℝ) < 4 * (C + 1) ^ 2 by positivity)).mp ht_lt_C
    linarith
  nlinarith [sq_pos_of_pos ht_pos]

private noncomputable def ceXVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b

@[simp]
private lemma ceXVec_zero (a b : ℝ) : ceXVec a b 0 = a := rfl

@[simp]
private lemma ceXVec_one (a b : ℝ) : ceXVec a b 1 = b := rfl

private noncomputable def ceX1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ a

@[simp]
private lemma ceX1_zero (a : ℝ) : ceX1 a 0 = a := rfl

private lemma ceX1_zero_eq_zero : ceX1 0 = 0 := by
  ext i; simp [ceX1]

private lemma norm_sq_fin2_ceX (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma norm_fin1_ceX (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
  nlinarith [norm_nonneg v, abs_nonneg (v 0)]

private lemma abs_min_sub_min_le (M a b : ℝ) : |min M a - min M b| ≤ |a - b| := by
  rcases le_total M a with hMa | haM <;> rcases le_total M b with hMb | hbM
  · simp [min_eq_left hMa, min_eq_left hMb]
  · rw [min_eq_left hMa, min_eq_right hbM, abs_of_nonneg (sub_nonneg.mpr hbM)]
    exact (sub_le_sub_right hMa b).trans (le_abs_self (a - b))
  · rw [min_eq_right haM, min_eq_left hMb, abs_of_nonpos (sub_nonpos.mpr haM), neg_sub]
    exact (sub_le_sub_right hMb a).trans ((le_abs_self (b - a)).trans_eq (abs_sub_comm b a))
  · simp [min_eq_right haM, min_eq_right hbM]

private def ceXDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ (x 0) ^ 2}

private noncomputable def ceXSlow
    (x : EuclideanSpace ℝ (Fin 2)) (ξ : EuclideanSpace ℝ (Fin 1))
    (_ : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let δ' : ℝ := min δ (1 / 4)
  @ite _ (|x 0| ≤ 1 / 4 ∧ x 0 ≠ 0 ∧ (x 0) ^ 2 / 2 ≤ x 1) (Classical.propDecidable _)
    (ceXVec ((1 + 5 * δ') * x 0) (max 0 (x 1 - δ' * |x 0|)))
    (ceXVec ((1 - δ') * x 0)
      (min (((1 - δ') * x 0) ^ 2) ((1 - δ') ^ 2 * x 1 + δ' * |ξ 0 - x 0|)))

private lemma ceXSlow_eq_of_pos {x : EuclideanSpace ℝ (Fin 2)} {ξ u : EuclideanSpace ℝ (Fin 1)}
    {δ : ℝ} (h : |x 0| ≤ 1 / 4 ∧ x 0 ≠ 0 ∧ (x 0) ^ 2 / 2 ≤ x 1) :
    ceXSlow x ξ u δ =
      ceXVec ((1 + 5 * min δ (1 / 4)) * x 0) (max 0 (x 1 - min δ (1 / 4) * |x 0|)) := by
  dsimp [ceXSlow]
  split_ifs with h'
  · rfl
  · exact absurd h h'

private lemma ceXSlow_eq_of_neg {x : EuclideanSpace ℝ (Fin 2)} {ξ u : EuclideanSpace ℝ (Fin 1)}
    {δ : ℝ} (h : ¬(|x 0| ≤ 1 / 4 ∧ x 0 ≠ 0 ∧ (x 0) ^ 2 / 2 ≤ x 1)) :
    ceXSlow x ξ u δ =
      ceXVec ((1 - min δ (1 / 4)) * x 0)
        (min (((1 - min δ (1 / 4)) * x 0) ^ 2)
          ((1 - min δ (1 / 4)) ^ 2 * x 1 + min δ (1 / 4) * |ξ 0 - x 0|)) :=
  ite_eq_right fun h' ↦ absurd h' h

private noncomputable def ceXFast
    (ξ : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 2))
    (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  ceX1 ((ξ 0 + x 0) / 2)

private noncomputable def ceXXiEq
    (x : EuclideanSpace ℝ (Fin 2)) (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ceX1 (x 0)

private noncomputable def ceXOpt
    (z : EuclideanSpace ℝ (Fin (1 * 1))) (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin (1 * 1)) :=
  (1 / 2 : ℝ) • z

private noncomputable def ceXW (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2 + 1000 * x 1

private noncomputable def ceXGradW (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • x + ceXVec 0 1000

private noncomputable def ceXStageCost
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖u‖ ^ 2 + ‖x‖ ^ 2

private lemma ceX_not_convex : ¬ Convex ℝ ceXDomain := by
  intro hconv
  have h1 : ceXVec 1 1 ∈ ceXDomain := by simp [ceXDomain]
  have h2 : ceXVec (-1) 1 ∈ ceXDomain := by simp [ceXDomain]
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have heq : (1 / 2 : ℝ) • ceXVec 1 1 + (1 / 2 : ℝ) • ceXVec (-1) 1 = ceXVec 0 1 := by
    ext i; fin_cases i <;> simp; norm_num
  rw [heq] at hmid
  norm_num [ceXDomain] at hmid

private lemma ceX_isSlowFastPlant :
    IsSlowFastPlant ceXSlow ceXFast ceXDomain Set.univ Set.univ 1 1 (1 / 2) := by
  refine ⟨zero_lt_one, zero_lt_one, by norm_num, fun x hx ξ _ _ _ δ hδ ↦ ?_,
    fun _ _ _ _ _ _ _ _ ↦ trivial, fun δ hδ x _ ξ₁ _ ξ₂ _ u₁ _ u₂ _ ↦ ?_,
    fun δ _ ξ₁ _ ξ₂ _ x _ u₁ _ u₂ _ ↦ ?_⟩
  · rcases hx with ⟨hx0, hx1_nn, hx1_sq⟩
    let δ' : ℝ := min δ (1 / 4)
    have hδ'0 : 0 ≤ δ' := le_min hδ.le (by norm_num)
    have hδ'1 : δ' ≤ 1 / 4 := min_le_right _ _
    dsimp [ceXSlow, ceXDomain]
    split_ifs with hcond
    · simp only [ceXVec_zero, ceXVec_one]
      refine ⟨?_, le_max_left _ _, max_le (sq_nonneg _) ?_⟩
      · rw [abs_mul, abs_of_pos (by linarith)]
        nlinarith [hcond.1, hδ'1]
      · have hid : ((1 + 5 * δ') * x 0) ^ 2 = (1 + 5 * δ') ^ 2 * (x 0) ^ 2 := by ring
        have hfac : 1 ≤ (1 + 5 * δ') ^ 2 := by nlinarith [sq_nonneg δ']
        have hsq : (x 0) ^ 2 ≤ (1 + 5 * δ') ^ 2 * (x 0) ^ 2 := by nlinarith [sq_nonneg (x 0)]
        rw [hid]
        nlinarith [abs_nonneg (x 0)]
    · simp only [ceXVec_zero, ceXVec_one]
      refine ⟨?_, le_min (sq_nonneg _) (add_nonneg (mul_nonneg (sq_nonneg _) hx1_nn)
        (mul_nonneg hδ'0 (abs_nonneg _))), min_le_left _ _⟩
      rw [abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg (x 0), hx0]
  · let δ' : ℝ := min δ (1 / 4)
    have hδ'0 : 0 ≤ δ' := le_min hδ.1.le (by norm_num)
    have hδ'le : δ' ≤ δ := min_le_left _ _
    dsimp [ceXSlow]
    split_ifs with hcond
    · rw [sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hδ.1.le zero_le_one)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · have hsq : ‖ceXVec ((1 - δ') * x 0) (min (((1 - δ') * x 0) ^ 2)
            ((1 - δ') ^ 2 * x 1 + δ' * |ξ₁ 0 - x 0|)) -
          ceXVec ((1 - δ') * x 0) (min (((1 - δ') * x 0) ^ 2)
            ((1 - δ') ^ 2 * x 1 + δ' * |ξ₂ 0 - x 0|))‖ =
          |min (((1 - δ') * x 0) ^ 2) ((1 - δ') ^ 2 * x 1 + δ' * |ξ₁ 0 - x 0|) -
            min (((1 - δ') * x 0) ^ 2) ((1 - δ') ^ 2 * x 1 + δ' * |ξ₂ 0 - x 0|)| := by
        have h2 : ‖ceXVec ((1 - δ') * x 0) (min (((1 - δ') * x 0) ^ 2)
              ((1 - δ') ^ 2 * x 1 + δ' * |ξ₁ 0 - x 0|)) -
            ceXVec ((1 - δ') * x 0) (min (((1 - δ') * x 0) ^ 2)
              ((1 - δ') ^ 2 * x 1 + δ' * |ξ₂ 0 - x 0|))‖ ^ 2 =
            |min (((1 - δ') * x 0) ^ 2) ((1 - δ') ^ 2 * x 1 + δ' * |ξ₁ 0 - x 0|) -
              min (((1 - δ') * x 0) ^ 2) ((1 - δ') ^ 2 * x 1 + δ' * |ξ₂ 0 - x 0|)| ^ 2 := by
          rw [norm_sq_fin2_ceX]
          simp [sq_abs]
        exact le_antisymm (le_of_sq_le_sq h2.le (abs_nonneg _))
          (le_of_sq_le_sq h2.symm.le (norm_nonneg _))
      have hmin := abs_min_sub_min_le (((1 - δ') * x 0) ^ 2)
        ((1 - δ') ^ 2 * x 1 + δ' * |ξ₁ 0 - x 0|) ((1 - δ') ^ 2 * x 1 + δ' * |ξ₂ 0 - x 0|)
      have hsub : ((1 - δ') ^ 2 * x 1 + δ' * |ξ₁ 0 - x 0|) -
          ((1 - δ') ^ 2 * x 1 + δ' * |ξ₂ 0 - x 0|) = δ' * (|ξ₁ 0 - x 0| - |ξ₂ 0 - x 0|) := by ring
      have habs : δ' * abs (|ξ₁ 0 - x 0| - |ξ₂ 0 - x 0|) ≤
          δ' * |(ξ₁ 0 - x 0) - (ξ₂ 0 - x 0)| :=
        mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) hδ'0
      have hxi : |(ξ₁ 0 - x 0) - (ξ₂ 0 - x 0)| = ‖ξ₁ - ξ₂‖ := by
        rw [norm_fin1_ceX]
        congr 1
        simp only [PiLp.sub_apply]
        ring
      rw [hxi] at habs
      rw [hsub, abs_mul, abs_of_nonneg hδ'0] at hmin
      rw [hsq]
      exact (hmin.trans habs).trans (by nlinarith [norm_nonneg (ξ₁ - ξ₂), norm_nonneg (u₁ - u₂)])
  · dsimp [ceXFast]
    have hdiff : ceX1 ((ξ₁ 0 + x 0) / 2) - ceX1 ((ξ₂ 0 + x 0) / 2) =
        ceX1 ((ξ₁ 0 - ξ₂ 0) / 2) := by
      ext i; fin_cases i; simp; ring
    rw [hdiff, norm_fin1_ceX, norm_fin1_ceX (ξ₁ - ξ₂)]
    simp only [ceX1_zero, PiLp.sub_apply]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (ξ₁ 0 - ξ₂ 0), norm_nonneg (u₁ - u₂)]

private lemma ceX_hasExpStableFastManifold :
    HasExpStableFastManifold ceXFast ceXXiEq (fun ξ ↦ ‖ξ‖ ^ 2) (fun ξ ↦ (2 : ℝ) • ξ)
      ceXDomain Set.univ Set.univ 1 1 1 1 (3 / 4) 2 := by
  have hsmooth1 : TauCeti.HasLipschitzGrad 2
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖ ^ 2) (fun v ↦ (2 : ℝ) • v) := by
    refine ⟨by norm_num, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
    · simpa [two_smul] using (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨zero_le_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    fun _ _ _ _ ↦ trivial, fun x₁ _ x₂ _ u₁ _ u₂ _ ↦ ?_, fun x _ u _ δ _ ↦ ?_,
    hsmooth1, fun _ _ _ _ _ _ ↦ ⟨by simp, by simp⟩, fun δ _ ξ _ x _ u _ ↦ ?_⟩
  · have hsq : ‖ceXXiEq x₁ u₁ - ceXXiEq x₂ u₂‖ ^ 2 ≤
        (1 * ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖) ^ 2 := by
      rw [one_mul, WithLp.prod_norm_sq_eq_of_L2, norm_fin1_ceX, sq_abs]
      change (ceXXiEq x₁ u₁ 0 - ceXXiEq x₂ u₂ 0) ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2
      rw [norm_sq_fin2_ceX]
      simp only [ceXXiEq, ceX1_zero, PiLp.sub_apply]
      nlinarith [sq_nonneg (x₁ 1 - x₂ 1), sq_nonneg ‖u₁ - u₂‖]
    exact le_of_sq_le_sq hsq (mul_nonneg zero_le_one (norm_nonneg _))
  · ext i; fin_cases i; simp [ceXFast, ceXXiEq]
  · have hdiff : (ceXFast ξ x u δ - ceXXiEq x u) 0 = (1 / 2 : ℝ) * (ξ 0 - x 0) := by
      simp [ceXFast, ceXXiEq]; ring
    have hsq : ‖ceXFast ξ x u δ - ceXXiEq x u‖ ^ 2 = (1 / 4 : ℝ) * ‖ξ - ceXXiEq x u‖ ^ 2 := by
      rw [norm_fin1_ceX, norm_fin1_ceX (ξ - ceXXiEq x u), sq_abs, sq_abs, hdiff]
      simp only [PiLp.sub_apply, ceXXiEq, ceX1_zero]
      ring
    dsimp only
    rw [hsq]
    nlinarith [sq_nonneg ‖ξ - ceXXiEq x u‖]

private lemma ceX_hasExpStableSuboptimalOptimizer :
    HasExpStableSuboptimalOptimizer ceXOpt (fun _ ↦ 0) (fun z ↦ ‖z‖ ^ 2)
      (fun z ↦ (2 : ℝ) • z) ceXDomain Set.univ Set.univ 1 1 (3 / 4) 2 := by
  have hsmooth1 : TauCeti.HasLipschitzGrad 2
      (fun v : EuclideanSpace ℝ (Fin (1 * 1)) ↦ ‖v‖ ^ 2) (fun v ↦ (2 : ℝ) • v) := by
    refine ⟨by norm_num, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
    · simpa [two_smul] using (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ ↦ by simp [ceXOpt], fun z ↦ sq_nonneg _, hsmooth1,
    fun _ _ _ _ ↦ ⟨by simp, by simp⟩, fun z _ x _ ↦ ?_⟩
  simp only [ceXOpt, sub_zero, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
  nlinarith [sq_nonneg ‖z‖]

private lemma ceX_isOptimalMPCSolution :
    IsOptimalMPCSolution (T := 1) ceXSlow ceXXiEq ceXStageCost (fun x ↦ ‖x‖ ^ 2)
      ceXDomain Set.univ Set.univ Set.univ Set.univ (1 / 2) (fun _ ↦ 0) := by
  intro x _
  refine ⟨trivial, ⟨fun _ ↦ ⟨trivial, trivial⟩, trivial⟩, fun z _ _ hne ↦ ?_⟩
  simp only [finiteHorizonMPCCost_def, Fin.sum_univ_one, Fin.val_zero, ceXStageCost]
  have hroll0 : ∀ w : EuclideanSpace ℝ (Fin (1 * 1)),
      reducedRollout (T := 1) ceXSlow ceXXiEq (1 / 2) x w 0 = x := fun _ ↦ rfl
  have hroll1 : ∀ w : EuclideanSpace ℝ (Fin (1 * 1)),
      reducedRollout (T := 1) ceXSlow ceXXiEq (1 / 2) x w 1 =
        ceXSlow x (ceX1 (x 0)) 0 (1 / 2) := by
    intro w
    simp [reducedRollout_succ, ceXXiEq]
    rfl
  rw [hroll0, hroll0, hroll1, hroll1]
  have hzero : horizonBlock (T := 1) (0 : EuclideanSpace ℝ (Fin (1 * 1))) 0 = 0 := by
    ext i; fin_cases i; simp
  rw [hzero, norm_zero, zero_pow two_ne_zero, zero_add]
  have hnorm_hb : ‖horizonBlock (T := 1) z 0‖ = ‖z‖ := by
    rw [norm_fin1_ceX, norm_fin1_ceX z]
    rfl
  rw [hnorm_hb]
  have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  linarith

private lemma ceX_reduced_lyapunov_decay {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ceXDomain) :
    ceXW (reducedMap ceXSlow ceXXiEq x (horizonProj (0 : EuclideanSpace ℝ (Fin (1 * 1)))) δ) -
      ceXW x ≤ -δ * 1 * ‖x - 0‖ ^ 2 := by
  rcases hx with ⟨_, hx1_nn, hx1_sq⟩
  have hδ0 : 0 ≤ δ := hδ.1.le
  have hδ4 : δ ≤ 1 / 4 := hδ.2.le
  have hmin_δ : min δ (1 / 4) = δ := min_eq_left hδ4
  rw [sub_zero, reducedMap_def, ceXW, ceXW, norm_sq_fin2_ceX, norm_sq_fin2_ceX]
  dsimp [ceXSlow]
  rw [hmin_δ]
  simp only [ceXXiEq, ceX1_zero, sub_self, abs_zero, mul_zero, add_zero]
  split_ifs with hcond
  · simp only [ceXVec_zero, ceXVec_one]
    have hx0_sq : (x 0) ^ 2 ≤ 1 / 16 := by
      have h : |x 0| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcond.1 2
      rw [sq_abs] at h; linarith
    have hx1_pow : (x 1) ^ 2 ≤ (x 0) ^ 2 := by nlinarith [sq_nonneg (x 0)]
    by_cases hmax : x 1 ≤ δ * |x 0|
    · rw [max_eq_left (sub_nonpos.mpr hmax)]
      have hfac : (1 + 5 * δ) ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), hcond.2.2]
    · have hgt : δ * |x 0| < x 1 := lt_of_not_ge hmax
      rw [max_eq_right (sub_nonneg.mpr hgt.le)]
      have hsq_x0 : (x 0) ^ 2 ≤ (1 / 4 : ℝ) * |x 0| := by
        have h := mul_le_mul_of_nonneg_right hcond.1 (abs_nonneg (x 0))
        nlinarith [sq_abs (x 0)]
      have hδ_norm : δ * ((x 0) ^ 2 + (x 1) ^ 2) ≤ δ * ((1 / 2 : ℝ) * |x 0|) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x 0)]) hδ0
      have hgrow : ((1 + 5 * δ) * x 0) ^ 2 - (x 0) ^ 2 ≤ δ * (65 / 16 : ℝ) * |x 0| := by
        have hδ_x0 : δ * (x 0) ^ 2 ≤ δ * ((1 / 4 : ℝ) * |x 0|) :=
          mul_le_mul_of_nonneg_left hsq_x0 hδ0
        calc ((1 + 5 * δ) * x 0) ^ 2 - (x 0) ^ 2
            = (10 + 25 * δ) * (δ * (x 0) ^ 2) := by ring
          _ ≤ (65 / 4 : ℝ) * (δ * ((1 / 4 : ℝ) * |x 0|)) :=
              mul_le_mul (by linarith) hδ_x0 (mul_nonneg hδ0 (sq_nonneg _)) (by norm_num)
          _ = δ * (65 / 16 : ℝ) * |x 0| := by ring
      have hy_diff : (x 1 - δ * |x 0|) ^ 2 - (x 1) ^ 2 ≤ δ * (1 / 4 : ℝ) * |x 0| := by
        have hid : (x 1 - δ * |x 0|) ^ 2 - (x 1) ^ 2 =
            δ * |x 0| * (-2 * x 1 + δ * |x 0|) := by ring
        rw [hid]
        nlinarith [mul_nonneg hδ0 (abs_nonneg (x 0))]
      linarith [mul_nonneg hδ0 (abs_nonneg (x 0))]
  · simp only [ceXVec_zero, ceXVec_one]
    have hsq_eq : ((1 - δ) * x 0) ^ 2 = (1 - δ) ^ 2 * (x 0) ^ 2 := by ring
    have hmin_eq : min (((1 - δ) * x 0) ^ 2) ((1 - δ) ^ 2 * x 1) = (1 - δ) ^ 2 * x 1 :=
      min_eq_right (hsq_eq ▸ mul_le_mul_of_nonneg_left hx1_sq (sq_nonneg _))
    rw [hmin_eq]
    have hcoef1 : (1 - δ) ^ 2 - 1 ≤ -δ := by nlinarith
    have hcoef2 : (1 - δ) ^ 4 - 1 ≤ -δ := by
      have hid : (1 - δ) ^ 4 - 1 = ((1 - δ) ^ 2 - 1) * ((1 - δ) ^ 2 + 1) := by ring
      rw [hid]
      nlinarith [sq_nonneg (1 - δ)]
    have ht1 : ((1 - δ) * x 0) ^ 2 - (x 0) ^ 2 ≤ -δ * (x 0) ^ 2 := by nlinarith [sq_nonneg (x 0)]
    have ht2 : ((1 - δ) ^ 2 * x 1) ^ 2 - (x 1) ^ 2 ≤ -δ * (x 1) ^ 2 := by
      have hid : ((1 - δ) ^ 2 * x 1) ^ 2 - (x 1) ^ 2 = ((1 - δ) ^ 4 - 1) * (x 1) ^ 2 := by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_right hcoef2 (sq_nonneg _)
    have ht3 : 1000 * ((1 - δ) ^ 2 * x 1 - x 1) ≤ 0 := by nlinarith
    linarith

private lemma ceX_reduced_step_bound {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ceXDomain) :
    ‖reducedMap ceXSlow ceXXiEq x (horizonProj (0 : EuclideanSpace ℝ (Fin (1 * 1)))) δ - x‖ ≤
      δ * 6 * ‖x - 0‖ := by
  rcases hx with ⟨_, hx1_nn, hx1_sq⟩
  have hδ0 : 0 ≤ δ := hδ.1.le
  have hδ4 : δ ≤ 1 / 4 := hδ.2.le
  have hmin_δ : min δ (1 / 4) = δ := min_eq_left hδ4
  have hsq : ‖reducedMap ceXSlow ceXXiEq x (horizonProj (0 : EuclideanSpace ℝ (Fin (1 * 1)))) δ -
        x‖ ^ 2 ≤ (δ * 6 * ‖x - 0‖) ^ 2 := by
    rw [sub_zero, norm_sq_fin2_ceX, mul_pow, mul_pow, norm_sq_fin2_ceX, reducedMap_def]
    dsimp [ceXSlow]
    rw [hmin_δ]
    simp only [ceXXiEq, ceX1_zero, sub_self, abs_zero, mul_zero, add_zero]
    split_ifs with hcond
    · simp only [ceXVec_zero, ceXVec_one]
      have hx0_diff : ((1 + 5 * δ) * x 0 - x 0) ^ 2 = 25 * δ ^ 2 * (x 0) ^ 2 := by ring
      have hx1_abs : |max 0 (x 1 - δ * |x 0|) - x 1| ≤ δ * |x 0| := by
        have hmax_le : max (0 : ℝ) (x 1 - δ * |x 0|) ≤ x 1 :=
          max_le hx1_nn (by linarith [mul_nonneg hδ0 (abs_nonneg (x 0))])
        rw [abs_le]
        exact ⟨by linarith [le_max_right (0 : ℝ) (x 1 - δ * |x 0|)],
          by linarith [mul_nonneg hδ0 (abs_nonneg (x 0))]⟩
      have hx1_sq_diff : (max 0 (x 1 - δ * |x 0|) - x 1) ^ 2 ≤ δ ^ 2 * (x 0) ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hx1_abs 2
        rw [sq_abs, mul_pow, sq_abs] at h
        exact h
      nlinarith [sq_nonneg δ, sq_nonneg (x 0), sq_nonneg (x 1)]
    · simp only [ceXVec_zero, ceXVec_one]
      have hsq_eq : ((1 - δ) * x 0) ^ 2 = (1 - δ) ^ 2 * (x 0) ^ 2 := by ring
      have hmin_eq : min (((1 - δ) * x 0) ^ 2) ((1 - δ) ^ 2 * x 1) = (1 - δ) ^ 2 * x 1 :=
        min_eq_right (hsq_eq ▸ mul_le_mul_of_nonneg_left hx1_sq (sq_nonneg _))
      rw [hmin_eq]
      have hx0_diff : ((1 - δ) * x 0 - x 0) ^ 2 = δ ^ 2 * (x 0) ^ 2 := by ring
      have hx1_diff : ((1 - δ) ^ 2 * x 1 - x 1) ^ 2 ≤ 4 * δ ^ 2 * (x 1) ^ 2 := by
        calc ((1 - δ) ^ 2 * x 1 - x 1) ^ 2
            = (2 - δ) ^ 2 * (δ ^ 2 * (x 1) ^ 2) := by ring
          _ ≤ 4 * (δ ^ 2 * (x 1) ^ 2) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (sq_nonneg δ) (sq_nonneg (x 1)))
          _ = 4 * δ ^ 2 * (x 1) ^ 2 := by ring
      nlinarith [sq_nonneg δ, sq_nonneg (x 0), sq_nonneg (x 1)]
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg hδ0 (by norm_num)) (norm_nonneg _))

private lemma ceX_hasExpStableReducedSystem :
    HasExpStableReducedSystem ceXSlow ceXXiEq
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin (1 * 1)))) ceXW ceXGradW
      ceXDomain 0 (1 / 4) 1 1001 1 2 6 := by
  refine ⟨by simp [ceXDomain], by norm_num, zero_lt_one, by norm_num, zero_lt_one,
    by norm_num, by norm_num, fun x _ ↦ ?_, fun x₁ _ x₂ _ ↦ ?_, fun x hx ↦ ?_,
    fun _ hδ _ hx ↦ ceX_reduced_lyapunov_decay hδ hx,
    fun _ hδ _ hx ↦ ceX_reduced_step_bound hδ hx⟩
  · have hc : ceXW = fun v : EuclideanSpace ℝ (Fin 2) ↦
        ‖v‖ ^ 2 + ⟪ceXVec 0 1000, v⟫ := by
      ext v
      rw [ceXW, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [ceXVec]
      ring
    rw [hc]
    have hf := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add
      (innerSL ℝ (ceXVec 0 1000)).hasFDerivAt
    have hlin : (2 : ℕ) • innerSL ℝ x + innerSL ℝ (ceXVec 0 1000) =
        innerSL ℝ (ceXGradW x) := by
      ext v
      simp [ceXGradW, two_smul]
    exact hf.congr_fderiv hlin
  · have hsub : ceXGradW x₁ - ceXGradW x₂ = (2 : ℝ) • (x₁ - x₂) := by
      dsimp [ceXGradW]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  · rcases hx with ⟨_, hx1_nn, hx1_sq⟩
    rw [sub_zero, ceXW, one_mul, norm_sq_fin2_ceX]
    refine ⟨by linarith, by nlinarith⟩

private lemma ceX_two_step {δ a b : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4))
    (ha0 : 0 < a) (ha_ub : a ≤ δ ^ 2 / 10) (hb0 : 0 ≤ b) (hb_ub : b ≤ a / (1 + 2 * δ)) :
    let w := mkClosedLoopState (ceXVec a 0) (ceX1 b) (0 : EuclideanSpace ℝ (Fin (1 * 1)))
    let a' := (1 + 5 * δ) * (1 - δ) * a
    let b' := b / 4 + (3 / 4 - δ / 2) * a
    (closedLoopStep ceXSlow ceXFast ceXOpt δ)^[2] w =
        mkClosedLoopState (ceXVec a' 0) (ceX1 b') 0 ∧
      (1 + 2 * δ) * a ≤ a' ∧ a' ≤ (9 / 4 : ℝ) * a ∧
      0 ≤ b' ∧ b' ≤ a' / (1 + 2 * δ) := by
  intro w a' b'
  have hδ0 : 0 < δ := hδ.1
  have hδ4 : δ < 1 / 4 := hδ.2
  have hmin_δ : min δ (1 / 4) = δ := min_eq_left hδ4.le
  have h12δ : 0 < 1 + 2 * δ := by linarith
  have hb_mul : (1 + 2 * δ) * b ≤ a := by
    have := (le_div_iff₀ h12δ).mp hb_ub
    linarith
  have hba : b ≤ a := by nlinarith
  have hstep1 : closedLoopStep ceXSlow ceXFast ceXOpt δ w =
      mkClosedLoopState (ceXVec ((1 - δ) * a) (((1 - δ) * a) ^ 2))
        (ceX1 ((b + a) / 2)) 0 := by
    have hs1 : ceXSlow (clSlow w) (clFast w) (horizonProj (clOpt w)) δ =
        ceXVec ((1 - δ) * a) (((1 - δ) * a) ^ 2) := by
      dsimp only [w]
      rw [clSlow_mkClosedLoopState, clFast_mkClosedLoopState]
      have hcond : ¬(|(ceXVec a 0) 0| ≤ 1 / 4 ∧ (ceXVec a 0) 0 ≠ 0 ∧
          ((ceXVec a 0) 0) ^ 2 / 2 ≤ (ceXVec a 0) 1) := by
        simp only [ceXVec_zero, ceXVec_one]
        rintro ⟨_, _, hle⟩
        have : 0 < a ^ 2 / 2 := half_pos (sq_pos_of_pos ha0)
        linarith
      rw [ceXSlow_eq_of_neg hcond, hmin_δ]
      simp only [ceXVec_zero, ceXVec_one, ceX1_zero, mul_zero, zero_add]
      have hmin_eq : min (((1 - δ) * a) ^ 2) (δ * |b - a|) = ((1 - δ) * a) ^ 2 := by
        refine min_eq_left ?_
        have hba_abs : |b - a| = a - b := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
        have h1 : 2 * δ * a ≤ (3 / 2 : ℝ) * (a - b) := by nlinarith
        have h2 : (4 / 3 : ℝ) * δ * a ≤ a - b := by linarith
        have h3_fac : (1 - δ) ^ 2 ≤ 1 := by nlinarith
        have h3 : ((1 - δ) * a) ^ 2 ≤ a ^ 2 := by
          calc ((1 - δ) * a) ^ 2 = (1 - δ) ^ 2 * a ^ 2 := by ring
            _ ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right h3_fac (sq_nonneg a)
            _ = a ^ 2 := one_mul _
        have h4 : a ^ 2 ≤ (δ ^ 2 / 10) * a := by
          have := mul_le_mul_of_nonneg_right ha_ub ha0.le
          linarith [show a ^ 2 = a * a by ring]
        have h5 : (δ ^ 2 / 10) * a ≤ (4 / 3 : ℝ) * δ ^ 2 * a := by
          nlinarith [sq_nonneg δ, ha0]
        rw [hba_abs]
        nlinarith
      rw [hmin_eq]
    have hf1 : ceXFast (clFast w) (clSlow w) (horizonProj (clOpt w)) δ =
        ceX1 ((b + a) / 2) := rfl
    have ho1 : ceXOpt (clOpt w) (clSlow w) = 0 := by simp [w, ceXOpt]
    rw [closedLoopStep_eq_mkClosedLoopState, hs1, hf1, ho1]
  have hstep2 : (closedLoopStep ceXSlow ceXFast ceXOpt δ)^[2] w =
      mkClosedLoopState (ceXVec a' 0) (ceX1 b') 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hstep1]
    set w₁ := mkClosedLoopState (ceXVec ((1 - δ) * a) (((1 - δ) * a) ^ 2))
      (ceX1 ((b + a) / 2)) (0 : EuclideanSpace ℝ (Fin (1 * 1)))
    have hs2 : ceXSlow (clSlow w₁) (clFast w₁) (horizonProj (clOpt w₁)) δ = ceXVec a' 0 := by
      dsimp only [w₁]
      rw [clSlow_mkClosedLoopState, clFast_mkClosedLoopState]
      have hpos1 : 0 < (1 - δ) * a := mul_pos (by linarith) ha0
      have hcond : |(ceXVec ((1 - δ) * a) (((1 - δ) * a) ^ 2)) 0| ≤ 1 / 4 ∧
          (ceXVec ((1 - δ) * a) (((1 - δ) * a) ^ 2)) 0 ≠ 0 ∧
          ((ceXVec ((1 - δ) * a) (((1 - δ) * a) ^ 2)) 0) ^ 2 / 2 ≤
            (ceXVec ((1 - δ) * a) (((1 - δ) * a) ^ 2)) 1 := by
        simp only [ceXVec_zero, ceXVec_one]
        refine ⟨?_, hpos1.ne', by linarith [sq_nonneg ((1 - δ) * a)]⟩
        rw [abs_of_pos hpos1]
        nlinarith
      rw [ceXSlow_eq_of_pos hcond, hmin_δ]
      simp only [ceXVec_zero, ceXVec_one]
      have hmax0 : max (0 : ℝ) (((1 - δ) * a) ^ 2 - δ * |(1 - δ) * a|) = 0 := by
        refine max_eq_left ?_
        rw [abs_of_pos hpos1]
        have hle_δ : (1 - δ) * a ≤ δ := by nlinarith [sq_nonneg δ]
        nlinarith
      rw [hmax0]
      congr 1
      dsimp [a']
      ring
    have hf2 : ceXFast (clFast w₁) (clSlow w₁) (horizonProj (clOpt w₁)) δ = ceX1 b' := by
      dsimp only [w₁]
      rw [clFast_mkClosedLoopState, clSlow_mkClosedLoopState]
      dsimp [ceXFast, b']
      congr 1
      ring
    have ho2 : ceXOpt (clOpt w₁) (clSlow w₁) = 0 := by simp [w₁, ceXOpt]
    rw [closedLoopStep_eq_mkClosedLoopState, hs2, hf2, ho2]
  have hfac_lb : 1 + 2 * δ ≤ (1 + 5 * δ) * (1 - δ) := by nlinarith
  have hfac_ub : (1 + 5 * δ) * (1 - δ) ≤ 9 / 4 := by nlinarith
  have ha'_lb : (1 + 2 * δ) * a ≤ a' := by
    have hm := mul_le_mul_of_nonneg_right hfac_lb ha0.le
    simpa only [a', mul_assoc] using hm
  have ha'_ub : a' ≤ (9 / 4 : ℝ) * a := by
    have hm := mul_le_mul_of_nonneg_right hfac_ub ha0.le
    simpa only [a', mul_assoc] using hm
  have hb'_nn : 0 ≤ b' := by
    dsimp [b']
    nlinarith
  have hb'_ub : b' ≤ a' / (1 + 2 * δ) := by
    refine (le_div_iff₀ h12δ).mpr ?_
    have hb'_le_a : b' ≤ a := by dsimp [b']; nlinarith
    have hmul : b' * (1 + 2 * δ) ≤ (1 + 2 * δ) * a := by nlinarith
    exact hmul.trans ha'_lb
  exact ⟨hstep2, ha'_lb, ha'_ub, hb'_nn, hb'_ub⟩

/-- Concrete non-convex cusp domain `X` counterexample:
`X = {x ∈ ℝ² | |x 0| ≤ 1 ∧ 0 ≤ x 1 ≤ (x 0)²}` satisfies `IsSlowFastPlant`,
`HasExpStableFastManifold`, `gradG 0 = 0`, `HasExpStableSuboptimalOptimizer`,
`HasExpStableReducedSystem`, `IsOptimalMPCSolution`, and Lipschitz `zStar`, yet fails both
closed-loop global exponential stability and local exponential stability on
`closedLoopDomain X Xi Z ∩ closedBall wStar r` for every `δ ∈ Ioo 0 (1 / 4)` and every `r > 0`. -/
theorem not_th_main_without_convex_X :
    let v2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun a b ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b
    let v1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun a ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ a
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | |x 0| ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ (x 0) ^ 2}
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2) := fun x ξ _ δ ↦
      let δ' : ℝ := min δ (1 / 4)
      @ite _ (|x 0| ≤ 1 / 4 ∧ x 0 ≠ 0 ∧ (x 0) ^ 2 / 2 ≤ x 1) (Classical.propDecidable _)
        (v2 ((1 + 5 * δ') * x 0) (max 0 (x 1 - δ' * |x 0|)))
        (v2 ((1 - δ') * x 0)
          (min (((1 - δ') * x 0) ^ 2) ((1 - δ') ^ 2 * x 1 + δ' * |ξ 0 - x 0|)))
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun ξ x _ _ ↦ v1 ((ξ 0 + x 0) / 2)
    let xiEq : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun x _ ↦ v1 (x 0)
    let A : EuclideanSpace ℝ (Fin (1 * 1)) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin (1 * 1)) := fun z _ ↦ (1 / 2 : ℝ) • z
    let zStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (1 * 1)) := fun _ ↦ 0
    let cG : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦ ‖ξ‖ ^ 2
    let gradG : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun ξ ↦ (2 : ℝ) • ξ
    let cL : EuclideanSpace ℝ (Fin (1 * 1)) → ℝ := fun z ↦ ‖z‖ ^ 2
    let gradL : EuclideanSpace ℝ (Fin (1 * 1)) → EuclideanSpace ℝ (Fin (1 * 1)) :=
      fun z ↦ (2 : ℝ) • z
    let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 + 1000 * x 1
    let gradW : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (2 : ℝ) • x + v2 0 1000
    let stageCost : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x u ↦ ‖u‖ ^ 2 + ‖x‖ ^ 2
    ¬ Convex ℝ X ∧ gradG 0 = 0 ∧
      IsSlowFastPlant f g X Set.univ Set.univ 1 1 (1 / 2) ∧
      HasExpStableFastManifold g xiEq cG gradG X Set.univ Set.univ 1 1 1 1 (3 / 4) 2 ∧
      HasExpStableSuboptimalOptimizer A zStar cL gradL X Set.univ Set.univ 1 1 (3 / 4) 2 ∧
      HasExpStableReducedSystem f xiEq zStar W gradW X 0 (1 / 4) 1 1001 1 2 6 ∧
      IsOptimalMPCSolution (T := 1) f xiEq stageCost (fun x ↦ ‖x‖ ^ 2)
        X Set.univ Set.univ Set.univ Set.univ (1 / 2) zStar ∧
      (∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖zStar x₁ - zStar x₂‖ ≤ 0 * ‖x₁ - x₂‖) ∧
      (∀ δ ∈ Ioo (0 : ℝ) (1 / 4), ∀ r > (0 : ℝ),
        ¬ Dynamics.IsDiscreteGloballyExpStableIn (closedLoopStep f g A δ)
            (closedLoopDomain X Set.univ Set.univ ∩
              Metric.closedBall (closedLoopEquilibrium xiEq zStar 0) r)
            (closedLoopEquilibrium xiEq zStar 0)) ∧
      ¬ (∃ δbar ∈ Ioo (0 : ℝ) (min 1 (min 1 (1 / 4))), ∀ δ ∈ Ioo (0 : ℝ) δbar,
          Dynamics.IsDiscreteGloballyExpStableIn (closedLoopStep f g A δ)
            (closedLoopDomain X Set.univ Set.univ)
            (closedLoopEquilibrium xiEq zStar 0)) := by
  intro v2 v1 X f g xiEq A zStar cG gradG cL gradL W gradW stageCost
  have hnot_local : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), ∀ r > (0 : ℝ),
      ¬ Dynamics.IsDiscreteGloballyExpStableIn (closedLoopStep f g A δ)
          (closedLoopDomain X Set.univ Set.univ ∩
            Metric.closedBall (closedLoopEquilibrium xiEq zStar 0) r)
          (closedLoopEquilibrium xiEq zStar 0) := by
    intro δ hδ r hr hges
    obtain ⟨C, hC, ρ, hρ0, hρ1, hbound⟩ := hges
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one hC) hρ1
    have hρ2M : C * ρ ^ (2 * M) < 1 := by
      have hpow : ρ ^ (2 * M) ≤ ρ ^ M := by
        rcases eq_or_ne M 0 with rfl | hM0
        · simp
        · exact pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
      have hlt : ρ ^ (2 * M) < 1 / C := hpow.trans_lt hM
      exact (lt_div_iff₀' hC).mp hlt
    let r₀ : ℝ := min (min r 1) ((δ ^ 2 / 10) / (9 / 4 : ℝ) ^ M)
    have hr₀_pos : 0 < r₀ := by
      have hδ0 : 0 < δ := hδ.1
      have h1 : 0 < (δ ^ 2 / 10) / (9 / 4 : ℝ) ^ M := by positivity
      exact lt_min (lt_min hr zero_lt_one) h1
    have hr₀_le_r : r₀ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
    have hr₀_le_1 : r₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hr₀_ub : (9 / 4 : ℝ) ^ M * r₀ ≤ δ ^ 2 / 10 :=
      (le_div_iff₀' (by positivity : (0 : ℝ) < (9 / 4 : ℝ) ^ M)).mp (min_le_right _ _)
    let w₀ : ClosedLoopState 2 1 1 1 := mkClosedLoopState (ceXVec r₀ 0) 0 0
    have hw_eq : closedLoopEquilibrium xiEq zStar 0 = 0 := by
      rw [closedLoopEquilibrium_def]
      have hxi : xiEq 0 (horizonProj (zStar 0)) = 0 := by
        ext i; simp [xiEq, v1]
      rw [hxi, show zStar 0 = 0 from rfl, mkClosedLoopState_zero]
    have hw₀_norm : ‖w₀‖ = r₀ := by
      have hsq : ‖w₀‖ ^ 2 = r₀ ^ 2 := by
        rw [norm_sq_closedLoopState]
        simp [w₀, norm_sq_fin2_ceX]
      exact le_antisymm (le_of_sq_le_sq hsq.le hr₀_pos.le)
        (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
    have hw₀_mem : w₀ ∈ closedLoopDomain X Set.univ Set.univ ∩
        Metric.closedBall (closedLoopEquilibrium xiEq zStar 0) r := by
      refine ⟨⟨⟨?_, le_refl 0, sq_nonneg r₀⟩, trivial, trivial⟩, ?_⟩
      · simpa [w₀, abs_of_pos hr₀_pos] using hr₀_le_1
      · rw [Metric.mem_closedBall, dist_eq_norm, hw_eq, sub_zero, hw₀_norm]
        exact hr₀_le_r
    have hind : ∀ k : ℕ, k ≤ M → ∃ a b : ℝ,
        (1 + 2 * δ) ^ k * r₀ ≤ a ∧ a ≤ (9 / 4 : ℝ) ^ k * r₀ ∧
          0 ≤ b ∧ b ≤ a / (1 + 2 * δ) ∧
          (closedLoopStep f g A δ)^[2 * k] w₀ = mkClosedLoopState (ceXVec a 0) (ceX1 b) 0 := by
      intro k hk
      have h12δ : 0 < 1 + 2 * δ := by linarith [hδ.1]
      induction k with
      | zero =>
          refine ⟨r₀, 0, by simp, by simp, le_refl 0, div_nonneg hr₀_pos.le h12δ.le, ?_⟩
          simp [w₀, ceX1_zero_eq_zero]
      | succ k ih =>
          obtain ⟨a, b, ha_lb, ha_ub, hb0, hb_ub, heq⟩ := ih (by omega)
          have ha_pos : 0 < a := lt_of_lt_of_le (mul_pos (pow_pos (by linarith [hδ.1]) k) hr₀_pos)
            ha_lb
          have ha_d2 : a ≤ δ ^ 2 / 10 := by
            have hpow : (9 / 4 : ℝ) ^ k ≤ (9 / 4 : ℝ) ^ M :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hmul := mul_le_mul_of_nonneg_right hpow hr₀_pos.le
            exact ha_ub.trans (hmul.trans hr₀_ub)
          obtain ⟨h2, ha'_lb, ha'_ub, hb'0, hb'_ub⟩ :=
            ceX_two_step hδ ha_pos ha_d2 hb0 hb_ub
          refine ⟨(1 + 5 * δ) * (1 - δ) * a, b / 4 + (3 / 4 - δ / 2) * a,
            ?_, ?_, hb'0, hb'_ub, ?_⟩
          · rw [pow_succ', mul_assoc]
            exact le_trans (mul_le_mul_of_nonneg_left ha_lb (by linarith [hδ.1])) ha'_lb
          · rw [pow_succ, mul_assoc]
            calc (1 + 5 * δ) * ((1 - δ) * a)
                = (1 + 5 * δ) * (1 - δ) * a := by ring
              _ ≤ (9 / 4 : ℝ) * a := ha'_ub
              _ ≤ (9 / 4 : ℝ) * ((9 / 4 : ℝ) ^ k * r₀) :=
                  mul_le_mul_of_nonneg_left ha_ub (by norm_num)
              _ = (9 / 4 : ℝ) ^ k * (9 / 4 : ℝ) * r₀ := by ring
          · have hid : 2 * (k + 1) = 2 + 2 * k := by omega
            rw [hid, Function.iterate_add_apply, heq]
            exact h2
    obtain ⟨a, b, ha_lb, _, _, _, heq⟩ := hind M (le_refl M)
    have hr₀_le_a : r₀ ≤ a := by
      have hpow : 1 ≤ (1 + 2 * δ) ^ M := one_le_pow₀ (by linarith [hδ.1])
      nlinarith
    have ha_le_norm : a ≤ ‖(closedLoopStep f g A δ)^[2 * M] w₀ -
        closedLoopEquilibrium xiEq zStar 0‖ := by
      rw [hw_eq, sub_zero, heq]
      have hsq : a ^ 2 ≤ ‖mkClosedLoopState (ceXVec a 0) (ceX1 b)
          (0 : EuclideanSpace ℝ (Fin (1 * 1)))‖ ^ 2 := by
        rw [norm_sq_closedLoopState, clSlow_mkClosedLoopState, norm_sq_fin2_ceX]
        simp
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    simp only [hw_eq, sub_zero] at ha_le_norm
    have hbd := hbound w₀ hw₀_mem (2 * M)
    simp only [hw_eq, sub_zero, hw₀_norm] at hbd
    have hlt : C * ρ ^ (2 * M) * r₀ < r₀ := by nlinarith
    linarith
  refine ⟨ceX_not_convex, by simp [gradG], ceX_isSlowFastPlant, ceX_hasExpStableFastManifold,
    ceX_hasExpStableSuboptimalOptimizer, ceX_hasExpStableReducedSystem, ceX_isOptimalMPCSolution,
    fun x₁ _ x₂ _ ↦ by simp [zStar], hnot_local, ?_⟩
  rintro ⟨δbar, hδbar, hges⟩
  have hδhalf : δbar / 2 ∈ Ioo (0 : ℝ) δbar := ⟨half_pos hδbar.1, half_lt_self hδbar.1⟩
  have hδquarter : δbar / 2 ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨half_pos hδbar.1, (half_lt_self hδbar.1).trans
      (hδbar.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
  exact hnot_local (δbar / 2) hδquarter 1 zero_lt_one
    ((hges (δbar / 2) hδhalf).mono Set.inter_subset_left)

end ErrataCounterexamples

section IntendedDomainWitness

/-- Forward-Euler discretized linearized damped pendulum slow plant map on `ℝ² × ℝ × ℝ`. -/
noncomputable def linPendulumSlow
    (x : EuclideanSpace ℝ (Fin 2)) (ξ : EuclideanSpace ℝ (Fin 1))
    (_ : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then x 0 + δ * x 1 else x 1 + δ * (-x 0 - x 1 + ξ 0)

/-- Definitional equality for `Papers.arxiv_2511_19336.linPendulumSlow`. -/
theorem linPendulumSlow_def
    (x : EuclideanSpace ℝ (Fin 2)) (ξ u : EuclideanSpace ℝ (Fin 1)) (δ : ℝ) :
    linPendulumSlow x ξ u δ = WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then x 0 + δ * x 1 else x 1 + δ * (-x 0 - x 1 + ξ 0) := rfl

/-- Quadratic MPC stage cost `‖x‖² + ‖u‖²` for the linearized pendulum witness. -/
noncomputable def linPendulumStageCost
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖x‖ ^ 2 + ‖u‖ ^ 2

/-- Definitional equality for `Papers.arxiv_2511_19336.linPendulumStageCost`. -/
theorem linPendulumStageCost_def
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    linPendulumStageCost x u = ‖x‖ ^ 2 + ‖u‖ ^ 2 := rfl

/-- Quadratic MPC terminal cost `‖x‖²` for the linearized pendulum witness. -/
noncomputable def linPendulumTermCost (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2

/-- Definitional equality for `Papers.arxiv_2511_19336.linPendulumTermCost`. -/
theorem linPendulumTermCost_def (x : EuclideanSpace ℝ (Fin 2)) :
    linPendulumTermCost x = ‖x‖ ^ 2 := rfl

/-- Closed-form unique `T = 2` optimal MPC input sequence for the linearized pendulum witness. -/
noncomputable def linPendulumZStar
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin (2 * 1)) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then (1 / 21 : ℝ) * x 0 - (2 / 21 : ℝ) * x 1
    else (1 / 5 : ℝ) * x 0 + (1 / 10 : ℝ) * x 1

/-- Definitional equality for `Papers.arxiv_2511_19336.linPendulumZStar`. -/
theorem linPendulumZStar_def (x : EuclideanSpace ℝ (Fin 2)) :
    linPendulumZStar x = WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then (1 / 21 : ℝ) * x 0 - (2 / 21 : ℝ) * x 1
      else (1 / 5 : ℝ) * x 0 + (1 / 10 : ℝ) * x 1 := rfl

@[simp]
theorem linPendulumZStar_zero (x : EuclideanSpace ℝ (Fin 2)) :
    linPendulumZStar x 0 = (1 / 21 : ℝ) * x 0 - (2 / 21 : ℝ) * x 1 := rfl

@[simp]
theorem linPendulumZStar_one (x : EuclideanSpace ℝ (Fin 2)) :
    linPendulumZStar x 1 = (1 / 5 : ℝ) * x 0 + (1 / 10 : ℝ) * x 1 := rfl

@[simp]
theorem horizonProj_linPendulumZStar_zero (x : EuclideanSpace ℝ (Fin 2)) :
    horizonProj (linPendulumZStar x) 0 = (1 / 21 : ℝ) * x 0 - (2 / 21 : ℝ) * x 1 := rfl

/-- One-step gradient-descent suboptimal MPC optimizer map for the linearized pendulum witness. -/
noncomputable def linPendulumOpt
    (z : EuclideanSpace ℝ (Fin (2 * 1))) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin (2 * 1)) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then z 0 - (1 / 2 : ℝ) * ((21 / 8 : ℝ) * (z 0 - linPendulumZStar x 0))
    else z 1 - (1 / 2 : ℝ) * ((5 / 2 : ℝ) * (z 1 - linPendulumZStar x 1))

/-- Definitional equality for `Papers.arxiv_2511_19336.linPendulumOpt`. -/
theorem linPendulumOpt_def
    (z : EuclideanSpace ℝ (Fin (2 * 1))) (x : EuclideanSpace ℝ (Fin 2)) :
    linPendulumOpt z x = WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then z 0 - (1 / 2 : ℝ) * ((21 / 8 : ℝ) * (z 0 - linPendulumZStar x 0))
      else z 1 - (1 / 2 : ℝ) * ((5 / 2 : ℝ) * (z 1 - linPendulumZStar x 1)) := rfl

/-- Quadratic Lyapunov function `3 x₀² + 2 x₀ x₁ + x₁²` for the reduced linearized pendulum. -/
noncomputable def linPendulumW (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 * (x 0) ^ 2 + 2 * (x 0) * (x 1) + (x 1) ^ 2

/-- Definitional equality for `Papers.arxiv_2511_19336.linPendulumW`. -/
theorem linPendulumW_def (x : EuclideanSpace ℝ (Fin 2)) :
    linPendulumW x = 3 * (x 0) ^ 2 + 2 * (x 0) * (x 1) + (x 1) ^ 2 := rfl

/-- Exact Euclidean gradient of `linPendulumW`. -/
noncomputable def linPendulumGradW (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then 6 * x 0 + 2 * x 1 else 2 * x 0 + 2 * x 1

/-- Definitional equality for `Papers.arxiv_2511_19336.linPendulumGradW`. -/
theorem linPendulumGradW_def (x : EuclideanSpace ℝ (Fin 2)) :
    linPendulumGradW x = WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then 6 * x 0 + 2 * x 1 else 2 * x 0 + 2 * x 1 := rfl

private lemma linPendulum_isSlowFastPlant :
    IsSlowFastPlant linPendulumSlow (pendulumFast 1 2 1)
      Set.univ Set.univ Set.univ 1 1 (max |1 - 1 / 2| (max (1 / 2) (1 / 2))) := by
  have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg v, abs_nonneg (v 0)]
  have hnorm2_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := fun x ↦ by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hLg_pos : (0 : ℝ) < max |1 - 1 / 2| (max (1 / 2) (1 / 2)) := by norm_num
  refine ⟨zero_lt_one, zero_lt_one, hLg_pos, fun _ _ _ _ _ _ _ _ ↦ trivial,
    fun _ _ _ _ _ _ _ _ ↦ trivial, fun δ hδ x _ ξ₁ _ ξ₂ _ u₁ _ u₂ _ ↦ ?_,
    fun δ _ ξ₁ _ ξ₂ _ x _ u₁ _ u₂ _ ↦ ?_⟩
  · have hsq : ‖linPendulumSlow x ξ₁ u₁ δ - linPendulumSlow x ξ₂ u₂ δ‖ ^ 2 =
        (δ * |ξ₁ 0 - ξ₂ 0|) ^ 2 := by
      rw [hnorm2_sq]
      simp only [linPendulumSlow, PiLp.sub_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [mul_pow, sq_abs]
      ring
    have hdiff : ‖linPendulumSlow x ξ₁ u₁ δ - linPendulumSlow x ξ₂ u₂ δ‖ = δ * ‖ξ₁ - ξ₂‖ := by
      rw [hnorm1 (ξ₁ - ξ₂)]
      have hid : |(ξ₁ - ξ₂) 0| = |ξ₁ 0 - ξ₂ 0| := rfl
      rw [hid]
      exact le_antisymm
        (le_of_sq_le_sq hsq.le (mul_nonneg hδ.1.le (abs_nonneg _)))
        (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
    rw [hdiff, mul_one]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hδ.1.le
  · have hdiff : ‖pendulumFast 1 2 1 ξ₁ x u₁ δ - pendulumFast 1 2 1 ξ₂ x u₂ δ‖ =
        |(1 - 1 / 2 : ℝ) * (ξ₁ 0 - ξ₂ 0) + (1 / 2 : ℝ) * (u₁ 0 - u₂ 0)| := by
      rw [hnorm1]
      simp only [PiLp.sub_apply, pendulumFast_apply_zero]
      congr 1; ring
    rw [hdiff, hnorm1 (ξ₁ - ξ₂), hnorm1 (u₁ - u₂)]
    have htri := abs_add_le ((1 - 1 / 2 : ℝ) * (ξ₁ 0 - ξ₂ 0)) ((1 / 2 : ℝ) * (u₁ 0 - u₂ 0))
    rw [abs_mul, abs_mul] at htri
    have h1 : |1 - (1 / 2 : ℝ)| ≤ max |1 - (1 / 2 : ℝ)| (max (1 / 2 : ℝ) (1 / 2 : ℝ)) :=
      le_max_left _ _
    have h2 : |(1 / 2 : ℝ)| ≤ max |1 - (1 / 2 : ℝ)| (max (1 / 2 : ℝ) (1 / 2 : ℝ)) := by norm_num
    have hξ0 : |ξ₁ 0 - ξ₂ 0| = |(ξ₁ - ξ₂) 0| := rfl
    have hu0 : |u₁ 0 - u₂ 0| = |(u₁ - u₂) 0| := rfl
    rw [hξ0, hu0] at htri
    exact htri.trans (add_le_add
      (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)))

private lemma linPendulum_hasExpStableSuboptimalOptimizer :
    HasExpStableSuboptimalOptimizer linPendulumOpt linPendulumZStar
      (fun z : EuclideanSpace ℝ (Fin (2 * 1)) ↦ ‖z‖ ^ 2) (fun z ↦ (2 : ℝ) • z)
      Set.univ Set.univ Set.univ 1 1 (1 / 2) 2 := by
  have hnorm2_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := fun x ↦ by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hsmoothL : TauCeti.HasLipschitzGrad 2
      (fun z : EuclideanSpace ℝ (Fin (2 * 1)) ↦ ‖z‖ ^ 2) (fun z ↦ (2 : ℝ) • z) := by
    refine ⟨by norm_num, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · simpa [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun x _ ↦ ?_,
    fun z ↦ sq_nonneg _, hsmoothL, fun z _ x _ ↦ ?_, fun z _ x _ ↦ ?_⟩
  · ext i; fin_cases i
    · simp [linPendulumOpt, linPendulumZStar]
    · simp [linPendulumOpt, linPendulumZStar]
  · simp only [one_mul, le_refl, and_self]
  · have h0 : (linPendulumOpt z x - linPendulumZStar x) 0 =
        -(5 / 16 : ℝ) * (z 0 - linPendulumZStar x 0) := by
      simp [linPendulumOpt, linPendulumZStar]; ring
    have h1 : (linPendulumOpt z x - linPendulumZStar x) 1 =
        -(1 / 4 : ℝ) * (z 1 - linPendulumZStar x 1) := by
      simp [linPendulumOpt, linPendulumZStar]; ring
    change ‖linPendulumOpt z x - linPendulumZStar x‖ ^ 2 - ‖z - linPendulumZStar x‖ ^ 2 ≤
      -(1 / 2 : ℝ) * ‖z - linPendulumZStar x‖ ^ 2
    rw [hnorm2_sq (linPendulumOpt z x - linPendulumZStar x), hnorm2_sq (z - linPendulumZStar x),
      h0, h1]
    simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg (z 0 - linPendulumZStar x 0), sq_nonneg (z 1 - linPendulumZStar x 1)]

private lemma linPendulum_hasExpStableReducedSystem :
    HasExpStableReducedSystem linPendulumSlow (pendulumXiEq 1 1) linPendulumZStar
      linPendulumW linPendulumGradW Set.univ 0 (1 / 40) (1 / 2) 4 (1 / 2) 8 4 := by
  have hnorm2_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := fun x ↦ by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  refine ⟨trivial, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun x _ ↦ ?_, fun x₁ _ x₂ _ ↦ ?_, fun x _ ↦ ?_, fun δ hδ x _ ↦ ?_,
    fun δ hδ x _ ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨c / 4, div_pos hc (by norm_num), fun h hh ↦ ?_⟩
    have hinner : ⟪linPendulumGradW x, h⟫ =
        (6 * x 0 + 2 * x 1) * h 0 + (2 * x 0 + 2 * x 1) * h 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [linPendulumGradW, mul_comm]
    have hrem_eq : linPendulumW (x + h) - linPendulumW x - innerSL ℝ (linPendulumGradW x) h =
        3 * (h 0) ^ 2 + 2 * (h 0) * (h 1) + (h 1) ^ 2 := by
      simp only [innerSL_apply_apply, hinner, linPendulumW, PiLp.add_apply]
      ring
    have hrem_bd : ‖linPendulumW (x + h) - linPendulumW x - innerSL ℝ (linPendulumGradW x) h‖ ≤
        4 * ‖h‖ * ‖h‖ := by
      rw [hrem_eq, Real.norm_eq_abs]
      have hsq : ‖h‖ ^ 2 = (h 0) ^ 2 + (h 1) ^ 2 := hnorm2_sq h
      have hnonneg : 0 ≤ 3 * (h 0) ^ 2 + 2 * (h 0) * (h 1) + (h 1) ^ 2 := by
        nlinarith [sq_nonneg (h 0 + h 1)]
      rw [abs_of_nonneg hnonneg]
      nlinarith [sq_nonneg (h 0 - h 1)]
    have hhc : ‖h‖ < c / 4 := by simpa [dist_zero_right] using hh
    exact hrem_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
  · have hsq : ‖linPendulumGradW x₁ - linPendulumGradW x₂‖ ^ 2 ≤ (8 * ‖x₁ - x₂‖) ^ 2 := by
      rw [hnorm2_sq (linPendulumGradW x₁ - linPendulumGradW x₂), mul_pow, hnorm2_sq (x₁ - x₂)]
      simp [linPendulumGradW]
      nlinarith [sq_nonneg (x₁ 0 - x₂ 0 - (x₁ 1 - x₂ 1))]
    exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg _))
  · rw [sub_zero, hnorm2_sq x]
    simp only [linPendulumW]
    constructor
    · nlinarith [sq_nonneg (2 * x 0 + x 1)]
    · nlinarith [sq_nonneg (x 0 - x 1)]
  · rw [sub_zero, hnorm2_sq x]
    simp only [reducedMap_def, linPendulumSlow, pendulumXiEq_apply_zero,
      horizonProj_linPendulumZStar_zero, Fin.isValue, ↓reduceIte, one_ne_zero, linPendulumW]
    have hδ0 : 0 ≤ δ := hδ.1.le
    have hδ40 : δ ≤ 1 / 40 := hδ.2.le
    have hdiff_id :
        (3 * (x 0 + δ * x 1) ^ 2 + 2 * (x 0 + δ * x 1) *
            (x 1 + δ * (-x 0 - x 1 +
              1 / 1 * (-1 * x 1 + (1 / 21 * x 0 - 2 / 21 * x 1)))) +
            (x 1 + δ * (-x 0 - x 1 +
              1 / 1 * (-1 * x 1 + (1 / 21 * x 0 - 2 / 21 * x 1)))) ^ 2) -
          (3 * x 0 ^ 2 + 2 * x 0 * x 1 + x 1 ^ 2) =
        δ * (-(40 / 21 : ℝ) * x 0 ^ 2 - (2 / 21 : ℝ) * x 0 * x 1 - (46 / 21 : ℝ) * x 1 ^ 2) +
          δ ^ 2 * (3 * x 1 ^ 2 + 2 * x 1 * (-(20 / 21 : ℝ) * x 0 - (44 / 21 : ℝ) * x 1) +
            (-(20 / 21 : ℝ) * x 0 - (44 / 21 : ℝ) * x 1) ^ 2) := by
      ring
    have hlin_bd :
        -(40 / 21 : ℝ) * x 0 ^ 2 - (2 / 21 : ℝ) * x 0 * x 1 - (46 / 21 : ℝ) * x 1 ^ 2 ≤
          -(39 / 21 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
      nlinarith [sq_nonneg (x 0 + x 1)]
    have hquad_bd :
        3 * x 1 ^ 2 + 2 * x 1 * (-(20 / 21 : ℝ) * x 0 - (44 / 21 : ℝ) * x 1) +
            (-(20 / 21 : ℝ) * x 0 - (44 / 21 : ℝ) * x 1) ^ 2 ≤
          40 * (x 0 ^ 2 + x 1 ^ 2) := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
    have h1 := mul_le_mul_of_nonneg_left hlin_bd hδ0
    have h2 := mul_le_mul_of_nonneg_left hquad_bd (sq_nonneg δ)
    have hδ_coef : δ * (-(39 / 21 : ℝ)) + δ ^ 2 * 40 ≤ -δ * (1 / 2 : ℝ) := by nlinarith
    have hrhs := mul_le_mul_of_nonneg_right hδ_coef
      (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
    linarith [hdiff_id, h1, h2, hrhs]
  · have hsq :
        ‖reducedMap linPendulumSlow (pendulumXiEq 1 1) x (horizonProj (linPendulumZStar x)) δ -
            x‖ ^ 2 ≤
          (δ * 4 * ‖x - 0‖) ^ 2 := by
      rw [sub_zero, hnorm2_sq, mul_pow, mul_pow, hnorm2_sq x]
      simp only [reducedMap_def, linPendulumSlow, pendulumXiEq_apply_zero,
        horizonProj_linPendulumZStar_zero, PiLp.sub_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      nlinarith [sq_nonneg (δ * x 0), sq_nonneg (δ * x 1), sq_nonneg (δ * (x 0 + x 1))]
    exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg hδ.1.le (by norm_num)) (norm_nonneg _))

private lemma linPendulum_isOptimalMPCSolution :
    IsOptimalMPCSolution linPendulumSlow (pendulumXiEq 1 1)
      linPendulumStageCost linPendulumTermCost
      Set.univ Set.univ Set.univ Set.univ Set.univ (1 / 2) linPendulumZStar := by
  have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg v, abs_nonneg (v 0)]
  have hnorm2_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := fun x ↦ by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  intro x _
  refine ⟨trivial, ⟨fun _ ↦ ⟨trivial, trivial⟩, trivial⟩, fun z _ _ hne ↦ ?_⟩
  have hhb0 : ∀ w : EuclideanSpace ℝ (Fin (2 * 1)), horizonBlock w (0 : Fin 2) 0 = w 0 :=
    fun _ ↦ rfl
  have hhb1 : ∀ w : EuclideanSpace ℝ (Fin (2 * 1)), horizonBlock w (1 : Fin 2) 0 = w 1 :=
    fun _ ↦ rfl
  have hroll0 : ∀ w : EuclideanSpace ℝ (Fin (2 * 1)),
      reducedRollout linPendulumSlow (pendulumXiEq 1 1) (1 / 2) x w 0 = x := fun _ ↦ rfl
  have hroll1 : ∀ w : EuclideanSpace ℝ (Fin (2 * 1)),
      reducedRollout linPendulumSlow (pendulumXiEq 1 1) (1 / 2) x w 1 =
        WithLp.toLp 2 fun i : Fin 2 ↦
          if i = 0 then x 0 + (1 / 2 : ℝ) * x 1
          else x 1 + (1 / 2 : ℝ) * (-x 0 - 2 * x 1 + w 0) := by
    intro w
    rw [reducedRollout_succ]
    simp only [Nat.zero_lt_two, ↓reduceDIte, hroll0]
    ext i
    fin_cases i
    · rfl
    · simp only [reducedMap_def, linPendulumSlow, pendulumXiEq_apply_zero,
        Fin.isValue, Fin.mk_zero, Fin.mk_one, one_ne_zero, ↓reduceIte, hhb0]
      ring
  have hroll2 : ∀ w : EuclideanSpace ℝ (Fin (2 * 1)),
      reducedRollout linPendulumSlow (pendulumXiEq 1 1) (1 / 2) x w 2 =
        WithLp.toLp 2 fun i : Fin 2 ↦
          if i = 0 then
            (x 0 + (1 / 2 : ℝ) * x 1) +
              (1 / 2 : ℝ) * (x 1 + (1 / 2 : ℝ) * (-x 0 - 2 * x 1 + w 0))
          else
            (x 1 + (1 / 2 : ℝ) * (-x 0 - 2 * x 1 + w 0)) +
              (1 / 2 : ℝ) * (-(x 0 + (1 / 2 : ℝ) * x 1) -
                2 * (x 1 + (1 / 2 : ℝ) * (-x 0 - 2 * x 1 + w 0)) + w 1) := by
    intro w
    rw [reducedRollout_succ]
    simp only [Nat.one_lt_two, ↓reduceDIte, hroll1]
    ext i
    fin_cases i
    · simp only [reducedMap_def, linPendulumSlow, Fin.isValue, Fin.zero_eta, ↓reduceIte]
      rfl
    · simp only [reducedMap_def, linPendulumSlow, pendulumXiEq_apply_zero,
        Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, hhb1]
      ring
  have hdiff :
      finiteHorizonMPCCost linPendulumSlow (pendulumXiEq 1 1)
          linPendulumStageCost linPendulumTermCost (1 / 2) x z -
        finiteHorizonMPCCost linPendulumSlow (pendulumXiEq 1 1)
          linPendulumStageCost linPendulumTermCost (1 / 2) x (linPendulumZStar x) =
        (21 / 16 : ℝ) * (z 0 - linPendulumZStar x 0) ^ 2 +
          (5 / 4 : ℝ) * (z 1 - linPendulumZStar x 1) ^ 2 := by
    simp only [finiteHorizonMPCCost_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      linPendulumStageCost, linPendulumTermCost, hnorm1, hnorm2_sq, sq_abs]
    rw [hroll0 z, hroll0 (linPendulumZStar x), hroll1 z, hroll1 (linPendulumZStar x),
      hroll2 z, hroll2 (linPendulumZStar x)]
    have h0 : ∀ w : EuclideanSpace ℝ (Fin (2 * 1)), horizonBlock w (0 : Fin 2) 0 = w 0 :=
      fun _ ↦ rfl
    have h1 : ∀ w : EuclideanSpace ℝ (Fin (2 * 1)), horizonBlock w (1 : Fin 2) 0 = w 1 :=
      fun _ ↦ rfl
    rw [h0 z, h1 z, h0 (linPendulumZStar x), h1 (linPendulumZStar x)]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, linPendulumZStar_zero, linPendulumZStar_one]
    ring
  have hpos : 0 < ‖z - linPendulumZStar x‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [hnorm2_sq (z - linPendulumZStar x)] at hpos
  simp only [PiLp.sub_apply] at hpos
  have hpos_diff : 0 <
      (21 / 16 : ℝ) * (z 0 - linPendulumZStar x 0) ^ 2 +
        (5 / 4 : ℝ) * (z 1 - linPendulumZStar x 1) ^ 2 := by
    nlinarith [sq_nonneg (z 0 - linPendulumZStar x 0), sq_nonneg (z 1 - linPendulumZStar x 1)]
  linarith

private lemma linPendulum_zStar_lipschitz :
    ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      ‖linPendulumZStar x₁ - linPendulumZStar x₂‖ ≤ 1 * ‖x₁ - x₂‖ := by
  intro x₁ x₂
  have hnorm2_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := fun x ↦ by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hsq : ‖linPendulumZStar x₁ - linPendulumZStar x₂‖ ^ 2 ≤ (1 * ‖x₁ - x₂‖) ^ 2 := by
    rw [one_mul, hnorm2_sq (linPendulumZStar x₁ - linPendulumZStar x₂), hnorm2_sq (x₁ - x₂)]
    simp only [linPendulumZStar, PiLp.sub_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    nlinarith [sq_nonneg (x₁ 0 - x₂ 0 - (x₁ 1 - x₂ 1)),
      sq_nonneg (x₁ 0 - x₂ 0 + (x₁ 1 - x₂ 1))]
  exact le_of_sq_le_sq hsq (mul_nonneg zero_le_one (norm_nonneg _))

/-- Joint intended-domain non-vacuity witness on `n = 2, p = 1, m = 1, T = 2`: a linearized damped
pendulum coupled with the actuated pendulum's fast DC-motor dynamics `pendulumFast 1 2 1` and
equilibrium map `pendulumXiEq 1 1`, solved suboptimally by one gradient-descent step on the
finite-horizon quadratic MPC cost, jointly satisfying `IsSlowFastPlant`,
`HasExpStableFastManifold`, `HasExpStableSuboptimalOptimizer`, `HasExpStableReducedSystem`,
`IsOptimalMPCSolution`, global Lipschitz continuity of `zStar`, and closed-loop global exponential
stability. -/
theorem coupledPendulumLinearWitness_th_main :
    let f := linPendulumSlow
    let g := pendulumFast 1 2 1
    let xiEq := pendulumXiEq 1 1
    let zStar := linPendulumZStar
    let A := linPendulumOpt
    let cG : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦ ‖ξ‖ ^ 2
    let gradG : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun ξ ↦ (2 : ℝ) • ξ
    let cL : EuclideanSpace ℝ (Fin (2 * 1)) → ℝ := fun z ↦ ‖z‖ ^ 2
    let gradL : EuclideanSpace ℝ (Fin (2 * 1)) → EuclideanSpace ℝ (Fin (2 * 1)) :=
      fun z ↦ (2 : ℝ) • z
    let W := linPendulumW
    let gradW := linPendulumGradW
    IsSlowFastPlant f g Set.univ Set.univ Set.univ 1 1 (max |1 - 1 / 2| (max (1 / 2) (1 / 2))) ∧
      HasExpStableFastManifold g xiEq cG gradG Set.univ Set.univ Set.univ
        (Real.sqrt (1 + 1 ^ 2) / 1) 1 1 1 (1 - (1 - 1 / 2) ^ 2) 2 ∧
      HasExpStableSuboptimalOptimizer A zStar cL gradL Set.univ Set.univ Set.univ
        1 1 (1 / 2) 2 ∧
      HasExpStableReducedSystem f xiEq zStar W gradW Set.univ 0
        (1 / 40) (1 / 2) 4 (1 / 2) 8 4 ∧
      IsOptimalMPCSolution f xiEq linPendulumStageCost linPendulumTermCost
        Set.univ Set.univ Set.univ Set.univ Set.univ (1 / 2) zStar ∧
      (∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2), ‖zStar x₁ - zStar x₂‖ ≤ 1 * ‖x₁ - x₂‖) ∧
      ∃ δbar ∈ Ioo (0 : ℝ) (min 1 (min 1 (1 / 40))), ∀ δ ∈ Ioo (0 : ℝ) δbar,
        Dynamics.IsDiscreteGloballyExpStableIn (closedLoopStep f g A δ)
          (closedLoopDomain Set.univ Set.univ Set.univ)
          (closedLoopEquilibrium xiEq zStar 0) := by
  have hFast : HasExpStableFastManifold (pendulumFast 1 2 1) (pendulumXiEq 1 1)
      (fun ξ ↦ ‖ξ‖ ^ 2) (fun ξ ↦ (2 : ℝ) • ξ) Set.univ Set.univ Set.univ
      (Real.sqrt (1 + 1 ^ 2) / 1) 1 1 1 (1 - (1 - 1 / 2) ^ 2) 2 :=
    pendulum_hasExpStableFastManifold (by norm_num) (by norm_num) zero_lt_one
  exact ⟨linPendulum_isSlowFastPlant, hFast, linPendulum_hasExpStableSuboptimalOptimizer,
    linPendulum_hasExpStableReducedSystem, linPendulum_isOptimalMPCSolution,
    linPendulum_zStar_lipschitz,
    th_main_univ linPendulum_isSlowFastPlant hFast linPendulum_hasExpStableSuboptimalOptimizer
      linPendulum_hasExpStableReducedSystem linPendulum_zStar_lipschitz⟩

end IntendedDomainWitness

end Papers.arxiv_2511_19336
