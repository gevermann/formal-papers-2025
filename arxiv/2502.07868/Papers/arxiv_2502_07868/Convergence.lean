module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moustapha Pemy, Na Zhang, "Minimal
   Shortfall Strategies for Liquidation of a Basket of Stocks using Reinforcement Learning",
   arXiv:2502.07868 (v1), https://arxiv.org/abs/2502.07868v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07868.PolicyGradient
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actor-Critic Convergence and Mini-Batch Implementation

This module formalizes the actor-critic convergence theorem (`Theorem 3.2`, lines 570–603) and
the two-network mini-batch reinforcement learning update
(`Section 4`, `Algorithm 1`, lines 604–632) of Moustapha Pemy and Na Zhang, *Minimal Shortfall
Strategies for Liquidation of a Basket of Stocks using Reinforcement Learning*
(`arXiv:2502.07868v1`):

1. **Global Lipschitz continuity of the Boltzmann policy gradient**: global Lipschitz bounds in
the policy parameter `θ` for `boltzmannPolicy`,
   `mdpValueFunc`, `mdpQFunc`, `discountedVisitation`, and the Fréchet derivative of
   `θ ↦ discountedObjective P r γ μ₀ (boltzmannPolicy φ θ)`.
2. **Smooth gradient ascent convergence (Sutton et al. 2000, Theorem 3)**: quadratic ascent
   remainder bound and convergence `∇J(θ_k) → 0` for any bounded-above Fréchet-differentiable
   objective `J : E → ℝ` with globally Lipschitz Fréchet derivative on a real Hilbert space `E`
   under a Robbins–Monro step-size schedule.
3. **Actor-critic convergence (`Theorem 3.2`)**: equivalence of
   the compatible actor-critic update `actorCriticGradStep` with `gradient` at critic stationary
   points and convergence `∇_θ ρ(π_k) → 0` under the harmonic
   schedule `1 / (k + 1)`.
4. **Algorithm 1 mini-batch step (`Section 4`) and non-vacuity witness**: replay transitions,
   online/target parameter state, TD targets, mini-batch MSE loss, empirical policy gradient,
   periodic target synchronization (`actorCriticBatchStep_target_sync`), and a concrete 2-state,
   2-action liquidation MDP witness satisfying all hypotheses of `Theorem 3.2` jointly.

## Main declarations

- `abs_mdpValueFunc_boltzmann_sub_le`, `abs_mdpQFunc_boltzmann_sub_le`,
  `sum_abs_discountedVisitation_boltzmann_sub_le`,
  `exists_lipschitz_fderiv_boltzmannObjective`.
- `abs_sub_sub_fderiv_le_of_lipschitz`, `tendsto_fderiv_zero_of_lipschitz_grad_ascent`.
- `actorCriticGradStep`, `actorCriticGradStep_eq_gradient`,
  `minimal_shortfall_actor_critic_convergence`.
- `ReplayTransition`, `ActorCriticAlgState`, `tdTarget`, `batchMSELoss`,
  `samplePolicyGradient`, `actorCriticBatchStep`, `actorCriticBatchStep_target_sync`,
  `exists_minimal_shortfall_actor_critic_witness`.

## Source correspondence

Corresponds to `LiquidationBasketofStocks.tex` (Subsection 3.1,
lines 570–603, and Section 4, lines 604–632, `arXiv:2502.07868v1`):
- Equations,,:
  `abs_mdpValueFunc_boltzmann_sub_le`, `abs_mdpQFunc_boltzmann_sub_le`,
  `sum_abs_discountedVisitation_boltzmann_sub_le`,
  `exists_lipschitz_fderiv_boltzmannObjective`.
- Sutton et al. (2000), Theorem 3: `abs_sub_sub_fderiv_le_of_lipschitz`,
  `tendsto_fderiv_zero_of_lipschitz_grad_ascent`.
- `Theorem 3.2`, equations,: `actorCriticGradStep`,
  `actorCriticGradStep_eq_gradient`, `minimal_shortfall_actor_critic_convergence`.
- `Section 4`, `Algorithm 1`: `ReplayTransition`, `ActorCriticAlgState`, `tdTarget`,
  `batchMSELoss`, `samplePolicyGradient`, `actorCriticBatchStep`,
  `actorCriticBatchStep_target_sync`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_07868

/-! ### 1. Global Lipschitz Continuity of the Boltzmann Policy Gradient -/

section BoltzmannLipschitz

variable {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype S] [DecidableEq S] in
private lemma abs_boltzmannPolicy_sub_le {φ : S → A → E} {M : ℝ} (hM : ∀ s a, ‖φ s a‖ ≤ M)
    (s : S) (a : A) (θ₁ θ₂ : E) :
    |boltzmannPolicy φ θ₂ s a - boltzmannPolicy φ θ₁ s a| ≤ 2 * M * ‖θ₂ - θ₁‖ := by
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun θ _ ↦ (hasFDerivAt_boltzmannPolicy φ θ s a).differentiableAt)
    (fun θ _ ↦ norm_fderiv_boltzmannPolicy_le hM θ s a) trivial trivial

omit [DecidableEq S] in
private lemma sum_abs_policyTransition_boltzmann_sub_le {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {φ : S → A → E} {M : ℝ} (hM : ∀ s a, ‖φ s a‖ ≤ M)
    (s : S) (θ₁ θ₂ : E) :
    ∑ s' : S,
      |policyTransition P (boltzmannPolicy φ θ₂) s s' -
        policyTransition P (boltzmannPolicy φ θ₁) s s'| ≤
      (Fintype.card A : ℝ) * (2 * M) * ‖θ₂ - θ₁‖ := by
  calc
    ∑ s' : S,
        |policyTransition P (boltzmannPolicy φ θ₂) s s' -
          policyTransition P (boltzmannPolicy φ θ₁) s s'|
      ≤ ∑ s' : S, ∑ a : A,
          |boltzmannPolicy φ θ₂ s a - boltzmannPolicy φ θ₁ s a| * P s a s' := by
        refine Finset.sum_le_sum fun s' _ ↦ ?_
        simp only [policyTransition_apply, ← Finset.sum_sub_distrib, ← sub_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hP.1 s a s')]
    _ = ∑ a : A, |boltzmannPolicy φ θ₂ s a - boltzmannPolicy φ θ₁ s a| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, hP.2 s a, mul_one]
    _ ≤ ∑ _a : A, 2 * M * ‖θ₂ - θ₁‖ :=
        Finset.sum_le_sum fun a _ ↦ abs_boltzmannPolicy_sub_le hM s a θ₁ θ₂
    _ = (Fintype.card A : ℝ) * (2 * M) * ‖θ₂ - θ₁‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Global Lipschitz bound in `θ` for the state value function under `boltzmannPolicy`. -/
theorem abs_mdpValueFunc_boltzmann_sub_le [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {r : S → A → ℝ} {R : ℝ} (hR : ∀ s a, |r s a| ≤ R)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {φ : S → A → E} {M : ℝ}
    (hM : ∀ s a, ‖φ s a‖ ≤ M) (s : S) (θ₁ θ₂ : E) :
    |mdpValueFunc P r γ (boltzmannPolicy φ θ₂) s -
        mdpValueFunc P r γ (boltzmannPolicy φ θ₁) s| ≤
      ((Fintype.card A : ℝ) * (2 * M * (R / (1 - γ))) / (1 - γ)) * ‖θ₂ - θ₁‖ := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have hR₀ : 0 ≤ R := (abs_nonneg (r s₀ a₀)).trans (hR s₀ a₀)
  have hM₀ : 0 ≤ M := (norm_nonneg (φ s₀ a₀)).trans (hM s₀ a₀)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let π₁ := boltzmannPolicy φ θ₁
  let π₂ := boltzmannPolicy φ θ₂
  let V₁ := mdpValueFunc P r γ π₁
  let V₂ := mdpValueFunc P r γ π₂
  have hπ₁ := isStochasticPolicy_boltzmannPolicy φ θ₁
  have hπ₂ := isStochasticPolicy_boltzmannPolicy φ θ₂
  let C₀ : ℝ := (Fintype.card A : ℝ) * (2 * M * (R / (1 - γ)))
  have hC₀ : 0 ≤ C₀ := by positivity
  have hstep (u : S) : |V₂ u - V₁ u| ≤ C₀ * ‖θ₂ - θ₁‖ + γ * ‖V₂ - V₁‖ := by
    have hb₂ := mdpValueFunc_bellman hP r hγ₀ hγ₁ hπ₂ u
    have hb₁ := mdpValueFunc_bellman hP r hγ₀ hγ₁ hπ₁ u
    have hrew :
        V₂ u - V₁ u =
          (policyReward r π₂ u - policyReward r π₁ u) +
            γ * (∑ s' : S, (policyTransition P π₂ u s' - policyTransition P π₁ u s') * V₂ s') +
            γ * (∑ s' : S, policyTransition P π₁ u s' * (V₂ s' - V₁ s')) := by
      change mdpValueFunc P r γ π₂ u - mdpValueFunc P r γ π₁ u = _
      rw [hb₂, hb₁]
      have hsum :
          (∑ s' : S, policyTransition P π₂ u s' * mdpValueFunc P r γ π₂ s') -
            (∑ s' : S, policyTransition P π₁ u s' * mdpValueFunc P r γ π₁ s') =
          (∑ s' : S, (policyTransition P π₂ u s' - policyTransition P π₁ u s') *
            mdpValueFunc P r γ π₂ s') +
          (∑ s' : S, policyTransition P π₁ u s' *
            (mdpValueFunc P r γ π₂ s' - mdpValueFunc P r γ π₁ s')) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s' _ ↦ by ring
      calc
        policyReward r π₂ u + γ * ∑ s' : S, policyTransition P π₂ u s' * mdpValueFunc P r γ π₂ s' -
            (policyReward r π₁ u +
              γ * ∑ s' : S, policyTransition P π₁ u s' * mdpValueFunc P r γ π₁ s')
          = (policyReward r π₂ u - policyReward r π₁ u) +
              γ * ((∑ s' : S, policyTransition P π₂ u s' * mdpValueFunc P r γ π₂ s') -
                (∑ s' : S, policyTransition P π₁ u s' * mdpValueFunc P r γ π₁ s')) := by ring
        _ = (policyReward r π₂ u - policyReward r π₁ u) +
              γ * (∑ s' : S, (policyTransition P π₂ u s' - policyTransition P π₁ u s') * V₂ s') +
              γ * (∑ s' : S, policyTransition P π₁ u s' * (V₂ s' - V₁ s')) := by
            rw [hsum]; dsimp [V₂, V₁]; ring
    have hr_diff :
        |policyReward r π₂ u - policyReward r π₁ u| ≤
          (Fintype.card A : ℝ) * (2 * M * R) * ‖θ₂ - θ₁‖ := by
      simp only [policyReward_apply, ← Finset.sum_sub_distrib, ← sub_mul]
      calc
        |∑ a : A, (π₂ u a - π₁ u a) * r u a|
          ≤ ∑ a : A, |(π₂ u a - π₁ u a) * r u a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : A, (2 * M * ‖θ₂ - θ₁‖) * R := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (abs_boltzmannPolicy_sub_le hM u a θ₁ θ₂) (hR u a)
              (abs_nonneg _) (by positivity)
        _ = (Fintype.card A : ℝ) * (2 * M * R) * ‖θ₂ - θ₁‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hP_diff :
        |∑ s' : S, (policyTransition P π₂ u s' - policyTransition P π₁ u s') * V₂ s'| ≤
          C₀ * ‖θ₂ - θ₁‖ := by
      calc
        |∑ s' : S, (policyTransition P π₂ u s' - policyTransition P π₁ u s') * V₂ s'|
          ≤ ∑ s' : S,
              |(policyTransition P π₂ u s' - policyTransition P π₁ u s') * V₂ s'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s' : S,
              |policyTransition P π₂ u s' - policyTransition P π₁ u s'| * (R / (1 - γ)) := by
            refine Finset.sum_le_sum fun s' _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (abs_mdpValueFunc_le hP hR hγ₀ hγ₁ hπ₂ s') (abs_nonneg _)
        _ = (∑ s' : S, |policyTransition P π₂ u s' - policyTransition P π₁ u s'|) *
              (R / (1 - γ)) := by rw [← Finset.sum_mul]
        _ ≤ ((Fintype.card A : ℝ) * (2 * M) * ‖θ₂ - θ₁‖) * (R / (1 - γ)) :=
            mul_le_mul_of_nonneg_right
              (sum_abs_policyTransition_boltzmann_sub_le hP hM u θ₁ θ₂) (by positivity)
        _ = C₀ * ‖θ₂ - θ₁‖ := by dsimp [C₀]; ring
    have hV_diff :
        |∑ s' : S, policyTransition P π₁ u s' * (V₂ s' - V₁ s')| ≤ ‖V₂ - V₁‖ := by
      calc
        |∑ s' : S, policyTransition P π₁ u s' * (V₂ s' - V₁ s')|
          ≤ ∑ s' : S, |policyTransition P π₁ u s' * (V₂ s' - V₁ s')| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s' : S, policyTransition P π₁ u s' * ‖V₂ - V₁‖ := by
            refine Finset.sum_le_sum fun s' _ ↦ ?_
            have hp : 0 ≤ policyTransition P π₁ u s' :=
              Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ₁.1 u a) (hP.1 u a s')
            rw [abs_mul, abs_of_nonneg hp, ← Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (V₂ - V₁) s') hp
        _ = ‖V₂ - V₁‖ := by
            rw [← Finset.sum_mul]
            have hπ₁_sum : ∀ v, ∑ a, π₁ v a = 1 := hπ₁.2
            have hrow : ∑ s' : S, policyTransition P π₁ u s' = 1 := by
              simp_rw [policyTransition_apply]
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, hP.2, mul_one, hπ₁_sum]
            rw [hrow, one_mul]
    have hC_id : (Fintype.card A : ℝ) * (2 * M * R) * ‖θ₂ - θ₁‖ + γ * (C₀ * ‖θ₂ - θ₁‖) =
        C₀ * ‖θ₂ - θ₁‖ := by
      dsimp [C₀]; field_simp [h1γ.ne']; ring
    have h12 :
        |(policyReward r π₂ u - policyReward r π₁ u) +
          γ * (∑ s' : S, (policyTransition P π₂ u s' - policyTransition P π₁ u s') * V₂ s')| ≤
          |policyReward r π₂ u - policyReward r π₁ u| +
            γ * |∑ s' : S, (policyTransition P π₂ u s' - policyTransition P π₁ u s') * V₂ s'| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hγ₀]
    have h3 :
        |γ * (∑ s' : S, policyTransition P π₁ u s' * (V₂ s' - V₁ s'))| =
          γ * |∑ s' : S, policyTransition P π₁ u s' * (V₂ s' - V₁ s')| := by
      rw [abs_mul, abs_of_nonneg hγ₀]
    have habs_rew :
        |V₂ u - V₁ u| ≤
          |policyReward r π₂ u - policyReward r π₁ u| +
            γ * |∑ s' : S, (policyTransition P π₂ u s' - policyTransition P π₁ u s') * V₂ s'| +
            γ * |∑ s' : S, policyTransition P π₁ u s' * (V₂ s' - V₁ s')| := by
      rw [hrew]
      linarith [abs_add_le
        ((policyReward r π₂ u - policyReward r π₁ u) +
          γ * (∑ s' : S, (policyTransition P π₂ u s' - policyTransition P π₁ u s') * V₂ s'))
        (γ * (∑ s' : S, policyTransition P π₁ u s' * (V₂ s' - V₁ s')))]
    have hmul_P := mul_le_mul_of_nonneg_left hP_diff hγ₀
    have hmul_V := mul_le_mul_of_nonneg_left hV_diff hγ₀
    linarith
  have hnorm_le : ‖V₂ - V₁‖ ≤ C₀ * ‖θ₂ - θ₁‖ + γ * ‖V₂ - V₁‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro u
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hstep u
  have h1γ_norm : (1 - γ) * ‖V₂ - V₁‖ ≤ C₀ * ‖θ₂ - θ₁‖ := by linarith
  have hV_s : |V₂ s - V₁ s| ≤ ‖V₂ - V₁‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (V₂ - V₁) s
  change |V₂ s - V₁ s| ≤ C₀ / (1 - γ) * ‖θ₂ - θ₁‖
  rw [div_mul_eq_mul_div, le_div_iff₀ h1γ]
  have hmul : |V₂ s - V₁ s| * (1 - γ) ≤ (1 - γ) * ‖V₂ - V₁‖ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hV_s h1γ.le
  linarith

/-- Global Lipschitz bound in `θ` for the state-action value function under `boltzmannPolicy`. -/
theorem abs_mdpQFunc_boltzmann_sub_le [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {r : S → A → ℝ} {R : ℝ} (hR : ∀ s a, |r s a| ≤ R)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {φ : S → A → E} {M : ℝ}
    (hM : ∀ s a, ‖φ s a‖ ≤ M) (s : S) (a : A) (θ₁ θ₂ : E) :
    |mdpQFunc P r γ (boltzmannPolicy φ θ₂) s a -
        mdpQFunc P r γ (boltzmannPolicy φ θ₁) s a| ≤
      (γ * ((Fintype.card A : ℝ) * (2 * M * (R / (1 - γ))) / (1 - γ))) * ‖θ₂ - θ₁‖ := by
  let L_V := (Fintype.card A : ℝ) * (2 * M * (R / (1 - γ))) / (1 - γ)
  have hrew :
      mdpQFunc P r γ (boltzmannPolicy φ θ₂) s a -
        mdpQFunc P r γ (boltzmannPolicy φ θ₁) s a =
      γ * ∑ s' : S, P s a s' *
        (mdpValueFunc P r γ (boltzmannPolicy φ θ₂) s' -
          mdpValueFunc P r γ (boltzmannPolicy φ θ₁) s') := by
    simp only [mdpQFunc_apply, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
  rw [hrew, abs_mul, abs_of_nonneg hγ₀, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  calc
    |∑ s' : S, P s a s' *
        (mdpValueFunc P r γ (boltzmannPolicy φ θ₂) s' -
          mdpValueFunc P r γ (boltzmannPolicy φ θ₁) s')|
      ≤ ∑ s' : S, |P s a s' *
          (mdpValueFunc P r γ (boltzmannPolicy φ θ₂) s' -
            mdpValueFunc P r γ (boltzmannPolicy φ θ₁) s')| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s' : S, P s a s' * (L_V * ‖θ₂ - θ₁‖) := by
        refine Finset.sum_le_sum fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hP.1 s a s')]
        exact mul_le_mul_of_nonneg_left
          (abs_mdpValueFunc_boltzmann_sub_le hP hR hγ₀ hγ₁ hM s' θ₁ θ₂) (hP.1 s a s')
    _ = L_V * ‖θ₂ - θ₁‖ := by rw [← Finset.sum_mul, hP.2 s a, one_mul]

omit [Nonempty A] in
private lemma discountedVisitation_recurrence {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ₀ : S → ℝ) {π : S → A → ℝ}
    (hπ : IsStochasticPolicy π) (s : S) :
    discountedVisitation P γ μ₀ π s =
      μ₀ s + γ * ∑ s' : S, discountedVisitation P γ μ₀ π s' * policyTransition P π s' s := by
  have hM_nonneg : ∀ u v, 0 ≤ policyTransition P π u v :=
    fun u v ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ.1 u a) (hP.1 u a v)
  have hM_row : ∀ u, ∑ v, policyTransition P π u v = 1 := by
    intro u
    simp_rw [policyTransition_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hP.2, mul_one, hπ.2]
  have hpow_row : ∀ k u, ∑ v, (policyTransition P π ^ k) u v = 1 := by
    intro k
    induction k with
    | zero => intro u; simp [Matrix.one_apply]
    | succ k ih =>
        intro u
        simp_rw [pow_succ', Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, ih, mul_one, hM_row]
  have hpow_nonneg : ∀ k u v, 0 ≤ (policyTransition P π ^ k) u v := by
    intro k
    induction k with
    | zero => intro u v; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
        intro u v
        rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (hM_nonneg u w) (ih w v)
  have hsumm (u : S) :
      Summable (fun k : ℕ ↦ γ ^ k * ∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ k) s₀ u) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (∑ s₀ : S, |μ₀ s₀|)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hγ₀ k)
    calc
      |∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ k) s₀ u|
        ≤ ∑ s₀ : S, |μ₀ s₀ * (policyTransition P π ^ k) s₀ u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s₀ : S, |μ₀ s₀| * 1 := by
          refine Finset.sum_le_sum fun s₀ _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hpow_nonneg k s₀ u)]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← hpow_row k s₀]
          exact Finset.single_le_sum (fun v _ ↦ hpow_nonneg k s₀ v) (Finset.mem_univ u)
      _ = ∑ s₀ : S, |μ₀ s₀| := by simp
  rw [discountedVisitation_apply, (hsumm s).tsum_eq_zero_add]
  congr 1
  · simp [Matrix.one_apply]
  · have hterm (k : ℕ) :
        γ ^ (k + 1) * ∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ (k + 1)) s₀ s =
          ∑ s' : S,
            γ * ((γ ^ k * ∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ k) s₀ s') *
              policyTransition P π s' s) := by
      simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₀ _ ↦ by ring
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum fun s' _ ↦
      ((hsumm s').mul_right (policyTransition P π s' s)).mul_left γ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [tsum_mul_left, tsum_mul_right, discountedVisitation_apply]

/-- Global `ℓ¹` Lipschitz bound in `θ` for `discountedVisitation` under `boltzmannPolicy`. -/
theorem sum_abs_discountedVisitation_boltzmann_sub_le {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ₀ : S → ℝ)
    {φ : S → A → E} {M : ℝ} (hM : ∀ s a, ‖φ s a‖ ≤ M) (θ₁ θ₂ : E) :
    ∑ s : S,
      |discountedVisitation P γ μ₀ (boltzmannPolicy φ θ₂) s -
        discountedVisitation P γ μ₀ (boltzmannPolicy φ θ₁) s| ≤
      (γ * (((∑ s₀ : S, |μ₀ s₀|) / (1 - γ)) * ((Fintype.card A : ℝ) * (2 * M))) / (1 - γ)) *
        ‖θ₂ - θ₁‖ := by
  by_cases hS : Nonempty S
  · obtain ⟨s₀⟩ := hS
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    have hM₀ : 0 ≤ M := (norm_nonneg (φ s₀ a₀)).trans (hM s₀ a₀)
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    let π₁ := boltzmannPolicy φ θ₁
    let π₂ := boltzmannPolicy φ θ₂
    let d₁ := discountedVisitation P γ μ₀ π₁
    let d₂ := discountedVisitation P γ μ₀ π₂
    have hπ₁ := isStochasticPolicy_boltzmannPolicy φ θ₁
    have hπ₂ := isStochasticPolicy_boltzmannPolicy φ θ₂
    let D : ℝ := ∑ s : S, |d₂ s - d₁ s|
    have hstep (s : S) :
        |d₂ s - d₁ s| ≤
          γ * ∑ s' : S, |d₂ s'| * |policyTransition P π₂ s' s - policyTransition P π₁ s' s| +
            γ * ∑ s' : S, |d₂ s' - d₁ s'| * policyTransition P π₁ s' s := by
      have hr₂ := discountedVisitation_recurrence hP hγ₀ hγ₁ μ₀ hπ₂ s
      have hr₁ := discountedVisitation_recurrence hP hγ₀ hγ₁ μ₀ hπ₁ s
      have hrew :
          d₂ s - d₁ s =
            γ * ∑ s' : S, d₂ s' * (policyTransition P π₂ s' s - policyTransition P π₁ s' s) +
              γ * ∑ s' : S, (d₂ s' - d₁ s') * policyTransition P π₁ s' s := by
        change discountedVisitation P γ μ₀ π₂ s - discountedVisitation P γ μ₀ π₁ s = _
        rw [hr₂, hr₁]
        have hsum :
            (∑ s' : S, discountedVisitation P γ μ₀ π₂ s' * policyTransition P π₂ s' s) -
              (∑ s' : S, discountedVisitation P γ μ₀ π₁ s' * policyTransition P π₁ s' s) =
            (∑ s' : S, discountedVisitation P γ μ₀ π₂ s' *
              (policyTransition P π₂ s' s - policyTransition P π₁ s' s)) +
            (∑ s' : S, (discountedVisitation P γ μ₀ π₂ s' - discountedVisitation P γ μ₀ π₁ s') *
              policyTransition P π₁ s' s) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s' _ ↦ by ring
        calc
          μ₀ s + γ * ∑ s' : S, discountedVisitation P γ μ₀ π₂ s' * policyTransition P π₂ s' s -
              (μ₀ s +
                γ * ∑ s' : S, discountedVisitation P γ μ₀ π₁ s' * policyTransition P π₁ s' s)
            = γ * ((∑ s' : S, discountedVisitation P γ μ₀ π₂ s' * policyTransition P π₂ s' s) -
                (∑ s' : S, discountedVisitation P γ μ₀ π₁ s' * policyTransition P π₁ s' s)) := by
              ring
          _ = γ * ∑ s' : S, d₂ s' * (policyTransition P π₂ s' s - policyTransition P π₁ s' s) +
                γ * ∑ s' : S, (d₂ s' - d₁ s') * policyTransition P π₁ s' s := by
              rw [hsum]; dsimp [d₂, d₁]; ring
      rw [hrew]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hγ₀]
        refine mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)) hγ₀
        rw [abs_mul]
      · rw [abs_mul, abs_of_nonneg hγ₀]
        refine mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)) hγ₀
        have hp : 0 ≤ policyTransition P π₁ s' s :=
          Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ₁.1 s' a) (hP.1 s' a s)
        rw [abs_mul, abs_of_nonneg hp]
    have hD_le :
        D ≤
          γ * (((∑ s₀ : S, |μ₀ s₀|) / (1 - γ)) * ((Fintype.card A : ℝ) * (2 * M))) * ‖θ₂ - θ₁‖ +
            γ * D := by
      calc
        D ≤ ∑ s : S,
              (γ * ∑ s' : S, |d₂ s'| * |policyTransition P π₂ s' s - policyTransition P π₁ s' s| +
                γ * ∑ s' : S, |d₂ s' - d₁ s'| * policyTransition P π₁ s' s) :=
            Finset.sum_le_sum fun s _ ↦ hstep s
        _ = γ * (∑ s' : S, |d₂ s'| *
              ∑ s : S, |policyTransition P π₂ s' s - policyTransition P π₁ s' s|) +
              γ * (∑ s' : S, |d₂ s' - d₁ s'| * ∑ s : S, policyTransition P π₁ s' s) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            congr 1
            · congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s' _ ↦ by rw [← Finset.mul_sum]
            · congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s' _ ↦ by rw [← Finset.mul_sum]
        _ ≤ γ * (((∑ s₀ : S, |μ₀ s₀|) / (1 - γ)) *
              ((Fintype.card A : ℝ) * (2 * M) * ‖θ₂ - θ₁‖)) + γ * D := by
            refine add_le_add (mul_le_mul_of_nonneg_left ?_ hγ₀) (mul_le_mul_of_nonneg_left ?_ hγ₀)
            · calc
                ∑ s' : S, |d₂ s'| *
                    ∑ s : S, |policyTransition P π₂ s' s - policyTransition P π₁ s' s|
                  ≤ ∑ s' : S, |d₂ s'| * ((Fintype.card A : ℝ) * (2 * M) * ‖θ₂ - θ₁‖) :=
                    Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
                      (sum_abs_policyTransition_boltzmann_sub_le hP hM s' θ₁ θ₂) (abs_nonneg _)
                _ = (∑ s' : S, |d₂ s'|) * ((Fintype.card A : ℝ) * (2 * M) * ‖θ₂ - θ₁‖) := by
                    rw [← Finset.sum_mul]
                _ ≤ ((∑ s₀ : S, |μ₀ s₀|) / (1 - γ)) *
                      ((Fintype.card A : ℝ) * (2 * M) * ‖θ₂ - θ₁‖) :=
                    mul_le_mul_of_nonneg_right
                      (sum_abs_discountedVisitation_le hP hγ₀ hγ₁ μ₀ hπ₂) (by positivity)
            · have hπ₁_sum : ∀ u, ∑ a, π₁ u a = 1 := hπ₁.2
              have hrow : ∀ s', ∑ s : S, policyTransition P π₁ s' s = 1 := by
                intro s'
                simp_rw [policyTransition_apply]
                rw [Finset.sum_comm]
                simp_rw [← Finset.mul_sum, hP.2, mul_one, hπ₁_sum]
              simp_rw [hrow, mul_one]
              exact le_rfl
        _ = γ * (((∑ s₀ : S, |μ₀ s₀|) / (1 - γ)) * ((Fintype.card A : ℝ) * (2 * M))) *
              ‖θ₂ - θ₁‖ + γ * D := by ring
    have h1γD : (1 - γ) * D ≤
        γ * (((∑ s₀ : S, |μ₀ s₀|) / (1 - γ)) * ((Fintype.card A : ℝ) * (2 * M))) * ‖θ₂ - θ₁‖ := by
      linarith
    change D ≤
      (γ * (((∑ s₀ : S, |μ₀ s₀|) / (1 - γ)) * ((Fintype.card A : ℝ) * (2 * M))) / (1 - γ)) *
        ‖θ₂ - θ₁‖
    rw [div_mul_eq_mul_div, le_div_iff₀ h1γ]
    linarith [show D * (1 - γ) = (1 - γ) * D by ring]
  · have hE : IsEmpty S := not_nonempty_iff.mp hS
    simp

/-- Global Lipschitz continuity of the Boltzmann policy gradient: there exists `L ≥ 0` such that
$\|\nabla_\theta \rho(\pi_{\theta_2}) - \nabla_\theta \rho(\pi_{\theta_1})\| \le
L \|\theta_2 - \theta_1\|$ for all $\theta_1, \theta_2 \in E$. -/
theorem exists_lipschitz_fderiv_boltzmannObjective {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {r : S → A → ℝ} {R : ℝ} (hR : ∀ s a, |r s a| ≤ R)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ₀ : S → ℝ) {φ : S → A → E} {M : ℝ}
    (hM : ∀ s a, ‖φ s a‖ ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ θ₁ θ₂ : E,
      ‖fderiv ℝ (fun θ ↦ discountedObjective P r γ μ₀ (boltzmannPolicy φ θ)) θ₂ -
          fderiv ℝ (fun θ ↦ discountedObjective P r γ μ₀ (boltzmannPolicy φ θ)) θ₁‖ ≤
        L * ‖θ₂ - θ₁‖ := by
  by_cases hS : Nonempty S
  · have : Nonempty S := hS
    obtain ⟨s₀⟩ := hS
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    have hR₀ : 0 ≤ R := (abs_nonneg (r s₀ a₀)).trans (hR s₀ a₀)
    have hM₀ : 0 ≤ M := (norm_nonneg (φ s₀ a₀)).trans (hM s₀ a₀)
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    let K_A : ℝ := Fintype.card A
    let B_Q : ℝ := R / (1 - γ)
    let B_d : ℝ := (∑ s : S, |μ₀ s|) / (1 - γ)
    let L_d : ℝ := γ * (B_d * (K_A * (2 * M))) / (1 - γ)
    let L_Q : ℝ := γ * (K_A * (2 * M * B_Q) / (1 - γ))
    let L₁ : ℝ := L_d * (K_A * (B_Q * (2 * M)))
    let L₂ : ℝ := B_d * (K_A * (L_Q * (2 * M)))
    let L₃ : ℝ := B_d * (K_A * (B_Q * (6 * M ^ 2)))
    have hBd : 0 ≤ B_d := div_nonneg (Finset.sum_nonneg fun s _ ↦ abs_nonneg _) h1γ.le
    have hBQ : 0 ≤ B_Q := by positivity
    have hLd : 0 ≤ L_d := by positivity
    have hLQ : 0 ≤ L_Q := by positivity
    refine ⟨L₁ + L₂ + L₃, by positivity, fun θ₁ θ₂ ↦ ?_⟩
    let d := fun θ ↦ discountedVisitation P γ μ₀ (boltzmannPolicy φ θ)
    let Q := fun θ ↦ mdpQFunc P r γ (boltzmannPolicy φ θ)
    let Dπ := fun θ s a ↦ fderiv ℝ (fun θ' ↦ boltzmannPolicy φ θ' s a) θ
    have hf (θ : E) :
        fderiv ℝ (fun θ' ↦ discountedObjective P r γ μ₀ (boltzmannPolicy φ θ')) θ =
          ∑ s : S, d θ s • ∑ a : A, Q θ s a • Dπ θ s a := by
      have hd := hasFDerivAt_discountedObjective hP r hγ₀ hγ₁ μ₀
        (isStochasticPolicy_boltzmannPolicy φ) (fun s a ↦ hasFDerivAt_boltzmannPolicy φ θ s a)
      rw [hd.fderiv]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change Q θ s a • (boltzmannPolicy φ θ s a • innerSL ℝ (boltzmannScore φ θ s a)) =
        Q θ s a • fderiv ℝ (fun θ' ↦ boltzmannPolicy φ θ' s a) θ
      rw [(hasFDerivAt_boltzmannPolicy φ θ s a).fderiv]
    rw [hf θ₂, hf θ₁]
    have hsplit :
        (∑ s : S, d θ₂ s • ∑ a : A, Q θ₂ s a • Dπ θ₂ s a) -
          (∑ s : S, d θ₁ s • ∑ a : A, Q θ₁ s a • Dπ θ₁ s a) =
        (∑ s : S, (d θ₂ s - d θ₁ s) • ∑ a : A, Q θ₂ s a • Dπ θ₂ s a) +
        (∑ s : S, d θ₁ s • ∑ a : A, (Q θ₂ s a - Q θ₁ s a) • Dπ θ₂ s a) +
        (∑ s : S, d θ₁ s • ∑ a : A, Q θ₁ s a • (Dπ θ₂ s a - Dπ θ₁ s a)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hinner :
          (∑ a : A, Q θ₂ s a • Dπ θ₂ s a) =
            (∑ a : A, (Q θ₂ s a - Q θ₁ s a) • Dπ θ₂ s a) +
              (∑ a : A, Q θ₁ s a • (Dπ θ₂ s a - Dπ θ₁ s a)) +
              (∑ a : A, Q θ₁ s a • Dπ θ₁ s a) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [sub_smul, smul_sub]
        abel
      rw [hinner, smul_add, smul_add, sub_smul]
      module
    have hpiece1 :
        ‖∑ s : S, (d θ₂ s - d θ₁ s) • ∑ a : A, Q θ₂ s a • Dπ θ₂ s a‖ ≤ L₁ * ‖θ₂ - θ₁‖ := by
      calc
        ‖∑ s : S, (d θ₂ s - d θ₁ s) • ∑ a : A, Q θ₂ s a • Dπ θ₂ s a‖
          ≤ ∑ s : S, |d θ₂ s - d θ₁ s| * ‖∑ a : A, Q θ₂ s a • Dπ θ₂ s a‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ by
              rw [norm_smul, Real.norm_eq_abs])
        _ ≤ ∑ s : S, |d θ₂ s - d θ₁ s| * (K_A * (B_Q * (2 * M))) := by
            refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc
              ‖∑ a : A, Q θ₂ s a • Dπ θ₂ s a‖
                ≤ ∑ _a : A, B_Q * (2 * M) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ by
                    rw [norm_smul, Real.norm_eq_abs]
                    exact mul_le_mul
                      (abs_mdpQFunc_le hP hR hγ₀ hγ₁ (isStochasticPolicy_boltzmannPolicy φ θ₂) s a)
                      (norm_fderiv_boltzmannPolicy_le hM θ₂ s a) (norm_nonneg _) hBQ)
              _ = K_A * (B_Q * (2 * M)) := by simp [K_A, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ s : S, |d θ₂ s - d θ₁ s|) * (K_A * (B_Q * (2 * M))) := by rw [← Finset.sum_mul]
        _ ≤ (L_d * ‖θ₂ - θ₁‖) * (K_A * (B_Q * (2 * M))) :=
            mul_le_mul_of_nonneg_right
              (sum_abs_discountedVisitation_boltzmann_sub_le hP hγ₀ hγ₁ μ₀ hM θ₁ θ₂)
              (by positivity)
        _ = L₁ * ‖θ₂ - θ₁‖ := by dsimp [L₁]; ring
    have hpiece2 :
        ‖∑ s : S, d θ₁ s • ∑ a : A, (Q θ₂ s a - Q θ₁ s a) • Dπ θ₂ s a‖ ≤ L₂ * ‖θ₂ - θ₁‖ := by
      calc
        ‖∑ s : S, d θ₁ s • ∑ a : A, (Q θ₂ s a - Q θ₁ s a) • Dπ θ₂ s a‖
          ≤ ∑ s : S, |d θ₁ s| * ‖∑ a : A, (Q θ₂ s a - Q θ₁ s a) • Dπ θ₂ s a‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ by
              rw [norm_smul, Real.norm_eq_abs])
        _ ≤ ∑ s : S, |d θ₁ s| * (K_A * ((L_Q * ‖θ₂ - θ₁‖) * (2 * M))) := by
            refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc
              ‖∑ a : A, (Q θ₂ s a - Q θ₁ s a) • Dπ θ₂ s a‖
                ≤ ∑ _a : A, (L_Q * ‖θ₂ - θ₁‖) * (2 * M) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ by
                    rw [norm_smul, Real.norm_eq_abs]
                    exact mul_le_mul
                      (abs_mdpQFunc_boltzmann_sub_le hP hR hγ₀ hγ₁ hM s a θ₁ θ₂)
                      (norm_fderiv_boltzmannPolicy_le hM θ₂ s a) (norm_nonneg _) (by positivity))
              _ = K_A * ((L_Q * ‖θ₂ - θ₁‖) * (2 * M)) := by
                  simp [K_A, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ s : S, |d θ₁ s|) * (K_A * ((L_Q * ‖θ₂ - θ₁‖) * (2 * M))) := by rw [← Finset.sum_mul]
        _ ≤ B_d * (K_A * ((L_Q * ‖θ₂ - θ₁‖) * (2 * M))) :=
            mul_le_mul_of_nonneg_right
              (sum_abs_discountedVisitation_le hP hγ₀ hγ₁ μ₀
                (isStochasticPolicy_boltzmannPolicy φ θ₁))
              (by positivity)
        _ = L₂ * ‖θ₂ - θ₁‖ := by dsimp [L₂]; ring
    have hpiece3 :
        ‖∑ s : S, d θ₁ s • ∑ a : A, Q θ₁ s a • (Dπ θ₂ s a - Dπ θ₁ s a)‖ ≤ L₃ * ‖θ₂ - θ₁‖ := by
      calc
        ‖∑ s : S, d θ₁ s • ∑ a : A, Q θ₁ s a • (Dπ θ₂ s a - Dπ θ₁ s a)‖
          ≤ ∑ s : S, |d θ₁ s| * ‖∑ a : A, Q θ₁ s a • (Dπ θ₂ s a - Dπ θ₁ s a)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ by
              rw [norm_smul, Real.norm_eq_abs])
        _ ≤ ∑ s : S, |d θ₁ s| * (K_A * (B_Q * (6 * M ^ 2 * ‖θ₂ - θ₁‖))) := by
            refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc
              ‖∑ a : A, Q θ₁ s a • (Dπ θ₂ s a - Dπ θ₁ s a)‖
                ≤ ∑ _a : A, B_Q * (6 * M ^ 2 * ‖θ₂ - θ₁‖) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ by
                    rw [norm_smul, Real.norm_eq_abs]
                    exact mul_le_mul
                      (abs_mdpQFunc_le hP hR hγ₀ hγ₁
                        (isStochasticPolicy_boltzmannPolicy φ θ₁) s a)
                      (norm_fderiv_boltzmannPolicy_sub_le hM s a θ₁ θ₂) (norm_nonneg _) hBQ)
              _ = K_A * (B_Q * (6 * M ^ 2 * ‖θ₂ - θ₁‖)) := by
                  simp [K_A, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ s : S, |d θ₁ s|) * (K_A * (B_Q * (6 * M ^ 2 * ‖θ₂ - θ₁‖))) := by
            rw [← Finset.sum_mul]
        _ ≤ B_d * (K_A * (B_Q * (6 * M ^ 2 * ‖θ₂ - θ₁‖))) :=
            mul_le_mul_of_nonneg_right
              (sum_abs_discountedVisitation_le hP hγ₀ hγ₁ μ₀
                (isStochasticPolicy_boltzmannPolicy φ θ₁))
              (by positivity)
        _ = L₃ * ‖θ₂ - θ₁‖ := by dsimp [L₃]; ring
    rw [hsplit]
    have htri1 := norm_add_le
      ((∑ s : S, (d θ₂ s - d θ₁ s) • ∑ a : A, Q θ₂ s a • Dπ θ₂ s a) +
        (∑ s : S, d θ₁ s • ∑ a : A, (Q θ₂ s a - Q θ₁ s a) • Dπ θ₂ s a))
      (∑ s : S, d θ₁ s • ∑ a : A, Q θ₁ s a • (Dπ θ₂ s a - Dπ θ₁ s a))
    have htri2 := norm_add_le
      (∑ s : S, (d θ₂ s - d θ₁ s) • ∑ a : A, Q θ₂ s a • Dπ θ₂ s a)
      (∑ s : S, d θ₁ s • ∑ a : A, (Q θ₂ s a - Q θ₁ s a) • Dπ θ₂ s a)
    linarith
  · have hE : IsEmpty S := not_nonempty_iff.mp hS
    refine ⟨0, le_rfl, fun θ₁ θ₂ ↦ ?_⟩
    have hzero : (fun θ ↦ discountedObjective P r γ μ₀ (boltzmannPolicy φ θ)) = fun _ ↦ 0 := by
      ext θ; simp [discountedObjective_apply]
    rw [hzero]
    simp

end BoltzmannLipschitz

/-! ### 2. Smooth Gradient Ascent Convergence Theorem (Sutton et al. 2000, Theorem 3) -/

section SmoothGradientAscent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Descent/ascent quadratic remainder lemma: if `J : E → ℝ` is everywhere Fréchet differentiable
with `L`-Lipschitz Fréchet derivative (`0 ≤ L`), then
$|J(x + v) - J(x) - DJ(x)(v)| \le L \|v\|^2$ for all `x, v : E`. -/
theorem abs_sub_sub_fderiv_le_of_lipschitz {J : E → ℝ} (hJ_diff : ∀ x : E, DifferentiableAt ℝ J x)
    {L : ℝ} (hL₀ : 0 ≤ L) (hJ_lip : ∀ x y : E, ‖fderiv ℝ J y - fderiv ℝ J x‖ ≤ L * ‖y - x‖)
    (x v : E) :
    |J (x + v) - J x - fderiv ℝ J x v| ≤ L * ‖v‖ ^ 2 := by
  have hbound : ∀ z ∈ segment ℝ x (x + v), ‖fderiv ℝ J z - fderiv ℝ J x‖ ≤ L * ‖v‖ := by
    intro z hz
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hsub : (a • x + b • (x + v)) - x = b • v := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq, sub_smul, one_smul, smul_add]
      abel
    have hnorm_sub : ‖(a • x + b • (x + v)) - x‖ ≤ ‖v‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg v) (by linarith)
    exact (hJ_lip x (a • x + b • (x + v))).trans (mul_le_mul_of_nonneg_left hnorm_sub hL₀)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ hJ_diff z) hbound (convex_segment x (x + v))
    (left_mem_segment ℝ x (x + v)) (right_mem_segment ℝ x (x + v))
  simpa [add_sub_cancel_left, Real.norm_eq_abs, sq, mul_assoc] using hmvt

/-- Smooth gradient ascent convergence theorem (Sutton et al. 2000, Theorem 3): on a real Hilbert
space `E`, if `J : E → ℝ` is bounded above and everywhere Fréchet differentiable with
`L`-Lipschitz Fréchet derivative, and `θ (k + 1) = θ k + α k • gradient J (θ k)` for a
Robbins–Monro step-size sequence `α`, then `fderiv ℝ J (θ k) → 0` and `gradient J (θ k) → 0`. -/
theorem tendsto_fderiv_zero_of_lipschitz_grad_ascent [CompleteSpace E] {J : E → ℝ}
    (hJ_diff : ∀ x : E, DifferentiableAt ℝ J x) {L : ℝ} (hL₀ : 0 ≤ L)
    (hJ_lip : ∀ x y : E, ‖fderiv ℝ J y - fderiv ℝ J x‖ ≤ L * ‖y - x‖)
    {Jmax : ℝ} (hJ_top : ∀ x : E, J x ≤ Jmax)
    {α : ℕ → ℝ} (hα : ProbabilityTheory.IsRobbinsMonroStepSize α)
    {θ : ℕ → E} (hstep : ∀ k : ℕ, θ (k + 1) = θ k + α k • gradient J (θ k)) :
    Filter.Tendsto (fun k ↦ fderiv ℝ J (θ k)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ gradient J (θ k)) Filter.atTop (nhds 0) := by
  let g : ℕ → E := fun k ↦ gradient J (θ k)
  let u : ℕ → ℝ := fun k ↦ ‖g k‖ ^ 2
  have hu_nonneg : ∀ k, 0 ≤ u k := fun k ↦ sq_nonneg _
  have hfderiv_g (x : E) : fderiv ℝ J x (gradient J x) = ‖gradient J x‖ ^ 2 := by
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hascent (k : ℕ) :
      α k * (1 - L * α k) * u k ≤ J (θ (k + 1)) - J (θ k) := by
    have hrem := abs_sub_sub_fderiv_le_of_lipschitz hJ_diff hL₀ hJ_lip (θ k) (α k • g k)
    rw [← hstep k] at hrem
    have hsub := neg_le_of_abs_le hrem
    have hlin : fderiv ℝ J (θ k) (α k • g k) = α k * u k := by
      rw [map_smul, smul_eq_mul]
      exact congrArg (α k * ·) (hfderiv_g (θ k))
    have hnorm_sq : L * ‖α k • g k‖ ^ 2 = L * α k ^ 2 * u k := by
      rw [norm_smul, Real.norm_of_nonneg (hα.nonneg k), mul_pow]
      dsimp [u]; ring
    rw [hlin, hnorm_sq] at hsub
    linarith [show α k * (1 - L * α k) * u k = α k * u k - L * α k ^ 2 * u k by ring]
  have hαL_zero : Filter.Tendsto (fun k ↦ L * α k) Filter.atTop (nhds 0) := by
    simpa using hα.tendsto_zero.const_mul L
  have hN₀_ev : ∀ᶠ k in Filter.atTop, dist (L * α k) 0 < 1 / 2 :=
    (Metric.tendsto_nhds.mp hαL_zero) (1 / 2) (by norm_num)
  rw [Filter.eventually_atTop] at hN₀_ev
  obtain ⟨N₀, hN₀⟩ := hN₀_ev
  have hN₀_le : ∀ k ≥ N₀, L * α k ≤ 1 / 2 := by
    intro k hk
    have h := hN₀ k hk
    rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg hL₀ (hα.nonneg k))] at h
    exact h.le
  have hsum_au : Summable (fun k ↦ α k * u k) := by
    rw [← summable_nat_add_iff N₀]
    refine summable_of_sum_range_le (fun k ↦ mul_nonneg (hα.nonneg _) (hu_nonneg _))
      (c := 2 * (Jmax - J (θ N₀))) fun n ↦ ?_
    have hhalf :
        ∑ k ∈ Finset.range n, (1 / 2) * (α (k + N₀) * u (k + N₀)) ≤
          ∑ k ∈ Finset.range n, (J (θ (k + 1 + N₀)) - J (θ (k + N₀))) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk : k + N₀ ≥ N₀ := Nat.le_add_left N₀ k
      have h1 : (1 / 2) * (α (k + N₀) * u (k + N₀)) ≤
          α (k + N₀) * (1 - L * α (k + N₀)) * u (k + N₀) := by
        have hpos : 0 ≤ α (k + N₀) * u (k + N₀) := mul_nonneg (hα.nonneg _) (hu_nonneg _)
        nlinarith [hN₀_le (k + N₀) hk]
      have h2 := hascent (k + N₀)
      have hidx : k + N₀ + 1 = k + 1 + N₀ := by ring
      rw [hidx] at h2
      linarith
    have htel :
        ∑ k ∈ Finset.range n, (J (θ (k + 1 + N₀)) - J (θ (k + N₀))) =
          J (θ (n + N₀)) - J (θ N₀) := by
      clear hhalf
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [← Finset.mul_sum, htel] at hhalf
    linarith [hJ_top (θ (n + N₀))]
  have hg_diff (k : ℕ) : ‖g (k + 1) - g k‖ ≤ L * α k * ‖g k‖ := by
    have heq : ‖g (k + 1) - g k‖ = ‖fderiv ℝ J (θ (k + 1)) - fderiv ℝ J (θ k)‖ := by
      dsimp [g]
      rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E), map_sub,
        toDual_gradient, toDual_gradient]
    rw [heq]
    calc
      ‖fderiv ℝ J (θ (k + 1)) - fderiv ℝ J (θ k)‖
        ≤ L * ‖θ (k + 1) - θ k‖ := hJ_lip (θ k) (θ (k + 1))
      _ = L * α k * ‖g k‖ := by
          rw [hstep k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hα.nonneg k), mul_assoc]
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail : Filter.Tendsto (fun N ↦ ∑' r, α (r + N) * u (r + N)) Filter.atTop (nhds 0) :=
      tendsto_sum_nat_add (fun k ↦ α k * u k)
    have hthresh : 0 < ε ^ 2 / (8 * (L + 1)) := by positivity
    have hN₂_ev :
        ∀ᶠ N in Filter.atTop, dist (∑' r, α (r + N) * u (r + N)) 0 < ε ^ 2 / (8 * (L + 1)) :=
      (Metric.tendsto_nhds.mp htail) (ε ^ 2 / (8 * (L + 1))) hthresh
    rw [Filter.eventually_atTop] at hN₂_ev
    obtain ⟨N₂, hN₂⟩ := hN₂_ev
    let N₁ := max N₀ N₂
    have hN₁_L : ∀ k ≥ N₁, L * α k ≤ 1 / 2 := fun k hk ↦ hN₀_le k ((le_max_left _ _).trans hk)
    have hN₁_tail : ∑' r, α (r + N₁) * u (r + N₁) < ε ^ 2 / (8 * (L + 1)) := by
      have h := hN₂ N₁ (le_max_right _ _)
      have hnn : 0 ≤ ∑' r, α (r + N₁) * u (r + N₁) :=
        tsum_nonneg fun r ↦ mul_nonneg (hα.nonneg _) (hu_nonneg _)
      rwa [Real.dist_0_eq_abs, abs_of_nonneg hnn] at h
    have hex_small : ∃ k₀ ≥ N₁, ‖g k₀‖ < ε / 2 := by
      by_contra hnone
      push Not at hnone
      have hsum_shift : Summable (fun r ↦ α (r + N₁)) := by
        have hpos : 0 < (ε / 2) ^ 2 := by positivity
        rw [← summable_mul_left_iff hpos.ne']
        refine Summable.of_nonneg_of_le (fun r ↦ mul_nonneg hpos.le (hα.nonneg _))
          (fun r ↦ ?_) ((summable_nat_add_iff N₁).mpr hsum_au)
        have hgk := hnone (r + N₁) (Nat.le_add_left N₁ r)
        have hsq : (ε / 2) ^ 2 ≤ u (r + N₁) :=
          sq_le_sq' (by linarith [norm_nonneg (g (r + N₁))]) hgk
        calc
          (ε / 2) ^ 2 * α (r + N₁) = α (r + N₁) * (ε / 2) ^ 2 := by ring
          _ ≤ α (r + N₁) * u (r + N₁) := mul_le_mul_of_nonneg_left hsq (hα.nonneg _)
      exact (hα.shift N₁).not_summable hsum_shift
    obtain ⟨k₀, hk₀_N₁, hk₀_lt⟩ := hex_small
    refine ⟨k₀, fun k hk ↦ ?_⟩
    rw [dist_zero_right]
    induction k, hk using Nat.le_induction with
    | base => linarith
    | succ m hm ih =>
        by_cases hm_half : ‖g m‖ < ε / 2
        · have hm_N₁ : m ≥ N₁ := hk₀_N₁.trans hm
          calc
            ‖g (m + 1)‖ ≤ ‖g m‖ + ‖g (m + 1) - g m‖ := norm_le_insert' _ _
            _ ≤ ‖g m‖ + L * α m * ‖g m‖ := add_le_add_right (hg_diff m) _
            _ ≤ ‖g m‖ + (1 / 2) * ‖g m‖ :=
                add_le_add_right (mul_le_mul_of_nonneg_right (hN₁_L m hm_N₁) (norm_nonneg _)) _
            _ < ε := by linarith
        · push Not at hm_half
          let S_bad := (Finset.Icc k₀ m).filter (fun j ↦ ‖g j‖ < ε / 2)
          have hS_ne : S_bad.Nonempty :=
            ⟨k₀, Finset.mem_filter.mpr ⟨Finset.left_mem_Icc.mpr hm, hk₀_lt⟩⟩
          let r₀ := S_bad.max' hS_ne
          have hr₀_mem := Finset.max'_mem S_bad hS_ne
          have hr₀_icc : r₀ ∈ Finset.Icc k₀ m := (Finset.mem_filter.mp hr₀_mem).1
          have hr₀_lt : ‖g r₀‖ < ε / 2 := (Finset.mem_filter.mp hr₀_mem).2
          have hr₀_ge_k₀ : k₀ ≤ r₀ := (Finset.mem_Icc.mp hr₀_icc).1
          have hr₀_le_m : r₀ ≤ m := (Finset.mem_Icc.mp hr₀_icc).2
          have hmid_ge : ∀ j ∈ Finset.Ico (r₀ + 1) (m + 1), ε / 2 ≤ ‖g j‖ := by
            intro j hj
            obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
            by_contra hlt_half
            push Not at hlt_half
            have hj_mem : j ∈ S_bad := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hr₀_ge_k₀.trans (Nat.le_of_lt hj1), Nat.lt_succ_iff.mp hj2⟩,
                hlt_half⟩
            exact Nat.not_lt.mpr (Finset.le_max' S_bad j hj_mem) hj1
          have htel_g : ‖g (m + 1) - g r₀‖ ≤ ∑ j ∈ Finset.Ico r₀ (m + 1), ‖g (j + 1) - g j‖ := by
            rw [← Finset.sum_Ico_sub g (Nat.le_succ_of_le hr₀_le_m)]
            exact norm_sum_le _ _
          rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hr₀_le_m)] at htel_g
          have hfirst : ‖g (r₀ + 1) - g r₀‖ ≤ ε / 4 := by
            have hr₀_N₁ : r₀ ≥ N₁ := hk₀_N₁.trans hr₀_ge_k₀
            calc
              ‖g (r₀ + 1) - g r₀‖ ≤ L * α r₀ * ‖g r₀‖ := hg_diff r₀
              _ ≤ (1 / 2) * (ε / 2) :=
                  mul_le_mul (hN₁_L r₀ hr₀_N₁) hr₀_lt.le (norm_nonneg _) (by norm_num)
              _ = ε / 4 := by ring
          have hsecond : ∑ j ∈ Finset.Ico (r₀ + 1) (m + 1), ‖g (j + 1) - g j‖ < ε / 4 := by
            have hterm (j : ℕ) (hj : j ∈ Finset.Ico (r₀ + 1) (m + 1)) :
                ‖g (j + 1) - g j‖ ≤ (L + 1) * (2 / ε) * (α j * u j) := by
              have hgj : ε / 2 ≤ ‖g j‖ := hmid_ge j hj
              have hgj_sq : ‖g j‖ ≤ (2 / ε) * u j := by
                have hmul : (ε / 2) * ‖g j‖ ≤ ‖g j‖ * ‖g j‖ :=
                  mul_le_mul_of_nonneg_right hgj (norm_nonneg _)
                dsimp [u]
                rw [sq]
                calc
                  ‖g j‖ = (2 / ε) * ((ε / 2) * ‖g j‖) := by field_simp [hε.ne']
                  _ ≤ (2 / ε) * (‖g j‖ * ‖g j‖) := mul_le_mul_of_nonneg_left hmul (by positivity)
              calc
                ‖g (j + 1) - g j‖ ≤ L * α j * ‖g j‖ := hg_diff j
                _ ≤ (L + 1) * α j * ((2 / ε) * u j) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (hα.nonneg j))
                      hgj_sq (norm_nonneg _) (mul_nonneg (by linarith) (hα.nonneg j))
                _ = (L + 1) * (2 / ε) * (α j * u j) := by ring
            have hsub_ico :
                ∑ j ∈ Finset.Ico (r₀ + 1) (m + 1), α j * u j ≤
                  ∑ j ∈ Finset.Ico N₁ (m + 1), α j * u j :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico_left (hk₀_N₁.trans (hr₀_ge_k₀.trans (Nat.le_succ r₀))))
                (fun j _ _ ↦ mul_nonneg (hα.nonneg j) (hu_nonneg j))
            have hico_tsum :
                ∑ j ∈ Finset.Ico N₁ (m + 1), α j * u j ≤ ∑' r, α (r + N₁) * u (r + N₁) := by
              rw [Finset.sum_Ico_eq_sum_range]
              have hcomm :
                  ∑ k ∈ Finset.range (m + 1 - N₁), α (N₁ + k) * u (N₁ + k) =
                    ∑ k ∈ Finset.range (m + 1 - N₁), α (k + N₁) * u (k + N₁) :=
                Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
              rw [hcomm]
              exact ((summable_nat_add_iff N₁).mpr hsum_au).sum_le_tsum _
                fun r _ ↦ mul_nonneg (hα.nonneg _) (hu_nonneg _)
            calc
              ∑ j ∈ Finset.Ico (r₀ + 1) (m + 1), ‖g (j + 1) - g j‖
                ≤ ∑ j ∈ Finset.Ico (r₀ + 1) (m + 1), (L + 1) * (2 / ε) * (α j * u j) :=
                  Finset.sum_le_sum hterm
              _ = (L + 1) * (2 / ε) * ∑ j ∈ Finset.Ico (r₀ + 1) (m + 1), α j * u j := by
                  rw [← Finset.mul_sum]
              _ ≤ (L + 1) * (2 / ε) * ∑' r, α (r + N₁) * u (r + N₁) :=
                  mul_le_mul_of_nonneg_left (hsub_ico.trans hico_tsum) (by positivity)
              _ < (L + 1) * (2 / ε) * (ε ^ 2 / (8 * (L + 1))) :=
                  mul_lt_mul_of_pos_left hN₁_tail (by positivity)
              _ = ε / 4 := by
                  have hL1 : 0 < L + 1 := by linarith
                  field_simp [hε.ne', hL1.ne']
                  ring
          calc
            ‖g (m + 1)‖ ≤ ‖g r₀‖ + ‖g (m + 1) - g r₀‖ := norm_le_insert' _ _
            _ < ε / 2 + (ε / 4 + ε / 4) := by linarith
            _ = ε := by ring
  refine ⟨?_, hg_tendsto⟩
  have hf_eq : (fun k ↦ fderiv ℝ J (θ k)) = fun k ↦ InnerProductSpace.toDual ℝ E (g k) :=
    funext fun k ↦ (toDual_gradient (f := J) (x := θ k)).symm
  rw [hf_eq, ← (map_zero (InnerProductSpace.toDual ℝ E))]
  exact ((InnerProductSpace.toDual ℝ E).continuous.tendsto 0).comp hg_tendsto

end SmoothGradientAscent

/-! ### 3. Main Actor-Critic Convergence Theorem (`Theorem 3.2`) -/

section ActorCriticConvergence

variable {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Compatible actor-critic policy gradient step (`Theorem 3.2`):
$\sum_{s \in S} d^{\pi_\theta}(s) \sum_{a \in A} \hat{Q}^{\pi_\theta}_\omega(s, a)
\pi_\theta(s, a) \psi_\theta(s, a)$. -/
@[expose] noncomputable def actorCriticGradStep (P : S → A → S → ℝ) (_ : S → A → ℝ) (γ : ℝ)
    (μ₀ : S → ℝ) (φ : S → A → E) (θ ω : E) : E :=
  ∑ s : S, discountedVisitation P γ μ₀ (boltzmannPolicy φ θ) s •
    ∑ a : A, compatibleLinearQ φ θ ω s a •
      (boltzmannPolicy φ θ s a • boltzmannScore φ θ s a)

/-- Definitional expansion of `actorCriticGradStep`. -/
lemma actorCriticGradStep_def (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (μ₀ : S → ℝ) (φ : S → A → E) (θ ω : E) :
    actorCriticGradStep P r γ μ₀ φ θ ω =
      ∑ s : S, discountedVisitation P γ μ₀ (boltzmannPolicy φ θ) s •
        ∑ a : A, compatibleLinearQ φ θ ω s a •
          (boltzmannPolicy φ θ s a • boltzmannScore φ θ s a) := rfl

/-- Pointwise evaluation of `actorCriticGradStep`. -/
@[simp] lemma actorCriticGradStep_apply (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (μ₀ : S → ℝ) (φ : S → A → E) (θ ω : E) :
    actorCriticGradStep P r γ μ₀ φ θ ω =
      ∑ s : S, discountedVisitation P γ μ₀ (boltzmannPolicy φ θ) s •
        ∑ a : A, compatibleLinearQ φ θ ω s a •
          (boltzmannPolicy φ θ s a • boltzmannScore φ θ s a) := rfl

/-- At any stationary point `ω` of the critic MSE, `actorCriticGradStep` equals
the exact gradient of the discounted objective `discountedObjective`. -/
theorem actorCriticGradStep_eq_gradient [Nonempty A] [CompleteSpace E] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ₀ : S → ℝ) (φ : S → A → E) {θ ω : E}
    (hstat :
      fderiv ℝ
        (fun ω' ↦
          criticMSE (discountedVisitation P γ μ₀ (boltzmannPolicy φ θ))
            (boltzmannPolicy φ θ) (mdpQFunc P r γ (boltzmannPolicy φ θ))
            (compatibleLinearQ φ θ ω'))
        ω = 0) :
    actorCriticGradStep P r γ μ₀ φ θ ω =
      gradient (fun θ' ↦ discountedObjective P r γ μ₀ (boltzmannPolicy φ θ')) θ := by
  let d := discountedVisitation P γ μ₀ (boltzmannPolicy φ θ)
  let π := boltzmannPolicy φ θ
  let Q := mdpQFunc P r γ π
  let Dπ : S → A → E →L[ℝ] ℝ :=
    fun s a ↦ boltzmannPolicy φ θ s a • innerSL ℝ (boltzmannScore φ θ s a)
  have hcompat := compatible_policy_gradient d π Q
    (fun s a ↦ hasFDerivAt_compatibleLinearQ φ θ ω s a) hstat (Dπ := Dπ) (fun _ _ ↦ rfl)
  have hpg := hasFDerivAt_discountedObjective hP r hγ₀ hγ₁ μ₀
    (isStochasticPolicy_boltzmannPolicy φ) (fun s a ↦ hasFDerivAt_boltzmannPolicy φ θ s a)
  have hgrad :
      HasGradientAt (fun θ' ↦ discountedObjective P r γ μ₀ (boltzmannPolicy φ θ'))
        (actorCriticGradStep P r γ μ₀ φ θ ω) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hpg.congr_fderiv ?_
    ext h
    have hcomp_h := congr_arg (fun L : E →L[ℝ] ℝ ↦ L h) hcompat
    simp only [sum_apply, smul_apply, smul_eq_mul, Dπ, innerSL_apply_apply] at hcomp_h ⊢
    dsimp only [d, Q, π] at hcomp_h
    rw [hcomp_h, InnerProductSpace.toDual_apply_apply, actorCriticGradStep_apply, sum_inner]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  exact hgrad.gradient.symm

/-- Main Convergence Theorem (`Theorem 3.2`): given any initial
parameter vector `θ₀ : E`, finite MDP `(P, r, γ, μ₀)`, bounded features `φ`, critic sequence
`ω : ℕ → E` satisfying critic stationarity at each step `k`, and parameter
sequence `θ : ℕ → E` with `θ 0 = θ₀` and step size `1 / (k + 1)`, both `fderiv` and `gradient`
of `θ' ↦ discountedObjective P r γ μ₀ (boltzmannPolicy φ θ')` converge to `0` as `k → ∞`. -/
theorem minimal_shortfall_actor_critic_convergence [Nonempty A] [CompleteSpace E]
    {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {r : S → A → ℝ} {R : ℝ} (hR : ∀ s a, |r s a| ≤ R)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ₀ : S → ℝ) {φ : S → A → E} {M : ℝ}
    (hM : ∀ s a, ‖φ s a‖ ≤ M) (θ₀ : E) (θ ω : ℕ → E) (hθ₀ : θ 0 = θ₀)
    (hstat :
      ∀ k : ℕ,
        fderiv ℝ
          (fun ω' ↦
            criticMSE (discountedVisitation P γ μ₀ (boltzmannPolicy φ (θ k)))
              (boltzmannPolicy φ (θ k)) (mdpQFunc P r γ (boltzmannPolicy φ (θ k)))
              (compatibleLinearQ φ (θ k) ω'))
          (ω k) = 0)
    (hstep :
      ∀ k : ℕ,
        θ (k + 1) =
          θ k + (1 / ((k : ℝ) + 1)) • actorCriticGradStep P r γ μ₀ φ (θ k) (ω k)) :
    Filter.Tendsto
        (fun k ↦ fderiv ℝ (fun θ' ↦ discountedObjective P r γ μ₀ (boltzmannPolicy φ θ')) (θ k))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun k ↦ gradient (fun θ' ↦ discountedObjective P r γ μ₀ (boltzmannPolicy φ θ')) (θ k))
        Filter.atTop (nhds 0) := by
  let J : E → ℝ := fun θ' ↦ discountedObjective P r γ μ₀ (boltzmannPolicy φ θ')
  have hJ_diff : ∀ x : E, DifferentiableAt ℝ J x := fun x ↦
    (hasFDerivAt_discountedObjective hP r hγ₀ hγ₁ μ₀
      (isStochasticPolicy_boltzmannPolicy φ)
      (fun s a ↦ hasFDerivAt_boltzmannPolicy φ x s a)).differentiableAt
  obtain ⟨L, hL₀, hJ_lip⟩ := exists_lipschitz_fderiv_boltzmannObjective hP hR hγ₀ hγ₁ μ₀ hM
  have hJ_top : ∃ Jmax : ℝ, ∀ x : E, J x ≤ Jmax := by
    by_cases hS : Nonempty S
    · have : Nonempty S := hS
      refine ⟨|J θ₀| + (∑ s : S, |μ₀ s|) * (R / (1 - γ)), fun x ↦ ?_⟩
      have hJx : |J x| ≤ (∑ s : S, |μ₀ s|) * (R / (1 - γ)) := by
        calc
          |J x| ≤ ∑ s : S, |μ₀ s| * |mdpValueFunc P r γ (boltzmannPolicy φ x) s| := by
              change |∑ s : S, μ₀ s * mdpValueFunc P r γ (boltzmannPolicy φ x) s| ≤ _
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
              rw [abs_mul]
          _ ≤ ∑ s : S, |μ₀ s| * (R / (1 - γ)) :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
                (abs_mdpValueFunc_le hP hR hγ₀ hγ₁ (isStochasticPolicy_boltzmannPolicy φ x) s)
                (abs_nonneg _)
          _ = (∑ s : S, |μ₀ s|) * (R / (1 - γ)) := by rw [← Finset.sum_mul]
      linarith [le_abs_self (J x), abs_nonneg (J θ₀)]
    · have hE : IsEmpty S := not_nonempty_iff.mp hS
      refine ⟨J θ₀, fun x ↦ ?_⟩
      rw [← hθ₀]
      simp [J, discountedObjective_apply]
  obtain ⟨Jmax, hJmax⟩ := hJ_top
  have hgrad_step (k : ℕ) : θ (k + 1) = θ k + (1 / ((k : ℝ) + 1)) • gradient J (θ k) := by
    rw [hstep k, actorCriticGradStep_eq_gradient hP r hγ₀ hγ₁ μ₀ φ (hstat k)]
  exact tendsto_fderiv_zero_of_lipschitz_grad_ascent hJ_diff hL₀ hJ_lip hJmax
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ hgrad_step

end ActorCriticConvergence

/-! ### 4. Algorithm 1 Mini-Batch Implementation (`Section 4`) and Non-Vacuity Witness -/

section Algorithm1

/-- Experience replay transition tuple `(s, a, reward, nextState)` stored in replay buffer `D`
(`Section 4`, Algorithm 1). -/
@[ext] structure ReplayTransition (S A : Type*) where
  /-- Current state `x_i`. -/
  state : S
  /-- Executed action `a_i`. -/
  action : A
  /-- Observed single-step reward/shortfall `F_i`. -/
  reward : ℝ
  /-- Subsequent state `x_{i+1}`. -/
  nextState : S

/-- Parameter state `(ω, θ, ωTarget, θTarget)` of the two-network actor-critic algorithm
(`Section 4`, Algorithm 1). -/
@[ext] structure ActorCriticAlgState (E : Type*) where
  /-- Online critic network weights `ω`. -/
  criticWeights : E
  /-- Online actor (policy) network weights `θ`. -/
  actorWeights : E
  /-- Target critic network weights `ω'`. -/
  targetCriticWeights : E
  /-- Target actor (policy) network weights `θ'`. -/
  targetActorWeights : E

/-- Initial algorithm state with synchronized target networks `ω' = ω` and `θ' = θ`
(`Section 4`, Algorithm 1, lines 611–613). -/
@[expose] def ActorCriticAlgState.init {E : Type*} (ω₀ θ₀ : E) : ActorCriticAlgState E :=
  { criticWeights := ω₀
    actorWeights := θ₀
    targetCriticWeights := ω₀
    targetActorWeights := θ₀ }

/-- Definitional expansion of `ActorCriticAlgState.init`. -/
lemma ActorCriticAlgState.init_def {E : Type*} (ω₀ θ₀ : E) :
    ActorCriticAlgState.init ω₀ θ₀ = ⟨ω₀, θ₀, ω₀, θ₀⟩ := rfl

/-- Critic weights of `ActorCriticAlgState.init`. -/
@[simp] lemma ActorCriticAlgState.init_criticWeights {E : Type*} (ω₀ θ₀ : E) :
    (ActorCriticAlgState.init ω₀ θ₀).criticWeights = ω₀ := rfl

/-- Actor weights of `ActorCriticAlgState.init`. -/
@[simp] lemma ActorCriticAlgState.init_actorWeights {E : Type*} (ω₀ θ₀ : E) :
    (ActorCriticAlgState.init ω₀ θ₀).actorWeights = θ₀ := rfl

/-- Target critic weights of `ActorCriticAlgState.init`. -/
@[simp] lemma ActorCriticAlgState.init_targetCriticWeights {E : Type*} (ω₀ θ₀ : E) :
    (ActorCriticAlgState.init ω₀ θ₀).targetCriticWeights = ω₀ := rfl

/-- Target actor weights of `ActorCriticAlgState.init`. -/
@[simp] lemma ActorCriticAlgState.init_targetActorWeights {E : Type*} (ω₀ θ₀ : E) :
    (ActorCriticAlgState.init ω₀ θ₀).targetActorWeights = θ₀ := rfl

variable {S A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Temporal-difference target $y_i = F_i + \gamma \hat{Q}_{\omega'}(x_{i+1}, a_{i+1})$ computed
using the target networks (`Section 4`, Algorithm 1, line 622). -/
@[expose] noncomputable def tdTarget (φ : S → A → E) (γ : ℝ) (ω' θ' : E)
    (tr : ReplayTransition S A) (a' : A) : ℝ :=
  tr.reward + γ * compatibleLinearQ φ θ' ω' tr.nextState a'

/-- Definitional expansion of `tdTarget`. -/
lemma tdTarget_def (φ : S → A → E) (γ : ℝ) (ω' θ' : E) (tr : ReplayTransition S A) (a' : A) :
    tdTarget φ γ ω' θ' tr a' = tr.reward + γ * compatibleLinearQ φ θ' ω' tr.nextState a' := rfl

/-- Pointwise evaluation of `tdTarget`. -/
@[simp] lemma tdTarget_apply (φ : S → A → E) (γ : ℝ) (ω' θ' : E)
    (tr : ReplayTransition S A) (a' : A) :
    tdTarget φ γ ω' θ' tr a' = tr.reward + γ * compatibleLinearQ φ θ' ω' tr.nextState a' := rfl

/-- Mini-batch empirical mean-squared Bellman loss
$L(\omega) = \frac{1}{N} \sum_{i=1}^N (y_i - \hat{Q}_\omega(x_i, a_i))^2$
(`Section 4`, Algorithm 1, line 623). -/
@[expose] noncomputable def batchMSELoss (φ : S → A → E) (θ ω : E) {N : ℕ}
    (batch : Fin N → ReplayTransition S A) (y : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N,
    (y i - compatibleLinearQ φ θ ω (batch i).state (batch i).action) ^ 2

/-- Definitional expansion of `batchMSELoss`. -/
lemma batchMSELoss_def (φ : S → A → E) (θ ω : E) {N : ℕ}
    (batch : Fin N → ReplayTransition S A) (y : Fin N → ℝ) :
    batchMSELoss φ θ ω batch y =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        (y i - compatibleLinearQ φ θ ω (batch i).state (batch i).action) ^ 2 := rfl

/-- Pointwise evaluation of `batchMSELoss`. -/
@[simp] lemma batchMSELoss_apply (φ : S → A → E) (θ ω : E) {N : ℕ}
    (batch : Fin N → ReplayTransition S A) (y : Fin N → ℝ) :
    batchMSELoss φ θ ω batch y =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        (y i - compatibleLinearQ φ θ ω (batch i).state (batch i).action) ^ 2 := rfl

/-- Empirical mini-batch policy gradient estimate
$\widehat{\nabla_\theta \rho} = \frac{1}{N} \sum_{i=1}^N \hat{Q}_\omega(x_i, a_i)
\pi_\theta(x_i, a_i) \psi_\theta(x_i, a_i)$ (`Section 4`, Algorithm 1, line 624). -/
@[expose] noncomputable def samplePolicyGradient (φ : S → A → E) (θ ω : E) {N : ℕ}
    (batch : Fin N → ReplayTransition S A) : E :=
  (1 / (N : ℝ)) • ∑ i : Fin N,
    compatibleLinearQ φ θ ω (batch i).state (batch i).action •
      (boltzmannPolicy φ θ (batch i).state (batch i).action •
        boltzmannScore φ θ (batch i).state (batch i).action)

/-- Definitional expansion of `samplePolicyGradient`. -/
lemma samplePolicyGradient_def (φ : S → A → E) (θ ω : E) {N : ℕ}
    (batch : Fin N → ReplayTransition S A) :
    samplePolicyGradient φ θ ω batch =
      (1 / (N : ℝ)) • ∑ i : Fin N,
        compatibleLinearQ φ θ ω (batch i).state (batch i).action •
          (boltzmannPolicy φ θ (batch i).state (batch i).action •
            boltzmannScore φ θ (batch i).state (batch i).action) := rfl

/-- Pointwise evaluation of `samplePolicyGradient`. -/
@[simp] lemma samplePolicyGradient_apply (φ : S → A → E) (θ ω : E) {N : ℕ}
    (batch : Fin N → ReplayTransition S A) :
    samplePolicyGradient φ θ ω batch =
      (1 / (N : ℝ)) • ∑ i : Fin N,
        compatibleLinearQ φ θ ω (batch i).state (batch i).action •
          (boltzmannPolicy φ θ (batch i).state (batch i).action •
            boltzmannScore φ θ (batch i).state (batch i).action) := rfl

/-- Single inner-loop update of `Algorithm 1` (`Section 4`, lines 622–626): updates critic weights
via gradient descent on `batchMSELoss`, updates actor weights with step size `1 / (k + 1)` along
`samplePolicyGradient`, and resets target weights to online weights every `C` steps when
`0 < C ∧ (k + 1) % C = 0`. -/
@[expose] noncomputable def actorCriticBatchStep [CompleteSpace E] (φ : S → A → E) (γ β : ℝ)
    (C k : ℕ) {N : ℕ} (batch : Fin N → ReplayTransition S A) (a' : Fin N → A)
    (st : ActorCriticAlgState E) : ActorCriticAlgState E :=
  let y : Fin N → ℝ := fun i ↦
    tdTarget φ γ st.targetCriticWeights st.targetActorWeights (batch i) (a' i)
  let ωNext : E :=
    st.criticWeights -
      β • gradient (fun ω' ↦ batchMSELoss φ st.actorWeights ω' batch y) st.criticWeights
  let θNext : E :=
    st.actorWeights +
      (1 / ((k : ℝ) + 1)) • samplePolicyGradient φ st.actorWeights ωNext batch
  if 0 < C ∧ (k + 1) % C = 0 then
    { criticWeights := ωNext
      actorWeights := θNext
      targetCriticWeights := ωNext
      targetActorWeights := θNext }
  else
    { criticWeights := ωNext
      actorWeights := θNext
      targetCriticWeights := st.targetCriticWeights
      targetActorWeights := st.targetActorWeights }

/-- Definitional expansion of `actorCriticBatchStep`. -/
lemma actorCriticBatchStep_def [CompleteSpace E] (φ : S → A → E) (γ β : ℝ) (C k : ℕ)
    {N : ℕ} (batch : Fin N → ReplayTransition S A) (a' : Fin N → A)
    (st : ActorCriticAlgState E) :
    actorCriticBatchStep φ γ β C k batch a' st =
      let y : Fin N → ℝ := fun i ↦
        tdTarget φ γ st.targetCriticWeights st.targetActorWeights (batch i) (a' i)
      let ωNext : E :=
        st.criticWeights -
          β • gradient (fun ω' ↦ batchMSELoss φ st.actorWeights ω' batch y) st.criticWeights
      let θNext : E :=
        st.actorWeights +
          (1 / ((k : ℝ) + 1)) • samplePolicyGradient φ st.actorWeights ωNext batch
      if 0 < C ∧ (k + 1) % C = 0 then
        { criticWeights := ωNext
          actorWeights := θNext
          targetCriticWeights := ωNext
          targetActorWeights := θNext }
      else
        { criticWeights := ωNext
          actorWeights := θNext
          targetCriticWeights := st.targetCriticWeights
          targetActorWeights := st.targetActorWeights } := rfl

/-- Target-network synchronization invariance (`Section 4`, Algorithm 1, line 626): whenever
`0 < C` and `(k + 1) % C = 0`, the target critic and actor weights equal the updated online
critic and actor weights. -/
theorem actorCriticBatchStep_target_sync [CompleteSpace E] (φ : S → A → E) (γ β : ℝ)
    {C k : ℕ} (hC : 0 < C) (hmod : (k + 1) % C = 0) {N : ℕ}
    (batch : Fin N → ReplayTransition S A) (a' : Fin N → A) (st : ActorCriticAlgState E) :
    let st' := actorCriticBatchStep φ γ β C k batch a' st
    st'.targetCriticWeights = st'.criticWeights ∧ st'.targetActorWeights = st'.actorWeights := by
  simp [actorCriticBatchStep, hC, hmod]

end Algorithm1

/-! ### 5. Non-Vacuity Witness for Theorem 3.2 -/

section NonVacuityWitness

private noncomputable def witnessKernel : Fin 2 → Fin 2 → Fin 2 → ℝ
  | 0, 0, 0 => 1 / 2
  | 0, 0, 1 => 1 / 2
  | 0, 1, 0 => 0
  | 0, 1, 1 => 1
  | 1, _, 0 => 0
  | 1, _, 1 => 1

private def witnessReward : Fin 2 → Fin 2 → ℝ
  | 0, 0 => -1
  | 0, 1 => -2
  | 1, _ => 0

private def witnessInit : Fin 2 → ℝ
  | 0 => 1
  | 1 => 0

private def witnessFeature : Fin 2 → Fin 2 → ℝ
  | _, 0 => 0
  | _, 1 => 1

private noncomputable def witnessExactCritic (θ : ℝ) : ℝ :=
  let d := discountedVisitation witnessKernel (1 / 2) witnessInit (boltzmannPolicy witnessFeature θ)
  let π := boltzmannPolicy witnessFeature θ
  let Q := mdpQFunc witnessKernel witnessReward (1 / 2) π
  let ψ := boltzmannScore witnessFeature θ
  (∑ s : Fin 2, d s * ∑ a : Fin 2, π s a * Q s a * ψ s a) /
    (∑ s : Fin 2, d s * ∑ a : Fin 2, π s a * (ψ s a) ^ 2)

private noncomputable def witnessActorSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      witnessActorSeq k +
        (1 / ((k : ℝ) + 1)) •
          actorCriticGradStep witnessKernel witnessReward (1 / 2) witnessInit witnessFeature
            (witnessActorSeq k) (witnessExactCritic (witnessActorSeq k))

/-- Non-vacuity witness for `minimal_shortfall_actor_critic_convergence` (`Theorem 3.2`):
on a 2-state, 2-action liquidation MDP (`S = Fin 2`, `A = Fin 2`, `E = ℝ`) with non-constant
features `φ` and initial parameter `θ₀ = 1`, all hypotheses of `Theorem 3.2` hold jointly and
the actor-critic gradient converges to `0`. -/
theorem exists_minimal_shortfall_actor_critic_witness :
    ∃ (P : Fin 2 → Fin 2 → Fin 2 → ℝ) (r : Fin 2 → Fin 2 → ℝ) (R : ℝ)
      (γ : ℝ) (μ₀ : Fin 2 → ℝ) (φ : Fin 2 → Fin 2 → ℝ) (M : ℝ)
      (θ₀ : ℝ) (θ ω : ℕ → ℝ),
      IsTransitionKernel P ∧ (∀ s a, |r s a| ≤ R) ∧ 0 ≤ γ ∧ γ < 1 ∧
      (∀ s a, ‖φ s a‖ ≤ M) ∧ φ 0 0 ≠ φ 0 1 ∧ θ₀ = 1 ∧ θ 0 = θ₀ ∧
      (∀ k : ℕ,
        fderiv ℝ
          (fun ω' ↦
            criticMSE (discountedVisitation P γ μ₀ (boltzmannPolicy φ (θ k)))
              (boltzmannPolicy φ (θ k)) (mdpQFunc P r γ (boltzmannPolicy φ (θ k)))
              (compatibleLinearQ φ (θ k) ω'))
          (ω k) = 0) ∧
      (∀ k : ℕ,
        θ (k + 1) =
          θ k + (1 / ((k : ℝ) + 1)) • actorCriticGradStep P r γ μ₀ φ (θ k) (ω k)) ∧
      Filter.Tendsto
        (fun k ↦ fderiv ℝ (fun θ' ↦ discountedObjective P r γ μ₀ (boltzmannPolicy φ θ')) (θ k))
        Filter.atTop (nhds 0) := by
  have hP : IsTransitionKernel witnessKernel := by
    refine ⟨fun s a s' ↦ ?_, fun s a ↦ ?_⟩
    · fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [witnessKernel]
    · fin_cases s <;> fin_cases a <;> norm_num [Fin.sum_univ_two, witnessKernel]
  have hR : ∀ s a, |witnessReward s a| ≤ 2 := by
    intro s a
    fin_cases s <;> fin_cases a <;> norm_num [witnessReward]
  have hM : ∀ s a, ‖witnessFeature s a‖ ≤ 1 := by
    intro s a
    fin_cases s <;> fin_cases a <;> norm_num [witnessFeature]
  have hstat :
      ∀ k : ℕ,
        fderiv ℝ
          (fun ω' ↦
            criticMSE
              (discountedVisitation witnessKernel (1 / 2) witnessInit
                (boltzmannPolicy witnessFeature (witnessActorSeq k)))
              (boltzmannPolicy witnessFeature (witnessActorSeq k))
              (mdpQFunc witnessKernel witnessReward (1 / 2)
                (boltzmannPolicy witnessFeature (witnessActorSeq k)))
              (compatibleLinearQ witnessFeature (witnessActorSeq k) ω'))
          (witnessExactCritic (witnessActorSeq k)) = 0 := by
    intro k
    let θ_k := witnessActorSeq k
    let d := discountedVisitation witnessKernel (1 / 2) witnessInit
      (boltzmannPolicy witnessFeature θ_k)
    let π := boltzmannPolicy witnessFeature θ_k
    let Q := mdpQFunc witnessKernel witnessReward (1 / 2) π
    let ψ := boltzmannScore witnessFeature θ_k
    have hπ_stoch := isStochasticPolicy_boltzmannPolicy witnessFeature θ_k
    have hd_nn : ∀ s', 0 ≤ d s' := by
      intro s'
      change 0 ≤ discountedVisitation witnessKernel (1 / 2) witnessInit π s'
      rw [discountedVisitation_apply]
      refine tsum_nonneg fun n ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun s₀ _ ↦ ?_)
      fin_cases s₀
      · simp only [witnessInit]
        refine mul_nonneg zero_le_one ?_
        induction n generalizing s' with
        | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
        | succ m ih =>
            rw [pow_succ, Matrix.mul_apply]
            refine Finset.sum_nonneg fun u _ ↦ mul_nonneg (ih u) ?_
            simp only [policyTransition_apply]
            exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ_stoch.1 u a) (hP.1 u a s')
      · simp [witnessInit]
    have hd0 : 1 ≤ d 0 := by
      have hrec := discountedVisitation_recurrence hP (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) witnessInit hπ_stoch 0
      have hp_nn : ∀ s', 0 ≤ policyTransition witnessKernel π s' 0 := by
        intro s'
        simp only [policyTransition_apply]
        exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ_stoch.1 s' a) (hP.1 s' a 0)
      have hsum_nn : 0 ≤ ∑ s' : Fin 2, d s' * policyTransition witnessKernel π s' 0 :=
        Finset.sum_nonneg fun s' _ ↦ mul_nonneg (hd_nn s') (hp_nn s')
      change 1 ≤ discountedVisitation witnessKernel (1 / 2) witnessInit π 0
      rw [hrec]
      simp only [witnessInit]
      linarith
    have hψ00 : ψ 0 0 = -π 0 1 := by
      change boltzmannScore witnessFeature θ_k 0 0 = -boltzmannPolicy witnessFeature θ_k 0 1
      simp [boltzmannScore_apply, Fin.sum_univ_two, witnessFeature]
    have hden_pos : 0 < ∑ s : Fin 2, d s * ∑ a : Fin 2, π s a * (ψ s a) ^ 2 := by
      have hterm0 : 0 < d 0 * ∑ a : Fin 2, π 0 a * (ψ 0 a) ^ 2 := by
        refine mul_pos (by linarith) ?_
        rw [Fin.sum_univ_two]
        have h00 : 0 < π 0 0 * (ψ 0 0) ^ 2 := by
          rw [hψ00, neg_sq]
          exact mul_pos (boltzmannPolicy_pos witnessFeature θ_k 0 0)
            (sq_pos_of_pos (boltzmannPolicy_pos witnessFeature θ_k 0 1))
        have h01 : 0 ≤ π 0 1 * (ψ 0 1) ^ 2 := mul_nonneg (hπ_stoch.1 0 1) (sq_nonneg _)
        linarith
      have hterm1 : 0 ≤ d 1 * ∑ a : Fin 2, π 1 a * (ψ 1 a) ^ 2 :=
        mul_nonneg (hd_nn 1) (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ_stoch.1 1 a) (sq_nonneg _))
      rw [Fin.sum_univ_two]
      linarith
    have hf := (hasFDerivAt_criticMSE d π Q
      (fun s a ↦ hasFDerivAt_compatibleLinearQ witnessFeature θ_k
        (witnessExactCritic θ_k) s a)).fderiv
    rw [hf]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, sum_apply, smul_eq_mul, innerSL_apply_apply,
      zero_apply, compatibleLinearQ_apply, RCLike.inner_apply, conj_trivial]
    have hlin :
        (-2 * ∑ s : Fin 2, d s * ∑ a : Fin 2,
          π s a * (Q s a - ψ s a * witnessExactCritic θ_k) * (v * ψ s a)) =
        -2 * v * ((∑ s : Fin 2, d s * ∑ a : Fin 2, π s a * Q s a * ψ s a) -
          witnessExactCritic θ_k * (∑ s : Fin 2, d s * ∑ a : Fin 2, π s a * (ψ s a) ^ 2)) := by
      simp_rw [Fin.sum_univ_two]
      ring
    have hcrit_mul :
        witnessExactCritic θ_k * (∑ s : Fin 2, d s * ∑ a : Fin 2, π s a * (ψ s a) ^ 2) =
          ∑ s : Fin 2, d s * ∑ a : Fin 2, π s a * Q s a * ψ s a :=
      div_mul_cancel₀ _ hden_pos.ne'
    rw [hlin, hcrit_mul]
    ring
  refine ⟨witnessKernel, witnessReward, 2, 1 / 2, witnessInit, witnessFeature, 1,
    1, witnessActorSeq, fun k ↦ witnessExactCritic (witnessActorSeq k),
    hP, hR, by norm_num, by norm_num, hM, by norm_num [witnessFeature], rfl, rfl,
    hstat, fun _ ↦ rfl, ?_⟩
  exact (minimal_shortfall_actor_critic_convergence hP hR (by norm_num) (by norm_num)
    witnessInit hM 1 witnessActorSeq (fun k ↦ witnessExactCritic (witnessActorSeq k))
    rfl hstat (fun _ ↦ rfl)).1

end NonVacuityWitness

end Papers.arxiv_2502_07868
