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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.Convex.CenteredLogRatio
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Policy Gradient, Compatible Function Approximation, and Boltzmann Policy Bounds

This module formalizes Subsection 3.1 (`A Reinforcement Learning Algorithm`, equations (12)–(21))
of Moustapha Pemy and Na Zhang, *Minimal Shortfall Strategies for Liquidation of a Basket of
Stocks using Reinforcement Learning* (`arXiv:2502.07868v1`):

1. **Finite discounted MDP functionals**: transition kernels, stochastic policies, induced
   state-transition matrix, Neumann-series value function, Bellman fixed-point equations,
   state-action value function, discounted state-visitation weights, expected discounted reward,
   and uniform bounds.
2. **Policy Gradient Theorem**: exact Fréchet derivative of the discounted objective with
   respect to policy parameters.
3. **Mean-squared critic error and compatible approximation**: Fréchet derivative of the
   weighted mean-squared Bellman/critic error and exact
   gradient substitution under compatible critic parameterization.
4. **Boltzmann (Gibbs) softmax policy and uniform derivative bounds**: stochasticity, strict
   positivity, score-function Fréchet derivative, compatible linear critic, uniform first- and
   second-derivative bounds, and global Lipschitz continuity of the policy
   gradient.

## Main declarations

- `IsTransitionKernel`, `IsStochasticPolicy`, `policyTransition`, `policyReward`,
  `mdpValueFunc`, `mdpQFunc`, `discountedVisitation`, `discountedObjective`,
  `mdpValueFunc_bellman`, `mdpValueFunc_eq_sum_mdpQFunc`,
  `discountedObjective_eq_visitation_sum`, `abs_mdpValueFunc_le`, `abs_mdpQFunc_le`,
  `sum_abs_discountedVisitation_le`.
- `hasFDerivAt_mdpValueFunc`, `hasFDerivAt_discountedObjective`.
- `criticMSE`, `hasFDerivAt_criticMSE`, `compatible_policy_gradient`.
- `boltzmannPolicy`, `boltzmannScore`, `compatibleLinearQ`,
  `isStochasticPolicy_boltzmannPolicy`, `boltzmannPolicy_pos`, `hasFDerivAt_boltzmannPolicy`,
  `hasFDerivAt_compatibleLinearQ`, `norm_fderiv_boltzmannPolicy_le`,
  `norm_fderiv_fderiv_boltzmannPolicy_le`, `abs_fderiv_fderiv_boltzmannPolicy_apply_le`,
  `norm_fderiv_boltzmannPolicy_sub_le`.

## Source correspondence

Corresponds to `LiquidationBasketofStocks.tex` (Subsection 3.1,
lines 493–603, `arXiv:2502.07868v1`):
- Equations,,: `mdpValueFunc`, `mdpQFunc`, `discountedVisitation`,
  `discountedObjective`, `mdpValueFunc_bellman`, `discountedObjective_eq_visitation_sum`.
- Equation: `hasFDerivAt_mdpValueFunc`,
  `hasFDerivAt_discountedObjective`.
- Equations,,,: `criticMSE`, `hasFDerivAt_criticMSE`,
  `compatible_policy_gradient`.
- Equations,,,,: `boltzmannPolicy`, `boltzmannScore`,
  `compatibleLinearQ`, `hasFDerivAt_boltzmannPolicy`, `hasFDerivAt_compatibleLinearQ`,
  `norm_fderiv_boltzmannPolicy_le`, `norm_fderiv_fderiv_boltzmannPolicy_le`,
  `abs_fderiv_fderiv_boltzmannPolicy_apply_le`, `norm_fderiv_boltzmannPolicy_sub_le`.

## Formalization Notes

None. (The paper writes $\sum_{k=1}^{\infty} \gamma^{k-1} F_k$ with $F_k = r(x_{k-1}, a_{k-1})$,
which we index from $k = 0$ as $\sum_{k=0}^{\infty} \gamma^k r(x_k, a_k)$.)
-/

public section

namespace Papers.arxiv_2502_07868

/-! ### 1. Finite Discounted MDP Value, State-Action Value, Visitation, and Objective -/

section KernelAndPolicy

/-- A Markov decision process transition kernel `P : S → A → S → ℝ` has nonnegative entries
summing to `1` over next states for every state-action pair `(s, a)`. -/
@[expose] def IsTransitionKernel {S A : Type*} [Fintype S] (P : S → A → S → ℝ) : Prop :=
  (∀ s a s', 0 ≤ P s a s') ∧ ∀ s a, ∑ s', P s a s' = 1

/-- Definitional expansion of `IsTransitionKernel`. -/
lemma isTransitionKernel_def {S A : Type*} [Fintype S] (P : S → A → S → ℝ) :
    IsTransitionKernel P = ((∀ s a s', 0 ≤ P s a s') ∧ ∀ s a, ∑ s', P s a s' = 1) := rfl

/-- Characterization of `IsTransitionKernel`. -/
@[simp] lemma isTransitionKernel_iff {S A : Type*} [Fintype S] {P : S → A → S → ℝ} :
    IsTransitionKernel P ↔ (∀ s a s', 0 ≤ P s a s') ∧ ∀ s a, ∑ s', P s a s' = 1 := Iff.rfl

/-- A stationary randomized policy `π : S → A → ℝ` assigns nonnegative probabilities summing to
`1` over actions in every state `s`. -/
@[expose] def IsStochasticPolicy {S A : Type*} [Fintype A] (π : S → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧ ∀ s, ∑ a, π s a = 1

/-- Definitional expansion of `IsStochasticPolicy`. -/
lemma isStochasticPolicy_def {S A : Type*} [Fintype A] (π : S → A → ℝ) :
    IsStochasticPolicy π = ((∀ s a, 0 ≤ π s a) ∧ ∀ s, ∑ a, π s a = 1) := rfl

/-- Characterization of `IsStochasticPolicy`. -/
@[simp] lemma isStochasticPolicy_iff {S A : Type*} [Fintype A] {π : S → A → ℝ} :
    IsStochasticPolicy π ↔ (∀ s a, 0 ≤ π s a) ∧ ∀ s, ∑ a, π s a = 1 := Iff.rfl

/-- State-to-state transition matrix $P^\pi(s, s') = \sum_{a \in A} \pi(s, a) P(s, a, s')$
induced by policy `π` and kernel `P`. -/
@[expose] def policyTransition {S A : Type*} [Fintype A] (P : S → A → S → ℝ)
    (π : S → A → ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A, π s a * P s a s'

/-- Definitional expansion of `policyTransition`. -/
lemma policyTransition_def {S A : Type*} [Fintype A] (P : S → A → S → ℝ) (π : S → A → ℝ) :
    policyTransition P π = Matrix.of fun s s' ↦ ∑ a : A, π s a * P s a s' := rfl

/-- Entrywise evaluation of `policyTransition`. -/
@[simp] lemma policyTransition_apply {S A : Type*} [Fintype A] (P : S → A → S → ℝ)
    (π : S → A → ℝ) (s s' : S) :
    policyTransition P π s s' = ∑ a : A, π s a * P s a s' := rfl

/-- Expected immediate reward $r^\pi(s) = \sum_{a \in A} \pi(s, a) r(s, a)$ under policy `π`. -/
@[expose] def policyReward {S A : Type*} [Fintype A] (r : S → A → ℝ) (π : S → A → ℝ)
    (s : S) : ℝ :=
  ∑ a : A, π s a * r s a

/-- Definitional expansion of `policyReward`. -/
lemma policyReward_def {S A : Type*} [Fintype A] (r : S → A → ℝ) (π : S → A → ℝ) :
    policyReward r π = fun s ↦ ∑ a : A, π s a * r s a := rfl

/-- Pointwise evaluation of `policyReward`. -/
@[simp] lemma policyReward_apply {S A : Type*} [Fintype A] (r : S → A → ℝ) (π : S → A → ℝ)
    (s : S) :
    policyReward r π s = ∑ a : A, π s a * r s a := rfl

end KernelAndPolicy

section NeumannHelpers

private def IsRowStochastic {S : Type*} [Fintype S] (M : Matrix S S ℝ) : Prop :=
  (∀ s s', 0 ≤ M s s') ∧ ∀ s, ∑ s', M s s' = 1

private lemma isRowStochastic_policyTransition {S A : Type*} [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsStochasticPolicy π) :
    IsRowStochastic (policyTransition P π) := by
  refine ⟨fun s s' ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ.1 s a) (hP.1 s a s'), fun s ↦ ?_⟩
  simp_rw [policyTransition_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hP.2, mul_one, hπ.2]

private lemma isRowStochastic_pow {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsRowStochastic M) : ∀ k : ℕ, IsRowStochastic (M ^ k)
  | 0 => ⟨fun s s' ↦ by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num,
      fun s ↦ by simp [Matrix.one_apply]⟩
  | k + 1 => by
    have ih := isRowStochastic_pow hM k
    rw [pow_succ']
    refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
    · rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hM.1 s u) (ih.1 u s')
    · simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ih.2, mul_one, hM.2]

private lemma norm_mulVec_le_of_isRowStochastic {S : Type*} [Fintype S] {M : Matrix S S ℝ}
    (hM : IsRowStochastic M) (v : S → ℝ) : ‖M.mulVec v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro s
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc
    |∑ s', M s s' * v s'| ≤ ∑ s', |M s s' * v s'| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s', M s s' * |v s'| :=
        Finset.sum_congr rfl fun s' _ ↦ by rw [abs_mul, abs_of_nonneg (hM.1 s s')]
    _ ≤ ∑ s', M s s' * ‖v‖ :=
        Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm v s') (hM.1 s s')
    _ = ‖v‖ := by rw [← Finset.sum_mul, hM.2, one_mul]

private noncomputable def neumannOp {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S ℝ)
    (γ : ℝ) (w : S → ℝ) : S → ℝ :=
  ∑' k : ℕ, γ ^ k • ((M ^ k).mulVec w)

private lemma summable_neumannOp {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsRowStochastic M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (w : S → ℝ) :
    Summable (fun k : ℕ ↦ γ ^ k • ((M ^ k).mulVec w)) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left ‖w‖) fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ₀ k), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_mulVec_le_of_isRowStochastic (isRowStochastic_pow hM k) w) (pow_nonneg hγ₀ k)

private lemma norm_neumannOp_le {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsRowStochastic M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (w : S → ℝ) :
    ‖neumannOp M γ w‖ ≤ (1 - γ)⁻¹ * ‖w‖ := by
  calc
    ‖neumannOp M γ w‖ ≤ ∑' k : ℕ, ‖γ ^ k • ((M ^ k).mulVec w)‖ :=
        norm_tsum_le_tsum_norm (summable_neumannOp hM hγ₀ hγ₁ w).norm
    _ ≤ ∑' k : ℕ, ‖w‖ * γ ^ k := by
        refine (summable_neumannOp hM hγ₀ hγ₁ w).norm.tsum_le_tsum (fun k ↦ ?_)
          ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left ‖w‖)
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ₀ k), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (norm_mulVec_le_of_isRowStochastic (isRowStochastic_pow hM k) w) (pow_nonneg hγ₀ k)
    _ = (1 - γ)⁻¹ * ‖w‖ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ₁, mul_comm]

private lemma neumannOp_spec {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsRowStochastic M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (w : S → ℝ) :
    neumannOp M γ w = w + γ • M.mulVec (neumannOp M γ w) := by
  have hs := summable_neumannOp hM hγ₀ hγ₁ w
  ext s
  simp only [neumannOp, Pi.tsum_apply hs]
  rw [(Pi.summable.mp hs s).tsum_eq_zero_add, Pi.add_apply]
  have h1 : (γ ^ 0 • ((M ^ 0).mulVec w)) s = w s := by simp
  have h2 :
      (∑' k : ℕ, (γ ^ (k + 1) • ((M ^ (k + 1)).mulVec w)) s) =
        (γ • M.mulVec (∑' k : ℕ, γ ^ k • ((M ^ k).mulVec w))) s := by
    have hterm (k : ℕ) :
        (γ ^ (k + 1) • ((M ^ (k + 1)).mulVec w)) s =
          γ * ∑ s' : S, M s s' * (γ ^ k • ((M ^ k).mulVec w)) s' := by
      rw [pow_succ' M k, ← Matrix.mulVec_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ by ring
    simp_rw [hterm]
    have hswap :
        (∑' k : ℕ, ∑ s' : S, M s s' * (γ ^ k • ((M ^ k).mulVec w)) s') =
          ∑ s' : S, ∑' k : ℕ, M s s' * (γ ^ k • ((M ^ k).mulVec w)) s' :=
      Summable.tsum_finsetSum fun s' _ ↦ (Pi.summable.mp hs s').mul_left (M s s')
    have hrhs :
        (γ • M.mulVec (∑' k : ℕ, γ ^ k • ((M ^ k).mulVec w))) s =
          γ * ∑ s' : S, M s s' * ∑' k : ℕ, (γ ^ k • ((M ^ k).mulVec w)) s' := by
      simp only [Pi.tsum_apply hs, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [Summable.tsum_mul_left γ
          (summable_sum fun s' _ ↦ (Pi.summable.mp hs s').mul_left _),
        hswap, hrhs]
    congr 1
    exact Finset.sum_congr rfl fun s' _ ↦ (Pi.summable.mp hs s').tsum_mul_left (M s s')
  rw [h1, h2]

private lemma neumannOp_unique {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsRowStochastic M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {w v : S → ℝ}
    (hv : v = w + γ • M.mulVec v) :
    v = neumannOp M γ w := by
  have hdiff : v - neumannOp M γ w = γ • M.mulVec (v - neumannOp M γ w) := by
    nth_rw 1 [hv, neumannOp_spec hM hγ₀ hγ₁ w]
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.mulVec_sub]
  have hnorm : ‖v - neumannOp M γ w‖ ≤ γ * ‖v - neumannOp M γ w‖ := by
    nth_rw 1 [hdiff]
    rw [norm_smul, Real.norm_of_nonneg hγ₀]
    exact mul_le_mul_of_nonneg_left (norm_mulVec_le_of_isRowStochastic hM _) hγ₀
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v - neumannOp M γ w)]))

private lemma neumannOp_sub_neumannOp {S : Type*} [Fintype S] [DecidableEq S] {M₁ M₂ : Matrix S S ℝ}
    (hM₁ : IsRowStochastic M₁) (hM₂ : IsRowStochastic M₂) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (w : S → ℝ) :
    neumannOp M₁ γ w - neumannOp M₂ γ w =
      neumannOp M₁ γ (γ • (M₁ - M₂).mulVec (neumannOp M₂ γ w)) := by
  refine neumannOp_unique hM₁ hγ₀ hγ₁ ?_
  have h1 := congr_fun (neumannOp_spec hM₁ hγ₀ hγ₁ w)
  have h2 := congr_fun (neumannOp_spec hM₂ hγ₀ hγ₁ w)
  ext s
  have h1s := h1 s
  have h2s := h2 s
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec,
    Matrix.mulVec_sub] at *
  linarith

private noncomputable def neumannCLM {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsRowStochastic M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (S → ℝ) →L[ℝ] (S → ℝ) :=
  LinearMap.mkContinuous
    { toFun := neumannOp M γ
      map_add' := fun u v ↦ by
        ext s
        have hs := summable_neumannOp hM hγ₀ hγ₁
        rw [neumannOp, Pi.tsum_apply (hs _), Pi.add_apply, neumannOp, neumannOp,
          Pi.tsum_apply (hs u), Pi.tsum_apply (hs v)]
        simp_rw [Matrix.mulVec_add, smul_add, Pi.add_apply]
        exact (Pi.summable.mp (hs u) s).tsum_add (Pi.summable.mp (hs v) s)
      map_smul' := fun c u ↦ by
        ext s
        have hs := summable_neumannOp hM hγ₀ hγ₁
        rw [neumannOp, Pi.tsum_apply (hs _), RingHom.id_apply, Pi.smul_apply, neumannOp,
          Pi.tsum_apply (hs u), smul_eq_mul]
        simp_rw [Matrix.mulVec_smul, smul_comm (γ ^ _) c, Pi.smul_apply, smul_eq_mul]
        exact (Pi.summable.mp (hs u) s).tsum_mul_left c }
    ((1 - γ)⁻¹) (norm_neumannOp_le hM hγ₀ hγ₁)

private lemma neumannCLM_comp_apply {S E : Type*} [Fintype S] [DecidableEq S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Matrix S S ℝ} (hM : IsRowStochastic M)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (L : E →L[ℝ] (S → ℝ)) (h : E) (s₀ : S) :
    ((neumannCLM hM hγ₀ hγ₁).comp L) h s₀ =
      ∑' k : ℕ, γ ^ k * ∑ s : S, (M ^ k) s₀ s * (L h s) := by
  change neumannOp M γ (L h) s₀ = _
  rw [neumannOp, Pi.tsum_apply (summable_neumannOp hM hγ₀ hγ₁ (L h))]
  rfl

end NeumannHelpers

section MDPValueDefs

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Discounted state value function $V^\pi(s) = \sum_{k=0}^{\infty} \gamma^k ((P^\pi)^k r^\pi)(s)$
defined via the Neumann series of `policyTransition P π`. -/
@[expose] noncomputable def mdpValueFunc [DecidableEq S] (P : S → A → S → ℝ) (r : S → A → ℝ)
    (γ : ℝ) (π : S → A → ℝ) : S → ℝ :=
  ∑' k : ℕ, γ ^ k • ((policyTransition P π ^ k).mulVec (policyReward r π))

/-- Definitional expansion of `mdpValueFunc`. -/
lemma mdpValueFunc_def [DecidableEq S] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (π : S → A → ℝ) :
    mdpValueFunc P r γ π =
      ∑' k : ℕ, γ ^ k • ((policyTransition P π ^ k).mulVec (policyReward r π)) := rfl

private lemma mdpValueFunc_eq_neumannOp [DecidableEq S] (P : S → A → S → ℝ) (r : S → A → ℝ)
    (γ : ℝ) (π : S → A → ℝ) :
    mdpValueFunc P r γ π = neumannOp (policyTransition P π) γ (policyReward r π) := rfl

/-- Discounted state-action value function
$Q^\pi(s, a) = r(s, a) + \gamma \sum_{s' \in S} P(s, a, s') V^\pi(s')$. -/
@[expose] noncomputable def mdpQFunc [DecidableEq S] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (s : S) (a : A) : ℝ :=
  r s a + γ * ∑ s' : S, P s a s' * mdpValueFunc P r γ π s'

/-- Definitional expansion of `mdpQFunc`. -/
lemma mdpQFunc_def [DecidableEq S] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (π : S → A → ℝ) :
    mdpQFunc P r γ π = fun s a ↦ r s a + γ * ∑ s' : S, P s a s' * mdpValueFunc P r γ π s' := rfl

/-- Pointwise evaluation of `mdpQFunc`. -/
@[simp] lemma mdpQFunc_apply [DecidableEq S] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (s : S) (a : A) :
    mdpQFunc P r γ π s a = r s a + γ * ∑ s' : S, P s a s' * mdpValueFunc P r γ π s' := rfl

/-- Unnormalized discounted state-visitation measure
$d^\pi(s) = \sum_{k=0}^{\infty} \gamma^k \sum_{s_0 \in S} \mu_0(s_0) (P^\pi)^k(s_0, s)$. -/
@[expose] noncomputable def discountedVisitation [DecidableEq S] (P : S → A → S → ℝ) (γ : ℝ)
    (μ₀ : S → ℝ) (π : S → A → ℝ) (s : S) : ℝ :=
  ∑' k : ℕ, γ ^ k * ∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ k) s₀ s

/-- Definitional expansion of `discountedVisitation`. -/
lemma discountedVisitation_def [DecidableEq S] (P : S → A → S → ℝ) (γ : ℝ)
    (μ₀ : S → ℝ) (π : S → A → ℝ) :
    discountedVisitation P γ μ₀ π =
      fun s ↦ ∑' k : ℕ, γ ^ k * ∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ k) s₀ s := rfl

/-- Pointwise evaluation of `discountedVisitation`. -/
@[simp] lemma discountedVisitation_apply [DecidableEq S] (P : S → A → S → ℝ) (γ : ℝ)
    (μ₀ : S → ℝ) (π : S → A → ℝ) (s : S) :
    discountedVisitation P γ μ₀ π s =
      ∑' k : ℕ, γ ^ k * ∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ k) s₀ s := rfl

/-- Expected discounted cumulative reward $\rho(\pi) = \sum_{s \in S} \mu_0(s) V^\pi(s)$
with respect to initial state weights `μ₀`. -/
@[expose] noncomputable def discountedObjective [DecidableEq S] (P : S → A → S → ℝ)
    (r : S → A → ℝ) (γ : ℝ) (μ₀ : S → ℝ) (π : S → A → ℝ) : ℝ :=
  ∑ s : S, μ₀ s * mdpValueFunc P r γ π s

/-- Definitional expansion of `discountedObjective`. -/
lemma discountedObjective_def [DecidableEq S] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (μ₀ : S → ℝ) (π : S → A → ℝ) :
    discountedObjective P r γ μ₀ π = ∑ s : S, μ₀ s * mdpValueFunc P r γ π s := rfl

/-- Pointwise evaluation of `discountedObjective`. -/
@[simp] lemma discountedObjective_apply [DecidableEq S] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (μ₀ : S → ℝ) (π : S → A → ℝ) :
    discountedObjective P r γ μ₀ π = ∑ s : S, μ₀ s * mdpValueFunc P r γ π s := rfl

end MDPValueDefs

section MDPTheorems

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Bellman fixed-point equation for `mdpValueFunc`:
$V^\pi(s) = r^\pi(s) + \gamma \sum_{s' \in S} P^\pi(s, s') V^\pi(s')$. -/
theorem mdpValueFunc_bellman [DecidableEq S] {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ}
    (hπ : IsStochasticPolicy π) (s : S) :
    mdpValueFunc P r γ π s =
      policyReward r π s + γ * ∑ s' : S, policyTransition P π s s' * mdpValueFunc P r γ π s' := by
  have heq := congr_fun
    (neumannOp_spec (isRowStochastic_policyTransition hP hπ) hγ₀ hγ₁ (policyReward r π)) s
  simpa [mdpValueFunc_eq_neumannOp, Matrix.mulVec, dotProduct] using heq

/-- State-value to action-value identity:
$V^\pi(s) = \sum_{a \in A} \pi(s, a) Q^\pi(s, a)$. -/
theorem mdpValueFunc_eq_sum_mdpQFunc [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π) (s : S) :
    mdpValueFunc P r γ π s = ∑ a : A, π s a * mdpQFunc P r γ π s a := by
  rw [mdpValueFunc_bellman hP r hγ₀ hγ₁ hπ s]
  simp_rw [mdpQFunc_apply, policyReward_apply, policyTransition_apply, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ by ring

private lemma summable_discountedVisitation_term [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ₀ : S → ℝ)
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π) (s : S) :
    Summable (fun k : ℕ ↦ γ ^ k * ∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ k) s₀ s) := by
  have hM := isRowStochastic_policyTransition hP hπ
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (∑ s₀ : S, |μ₀ s₀|)) fun k ↦ ?_
  have hk := isRowStochastic_pow hM k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hγ₀ k)
  calc
    |∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ k) s₀ s|
      ≤ ∑ s₀ : S, |μ₀ s₀ * (policyTransition P π ^ k) s₀ s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s₀ : S, |μ₀ s₀| * (policyTransition P π ^ k) s₀ s :=
        Finset.sum_congr rfl fun s₀ _ ↦ by rw [abs_mul, abs_of_nonneg (hk.1 s₀ s)]
    _ ≤ ∑ s₀ : S, |μ₀ s₀| * 1 := by
        refine Finset.sum_le_sum fun s₀ _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← hk.2 s₀]
        exact Finset.single_le_sum (fun s' _ ↦ hk.1 s₀ s') (Finset.mem_univ s)
    _ = ∑ s₀ : S, |μ₀ s₀| := by simp

private lemma summable_weighted_step [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (w : S → ℝ)
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π) (c : ℝ) (s₀ : S) :
    Summable (fun k : ℕ ↦ c * (γ ^ k * ∑ s : S, (policyTransition P π ^ k) s₀ s * w s)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (|c| * ‖w‖)) fun k ↦ ?_
  have hk := isRowStochastic_pow (isRowStochastic_policyTransition hP hπ) k
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
  have hinner : |∑ s : S, (policyTransition P π ^ k) s₀ s * w s| ≤ ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((policyTransition P π ^ k).mulVec w) s₀).trans
      (norm_mulVec_le_of_isRowStochastic hk w)
  calc
    |c| * (γ ^ k * |∑ s : S, (policyTransition P π ^ k) s₀ s * w s|)
      ≤ |c| * (γ ^ k * ‖w‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinner (pow_nonneg hγ₀ k)) (abs_nonneg _)
    _ = |c| * ‖w‖ * γ ^ k := by ring

/-- Discounted objective written as the inner product of `discountedVisitation` and
`policyReward`: $\rho(\pi) = \sum_{s \in S} d^\pi(s) r^\pi(s)$. -/
theorem discountedObjective_eq_visitation_sum [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ₀ : S → ℝ) {π : S → A → ℝ} (hπ : IsStochasticPolicy π) :
    discountedObjective P r γ μ₀ π =
      ∑ s : S, discountedVisitation P γ μ₀ π s * policyReward r π s := by
  have hsV := summable_neumannOp (isRowStochastic_policyTransition hP hπ) hγ₀ hγ₁ (policyReward r π)
  have hsd := summable_discountedVisitation_term hP hγ₀ hγ₁ μ₀ hπ
  simp only [discountedObjective_apply, discountedVisitation_apply, mdpValueFunc_def,
    Pi.tsum_apply hsV, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hL (s₀ : S) :
      μ₀ s₀ * ∑' k : ℕ, γ ^ k * ∑ s : S, (policyTransition P π ^ k) s₀ s * policyReward r π s =
        ∑' k : ℕ,
          μ₀ s₀ * (γ ^ k * ∑ s : S, (policyTransition P π ^ k) s₀ s * policyReward r π s) :=
    ((Pi.summable.mp hsV s₀).tsum_mul_left (μ₀ s₀)).symm
  have hR (s : S) :
      (∑' k : ℕ, γ ^ k * ∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ k) s₀ s) * policyReward r π s =
        ∑' k : ℕ,
          (γ ^ k * ∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ k) s₀ s) * policyReward r π s :=
    ((hsd s).tsum_mul_right (policyReward r π s)).symm
  simp_rw [hL, hR]
  rw [← Summable.tsum_finsetSum fun s₀ _ ↦
        summable_weighted_step hP hγ₀ hγ₁ (policyReward r π) hπ (μ₀ s₀) s₀,
    ← Summable.tsum_finsetSum fun s _ ↦ (hsd s).mul_right _]
  congr 1; ext k
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s₀ _ ↦ by ring

/-- Uniform bound on `mdpValueFunc` when rewards are uniformly bounded by `R`. -/
theorem abs_mdpValueFunc_le [Nonempty S] [Nonempty A] [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {r : S → A → ℝ} {R : ℝ} (hR : ∀ s a, |r s a| ≤ R)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStochasticPolicy π) (s : S) :
    |mdpValueFunc P r γ π s| ≤ R / (1 - γ) := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have hR₀ : 0 ≤ R := (abs_nonneg (r s₀ a₀)).trans (hR s₀ a₀)
  have hr_norm : ‖policyReward r π‖ ≤ R := by
    rw [pi_norm_le_iff_of_nonneg hR₀]
    intro s'
    rw [Real.norm_eq_abs, policyReward_apply]
    calc
      |∑ a : A, π s' a * r s' a| ≤ ∑ a : A, |π s' a * r s' a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : A, π s' a * |r s' a| :=
          Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg (hπ.1 s' a)]
      _ ≤ ∑ a : A, π s' a * R :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hR s' a) (hπ.1 s' a)
      _ = R := by rw [← Finset.sum_mul, hπ.2 s', one_mul]
  calc
    |mdpValueFunc P r γ π s| = ‖mdpValueFunc P r γ π s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖mdpValueFunc P r γ π‖ := norm_le_pi_norm _ s
    _ ≤ (1 - γ)⁻¹ * ‖policyReward r π‖ :=
        norm_neumannOp_le (isRowStochastic_policyTransition hP hπ) hγ₀ hγ₁ _
    _ ≤ (1 - γ)⁻¹ * R := mul_le_mul_of_nonneg_left hr_norm (inv_nonneg.mpr (sub_pos.mpr hγ₁).le)
    _ = R / (1 - γ) := by rw [div_eq_inv_mul]

/-- Uniform bound on `mdpQFunc` when rewards are uniformly bounded by `R`. -/
theorem abs_mdpQFunc_le [Nonempty S] [Nonempty A] [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {r : S → A → ℝ} {R : ℝ} (hR : ∀ s a, |r s a| ≤ R)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStochasticPolicy π)
    (s : S) (a : A) :
    |mdpQFunc P r γ π s a| ≤ R / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hsum : |∑ s' : S, P s a s' * mdpValueFunc P r γ π s'| ≤ R / (1 - γ) := by
    calc
      |∑ s' : S, P s a s' * mdpValueFunc P r γ π s'|
        ≤ ∑ s' : S, |P s a s' * mdpValueFunc P r γ π s'| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, P s a s' * |mdpValueFunc P r γ π s'| :=
          Finset.sum_congr rfl fun s' _ ↦ by rw [abs_mul, abs_of_nonneg (hP.1 s a s')]
      _ ≤ ∑ s' : S, P s a s' * (R / (1 - γ)) :=
          Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (abs_mdpValueFunc_le hP hR hγ₀ hγ₁ hπ s') (hP.1 s a s')
      _ = R / (1 - γ) := by rw [← Finset.sum_mul, hP.2 s a, one_mul]
  calc
    |mdpQFunc P r γ π s a|
      ≤ |r s a| + γ * |∑ s' : S, P s a s' * mdpValueFunc P r γ π s'| := by
        simpa [mdpQFunc_apply, abs_mul, abs_of_nonneg hγ₀] using
          abs_add_le (r s a) (γ * ∑ s' : S, P s a s' * mdpValueFunc P r γ π s')
    _ ≤ R + γ * (R / (1 - γ)) := add_le_add (hR s a) (mul_le_mul_of_nonneg_left hsum hγ₀)
    _ = R / (1 - γ) := by field_simp [h1γ.ne']; ring

/-- Total `ℓ¹` bound on `discountedVisitation`:
$\sum_{s \in S} |d^\pi(s)| \le \frac{1}{1 - \gamma} \sum_{s \in S} |\mu_0(s)|$. -/
theorem sum_abs_discountedVisitation_le [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ₀ : S → ℝ)
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π) :
    ∑ s : S, |discountedVisitation P γ μ₀ π s| ≤ (∑ s : S, |μ₀ s|) / (1 - γ) := by
  have hM := isRowStochastic_policyTransition hP hπ
  have hsd := summable_discountedVisitation_term hP hγ₀ hγ₁ μ₀ hπ
  have hpos_sum (s : S) :
      Summable (fun k : ℕ ↦ γ ^ k * ∑ s₀ : S, |μ₀ s₀| * (policyTransition P π ^ k) s₀ s) := by
    simpa only [abs_abs] using
      summable_discountedVisitation_term hP hγ₀ hγ₁ (fun s₀ ↦ |μ₀ s₀|) hπ s
  have hterm (s : S) :
      |discountedVisitation P γ μ₀ π s| ≤
        ∑' k : ℕ, γ ^ k * ∑ s₀ : S, |μ₀ s₀| * (policyTransition P π ^ k) s₀ s := by
    calc
      |discountedVisitation P γ μ₀ π s|
        = ‖discountedVisitation P γ μ₀ π s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖γ ^ k * ∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ k) s₀ s‖ :=
          norm_tsum_le_tsum_norm (hsd s).norm
      _ ≤ ∑' k : ℕ, γ ^ k * ∑ s₀ : S, |μ₀ s₀| * (policyTransition P π ^ k) s₀ s := by
          refine (hsd s).norm.tsum_le_tsum (fun k ↦ ?_) (hpos_sum s)
          have hk := isRowStochastic_pow hM k
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ k)
          calc
            |∑ s₀ : S, μ₀ s₀ * (policyTransition P π ^ k) s₀ s|
              ≤ ∑ s₀ : S, |μ₀ s₀ * (policyTransition P π ^ k) s₀ s| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ s₀ : S, |μ₀ s₀| * (policyTransition P π ^ k) s₀ s :=
                Finset.sum_congr rfl fun s₀ _ ↦ by rw [abs_mul, abs_of_nonneg (hk.1 s₀ s)]
  calc
    ∑ s : S, |discountedVisitation P γ μ₀ π s|
      ≤ ∑ s : S, ∑' k : ℕ, γ ^ k * ∑ s₀ : S, |μ₀ s₀| * (policyTransition P π ^ k) s₀ s :=
        Finset.sum_le_sum fun s _ ↦ hterm s
    _ = ∑' k : ℕ, (∑ s₀ : S, |μ₀ s₀|) * γ ^ k := by
        rw [← Summable.tsum_finsetSum fun s _ ↦ hpos_sum s]
        congr 1; ext k
        have hk := isRowStochastic_pow hM k
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hk.2, mul_one, mul_comm]
    _ = (∑ s₀ : S, |μ₀ s₀|) / (1 - γ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ₁, div_eq_mul_inv]

end MDPTheorems

/-! ### 2. Policy Gradient Theorem -/

section PolicyGradient

variable {S A E : Type*} [Fintype S] [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def policyGradStepCLM [DecidableEq S] (P : S → A → S → ℝ)
    (r : S → A → ℝ) (γ : ℝ) (π : S → A → ℝ) (Dπ : S → A → E →L[ℝ] ℝ) (k : ℕ) :
    E →L[ℝ] (S → ℝ) :=
  γ ^ k •
    ContinuousLinearMap.pi fun s₀ : S ↦
      ∑ s : S, (policyTransition P π ^ k) s₀ s •
        ∑ a : A, mdpQFunc P r γ π s a • Dπ s a

private lemma summable_policyGradStepCLM [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : S → A → ℝ} (hπ : IsStochasticPolicy π) (Dπ : S → A → E →L[ℝ] ℝ) :
    Summable (policyGradStepCLM P r γ π Dπ) := by
  let DW : E →L[ℝ] (S → ℝ) :=
    ContinuousLinearMap.pi fun s : S ↦ ∑ a : A, mdpQFunc P r γ π s a • Dπ s a
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left ‖DW‖) fun k ↦ ?_
  rw [policyGradStepCLM, norm_smul, Real.norm_of_nonneg (pow_nonneg hγ₀ k), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hγ₀ k)
  rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg DW)]
  intro h
  have hvec :
      (ContinuousLinearMap.pi fun s₀ : S ↦
        ∑ s : S, (policyTransition P π ^ k) s₀ s •
          ∑ a : A, mdpQFunc P r γ π s a • Dπ s a) h =
      ((policyTransition P π ^ k).mulVec (DW h)) := by
    ext s₀
    simp only [DW, ContinuousLinearMap.pi_apply, sum_apply,
      smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [hvec]
  exact (norm_mulVec_le_of_isRowStochastic
    (isRowStochastic_pow (isRowStochastic_policyTransition hP hπ) k) (DW h)).trans (DW.le_opNorm h)

private lemma hasFDerivAt_mdpValueFunc_step [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : E → S → A → ℝ} (hπ_stoch : ∀ θ', IsStochasticPolicy (π θ')) {θ : E}
    {Dπ : S → A → E →L[ℝ] ℝ} (hπ_diff : ∀ s a, HasFDerivAt (fun θ' ↦ π θ' s a) (Dπ s a) θ) :
    HasFDerivAt (fun θ' ↦ mdpValueFunc P r γ (π θ'))
      (∑' k : ℕ, policyGradStepCLM P r γ (π θ) Dπ k) θ := by
  let V₀ : S → ℝ := mdpValueFunc P r γ (π θ)
  let Q₀ : S → A → ℝ := mdpQFunc P r γ (π θ)
  let M : E → Matrix S S ℝ := fun θ' ↦ policyTransition P (π θ')
  let hM : ∀ θ', IsRowStochastic (M θ') :=
    fun θ' ↦ isRowStochastic_policyTransition hP (hπ_stoch θ')
  let W : E → S → ℝ := fun θ' ↦
    (policyReward r (π θ') - policyReward r (π θ)) + γ • (M θ' - M θ).mulVec V₀
  let DW : E →L[ℝ] (S → ℝ) := ContinuousLinearMap.pi fun s : S ↦ ∑ a : A, Q₀ s a • Dπ s a
  have hW_eq (θ' : E) (s : S) : W θ' s = ∑ a : A, (π θ' s a - π θ s a) * Q₀ s a := by
    simp only [W, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, policyReward_apply,
      Matrix.sub_mulVec, Matrix.mulVec, dotProduct, M, policyTransition_apply, Q₀, mdpQFunc_apply,
      V₀]
    simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have htail :
        (∑ s' : S, γ * (π θ' s a * P s a s' * mdpValueFunc P r γ (π θ) s' -
          π θ s a * P s a s' * mdpValueFunc P r γ (π θ) s')) =
          (π θ' s a - π θ s a) * ∑ s' : S, γ * (P s a s' * mdpValueFunc P r γ (π θ) s') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [htail]; ring
  have hW_diff : HasFDerivAt W DW θ := by
    rw [hasFDerivAt_pi']
    intro s
    rw [show (fun θ' ↦ W θ' s) = fun θ' ↦ ∑ a : A, (π θ' s a - π θ s a) * Q₀ s a from
      funext fun θ' ↦ hW_eq θ' s]
    simpa [DW] using HasFDerivAt.fun_sum fun a _ ↦ by
      simpa only [mul_comm, smul_eq_mul] using
        ((hπ_diff s a).sub_const (π θ s a)).mul_const (Q₀ s a)
  have hW_zero : W θ = 0 := by ext s; simp [hW_eq]
  have hV_sub (θ' : E) : mdpValueFunc P r γ (π θ') - V₀ = neumannOp (M θ') γ (W θ') := by
    refine neumannOp_unique (hM θ') hγ₀ hγ₁ ?_
    have hb' := mdpValueFunc_bellman hP r hγ₀ hγ₁ (hπ_stoch θ')
    have hb₀ := mdpValueFunc_bellman hP r hγ₀ hγ₁ (hπ_stoch θ)
    ext s
    have hs' := hb' s
    have hs₀ := hb₀ s
    dsimp [V₀, M, W]
    simp only [Pi.sub_apply, policyReward_apply, Matrix.mulVec, dotProduct] at hs' hs₀ ⊢
    have hsum_eq :
        (∑ x : S, (policyTransition P (π θ') - policyTransition P (π θ)) s x *
          mdpValueFunc P r γ (π θ) x) +
        (∑ x : S, policyTransition P (π θ') s x *
          (mdpValueFunc P r γ (π θ') x - mdpValueFunc P r γ (π θ) x)) =
        (∑ x : S, policyTransition P (π θ') s x * mdpValueFunc P r γ (π θ') x) -
        (∑ x : S, policyTransition P (π θ) s x * mdpValueFunc P r γ (π θ) x) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Matrix.sub_apply]
      ring
    have hγ_sum :
        γ * (∑ x : S, (policyTransition P (π θ') - policyTransition P (π θ)) s x *
          mdpValueFunc P r γ (π θ) x) +
        γ * (∑ x : S, policyTransition P (π θ') s x *
          (mdpValueFunc P r γ (π θ') x - mdpValueFunc P r γ (π θ) x)) =
        γ * (∑ x : S, policyTransition P (π θ') s x * mdpValueFunc P r γ (π θ') x) -
        γ * (∑ x : S, policyTransition P (π θ) s x * mdpValueFunc P r γ (π θ) x) := by
      rw [← mul_add, ← mul_sub, hsum_eq]
    linarith
  have hN₀_comp :
      (neumannCLM (hM θ) hγ₀ hγ₁).comp DW = ∑' k : ℕ, policyGradStepCLM P r γ (π θ) Dπ k := by
    have hsumm_clm := summable_policyGradStepCLM hP r hγ₀ hγ₁ (hπ_stoch θ) Dπ
    refine ContinuousLinearMap.ext fun h ↦ funext fun s₀ ↦ ?_
    rw [neumannCLM_comp_apply]
    change ∑' k : ℕ, γ ^ k * ∑ s : S, (M θ ^ k) s₀ s * DW h s =
      ((ContinuousLinearMap.apply ℝ (S → ℝ) h) (∑' k : ℕ, policyGradStepCLM P r γ (π θ) Dπ k)) s₀
    rw [(ContinuousLinearMap.apply ℝ (S → ℝ) h).map_tsum hsumm_clm,
      Pi.tsum_apply ((ContinuousLinearMap.apply ℝ (S → ℝ) h).summable hsumm_clm)]
    congr 1; ext k
    change γ ^ k * ∑ s : S, (M θ ^ k) s₀ s * DW h s =
      γ ^ k * (∑ s : S, (policyTransition P (π θ) ^ k) s₀ s •
        ∑ a : A, mdpQFunc P r γ (π θ) s a • Dπ s a) h
    simp only [DW, Q₀, M, sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.pi_apply]
  rw [← hN₀_comp, hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hadd_tendsto : Filter.Tendsto (fun h : E ↦ θ + h) (nhds 0) (nhds θ) := by
    simpa using (tendsto_const_nhds (x := θ) (f := nhds (0 : E))).add Filter.tendsto_id
  have hW_o : (fun h : E ↦ W (θ + h) - DW h) =o[nhds 0] (fun h : E ↦ h) := by
    simpa [Function.comp_def, hW_zero, add_sub_cancel_left] using
      hW_diff.isLittleO.comp_tendsto hadd_tendsto
  have hM_tendsto : Filter.Tendsto (fun h : E ↦ M (θ + h)) (nhds 0) (nhds (M θ)) := by
    change Filter.Tendsto (fun h : E ↦ fun s s' ↦ policyTransition P (π (θ + h)) s s')
      (nhds 0) (nhds (fun s s' ↦ policyTransition P (π θ) s s'))
    rw [tendsto_pi_nhds]; intro s; rw [tendsto_pi_nhds]; intro s'
    exact tendsto_finsetSum Finset.univ fun a _ ↦
      ((hπ_diff s a).continuousAt.tendsto.comp hadd_tendsto).mul_const (P s a s')
  let c₀ : ℝ := (1 - γ)⁻¹ * (γ * ((1 - γ)⁻¹ * ‖DW‖))
  let δ : E → ℝ := fun h ↦ ∑ s : S, ∑ s' : S, |M (θ + h) s s' - M θ s s'|
  have hrem_bound (h : E) :
      ‖mdpValueFunc P r γ (π (θ + h)) - V₀ - (neumannCLM (hM θ) hγ₀ hγ₁) (DW h)‖ ≤
        (1 - γ)⁻¹ * ‖W (θ + h) - DW h‖ + c₀ * δ h * ‖h‖ := by
    have hsplit :
        mdpValueFunc P r γ (π (θ + h)) - V₀ - (neumannCLM (hM θ) hγ₀ hγ₁) (DW h) =
          neumannOp (M (θ + h)) γ (W (θ + h) - DW h) +
            (neumannOp (M (θ + h)) γ (DW h) - neumannOp (M θ) γ (DW h)) := by
      rw [hV_sub (θ + h)]
      ext s
      have hs1 := summable_neumannOp (hM (θ + h)) hγ₀ hγ₁
      have hs0 := summable_neumannOp (hM θ) hγ₀ hγ₁ (DW h)
      change neumannOp (M (θ + h)) γ (W (θ + h)) s - neumannOp (M θ) γ (DW h) s =
        neumannOp (M (θ + h)) γ (W (θ + h) - DW h) s +
          (neumannOp (M (θ + h)) γ (DW h) s - neumannOp (M θ) γ (DW h) s)
      rw [neumannOp, neumannOp, neumannOp, neumannOp,
        Pi.tsum_apply (hs1 (W (θ + h))), Pi.tsum_apply (hs1 (DW h)),
        Pi.tsum_apply (hs1 (W (θ + h) - DW h)), Pi.tsum_apply hs0]
      have hsub_tsum :
          (∑' k : ℕ, (γ ^ k • (M (θ + h) ^ k).mulVec (W (θ + h))) s) -
            (∑' k : ℕ, (γ ^ k • (M (θ + h) ^ k).mulVec (DW h)) s) =
          ∑' k : ℕ, (γ ^ k • (M (θ + h) ^ k).mulVec (W (θ + h) - DW h)) s := by
        rw [← (Pi.summable.mp (hs1 (W (θ + h))) s).tsum_sub
          (Pi.summable.mp (hs1 (DW h)) s)]
        refine tsum_congr fun k ↦ ?_
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec_sub]
        ring
      linarith [hsub_tsum]
    have hM_diff_norm (u : S → ℝ) : ‖(M (θ + h) - M θ).mulVec u‖ ≤ δ h * ‖u‖ := by
      have hδ_nonneg : 0 ≤ δ h :=
        Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ abs_nonneg _
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hδ_nonneg (norm_nonneg u))]
      intro s
      rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
      calc
        |∑ s' : S, (M (θ + h) - M θ) s s' * u s'|
          ≤ ∑ s' : S, |M (θ + h) s s' - M θ s s'| * ‖u‖ :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u s') (abs_nonneg _))
        _ = (∑ s' : S, |M (θ + h) s s' - M θ s s'|) * ‖u‖ := by rw [← Finset.sum_mul]
        _ ≤ δ h * ‖u‖ := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun s₀ : S ↦ ∑ s' : S, |M (θ + h) s₀ s' - M θ s₀ s'|)
              (fun s₀ _ ↦ Finset.sum_nonneg fun s' _ ↦ abs_nonneg _) (Finset.mem_univ s))
            (norm_nonneg u)
    have hterm2 :
        ‖neumannOp (M (θ + h)) γ (DW h) - neumannOp (M θ) γ (DW h)‖ ≤ c₀ * δ h * ‖h‖ := by
      have hδ_nonneg : 0 ≤ δ h :=
        Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ abs_nonneg _
      rw [neumannOp_sub_neumannOp (hM (θ + h)) (hM θ) hγ₀ hγ₁ (DW h)]
      calc
        ‖neumannOp (M (θ + h)) γ (γ • (M (θ + h) - M θ).mulVec (neumannOp (M θ) γ (DW h)))‖
          ≤ (1 - γ)⁻¹ * (γ * (δ h * ((1 - γ)⁻¹ * (‖DW‖ * ‖h‖)))) := by
            refine (norm_neumannOp_le (hM (θ + h)) hγ₀ hγ₁ _).trans
              (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1γ.le))
            rw [norm_smul, Real.norm_of_nonneg hγ₀]
            refine mul_le_mul_of_nonneg_left ((hM_diff_norm _).trans
              (mul_le_mul_of_nonneg_left ?_ hδ_nonneg)) hγ₀
            exact (norm_neumannOp_le (hM θ) hγ₀ hγ₁ (DW h)).trans
              (mul_le_mul_of_nonneg_left (DW.le_opNorm h) (inv_nonneg.mpr h1γ.le))
        _ = c₀ * δ h * ‖h‖ := by dsimp [c₀]; ring
    calc
      ‖mdpValueFunc P r γ (π (θ + h)) - V₀ - (neumannCLM (hM θ) hγ₀ hγ₁) (DW h)‖
        ≤ ‖neumannOp (M (θ + h)) γ (W (θ + h) - DW h)‖ +
            ‖neumannOp (M (θ + h)) γ (DW h) - neumannOp (M θ) γ (DW h)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ (1 - γ)⁻¹ * ‖W (θ + h) - DW h‖ + c₀ * δ h * ‖h‖ :=
          add_le_add (norm_neumannOp_le (hM (θ + h)) hγ₀ hγ₁ _) hterm2
  have hδ_tendsto : Filter.Tendsto (fun h : E ↦ c₀ * δ h) (nhds 0) (nhds 0) := by
    have h0 : Filter.Tendsto δ (nhds 0) (nhds 0) := by
      have hsum0 : (∑ _s : S, ∑ _s' : S, (0 : ℝ)) = 0 := by simp
      rw [← hsum0]
      refine tendsto_finsetSum Finset.univ fun s _ ↦ tendsto_finsetSum Finset.univ fun s' _ ↦ ?_
      have hentry :
          Filter.Tendsto (fun h : E ↦ M (θ + h) s s' - M θ s s') (nhds 0) (nhds 0) := by
        have h1 : Filter.Tendsto (fun h : E ↦ M (θ + h) s s') (nhds 0) (nhds (M θ s s')) :=
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM_tendsto s) s')
        simpa using h1.sub_const (M θ s s')
      have habs : Filter.Tendsto (fun x : ℝ ↦ |x|) (nhds 0) (nhds 0) := by
        simpa using continuous_abs.tendsto (0 : ℝ)
      exact habs.comp hentry
    simpa using h0.const_mul c₀
  have ho2 : (fun h : E ↦ c₀ * δ h * ‖h‖) =o[nhds 0] (fun h : E ↦ h) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [(Metric.tendsto_nhds.mp hδ_tendsto) c hc] with h hh
    have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
    have hδ : 0 ≤ δ h := Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ abs_nonneg _
    rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg hc₀ hδ)] at hh
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc₀ hδ) (norm_nonneg h))]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_)
    ((hW_o.norm_left.const_mul_left (1 - γ)⁻¹).add ho2)
  filter_upwards with h
  have hnonneg : 0 ≤ (1 - γ)⁻¹ * ‖W (θ + h) - DW h‖ + c₀ * δ h * ‖h‖ := by
    have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
    have hδ : 0 ≤ δ h := Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ abs_nonneg _
    positivity
  simpa [Real.norm_of_nonneg hnonneg] using hrem_bound h

/-- Fréchet derivative of the state value function `θ ↦ mdpValueFunc P r γ (π θ)` at `θ`
for a differentiable family of stochastic policies `π : E → S → A → ℝ`. -/
theorem hasFDerivAt_mdpValueFunc [DecidableEq S] {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : E → S → A → ℝ}
    (hπ_stoch : ∀ θ', IsStochasticPolicy (π θ')) {θ : E} {Dπ : S → A → E →L[ℝ] ℝ}
    (hπ_diff : ∀ s a, HasFDerivAt (fun θ' ↦ π θ' s a) (Dπ s a) θ) :
    HasFDerivAt (fun θ' ↦ mdpValueFunc P r γ (π θ'))
      (∑' k : ℕ, γ ^ k •
        ContinuousLinearMap.pi fun s₀ : S ↦
          ∑ s : S, (policyTransition P (π θ) ^ k) s₀ s •
            ∑ a : A, mdpQFunc P r γ (π θ) s a • Dπ s a) θ :=
  (hasFDerivAt_mdpValueFunc_step hP r hγ₀ hγ₁ hπ_stoch hπ_diff).congr_fderiv
    (tsum_congr fun _ ↦ rfl)

/-- Policy Gradient Theorem:
$\nabla_\theta \rho(\pi_\theta) = \sum_{s \in S} d^{\pi_\theta}(s) \sum_{a \in A}
Q^{\pi_\theta}(s, a) \nabla_\theta \pi_\theta(s, a)$. -/
theorem hasFDerivAt_discountedObjective [DecidableEq S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ₀ : S → ℝ) {π : E → S → A → ℝ} (hπ_stoch : ∀ θ', IsStochasticPolicy (π θ'))
    {θ : E} {Dπ : S → A → E →L[ℝ] ℝ}
    (hπ_diff : ∀ s a, HasFDerivAt (fun θ' ↦ π θ' s a) (Dπ s a) θ) :
    HasFDerivAt (fun θ' ↦ discountedObjective P r γ μ₀ (π θ'))
      (∑ s : S, discountedVisitation P γ μ₀ (π θ) s •
        ∑ a : A, mdpQFunc P r γ (π θ) s a • Dπ s a) θ := by
  have hV := hasFDerivAt_mdpValueFunc_step hP r hγ₀ hγ₁ hπ_stoch hπ_diff
  have hsum :
      HasFDerivAt (fun θ' ↦ discountedObjective P r γ μ₀ (π θ'))
        (∑ s₀ : S, μ₀ s₀ •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s₀).comp
            (∑' k : ℕ, policyGradStepCLM P r γ (π θ) Dπ k))) θ := by
    simp only [discountedObjective_apply]
    exact HasFDerivAt.fun_sum fun s₀ _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s₀).hasFDerivAt.comp θ
        hV).const_mul (μ₀ s₀)
  refine hsum.congr_fderiv ?_
  ext h
  have hsd := summable_discountedVisitation_term hP hγ₀ hγ₁ μ₀ (hπ_stoch θ)
  have hsumm_clm := summable_policyGradStepCLM hP r hγ₀ hγ₁ (hπ_stoch θ) Dπ
  have happ_tsum (s₀ : S) :
      (∑' k : ℕ, policyGradStepCLM P r γ (π θ) Dπ k) h s₀ =
        ∑' k : ℕ, γ ^ k * ∑ s : S, (policyTransition P (π θ) ^ k) s₀ s *
          ∑ a : A, mdpQFunc P r γ (π θ) s a * Dπ s a h := by
    change ((ContinuousLinearMap.apply ℝ (S → ℝ) h)
      (∑' k : ℕ, policyGradStepCLM P r γ (π θ) Dπ k)) s₀ = _
    rw [(ContinuousLinearMap.apply ℝ (S → ℝ) h).map_tsum hsumm_clm,
      Pi.tsum_apply ((ContinuousLinearMap.apply ℝ (S → ℝ) h).summable hsumm_clm)]
    congr 1; ext k
    change γ ^ k * (∑ s : S, (policyTransition P (π θ) ^ k) s₀ s •
      ∑ a : A, mdpQFunc P r γ (π θ) s a • Dπ s a) h = _
    simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [sum_apply, sum_apply]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    happ_tsum, smul_eq_mul, discountedVisitation_apply]
  have hL :
      (∑ s₀ : S, μ₀ s₀ * ∑' k : ℕ, γ ^ k * ∑ s : S, (policyTransition P (π θ) ^ k) s₀ s *
        ∑ a : A, mdpQFunc P r γ (π θ) s a * Dπ s a h) =
      ∑ s₀ : S, ∑' k : ℕ, μ₀ s₀ * (γ ^ k * ∑ s : S, (policyTransition P (π θ) ^ k) s₀ s *
        ∑ a : A, mdpQFunc P r γ (π θ) s a * Dπ s a h) :=
    Finset.sum_congr rfl fun s₀ _ ↦ tsum_mul_left.symm
  have hR :
      (∑ s : S, (∑' k : ℕ, γ ^ k * ∑ s₀ : S, μ₀ s₀ * (policyTransition P (π θ) ^ k) s₀ s) *
        ∑ a : A, mdpQFunc P r γ (π θ) s a * Dπ s a h) =
      ∑ s : S, ∑' k : ℕ, (γ ^ k * ∑ s₀ : S, μ₀ s₀ * (policyTransition P (π θ) ^ k) s₀ s) *
        ∑ a : A, mdpQFunc P r γ (π θ) s a * Dπ s a h :=
    Finset.sum_congr rfl fun s _ ↦ tsum_mul_right.symm
  rw [hL, hR,
    ← Summable.tsum_finsetSum fun s₀ _ ↦
        summable_weighted_step hP hγ₀ hγ₁
          (fun s ↦ ∑ a : A, mdpQFunc P r γ (π θ) s a * Dπ s a h) (hπ_stoch θ) (μ₀ s₀) s₀,
    ← Summable.tsum_finsetSum fun s _ ↦ (hsd s).mul_right _]
  congr 1; ext k
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s₀ _ ↦ by ring

end PolicyGradient

/-! ### 3. Mean-Squared Critic Error and Compatible Function Approximation -/

section CompatibleApproximation

variable {S A F : Type*} [Fintype S] [Fintype A] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Weighted mean-squared state-action critic error
$e^\pi(\omega) = \sum_{s \in S} d(s) \sum_{a \in A} \pi(s, a)
(Q(s, a) - \hat{Q}_\omega(s, a))^2$. -/
@[expose] def criticMSE (d : S → ℝ) (π : S → A → ℝ) (Q Qhat : S → A → ℝ) : ℝ :=
  ∑ s : S, d s * ∑ a : A, π s a * (Q s a - Qhat s a) ^ 2

/-- Definitional expansion of `criticMSE`. -/
lemma criticMSE_def (d : S → ℝ) (π : S → A → ℝ) (Q Qhat : S → A → ℝ) :
    criticMSE d π Q Qhat = ∑ s : S, d s * ∑ a : A, π s a * (Q s a - Qhat s a) ^ 2 := rfl

/-- Pointwise evaluation of `criticMSE`. -/
@[simp] lemma criticMSE_apply (d : S → ℝ) (π : S → A → ℝ) (Q Qhat : S → A → ℝ) :
    criticMSE d π Q Qhat = ∑ s : S, d s * ∑ a : A, π s a * (Q s a - Qhat s a) ^ 2 := rfl

/-- Fréchet derivative of `criticMSE` with respect to critic weights `ω`. -/
theorem hasFDerivAt_criticMSE (d : S → ℝ) (π : S → A → ℝ) (Q : S → A → ℝ)
    {Qhat : F → S → A → ℝ} {ω : F} {DQhat : S → A → F →L[ℝ] ℝ}
    (hQ_diff : ∀ s a, HasFDerivAt (fun ω' ↦ Qhat ω' s a) (DQhat s a) ω) :
    HasFDerivAt (fun ω' ↦ criticMSE d π Q (Qhat ω'))
      ((-2 : ℝ) • ∑ s : S, d s •
        ∑ a : A, (π s a * (Q s a - Qhat ω s a)) • DQhat s a) ω := by
  have hterm (s : S) (a : A) :
      HasFDerivAt (fun ω' ↦ π s a * (Q s a - Qhat ω' s a) ^ 2)
        ((-2 * (π s a * (Q s a - Qhat ω s a))) • DQhat s a) ω := by
    have hsub : HasFDerivAt (fun ω' ↦ Q s a - Qhat ω' s a) (-DQhat s a) ω :=
      ((hasFDerivAt_const (Q s a) ω).fun_sub (hQ_diff s a)).congr_fderiv (zero_sub _)
    have hsq : HasFDerivAt (fun ω' ↦ (Q s a - Qhat ω' s a) ^ 2)
        ((-2 * (Q s a - Qhat ω s a)) • DQhat s a) ω := by
      rw [show (fun ω' ↦ (Q s a - Qhat ω' s a) ^ 2) =
        fun ω' ↦ (Q s a - Qhat ω' s a) * (Q s a - Qhat ω' s a) from funext fun _ ↦ sq _]
      exact (hsub.mul hsub).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp; ring)
    simpa [mul_assoc, mul_left_comm, mul_comm, smul_smul] using hsq.const_mul (π s a)
  have hsum :
      HasFDerivAt (fun ω' ↦ criticMSE d π Q (Qhat ω'))
        (∑ s : S, d s • ∑ a : A, (-2 * (π s a * (Q s a - Qhat ω s a))) • DQhat s a) ω := by
    simp only [criticMSE_apply]
    exact HasFDerivAt.fun_sum fun s _ ↦ (HasFDerivAt.fun_sum fun a _ ↦ hterm s a).const_mul (d s)
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Compatible Function Approximation Theorem:
at any stationary point `ω` of `criticMSE` where $\pi(s, a) \nabla_\omega \hat{Q}_\omega(s, a)
= \nabla_\theta \pi(s, a)$, replacing $Q$ by $\hat{Q}_\omega$ preserves the policy gradient. -/
theorem compatible_policy_gradient (d : S → ℝ) (π : S → A → ℝ) (Q : S → A → ℝ)
    {Qhat : F → S → A → ℝ} {ω : F} {DQhat : S → A → F →L[ℝ] ℝ}
    (hQ_diff : ∀ s a, HasFDerivAt (fun ω' ↦ Qhat ω' s a) (DQhat s a) ω)
    (hstat : fderiv ℝ (fun ω' ↦ criticMSE d π Q (Qhat ω')) ω = 0)
    {Dπ : S → A → F →L[ℝ] ℝ} (hcompat : ∀ s a, π s a • DQhat s a = Dπ s a) :
    ∑ s : S, d s • ∑ a : A, Q s a • Dπ s a =
      ∑ s : S, d s • ∑ a : A, Qhat ω s a • Dπ s a := by
  have hf := (hasFDerivAt_criticMSE d π Q hQ_diff).fderiv
  rw [hstat] at hf
  have hzero :
      ∑ s : S, d s • ∑ a : A, (π s a * (Q s a - Qhat ω s a)) • DQhat s a = 0 :=
    (smul_eq_zero.mp hf.symm).resolve_left (by norm_num)
  have hrew :
      (∑ s : S, d s • ∑ a : A, (π s a * (Q s a - Qhat ω s a)) • DQhat s a) =
        (∑ s : S, d s • ∑ a : A, Q s a • Dπ s a) -
          (∑ s : S, d s • ∑ a : A, Qhat ω s a • Dπ s a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_comm, mul_smul, hcompat s a, sub_smul]
  rw [hrew, sub_eq_zero] at hzero
  exact hzero

end CompatibleApproximation

/-! ### 4. Boltzmann (Gibbs) Softmax Policy and Uniform Derivative Bounds -/

section BoltzmannDefs

variable {S A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gibbs (Boltzmann) softmax policy:
$\pi(s, a, \theta) = \frac{\exp(\langle \theta, \phi_{s, a} \rangle)}{\sum_{b \in A}
\exp(\langle \theta, \phi_{s, b} \rangle)}$. -/
@[expose] noncomputable def boltzmannPolicy (φ : S → A → E) (θ : E) (s : S) (a : A) : ℝ :=
  Finset.univ.softmax (fun b ↦ inner ℝ θ (φ s b)) a

/-- Definitional expansion of `boltzmannPolicy`. -/
lemma boltzmannPolicy_def (φ : S → A → E) (θ : E) :
    boltzmannPolicy φ θ = fun s a ↦ Finset.univ.softmax (fun b ↦ inner ℝ θ (φ s b)) a := rfl

/-- Pointwise evaluation of `boltzmannPolicy`. -/
@[simp] lemma boltzmannPolicy_apply (φ : S → A → E) (θ : E) (s : S) (a : A) :
    boltzmannPolicy φ θ s a = Finset.univ.softmax (fun b ↦ inner ℝ θ (φ s b)) a := rfl

/-- Score feature vector:
$\psi(s, a, \theta) = \phi_{s, a} - \sum_{b \in A} \pi(s, b, \theta) \phi_{s, b}$. -/
@[expose] noncomputable def boltzmannScore (φ : S → A → E) (θ : E) (s : S) (a : A) : E :=
  φ s a - ∑ b : A, boltzmannPolicy φ θ s b • φ s b

/-- Definitional expansion of `boltzmannScore`. -/
lemma boltzmannScore_def (φ : S → A → E) (θ : E) :
    boltzmannScore φ θ = fun s a ↦ φ s a - ∑ b : A, boltzmannPolicy φ θ s b • φ s b := rfl

/-- Pointwise evaluation of `boltzmannScore`. -/
@[simp] lemma boltzmannScore_apply (φ : S → A → E) (θ : E) (s : S) (a : A) :
    boltzmannScore φ θ s a = φ s a - ∑ b : A, boltzmannPolicy φ θ s b • φ s b := rfl

/-- Compatible linear state-action value approximator:
$\hat{Q}^\pi_\omega(s, a) = \langle \omega, \phi_{s, a} - \sum_{b \in A} \pi(s, b, \theta)
\phi_{s, b} \rangle$. -/
@[expose] noncomputable def compatibleLinearQ (φ : S → A → E) (θ ω : E) (s : S) (a : A) : ℝ :=
  inner ℝ ω (boltzmannScore φ θ s a)

/-- Definitional expansion of `compatibleLinearQ`. -/
lemma compatibleLinearQ_def (φ : S → A → E) (θ ω : E) :
    compatibleLinearQ φ θ ω = fun s a ↦ inner ℝ ω (boltzmannScore φ θ s a) := rfl

/-- Pointwise evaluation of `compatibleLinearQ`. -/
@[simp] lemma compatibleLinearQ_apply (φ : S → A → E) (θ ω : E) (s : S) (a : A) :
    compatibleLinearQ φ θ ω s a = inner ℝ ω (boltzmannScore φ θ s a) := rfl

/-- Every coordinate of `boltzmannPolicy` is nonnegative. -/
theorem boltzmannPolicy_nonneg (φ : S → A → E) (θ : E) (s : S) (a : A) :
    0 ≤ boltzmannPolicy φ θ s a := Finset.softmax_nonneg Finset.univ _ a

/-- Every coordinate of `boltzmannPolicy` is at most `1`. -/
theorem boltzmannPolicy_le_one (φ : S → A → E) (θ : E) (s : S) (a : A) :
    boltzmannPolicy φ θ s a ≤ 1 := Finset.softmax_le_one _ (Finset.mem_univ a)

/-- Exact Fréchet derivative of the compatible linear critic `compatibleLinearQ` with respect to
`ω`, satisfying $\pi(s, a, \theta) \nabla_\omega \hat{Q}^\pi_\omega(s, a)
= \nabla_\theta \pi(s, a, \theta)$. -/
theorem hasFDerivAt_compatibleLinearQ (φ : S → A → E) (θ ω : E) (s : S) (a : A) :
    HasFDerivAt (fun ω' ↦ compatibleLinearQ φ θ ω' s a)
      (innerSL ℝ (boltzmannScore φ θ s a)) ω := by
  have heq :
      (fun ω' ↦ compatibleLinearQ φ θ ω' s a) =
        fun ω' ↦ innerSL ℝ (boltzmannScore φ θ s a) ω' := by
    ext ω'; rw [compatibleLinearQ_apply, real_inner_comm]; rfl
  rw [heq]; exact (innerSL ℝ (boltzmannScore φ θ s a)).hasFDerivAt

end BoltzmannDefs

section BoltzmannTheorems

variable {S A E : Type*} [Fintype A] [Nonempty A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every coordinate of `boltzmannPolicy` is strictly positive (`[Nonempty A]`). -/
theorem boltzmannPolicy_pos (φ : S → A → E) (θ : E) (s : S) (a : A) :
    0 < boltzmannPolicy φ θ s a := Finset.softmax_pos Finset.univ_nonempty _ a

/-- Action probabilities under `boltzmannPolicy` sum to `1` in every state. -/
theorem sum_boltzmannPolicy (φ : S → A → E) (θ : E) (s : S) :
    ∑ a : A, boltzmannPolicy φ θ s a = 1 := Finset.sum_softmax Finset.univ_nonempty _

/-- `boltzmannPolicy φ θ` is a stochastic policy for every parameter vector `θ`. -/
theorem isStochasticPolicy_boltzmannPolicy (φ : S → A → E) (θ : E) :
    IsStochasticPolicy (boltzmannPolicy φ θ) :=
  ⟨fun s a ↦ boltzmannPolicy_nonneg φ θ s a, fun s ↦ sum_boltzmannPolicy φ θ s⟩

private noncomputable def innerLeftCLM : E →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := innerSL ℝ
      map_add' := fun x y ↦ by ext z; exact inner_add_left x y z
      map_smul' := fun c x ↦ by ext z; exact inner_smul_left x z c }
    1 fun x ↦ by rw [one_mul]; exact (innerSL_apply_norm ℝ x).le

private lemma norm_innerLeftCLM_le : ‖(innerLeftCLM : E →L[ℝ] (E →L[ℝ] ℝ))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma opNorm_smulRight_le {F G : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] (c : F →L[ℝ] ℝ) (y : G) :
    ‖c.smulRight y‖ ≤ ‖c‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg c) (norm_nonneg y))
    fun x ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  have h1 : |c x| * ‖y‖ ≤ (‖c‖ * ‖x‖) * ‖y‖ :=
    mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.le.trans (c.le_opNorm x)) (norm_nonneg y)
  linarith [show (‖c‖ * ‖x‖) * ‖y‖ = ‖c‖ * (‖y‖ * ‖x‖) by ring]

/-- Score-function Fréchet derivative of `boltzmannPolicy`:
$\nabla_\theta \pi(s, a, \theta) = \pi(s, a, \theta) \langle \cdot, \psi(s, a, \theta) \rangle$. -/
theorem hasFDerivAt_boltzmannPolicy (φ : S → A → E) (θ : E) (s : S) (a : A) :
    HasFDerivAt (fun θ' ↦ boltzmannPolicy φ θ' s a)
      (boltzmannPolicy φ θ s a • innerSL ℝ (boltzmannScore φ θ s a)) θ := by
  let L : E →L[ℝ] (A → ℝ) := ContinuousLinearMap.pi fun b : A ↦ innerSL ℝ (φ s b)
  have hL : ∀ θ' : E, L θ' = fun b : A ↦ inner ℝ θ' (φ s b) := fun θ' ↦ by
    ext b; simp [L, real_inner_comm]
  rw [show (fun θ' ↦ boltzmannPolicy φ θ' s a) = fun θ' ↦ (Finset.univ.softmax (L θ')) a from
    funext fun θ' ↦ by simp [boltzmannPolicy_apply, hL θ']]
  refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a).hasFDerivAt.comp θ
    ((Convexity.hasFDerivAt_softmax (L θ)).comp θ L.hasFDerivAt)).congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Convexity.softmaxDerivCLM_apply, hL θ, hL h, boltzmannPolicy_apply, smul_apply,
    boltzmannScore_apply, smul_eq_mul]
  change Finset.univ.softmax (fun b ↦ inner ℝ θ (φ s b)) a *
      (inner ℝ h (φ s a) - ∑ j : A, Finset.univ.softmax (fun b ↦ inner ℝ θ (φ s b)) j *
        inner ℝ h (φ s j)) =
    Finset.univ.softmax (fun b ↦ inner ℝ θ (φ s b)) a *
      inner ℝ (φ s a - ∑ b : A, Finset.univ.softmax (fun b ↦ inner ℝ θ (φ s b)) b • φ s b) h
  rw [real_inner_comm h (φ s a - _), inner_sub_right, inner_sum]
  simp_rw [inner_smul_right]

private lemma norm_boltzmannScore_le {φ : S → A → E} {M : ℝ} (hM : ∀ s a, ‖φ s a‖ ≤ M)
    (θ : E) (s : S) (a : A) : ‖boltzmannScore φ θ s a‖ ≤ 2 * M := by
  calc
    ‖boltzmannScore φ θ s a‖
      ≤ ‖φ s a‖ + ∑ b : A, ‖boltzmannPolicy φ θ s b • φ s b‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ = ‖φ s a‖ + ∑ b : A, boltzmannPolicy φ θ s b * ‖φ s b‖ := by
        congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (boltzmannPolicy_nonneg φ θ s b)]
    _ ≤ M + ∑ b : A, boltzmannPolicy φ θ s b * M :=
        add_le_add (hM s a) (Finset.sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (hM s b) (boltzmannPolicy_nonneg φ θ s b))
    _ = 2 * M := by rw [← Finset.sum_mul, sum_boltzmannPolicy, one_mul]; ring

/-- Uniform first-derivative bound for `boltzmannPolicy` when `∀ s a, ‖φ s a‖ ≤ M`:
$\|\nabla_\theta \pi(s, a, \theta)\| \le 2 M$. -/
theorem norm_fderiv_boltzmannPolicy_le {φ : S → A → E} {M : ℝ} (hM : ∀ s a, ‖φ s a‖ ≤ M)
    (θ : E) (s : S) (a : A) :
    ‖fderiv ℝ (fun θ' ↦ boltzmannPolicy φ θ' s a) θ‖ ≤ 2 * M := by
  rw [(hasFDerivAt_boltzmannPolicy φ θ s a).fderiv, norm_smul,
    Real.norm_of_nonneg (boltzmannPolicy_nonneg φ θ s a)]
  calc
    boltzmannPolicy φ θ s a * ‖innerSL ℝ (boltzmannScore φ θ s a)‖
      ≤ 1 * (2 * M) := mul_le_mul (boltzmannPolicy_le_one φ θ s a)
        ((innerSL_apply_norm ℝ _).le.trans (norm_boltzmannScore_le hM θ s a))
        (norm_nonneg _) zero_le_one
    _ = 2 * M := one_mul _

/-- Uniform second-derivative operator-norm bound:
when `∀ s a, ‖φ s a‖ ≤ M`, $\|D^2_\theta \pi(s, a, \theta)\| \le 6 M^2$. -/
theorem norm_fderiv_fderiv_boltzmannPolicy_le {φ : S → A → E} {M : ℝ} (hM : ∀ s a, ‖φ s a‖ ≤ M)
    (θ : E) (s : S) (a : A) :
    ‖fderiv ℝ (fun θ' ↦ fderiv ℝ (fun θ'' ↦ boltzmannPolicy φ θ'' s a) θ') θ‖ ≤ 6 * M ^ 2 := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have hM₀ : 0 ≤ M := (norm_nonneg (φ s a₀)).trans (hM s a₀)
  have hf_eq :
      (fun θ' ↦ fderiv ℝ (fun θ'' ↦ boltzmannPolicy φ θ'' s a) θ') =
        fun θ' ↦ boltzmannPolicy φ θ' s a • innerLeftCLM (boltzmannScore φ θ' s a) :=
    funext fun θ' ↦ (hasFDerivAt_boltzmannPolicy φ θ' s a).fderiv
  rw [hf_eq]
  let Dp : A → E →L[ℝ] ℝ := fun b ↦
    boltzmannPolicy φ θ s b • innerSL ℝ (boltzmannScore φ θ s b)
  let Dψ : E →L[ℝ] E := -∑ b : A, (Dp b).smulRight (φ s b)
  have hψ_diff : HasFDerivAt (fun θ' ↦ boltzmannScore φ θ' s a) Dψ θ := by
    have hsum :
        HasFDerivAt (fun θ' ↦ ∑ b : A, boltzmannPolicy φ θ' s b • φ s b)
          (∑ b : A, (Dp b).smulRight (φ s b)) θ :=
      HasFDerivAt.fun_sum fun b _ ↦ (hasFDerivAt_boltzmannPolicy φ θ s b).smul_const (φ s b)
    simpa [boltzmannScore_apply, Dψ] using
      ((hasFDerivAt_const (φ s a) θ).fun_sub hsum).congr_fderiv (zero_sub _)
  have hDψ_norm : ‖Dψ‖ ≤ 2 * M ^ 2 := by
    calc
      ‖Dψ‖ ≤ ∑ b : A, ‖Dp b‖ * ‖φ s b‖ :=
          (norm_neg _).le.trans ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun b _ ↦ opNorm_smulRight_le _ _))
      _ ≤ ∑ b : A, (boltzmannPolicy φ θ s b * (2 * M)) * M := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          have hDpb : ‖Dp b‖ ≤ boltzmannPolicy φ θ s b * (2 * M) := by
            rw [norm_smul, Real.norm_of_nonneg (boltzmannPolicy_nonneg φ θ s b)]
            exact mul_le_mul_of_nonneg_left
              ((innerSL_apply_norm ℝ _).le.trans (norm_boltzmannScore_le hM θ s b))
              (boltzmannPolicy_nonneg φ θ s b)
          exact mul_le_mul hDpb (hM s b) (norm_nonneg _)
            (mul_nonneg (boltzmannPolicy_nonneg φ θ s b) (by positivity))
      _ = 2 * M ^ 2 := by
          have hfac :
              (∑ b : A, (boltzmannPolicy φ θ s b * (2 * M)) * M) =
                (∑ b : A, boltzmannPolicy φ θ s b) * (2 * M ^ 2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ by ring
          rw [hfac, sum_boltzmannPolicy, one_mul]
  let Dg : E →L[ℝ] (E →L[ℝ] ℝ) :=
    boltzmannPolicy φ θ s a • (innerLeftCLM.comp Dψ) +
      (Dp a).smulRight (innerLeftCLM (boltzmannScore φ θ s a))
  have hg_diff :
      HasFDerivAt (fun θ' ↦ boltzmannPolicy φ θ' s a • innerLeftCLM (boltzmannScore φ θ' s a))
        Dg θ :=
    (hasFDerivAt_boltzmannPolicy φ θ s a).smul (innerLeftCLM.hasFDerivAt.comp θ hψ_diff)
  rw [hg_diff.fderiv]
  have h1 : ‖boltzmannPolicy φ θ s a • (innerLeftCLM.comp Dψ)‖ ≤ 2 * M ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (boltzmannPolicy_nonneg φ θ s a)]
    calc
      boltzmannPolicy φ θ s a * ‖innerLeftCLM.comp Dψ‖
        ≤ 1 * (1 * (2 * M ^ 2)) :=
          mul_le_mul (boltzmannPolicy_le_one φ θ s a)
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul norm_innerLeftCLM_le hDψ_norm (norm_nonneg _) zero_le_one))
            (norm_nonneg _) zero_le_one
      _ = 2 * M ^ 2 := by ring
  have h2 : ‖(Dp a).smulRight (innerLeftCLM (boltzmannScore φ θ s a))‖ ≤ 4 * M ^ 2 := by
    have hDpa : ‖Dp a‖ ≤ 2 * M := by
      dsimp only [Dp]
      rw [← (hasFDerivAt_boltzmannPolicy φ θ s a).fderiv]
      exact norm_fderiv_boltzmannPolicy_le hM θ s a
    calc
      ‖(Dp a).smulRight (innerLeftCLM (boltzmannScore φ θ s a))‖
        ≤ (2 * M) * (2 * M) :=
          (opNorm_smulRight_le _ _).trans
            (mul_le_mul hDpa ((innerSL_apply_norm ℝ _).le.trans (norm_boltzmannScore_le hM θ s a))
              (norm_nonneg _) (by positivity))
      _ = 4 * M ^ 2 := by ring
  calc
    ‖Dg‖ ≤ 2 * M ^ 2 + 4 * M ^ 2 := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 6 * M ^ 2 := by ring

private lemma differentiableAt_fderiv_boltzmannPolicy (φ : S → A → E) (θ : E) (s : S) (a : A) :
    DifferentiableAt ℝ (fun θ' ↦ fderiv ℝ (fun θ'' ↦ boltzmannPolicy φ θ'' s a) θ') θ := by
  have hf_eq :
      (fun θ' ↦ fderiv ℝ (fun θ'' ↦ boltzmannPolicy φ θ'' s a) θ') =
        fun θ' ↦ boltzmannPolicy φ θ' s a • innerLeftCLM (boltzmannScore φ θ' s a) :=
    funext fun θ' ↦ (hasFDerivAt_boltzmannPolicy φ θ' s a).fderiv
  rw [hf_eq]
  have hψ_diff : DifferentiableAt ℝ (fun θ' ↦ boltzmannScore φ θ' s a) θ := by
    simp only [boltzmannScore_apply]
    exact (differentiableAt_const _).fun_sub (DifferentiableAt.fun_sum fun b _ ↦
      (hasFDerivAt_boltzmannPolicy φ θ s b).differentiableAt.smul_const (φ s b))
  exact (hasFDerivAt_boltzmannPolicy φ θ s a).differentiableAt.smul
    (innerLeftCLM.differentiableAt.comp θ hψ_diff)

/-- Coordinatewise mixed second-partial bound:
for any unit-bounded directions `‖e₁‖ ≤ 1` and `‖e₂‖ ≤ 1`,
$|D^2_\theta \pi(s, a, \theta)(e_1, e_2)| \le 6 M^2$. -/
theorem abs_fderiv_fderiv_boltzmannPolicy_apply_le {φ : S → A → E} {M : ℝ}
    (hM : ∀ s a, ‖φ s a‖ ≤ M) (θ : E) (s : S) (a : A) {e₁ e₂ : E} (he₁ : ‖e₁‖ ≤ 1)
    (he₂ : ‖e₂‖ ≤ 1) :
    |fderiv ℝ (fun θ' ↦ fderiv ℝ (fun θ'' ↦ boltzmannPolicy φ θ'' s a) θ' e₁) θ e₂| ≤
      6 * M ^ 2 := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have hM₀ : 0 ≤ M := (norm_nonneg (φ s a₀)).trans (hM s a₀)
  have happ :=
    ((ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp θ
      (differentiableAt_fderiv_boltzmannPolicy φ θ s a).hasFDerivAt).fderiv
  dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply] at happ
  rw [happ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ← Real.norm_eq_abs]
  calc
    ‖fderiv ℝ (fun θ' ↦ fderiv ℝ (fun θ'' ↦ boltzmannPolicy φ θ'' s a) θ') θ e₂ e₁‖
      ≤ (‖fderiv ℝ (fun θ' ↦ fderiv ℝ (fun θ'' ↦ boltzmannPolicy φ θ'' s a) θ') θ‖ * ‖e₂‖) *
          ‖e₁‖ :=
        (ContinuousLinearMap.le_opNorm _ e₁).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ e₂) (norm_nonneg e₁))
    _ ≤ ((6 * M ^ 2) * 1) * 1 :=
        mul_le_mul (mul_le_mul (norm_fderiv_fderiv_boltzmannPolicy_le hM θ s a) he₂
          (norm_nonneg e₂) (by positivity)) he₁ (norm_nonneg e₁) (by positivity)
    _ = 6 * M ^ 2 := by ring

/-- Global Lipschitz continuity of the Boltzmann policy gradient:
$\|\nabla_\theta \pi(s, a, \theta_2) - \nabla_\theta \pi(s, a, \theta_1)\| \le
6 M^2 \|\theta_2 - \theta_1\|$. -/
theorem norm_fderiv_boltzmannPolicy_sub_le {φ : S → A → E} {M : ℝ} (hM : ∀ s a, ‖φ s a‖ ≤ M)
    (s : S) (a : A) (θ₁ θ₂ : E) :
    ‖fderiv ℝ (fun θ ↦ boltzmannPolicy φ θ s a) θ₂ -
        fderiv ℝ (fun θ ↦ boltzmannPolicy φ θ s a) θ₁‖ ≤
      6 * M ^ 2 * ‖θ₂ - θ₁‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun θ _ ↦ differentiableAt_fderiv_boltzmannPolicy φ θ s a)
    (fun θ _ ↦ norm_fderiv_fderiv_boltzmannPolicy_le hM θ s a) trivial trivial

end BoltzmannTheorems

end Papers.arxiv_2502_07868
