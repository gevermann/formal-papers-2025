module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Döring, Benedikt Wille, Maximilian
   Birr, Mihail Bîrsan, Martin Slowik, "ADDQ: Adaptive Distributional Double Q-Learning",
   arXiv:2506.19478 (v1), https://arxiv.org/abs/2506.19478. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Markov Decision Process Kernels, Action-Value Bellman Operators, and Optimal Policies

This module formalizes the joint reward-state Markov decision process carriers, action-value
policy and optimality Bellman operators, contraction fixed points `Q^π` and `Q^*`, greedy action
selection, unique optimal deterministic policies, minimum action suboptimality gaps, and the
canonical two-sided Gaussian bandit MDP studied in `arXiv:2506.19478v1`, proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2506_19478.rewardSubmeasure`, `Papers.arxiv_2506_19478.stateTransProb`,
  `Papers.arxiv_2506_19478.stateTransPMF`, `Papers.arxiv_2506_19478.meanReward`: reward
  sub-measures, state-transition probabilities, transition PMFs, and expected immediate rewards
  from a joint reward-state kernel `κ : S → A → Measure (ℝ × S)`.
* `Papers.arxiv_2506_19478.qPolicyBellmanOp`, `Papers.arxiv_2506_19478.qOptBellmanOp`,
  `Papers.arxiv_2506_19478.qPolicyValue`, `Papers.arxiv_2506_19478.qStar`: action-value
  policy and optimality Bellman operators, contraction proofs, and unique fixed points `Q^π`, `Q^*`.
* `Papers.arxiv_2506_19478.IsGreedyAction`, `Papers.arxiv_2506_19478.IsQGreedyPolicy`,
  `Papers.arxiv_2506_19478.IsUniqueOptimalPolicy`, `Papers.arxiv_2506_19478.minActionGap`,
  `Papers.arxiv_2506_19478.minActionGap_pos_and_unique_greedy`: greedy action selection, unique
  optimal deterministic policies, and positive action-gap stability of greedy actions.
* `Papers.arxiv_2506_19478.BanditState`, `Papers.arxiv_2506_19478.BanditRootAction`,
  `Papers.arxiv_2506_19478.BanditAction`, `Papers.arxiv_2506_19478.twoSidedBanditKernel`,
  `qStar_twoSidedBanditKernel_eq`: the two-sided Gaussian bandit MDP and its exact optimal
  action-value function `Q^*`.

## Source correspondence

* Section 2.1 (`main.tex`, lines 201–213): `rewardSubmeasure`,
  `stateTransProb`, `stateTransPMF`, `meanReward`, `qPolicyBellmanOp`, `qOptBellmanOp`,
  `qPolicyValue`, `qStar`.
* Section 2.2 `\label{figure71}` & Appendix A.1 `\label{figure7}` (`main.tex`, lines 224–275,
  784–836): `BanditState`, `BanditRootAction`, `BanditAction`, `twoSidedBanditKernel`,
  `qStar_twoSidedBanditKernel_eq`.
* Section 3.2 & Appendix F (`main.tex`, lines 457–467, 1628–1638, 1945–1968): `IsGreedyAction`,
  `IsQGreedyPolicy`, `IsUniqueOptimalPolicy`, `minActionGap`, `minActionGap_pos_and_unique_greedy`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for statement-level notes on
Appendix A).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19478

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Joint Reward-State Kernels and Transition Probabilities -/

section KernelPrimitives

variable {S A : Type*} [MeasurableSpace S]

/-- Reward sub-measure on `ℝ` for transitioning from `(s, a)` into a specific next state `s'`. -/
def rewardSubmeasure (κ : S → A → Measure (ℝ × S)) (s : S) (a : A) (s' : S) : Measure ℝ :=
  ((κ s a).restrict (Set.univ ×ˢ ({s'} : Set S))).map Prod.fst

/-- Definitional unfolding of `rewardSubmeasure`. -/
lemma rewardSubmeasure_def (κ : S → A → Measure (ℝ × S)) (s : S) (a : A) (s' : S) :
    rewardSubmeasure κ s a s' =
      ((κ s a).restrict (Set.univ ×ˢ ({s'} : Set S))).map Prod.fst := (rfl)

/-- Real-valued state-transition probability `p(ℝ × {s'} | s, a)`. -/
def stateTransProb (κ : S → A → Measure (ℝ × S)) (s : S) (a : A) (s' : S) : ℝ :=
  (κ s a).real (Set.univ ×ˢ ({s'} : Set S))

/-- Definitional unfolding of `stateTransProb`. -/
lemma stateTransProb_def (κ : S → A → Measure (ℝ × S)) (s : S) (a : A) (s' : S) :
    stateTransProb κ s a s' = (κ s a).real (Set.univ ×ˢ ({s'} : Set S)) := (rfl)

@[simp]
lemma stateTransProb_nonneg (κ : S → A → Measure (ℝ × S)) (s : S) (a : A) (s' : S) :
    0 ≤ stateTransProb κ s a s' := measureReal_nonneg

/-- Total mass of `rewardSubmeasure κ s a s'` equals `stateTransProb κ s a s'`. -/
@[simp]
lemma rewardSubmeasure_real_univ (κ : S → A → Measure (ℝ × S))
    (s : S) (a : A) (s' : S) :
    (rewardSubmeasure κ s a s').real Set.univ = stateTransProb κ s a s' := by
  rw [rewardSubmeasure, stateTransProb, measureReal_def,
    Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, ← measureReal_def]

/-- `rewardSubmeasure` inherits finiteness from `κ`. -/
instance instIsFiniteMeasureRewardSubmeasure (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsFiniteMeasure (κ s a)] (s : S) (a : A) (s' : S) :
    IsFiniteMeasure (rewardSubmeasure κ s a s') := by
  rw [rewardSubmeasure]
  infer_instance

/-- Expected one-step reward `r(s, a) = ∫ (r, s'), r ∂κ(s, a)`. -/
def meanReward (κ : S → A → Measure (ℝ × S)) (s : S) (a : A) : ℝ :=
  ∫ rs, rs.1 ∂(κ s a)

/-- Definitional unfolding of `meanReward`. -/
lemma meanReward_def (κ : S → A → Measure (ℝ × S)) (s : S) (a : A) :
    meanReward κ s a = ∫ rs, rs.1 ∂(κ s a) := (rfl)

end KernelPrimitives

section StateTransPMF

variable {S A : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- State-transition probability mass function `s' ↦ κ(s, a)(ℝ × {s'})`. -/
def stateTransPMF (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)]
    (s : S) (a : A) : PMF S :=
  ((κ s a).map Prod.snd).toPMF

/-- Definitional unfolding of `stateTransPMF`. -/
lemma stateTransPMF_def (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)]
    (s : S) (a : A) : stateTransPMF κ s a = ((κ s a).map Prod.snd).toPMF := (rfl)

@[simp]
lemma toReal_stateTransPMF_apply (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] (s : S) (a : A) (s' : S) :
    (stateTransPMF κ s a s').toReal = stateTransProb κ s a s' := by
  rw [stateTransPMF, Measure.toPMF_apply,
    Measure.map_apply measurable_snd (measurableSet_singleton s'), stateTransProb,
    measureReal_def]
  congr 2
  ext ⟨r, t⟩
  simp

/-- Sum of state-transition probabilities over `s' : S` equals `1`. -/
@[simp]
theorem sum_stateTransProb (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)]
    (s : S) (a : A) : ∑ s' : S, stateTransProb κ s a s' = 1 := by
  simp_rw [← toReal_stateTransPMF_apply]
  exact PMF.sum_toReal_eq_one (stateTransPMF κ s a)

end StateTransPMF

/-! ### 2. Classical Action-Value Bellman Operators and Contraction Fixed Points -/

section TabularBellmanDefs

variable {S A : Type*} [Fintype S] [MeasurableSpace S] [Fintype A]

/-- Action-value policy Bellman operator `(T^π Q)(s, a)`. -/
def qPolicyBellmanOp (κ : S → A → Measure (ℝ × S)) (γ : ℝ) (π : S → PMF A)
    (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  meanReward κ sa.1 sa.2 +
    γ * ∑ s' : S, stateTransProb κ sa.1 sa.2 s' * ∑ a' : A, (π s' a').toReal * Q (s', a')

/-- Definitional unfolding of `qPolicyBellmanOp`. -/
lemma qPolicyBellmanOp_def (κ : S → A → Measure (ℝ × S)) (γ : ℝ) (π : S → PMF A)
    (Q : S × A → ℝ) :
    qPolicyBellmanOp κ γ π Q = fun sa ↦ meanReward κ sa.1 sa.2 +
      γ * ∑ s' : S, stateTransProb κ sa.1 sa.2 s' *
        ∑ a' : A, (π s' a').toReal * Q (s', a') := (rfl)

@[simp]
lemma qPolicyBellmanOp_apply (κ : S → A → Measure (ℝ × S)) (γ : ℝ) (π : S → PMF A)
    (Q : S × A → ℝ) (s : S) (a : A) :
    qPolicyBellmanOp κ γ π Q (s, a) = meanReward κ s a +
      γ * ∑ s' : S, stateTransProb κ s a s' * ∑ a' : A, (π s' a').toReal * Q (s', a') := (rfl)

/-- Bellman optimality operator
`(T^* Q)(s, a) = r(s, a) + γ ∑_{s'} P(s'|s,a) max_{a'} Q(s', a')`. -/
def qOptBellmanOp [Nonempty A] (κ : S → A → Measure (ℝ × S)) (γ : ℝ)
    (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  meanReward κ sa.1 sa.2 +
    γ * ∑ s' : S, stateTransProb κ sa.1 sa.2 s' *
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a'))

/-- Definitional unfolding of `qOptBellmanOp`. -/
lemma qOptBellmanOp_def [Nonempty A] (κ : S → A → Measure (ℝ × S)) (γ : ℝ) (Q : S × A → ℝ) :
    qOptBellmanOp κ γ Q = fun sa ↦ meanReward κ sa.1 sa.2 +
      γ * ∑ s' : S, stateTransProb κ sa.1 sa.2 s' *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')) := (rfl)

@[simp]
lemma qOptBellmanOp_apply [Nonempty A] (κ : S → A → Measure (ℝ × S)) (γ : ℝ)
    (Q : S × A → ℝ) (s : S) (a : A) :
    qOptBellmanOp κ γ Q (s, a) = meanReward κ s a +
      γ * ∑ s' : S, stateTransProb κ s a s' *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a')) := (rfl)

end TabularBellmanDefs

section TabularBellmanContraction

variable {S A : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [Fintype A]

private lemma abs_sup'_sub_sup'_le {ι : Type*} [Fintype ι] [Nonempty ι] (f g : ι → ℝ) :
    |Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.sup' Finset.univ_nonempty g| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |f i - g i|) := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦ ?_
    have h1 : f i - g i ≤ |f i - g i| := le_abs_self _
    have h2 : g i ≤ Finset.univ.sup' Finset.univ_nonempty g := Finset.le_sup' g hi
    have h3 : |f i - g i| ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |f j - g j|) :=
      Finset.le_sup' (fun j ↦ |f j - g j|) hi
    linarith
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦ ?_
    have h1 : g i - f i ≤ |f i - g i| := by rw [abs_sub_comm]; exact le_abs_self _
    have h2 : f i ≤ Finset.univ.sup' Finset.univ_nonempty f := Finset.le_sup' f hi
    have h3 : |f i - g i| ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |f j - g j|) :=
      Finset.le_sup' (fun j ↦ |f j - g j|) hi
    linarith

/-- Sup-norm contraction bound for `qPolicyBellmanOp`. -/
theorem norm_qPolicyBellmanOp_sub_le (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A)
    (Q₁ Q₂ : S × A → ℝ) :
    ‖qPolicyBellmanOp κ γ π Q₁ - qPolicyBellmanOp κ γ π Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))]
  rintro ⟨s, a⟩
  simp only [Pi.sub_apply, qPolicyBellmanOp_apply, Real.norm_eq_abs, add_sub_add_left_eq_sub]
  rw [← mul_sub, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ s' : S, (stateTransProb κ s a s' * ∑ a' : A, (π s' a').toReal * Q₁ (s', a') -
        stateTransProb κ s a s' * ∑ a' : A, (π s' a').toReal * Q₂ (s', a'))|
      ≤ ∑ s' : S, stateTransProb κ s a s' *
          ∑ a' : A, (π s' a').toReal * |Q₁ (s', a') - Q₂ (s', a')| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (stateTransProb_nonneg κ s a s')]
        refine mul_le_mul_of_nonneg_left ?_ (stateTransProb_nonneg κ s a s')
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a' _ ↦ ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s' : S, stateTransProb κ s a s' * (∑ a' : A, (π s' a').toReal * ‖Q₁ - Q₂‖) := by
        refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
            (norm_le_pi_norm (Q₁ - Q₂) (s', a')) ENNReal.toReal_nonneg)
          (stateTransProb_nonneg κ s a s')
    _ = ‖Q₁ - Q₂‖ := by
        simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, ← Finset.sum_mul,
          sum_stateTransProb, one_mul]

/-- `qPolicyBellmanOp` is a `γ`-contraction on `S × A → ℝ` when `0 ≤ γ < 1`. -/
theorem contractingWith_qPolicyBellmanOp (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (qPolicyBellmanOp κ γ π) := by
  refine ⟨hγ₁, lipschitzWith_iff_norm_sub_le.mpr fun Q₁ Q₂ ↦ ?_⟩
  exact norm_qPolicyBellmanOp_sub_le κ hγ₀ π Q₁ Q₂

/-- Unique action-value function `Q^π` of a stationary policy `π`. -/
def qPolicyValue [Nonempty A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) : S × A → ℝ := by
  classical
  exact if hS : Nonempty S then
    let _ : Nonempty (S × A) := ⟨⟨Classical.choice hS, Classical.arbitrary A⟩⟩
    (contractingWith_qPolicyBellmanOp κ hγ₀ hγ₁ π).fixedPoint (qPolicyBellmanOp κ γ π)
  else fun sa ↦ False.elim (hS ⟨sa.1⟩)

/-- Fixed-point equation `T^π Q^π = Q^π`. -/
@[simp]
theorem qPolicyBellmanOp_qPolicyValue [Nonempty A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    qPolicyBellmanOp κ γ π (qPolicyValue κ hγ₀ hγ₁ π) = qPolicyValue κ hγ₀ hγ₁ π := by
  classical
  by_cases hS : Nonempty S
  · simp only [qPolicyValue, hS, ↓reduceDIte]
    let _ : Nonempty (S × A) := ⟨⟨Classical.choice hS, Classical.arbitrary A⟩⟩
    exact (contractingWith_qPolicyBellmanOp κ hγ₀ hγ₁ π).fixedPoint_isFixedPt
  · ext ⟨s, _⟩; exact False.elim (hS ⟨s⟩)

/-- Uniqueness of the fixed point `Q^π` of `qPolicyBellmanOp`. -/
theorem qPolicyValue_unique [Nonempty A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) {Q : S × A → ℝ} (hQ : qPolicyBellmanOp κ γ π Q = Q) :
    Q = qPolicyValue κ hγ₀ hγ₁ π := by
  classical
  by_cases hS : Nonempty S
  · simp only [qPolicyValue, hS, ↓reduceDIte]
    let _ : Nonempty (S × A) := ⟨⟨Classical.choice hS, Classical.arbitrary A⟩⟩
    exact (contractingWith_qPolicyBellmanOp κ hγ₀ hγ₁ π).fixedPoint_unique hQ
  · ext ⟨s, _⟩; exact False.elim (hS ⟨s⟩)

/-- Sup-norm contraction bound for Bellman's optimality operator `qOptBellmanOp`. -/
theorem norm_qOptBellmanOp_sub_le [Nonempty A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (Q₁ Q₂ : S × A → ℝ) :
    ‖qOptBellmanOp κ γ Q₁ - qOptBellmanOp κ γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))]
  rintro ⟨s, a⟩
  simp only [Pi.sub_apply, qOptBellmanOp_apply, Real.norm_eq_abs, add_sub_add_left_eq_sub]
  rw [← mul_sub, abs_mul, abs_of_nonneg hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ s' : S, (stateTransProb κ s a s' *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ (s', a')) -
        stateTransProb κ s a s' *
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ (s', a')))|
      ≤ ∑ s' : S, stateTransProb κ s a s' * ‖Q₁ - Q₂‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (stateTransProb_nonneg κ s a s')]
        refine mul_le_mul_of_nonneg_left ?_ (stateTransProb_nonneg κ s a s')
        exact (abs_sup'_sub_sup'_le _ _).trans (Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦
          norm_le_pi_norm (Q₁ - Q₂) (s', a'))
    _ = ‖Q₁ - Q₂‖ := by rw [← Finset.sum_mul, sum_stateTransProb, one_mul]

/-- Bellman's optimality operator `T^*` is a `γ`-contraction on `S × A → ℝ` when `0 ≤ γ < 1`. -/
theorem contractingWith_qOptBellmanOp [Nonempty A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (qOptBellmanOp κ γ) := by
  refine ⟨hγ₁, lipschitzWith_iff_norm_sub_le.mpr fun Q₁ Q₂ ↦ ?_⟩
  exact norm_qOptBellmanOp_sub_le κ hγ₀ Q₁ Q₂

/-- Optimal state-action value function `Q^*`, the unique fixed point of `T^*`. -/
def qStar [Nonempty A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S × A → ℝ := by
  classical
  exact if hS : Nonempty S then
    let _ : Nonempty (S × A) := ⟨⟨Classical.choice hS, Classical.arbitrary A⟩⟩
    (contractingWith_qOptBellmanOp κ hγ₀ hγ₁).fixedPoint (qOptBellmanOp κ γ)
  else fun sa ↦ False.elim (hS ⟨sa.1⟩)

/-- Bellman optimality fixed-point equation `T^* Q^* = Q^*`. -/
@[simp]
theorem qOptBellmanOp_qStar [Nonempty A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    qOptBellmanOp κ γ (qStar κ hγ₀ hγ₁) = qStar κ hγ₀ hγ₁ := by
  classical
  by_cases hS : Nonempty S
  · simp only [qStar, hS, ↓reduceDIte]
    let _ : Nonempty (S × A) := ⟨⟨Classical.choice hS, Classical.arbitrary A⟩⟩
    exact (contractingWith_qOptBellmanOp κ hγ₀ hγ₁).fixedPoint_isFixedPt
  · ext ⟨s, _⟩; exact False.elim (hS ⟨s⟩)

/-- Uniqueness of the solution `Q^*` to `T^* Q = Q`. -/
theorem qStar_unique [Nonempty A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q : S × A → ℝ} (hQ : qOptBellmanOp κ γ Q = Q) :
    Q = qStar κ hγ₀ hγ₁ := by
  classical
  by_cases hS : Nonempty S
  · simp only [qStar, hS, ↓reduceDIte]
    let _ : Nonempty (S × A) := ⟨⟨Classical.choice hS, Classical.arbitrary A⟩⟩
    exact (contractingWith_qOptBellmanOp κ hγ₀ hγ₁).fixedPoint_unique hQ
  · ext ⟨s, _⟩; exact False.elim (hS ⟨s⟩)

/-- Connection between `qStar` and `ProbabilityTheory.optValue` from `PaperLib`. -/
theorem qStar_eq_bellmanActionVal_optValue [Nonempty A] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) (a : A) :
    qStar κ hγ₀ hγ₁ (s, a) =
      bellmanActionVal (stateTransPMF κ) (meanReward κ) γ
        (optValue (stateTransPMF κ) (meanReward κ) hγ₀ hγ₁) s a := by
  let Q₀ : S × A → ℝ := fun sa ↦
    bellmanActionVal (stateTransPMF κ) (meanReward κ) γ
      (optValue (stateTransPMF κ) (meanReward κ) hγ₀ hγ₁) sa.1 sa.2
  suffices hfix : qOptBellmanOp κ γ Q₀ = Q₀ by
    exact congr_fun (qStar_unique κ hγ₀ hγ₁ hfix).symm (s, a)
  ext ⟨s₁, a₁⟩
  simp only [qOptBellmanOp_apply, Q₀]
  have hsup : ∀ s' : S, Finset.univ.sup' Finset.univ_nonempty (fun a' ↦
      bellmanActionVal (stateTransPMF κ) (meanReward κ) γ
        (optValue (stateTransPMF κ) (meanReward κ) hγ₀ hγ₁) s' a') =
      optValue (stateTransPMF κ) (meanReward κ) hγ₀ hγ₁ s' := fun s' ↦ by
    rw [← optBellmanOp_apply, optBellmanOp_optValue]
  simp_rw [hsup, bellmanActionVal_def, toReal_stateTransPMF_apply]

end TabularBellmanContraction

/-! ### 3. Greedy Action Selection, Unique Optimal Policies, and Action Gaps -/

section GreedyPolicies

variable {S A : Type*}

/-- An action `aStar` is greedy at state `s` with respect to action-value matrix `Q`. -/
def IsGreedyAction (Q : S × A → ℝ) (s : S) (aStar : A) : Prop :=
  ∀ a : A, Q (s, a) ≤ Q (s, aStar)

/-- Definitional unfolding of `IsGreedyAction`. -/
lemma isGreedyAction_def (Q : S × A → ℝ) (s : S) (aStar : A) :
    IsGreedyAction Q s aStar ↔ ∀ a : A, Q (s, a) ≤ Q (s, aStar) := by
  rw [IsGreedyAction]

@[simp]
lemma isGreedyAction_iff {Q : S × A → ℝ} {s : S} {aStar : A} :
    IsGreedyAction Q s aStar ↔ ∀ a : A, Q (s, a) ≤ Q (s, aStar) := by
  rw [IsGreedyAction]

lemma IsGreedyAction.eq_sup' [Fintype A] [Nonempty A] {Q : S × A → ℝ} {s : S} {aStar : A}
    (h : IsGreedyAction Q s aStar) :
    Q (s, aStar) = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) :=
  le_antisymm (Finset.le_sup' (fun a ↦ Q (s, a)) (Finset.mem_univ aStar))
    (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ h a)

/-- Deterministic policy `d : S → A` is statewise greedy with respect to `Q`. -/
def IsQGreedyPolicy (Q : S × A → ℝ) (d : S → A) : Prop :=
  ∀ s : S, IsGreedyAction Q s (d s)

/-- Definitional unfolding of `IsQGreedyPolicy`. -/
lemma isQGreedyPolicy_def (Q : S × A → ℝ) (d : S → A) :
    IsQGreedyPolicy Q d ↔ ∀ s : S, IsGreedyAction Q s (d s) := by
  rw [IsQGreedyPolicy]

@[simp]
lemma isQGreedyPolicy_iff {Q : S × A → ℝ} {d : S → A} :
    IsQGreedyPolicy Q d ↔ ∀ s a, Q (s, a) ≤ Q (s, d s) := by
  simp [IsQGreedyPolicy]

end GreedyPolicies

section UniqueOptimalPolicy

variable {S A : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [Fintype A] [Nonempty A]

/-- If `d` is greedy with respect to `Q^*`, then `Q^d = Q^*`. -/
theorem qPolicyValue_pure_eq_qStar_of_isQGreedyPolicy
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {d : S → A}
    (hd : IsQGreedyPolicy (qStar κ hγ₀ hγ₁) d) :
    qPolicyValue κ hγ₀ hγ₁ (fun s ↦ PMF.pure (d s)) = qStar κ hγ₀ hγ₁ := by
  symm
  refine qPolicyValue_unique κ hγ₀ hγ₁ (fun s ↦ PMF.pure (d s)) ?_
  ext ⟨s, a⟩
  have h1 := congr_fun (qOptBellmanOp_qStar κ hγ₀ hγ₁) (s, a)
  rw [qOptBellmanOp_apply] at h1
  rw [qPolicyBellmanOp_apply]
  have hpure : ∀ s' : S, (∑ a' : A, ((PMF.pure (d s') : PMF A) a').toReal *
      qStar κ hγ₀ hγ₁ (s', a')) =
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ qStar κ hγ₀ hγ₁ (s', a')) := fun s' ↦ by
    classical
    rw [Finset.sum_eq_single (d s')]
    · have hds := isQGreedyPolicy_iff.mp hd s'
      have hg : IsGreedyAction (qStar κ hγ₀ hγ₁) s' (d s') := isGreedyAction_iff.mpr hds
      simp [hg.eq_sup']
    · intro b _ hb; simp [PMF.pure_apply, hb]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [hpure]
  exact h1

/-- `πStar : S → A` is the unique optimal deterministic policy of the MDP: at every state `s`,
`πStar s` strictly dominates every alternative action `a ≠ πStar s` under `Q^*`. -/
def IsUniqueOptimalPolicy (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (πStar : S → A) : Prop :=
  ∀ s : S, ∀ a : A, a ≠ πStar s → qStar κ hγ₀ hγ₁ (s, a) < qStar κ hγ₀ hγ₁ (s, πStar s)

/-- Definitional unfolding of `IsUniqueOptimalPolicy`. -/
lemma isUniqueOptimalPolicy_def (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (πStar : S → A) :
    IsUniqueOptimalPolicy κ hγ₀ hγ₁ πStar ↔
      ∀ s : S, ∀ a : A, a ≠ πStar s →
        qStar κ hγ₀ hγ₁ (s, a) < qStar κ hγ₀ hγ₁ (s, πStar s) := by
  rw [IsUniqueOptimalPolicy]

@[simp]
lemma isUniqueOptimalPolicy_iff {κ : S → A → Measure (ℝ × S)}
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {πStar : S → A} :
    IsUniqueOptimalPolicy κ hγ₀ hγ₁ πStar ↔
      ∀ s : S, ∀ a : A, a ≠ πStar s →
        qStar κ hγ₀ hγ₁ (s, a) < qStar κ hγ₀ hγ₁ (s, πStar s) := by
  rw [IsUniqueOptimalPolicy]

lemma IsUniqueOptimalPolicy.isQGreedyPolicy {κ : S → A → Measure (ℝ × S)}
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {πStar : S → A} (hπ : IsUniqueOptimalPolicy κ hγ₀ hγ₁ πStar) :
    IsQGreedyPolicy (qStar κ hγ₀ hγ₁) πStar := by
  rw [isQGreedyPolicy_iff]
  intro s a
  by_cases ha : a = πStar s
  · subst ha; exact le_rfl
  · exact (hπ s a ha).le

/-- Minimum suboptimality gap `min_s min_{a ≠ π^*(s)} (Q^*(s, π^*(s)) - Q^*(s, a))` when
nontrivial alternatives exist (`1` when `S` is empty or `A` is a subsingleton). -/
def minActionGap (Q : S × A → ℝ) (πStar : S → A) : ℝ := by
  classical
  let pairs : Finset (S × A) := Finset.univ.filter fun sa ↦ sa.2 ≠ πStar sa.1
  exact if hp : pairs.Nonempty then
    pairs.inf' hp (fun sa ↦ Q (sa.1, πStar sa.1) - Q sa)
  else 1

/-- Under `IsUniqueOptimalPolicy`, `minActionGap` is strictly positive and every statewise
`Q`-approximation within `< minActionGap / 2` has `πStar` as its unique greedy policy. -/
theorem minActionGap_pos_and_unique_greedy {κ : S → A → Measure (ℝ × S)}
    [∀ s a, IsProbabilityMeasure (κ s a)] {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {πStar : S → A} (hπ : IsUniqueOptimalPolicy κ hγ₀ hγ₁ πStar) :
    0 < minActionGap (qStar κ hγ₀ hγ₁) πStar ∧
      ∀ (Q : S × A → ℝ),
        ‖Q - qStar κ hγ₀ hγ₁‖ < minActionGap (qStar κ hγ₀ hγ₁) πStar / 2 →
          ∀ s aStar, IsGreedyAction Q s aStar → aStar = πStar s := by
  classical
  set QStar := qStar κ hγ₀ hγ₁
  let pairs : Finset (S × A) := Finset.univ.filter fun sa ↦ sa.2 ≠ πStar sa.1
  have hpos : 0 < minActionGap QStar πStar := by
    simp only [minActionGap]
    split_ifs with hp
    · rw [Finset.lt_inf'_iff]
      rintro ⟨s, a⟩ hsa
      have hne : a ≠ πStar s := (Finset.mem_filter.mp hsa).2
      linarith [hπ s a hne]
    · norm_num
  refine ⟨hpos, fun Q hQ s aStar hgreedy ↦ ?_⟩
  by_contra hne
  have hmem : (s, aStar) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have hne_pairs : pairs.Nonempty := ⟨(s, aStar), hmem⟩
  have hgap_le : minActionGap QStar πStar ≤ QStar (s, πStar s) - QStar (s, aStar) := by
    simp only [minActionGap, pairs, hne_pairs, ↓reduceDIte]
    exact Finset.inf'_le _ hmem
  have h1 : |Q (s, aStar) - QStar (s, aStar)| ≤ ‖Q - QStar‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (Q - QStar) (s, aStar)
  have h2 : |Q (s, πStar s) - QStar (s, πStar s)| ≤ ‖Q - QStar‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (Q - QStar) (s, πStar s)
  have hle : Q (s, πStar s) ≤ Q (s, aStar) := isGreedyAction_iff.mp hgreedy (πStar s)
  rw [abs_le] at h1 h2
  linarith

end UniqueOptimalPolicy

/-! ### 4. Canonical Two-Sided Gaussian Bandit MDP -/

section TwoSidedBanditMDP

/-- State space of the episodic two-sided bandit MDP:
start state `s0`, left pre-terminal state `s1`, right pre-terminal state `s2`, and absorbing
`terminal` state. -/
inductive BanditState : Type
  | s0
  | s1
  | s2
  | terminal
  deriving DecidableEq

/-- Finite enumeration of `BanditState`. -/
instance instFintypeBanditState : Fintype BanditState where
  elems := {.s0, .s1, .s2, .terminal}
  complete x := by cases x <;> simp

/-- Discrete measurable space on `BanditState`. -/
instance instMeasurableSpaceBanditState : MeasurableSpace BanditState := ⊤

/-- Discrete measurable singletons on `BanditState`. -/
instance instDiscreteMeasurableSpaceBanditState : DiscreteMeasurableSpace BanditState :=
  ⟨fun _ ↦ trivial⟩

/-- Root choice at `s0` in the two-sided bandit MDP (`"left"`, `"right"`, or `"down"`). -/
inductive BanditRootAction : Type
  | left
  | right
  | down
  deriving DecidableEq

/-- Finite enumeration of `BanditRootAction`. -/
instance instFintypeBanditRootAction : Fintype BanditRootAction where
  elems := {.left, .right, .down}
  complete x := by cases x <;> simp

/-- Default root action `left`. -/
instance instInhabitedBanditRootAction : Inhabited BanditRootAction := ⟨.left⟩

/-- Joint action tuple `(rootChoice, leftArm, rightArm)` indexing the `3` root choices at `s0`,
`k₁` Gaussian arms at `s1`, and `k₂` Gaussian arms at `s2`. -/
abbrev BanditAction (k₁ k₂ : ℕ) : Type := BanditRootAction × Fin k₁ × Fin k₂

/-- Canonical `"left"` action at `s0` when `k₁, k₂ ≥ 1`. -/
def banditLeftAction {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] : BanditAction k₁ k₂ :=
  (.left, 0, 0)

/-- Canonical `"right"` action at `s0` when `k₁, k₂ ≥ 1`. -/
def banditRightAction {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] : BanditAction k₁ k₂ :=
  (.right, 0, 0)

/-- Canonical `"down"` action at `s0` when `k₁, k₂ ≥ 1`. -/
def banditDownAction {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] : BanditAction k₁ k₂ :=
  (.down, 0, 0)

/-- Canonical `i`-th arm action at `s1`. -/
def banditLeftArm {k₁ k₂ : ℕ} [NeZero k₂] (i : Fin k₁) : BanditAction k₁ k₂ :=
  (.left, i, 0)

/-- Definitional unfolding of `banditLeftArm`. -/
lemma banditLeftArm_def {k₁ k₂ : ℕ} [NeZero k₂] (i : Fin k₁) :
    banditLeftArm (k₁ := k₁) (k₂ := k₂) i = (.left, i, 0) := by rw [banditLeftArm]

/-- Canonical `j`-th arm action at `s2`. -/
def banditRightArm {k₁ k₂ : ℕ} [NeZero k₁] (j : Fin k₂) : BanditAction k₁ k₂ :=
  (.right, 0, j)

/-- Definitional unfolding of `banditRightArm`. -/
lemma banditRightArm_def {k₁ k₂ : ℕ} [NeZero k₁] (j : Fin k₂) :
    banditRightArm (k₁ := k₁) (k₂ := k₂) j = (.right, 0, j) := by rw [banditRightArm]

/-- Joint reward-state kernel of the two-sided Gaussian bandit MDP (`main.tex:224-275, 784-836`):
at `s0`, `"left"` transitions to `(0, s1)`, `"right"` to `(0, s2)`, and `"down"` to `(0, terminal)`;
at `s1` each of the `k₁` arms yields reward `𝒩(μ₁, σ₁²)` and transitions to `terminal`; at `s2`
each of the `k₂` arms yields reward `𝒩(μ₂, σ₂²)` and transitions to `terminal`; `terminal` absorbs
with reward `0`. -/
def twoSidedBanditKernel {k₁ k₂ : ℕ} (μ₁ σ₁ μ₂ σ₂ : ℝ) :
    BanditState → BanditAction k₁ k₂ → Measure (ℝ × BanditState)
  | .s0, (.left, _, _) => Measure.dirac (0, .s1)
  | .s0, (.right, _, _) => Measure.dirac (0, .s2)
  | .s0, (.down, _, _) => Measure.dirac (0, .terminal)
  | .s1, _ => (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩).prod (Measure.dirac .terminal)
  | .s2, _ => (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩).prod (Measure.dirac .terminal)
  | .terminal, _ => Measure.dirac (0, .terminal)

/-- Evaluation of `twoSidedBanditKernel` at state `s1`. -/
lemma twoSidedBanditKernel_s1 {k₁ k₂ : ℕ} (μ₁ σ₁ μ₂ σ₂ : ℝ) (a : BanditAction k₁ k₂) :
    twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂ .s1 a =
      (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩).prod (Measure.dirac .terminal) := by
  simp only [twoSidedBanditKernel]

/-- Evaluation of `twoSidedBanditKernel` at state `s2`. -/
lemma twoSidedBanditKernel_s2 {k₁ k₂ : ℕ} (μ₁ σ₁ μ₂ σ₂ : ℝ) (a : BanditAction k₁ k₂) :
    twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂ .s2 a =
      (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩).prod (Measure.dirac .terminal) := by
  simp only [twoSidedBanditKernel]

/-- Every transition kernel of `twoSidedBanditKernel` is a probability measure. -/
instance instIsProbabilityMeasureTwoSidedBanditKernel {k₁ k₂ : ℕ} (μ₁ σ₁ μ₂ σ₂ : ℝ)
    (s : BanditState) (a : BanditAction k₁ k₂) :
    IsProbabilityMeasure (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂ s a) := by
  have := instIsProbabilityMeasureGaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  have := instIsProbabilityMeasureGaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  rcases s with _ | _ | _ | _
  · rcases a with ⟨_ | _ | _, _, _⟩ <;> simp only [twoSidedBanditKernel] <;> infer_instance
  · simp only [twoSidedBanditKernel]; infer_instance
  · simp only [twoSidedBanditKernel]; infer_instance
  · simp only [twoSidedBanditKernel]; infer_instance

private lemma integral_fst_gaussian_prod_dirac (m : ℝ) (v : ℝ≥0) (s' : BanditState) :
    ∫ rs : ℝ × BanditState, rs.1 ∂((gaussianReal m v).prod (Measure.dirac s')) = m := by
  have h1 := integral_map (μ := (gaussianReal m v).prod (Measure.dirac s'))
    measurable_fst.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
  have hmap : ((gaussianReal m v).prod (Measure.dirac s')).map Prod.fst = gaussianReal m v := by
    simp [Measure.map_fst_prod]
  rw [hmap, integral_id_gaussianReal] at h1
  exact h1.symm

@[simp]
lemma meanReward_twoSidedBanditKernel_s0 {k₁ k₂ : ℕ} (μ₁ σ₁ μ₂ σ₂ : ℝ)
    (a : BanditAction k₁ k₂) :
    meanReward (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂) .s0 a = 0 := by
  rcases a with ⟨_ | _ | _, _, _⟩ <;> simp [meanReward, twoSidedBanditKernel]

@[simp]
lemma meanReward_twoSidedBanditKernel_s1 {k₁ k₂ : ℕ} (μ₁ σ₁ μ₂ σ₂ : ℝ)
    (a : BanditAction k₁ k₂) :
    meanReward (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂) .s1 a = μ₁ :=
  integral_fst_gaussian_prod_dirac μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ .terminal

@[simp]
lemma meanReward_twoSidedBanditKernel_s2 {k₁ k₂ : ℕ} (μ₁ σ₁ μ₂ σ₂ : ℝ)
    (a : BanditAction k₁ k₂) :
    meanReward (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂) .s2 a = μ₂ :=
  integral_fst_gaussian_prod_dirac μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ .terminal

@[simp]
lemma meanReward_twoSidedBanditKernel_terminal {k₁ k₂ : ℕ} (μ₁ σ₁ μ₂ σ₂ : ℝ)
    (a : BanditAction k₁ k₂) :
    meanReward (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂) .terminal a = 0 := by
  simp [meanReward, twoSidedBanditKernel]

private lemma stateTransProb_dirac_zero {k₁ k₂ : ℕ} (μ₁ σ₁ μ₂ σ₂ : ℝ)
    {s target s' : BanditState} {a : BanditAction k₁ k₂}
    (hk : twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂ s a = Measure.dirac (0, target)) :
    stateTransProb (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂) s a s' = if target = s' then 1 else 0 := by
  rw [stateTransProb, hk, measureReal_def,
    Measure.dirac_apply' _ (MeasurableSet.univ.prod (measurableSet_singleton s'))]
  by_cases h : target = s' <;> simp [h]

private lemma stateTransProb_gaussian_prod_terminal (m : ℝ) (v : ℝ≥0) (s' : BanditState) :
    ((gaussianReal m v).prod (Measure.dirac BanditState.terminal)).real
      (Set.univ ×ˢ ({s'} : Set BanditState)) =
      if s' = .terminal then 1 else 0 := by
  rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul,
    Measure.dirac_apply' _ (measurableSet_singleton s')]
  by_cases h : s' = .terminal <;> simp [h]

/-- Closed-form optimal action-value table of the two-sided bandit MDP. -/
def banditOptimalQ {k₁ k₂ : ℕ} (γ μ₁ μ₂ : ℝ) : BanditState × BanditAction k₁ k₂ → ℝ
  | (.s0, (.left, _, _)) => γ * μ₁
  | (.s0, (.right, _, _)) => γ * μ₂
  | (.s0, (.down, _, _)) => 0
  | (.s1, _) => μ₁
  | (.s2, _) => μ₂
  | (.terminal, _) => 0

/-- Exact Bellman-optimal action-value function `Q^*` on `twoSidedBanditKernel`. -/
theorem qStar_twoSidedBanditKernel_eq {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (μ₁ σ₁ μ₂ σ₂ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁ =
      banditOptimalQ γ μ₁ μ₂ := by
  symm
  refine qStar_unique (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁ ?_
  ext ⟨s, a⟩
  rcases s with _ | _ | _ | _
  · rcases a with ⟨_ | _ | _, i₁, i₂⟩
    · rw [qOptBellmanOp_apply, meanReward_twoSidedBanditKernel_s0, zero_add]
      have hsum : ∀ s', stateTransProb (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂) .s0 (.left, i₁, i₂) s' =
          if BanditState.s1 = s' then 1 else 0 :=
        fun s' ↦ stateTransProb_dirac_zero μ₁ σ₁ μ₂ σ₂ rfl
      simp [hsum, banditOptimalQ]
    · rw [qOptBellmanOp_apply, meanReward_twoSidedBanditKernel_s0, zero_add]
      have hsum : ∀ s', stateTransProb (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂) .s0 (.right, i₁, i₂) s' =
          if BanditState.s2 = s' then 1 else 0 :=
        fun s' ↦ stateTransProb_dirac_zero μ₁ σ₁ μ₂ σ₂ rfl
      simp [hsum, banditOptimalQ]
    · rw [qOptBellmanOp_apply, meanReward_twoSidedBanditKernel_s0, zero_add]
      have hsum : ∀ s', stateTransProb (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂) .s0 (.down, i₁, i₂) s' =
          if BanditState.terminal = s' then 1 else 0 :=
        fun s' ↦ stateTransProb_dirac_zero μ₁ σ₁ μ₂ σ₂ rfl
      simp [hsum, banditOptimalQ]
  · rw [qOptBellmanOp_apply, meanReward_twoSidedBanditKernel_s1]
    have hsum : ∀ s', stateTransProb (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂) .s1 a s' =
        if s' = .terminal then 1 else 0 :=
      fun s' ↦ stateTransProb_gaussian_prod_terminal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ s'
    simp [hsum, banditOptimalQ]
  · rw [qOptBellmanOp_apply, meanReward_twoSidedBanditKernel_s2]
    have hsum : ∀ s', stateTransProb (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂) .s2 a s' =
        if s' = .terminal then 1 else 0 :=
      fun s' ↦ stateTransProb_gaussian_prod_terminal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ s'
    simp [hsum, banditOptimalQ]
  · rw [qOptBellmanOp_apply, meanReward_twoSidedBanditKernel_terminal, zero_add]
    have hsum : ∀ s', stateTransProb (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂) .terminal a s' =
        if BanditState.terminal = s' then 1 else 0 :=
      fun s' ↦ stateTransProb_dirac_zero μ₁ σ₁ μ₂ σ₂ rfl
    simp [hsum, banditOptimalQ]

@[simp]
theorem qStar_twoSidedBanditKernel_s0_left {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (μ₁ σ₁ μ₂ σ₂ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (i₁ : Fin k₁) (i₂ : Fin k₂) :
    qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁
      (.s0, (.left, i₁, i₂)) = γ * μ₁ := by
  rw [qStar_twoSidedBanditKernel_eq]; rfl

@[simp]
theorem qStar_twoSidedBanditKernel_s0_right {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (μ₁ σ₁ μ₂ σ₂ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (i₁ : Fin k₁) (i₂ : Fin k₂) :
    qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁
      (.s0, (.right, i₁, i₂)) = γ * μ₂ := by
  rw [qStar_twoSidedBanditKernel_eq]; rfl

@[simp]
theorem qStar_twoSidedBanditKernel_s0_down {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (μ₁ σ₁ μ₂ σ₂ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (i₁ : Fin k₁) (i₂ : Fin k₂) :
    qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁
      (.s0, (.down, i₁, i₂)) = 0 := by
  rw [qStar_twoSidedBanditKernel_eq]; rfl

@[simp]
theorem qStar_twoSidedBanditKernel_s1 {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (μ₁ σ₁ μ₂ σ₂ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a : BanditAction k₁ k₂) :
    qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁ (.s1, a) = μ₁ := by
  rw [qStar_twoSidedBanditKernel_eq]; rfl

@[simp]
theorem qStar_twoSidedBanditKernel_s2 {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (μ₁ σ₁ μ₂ σ₂ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a : BanditAction k₁ k₂) :
    qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁ (.s2, a) = μ₂ := by
  rw [qStar_twoSidedBanditKernel_eq]; rfl

@[simp]
theorem qStar_twoSidedBanditKernel_terminal {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (μ₁ σ₁ μ₂ σ₂ : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a : BanditAction k₁ k₂) :
    qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁ (.terminal, a) = 0 := by
  rw [qStar_twoSidedBanditKernel_eq]; rfl

end TwoSidedBanditMDP

end Papers.arxiv_2506_19478
