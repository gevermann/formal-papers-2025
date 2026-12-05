module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Hongxu Chen, Jiacai Liu, Ke Wei,
   "Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
   Data", arXiv:2512.24056 (v1), https://arxiv.org/abs/2512.24056v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_24056/README.md.
-/

public import Papers.arxiv_2512_24056.ExpectedAdaptive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Batch Q-Learning as Adaptive-Step Expected TD-PMD

Formalizes Section 3.2.1 (and explicit Bregman divergence upper bounds from Sections 3.1–3.2) of
*Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
Data* (`arXiv:2512.24056v1`) under standard Lean axioms:

## Main declarations

- **Explicit Bregman divergence bounds**:
  `bregmanDiv_euclideanMirrorMap_le_one`, `maxBregmanDiv_euclideanMirrorMap_le_one`,
  `bregmanDiv_negEntropyMirrorMap_le_log_inv`, `maxBregmanDiv_negEntropyMirrorMap_le_log_inv`,
  `maxBregmanDiv_negEntropyMirrorMap_uniform_le_log_card`.
- **Greedy action set & action-value gap**:
  `greedyActionSet`, `isGreedyPolicy_iff_eq_zero_of_notMem_greedyActionSet`, `actionValueGap`,
  `actionValueGap_pos`, `actionValueGap_eq_top_iff`, `invActionValueGap`.
- **Finite-step equivalence of Expected TD-PMD and Batch Q-learning**:
  `policyMirrorStep_euclidean_eq_zero_of_stepsize`,
  `isGreedyPolicy_policyMirrorStep_euclidean_of_stepsize`,
  `expectedCriticStep_policyMirrorStep_euclidean_eq_batchQCriticStep_of_stepsize`,
  `expectedAdaptivePi_isGreedyPolicy_of_stepsize`, `expectedAdaptiveQ_eq_batchQQ_of_stepsize`,
  `expectedAdaptiveState_eq_batchQState_of_stepsize`,
  `expectedAdaptiveTracePMF_eq_batchQTracePMF`,
  `map_expectedAdaptiveQ_eq_map_batchQQ_of_stepsize`.
- **Last-iterate convergence of Batch Q-learning & greedy policy error amplification**:
  `batch_q_learning_convergence`, `batch_q_learning_convergence_inv_card`,
  `norm_optQ_sub_policyQ_le_of_isGreedyPolicy`, `batch_q_learning_greedyPolicy_convergence`.

## Source correspondence

- `manuscript.tex`:
  - Remark `\label{rem:Expected-TD-AC-PMD:constant-step-size}` & Section 3.2 Bregman bounds
    (lines 704, 853–855, 945): `bregmanDiv_euclideanMirrorMap_le_one`,
    `maxBregmanDiv_euclideanMirrorMap_le_one`, `maxBregmanDiv_negEntropyMirrorMap_le_log_inv`,
    `maxBregmanDiv_negEntropyMirrorMap_uniform_le_log_card`.
  - Eq. `\label{eq:Qlearning-stepsize}` & Proposition
    `\label{pro:Expected-TD-AC-PMD:equivalence}`: `greedyActionSet`, `actionValueGap`,
    `invActionValueGap`, `policyMirrorStep_euclidean_eq_zero_of_stepsize`,
    `isGreedyPolicy_policyMirrorStep_euclidean_of_stepsize`,
    `expectedAdaptivePi_isGreedyPolicy_of_stepsize`, `expectedAdaptiveQ_eq_batchQQ_of_stepsize`,
    `expectedAdaptiveTracePMF_eq_batchQTracePMF`,
    `map_expectedAdaptiveQ_eq_map_batchQQ_of_stepsize`.
  - Corollary `\label{cor:batch-Q-learning}` & greedy error-amplification remark (lines 936–954):
    `batch_q_learning_convergence`, `batch_q_learning_convergence_inv_card`,
    `norm_optQ_sub_policyQ_le_of_isGreedyPolicy`, `batch_q_learning_greedyPolicy_convergence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators ENNReal Matrix NNReal Topology
open Finset ProbabilityTheory Set

/-! ### 1. Explicit Bregman Divergence Upper Bounds -/

section BregmanUpperBounds

private lemma maxBregmanDiv_eq {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    (mir : MirrorMap A) (π' π : S → PMF A) :
    maxBregmanDiv mir π' π =
      Finset.univ.sup' Finset.univ_nonempty
        (fun s : S ↦ bregmanDiv mir (pmfToVec (π' s)) (pmfToVec (π s))) := rfl

private lemma rintDom_euclideanMirrorMap (A : Type*) [Fintype A] [Nonempty A] :
    (euclideanMirrorMap A).rintDom = Set.univ := rfl

private lemma rintDom_negEntropyMirrorMap (A : Type*) [Fintype A] [Nonempty A] :
    (negEntropyMirrorMap A).rintDom = {p : A → ℝ | ∀ a : A, 0 < p a} := rfl

/-- On the probability simplex $\Delta(\mathcal{A})$, the Bregman divergence of the squared
Euclidean mirror map $h(p) = \frac{1}{2}\|p\|_2^2$ satisfies
$D_h(p \| q) = \frac{1}{2}\|p - q\|_2^2 \le 1$. -/
theorem bregmanDiv_euclideanMirrorMap_le_one {A : Type*} [Fintype A] [Nonempty A]
    {p q : A → ℝ} (hp : p ∈ simplex A) (hq : q ∈ simplex A) :
    bregmanDiv (euclideanMirrorMap A) p q ≤ 1 := by
  rw [bregmanDiv_euclideanMirrorMap]
  have hp_le1 : ∀ a : A, p a ≤ 1 := fun a ↦
    (Finset.single_le_sum (fun b _ ↦ hp.1 b) (Finset.mem_univ a)).trans_eq hp.2
  have hq_le1 : ∀ a : A, q a ≤ 1 := fun a ↦
    (Finset.single_le_sum (fun b _ ↦ hq.1 b) (Finset.mem_univ a)).trans_eq hq.2
  have hterm : ∀ a : A, (p a - q a) ^ 2 ≤ p a + q a := fun a ↦ by
    nlinarith [hp.1 a, hq.1 a, hp_le1 a, hq_le1 a]
  have hsum : ∑ a : A, (p a - q a) ^ 2 ≤ 2 := by
    calc ∑ a : A, (p a - q a) ^ 2
        ≤ ∑ a : A, (p a + q a) := Finset.sum_le_sum fun a _ ↦ hterm a
      _ = ∑ a : A, p a + ∑ a : A, q a := Finset.sum_add_distrib
      _ = 2 := by rw [hp.2, hq.2]; norm_num
  linarith

/-- For the squared Euclidean mirror map $h(p) = \frac{1}{2}\|p\|_2^2$, any two policies
$\pi', \pi : S \to \mathrm{PMF}(A)$ satisfy $\|D^{\pi'}_{\pi}\|_\infty \le 1$. -/
theorem maxBregmanDiv_euclideanMirrorMap_le_one {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (π' π : S → PMF A) :
    maxBregmanDiv (euclideanMirrorMap A) π' π ≤ 1 := by
  rw [maxBregmanDiv_eq]
  exact Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦
    bregmanDiv_euclideanMirrorMap_le_one (pmfToVec_mem_simplex (π' s))
      (pmfToVec_mem_simplex (π s))

/-- On the probability simplex $\Delta(\mathcal{A})$, if $q \in \Delta(\mathcal{A})$ is bounded
below entrywise by $c > 0$, then the negative-entropy Bregman divergence (KL divergence) satisfies
$D_h(p \| q) \le \log(c^{-1})$. -/
theorem bregmanDiv_negEntropyMirrorMap_le_log_inv {A : Type*} [Fintype A] [Nonempty A]
    {p q : A → ℝ} (hp : p ∈ simplex A) (hq : q ∈ simplex A) {c : ℝ} (hc : 0 < c)
    (hqc : ∀ a : A, c ≤ q a) :
    bregmanDiv (negEntropyMirrorMap A) p q ≤ Real.log c⁻¹ := by
  have hq_pos : ∀ a : A, 0 < q a := fun a ↦ hc.trans_le (hqc a)
  have hq_rint : q ∈ (negEntropyMirrorMap A).rintDom ∩ simplex A := by
    rw [rintDom_negEntropyMirrorMap]
    exact ⟨hq_pos, hq⟩
  rw [bregmanDiv_negEntropyMirrorMap hp hq_rint]
  have hp_le1 : ∀ a : A, p a ≤ 1 := fun a ↦
    (Finset.single_le_sum (fun b _ ↦ hp.1 b) (Finset.mem_univ a)).trans_eq hp.2
  have hterm : ∀ a : A, p a * Real.log (p a / q a) ≤ p a * Real.log c⁻¹ := by
    intro a
    rcases (hp.1 a).eq_or_lt with hpa0 | hpa_pos
    · rw [← hpa0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hpa_pos.le
      refine Real.log_le_log (div_pos hpa_pos (hq_pos a)) ?_
      calc p a / q a
          ≤ 1 / q a := div_le_div_of_nonneg_right (hp_le1 a) (hq_pos a).le
        _ ≤ 1 / c := one_div_le_one_div_of_le hc (hqc a)
        _ = c⁻¹ := one_div c
  calc ∑ a : A, p a * Real.log (p a / q a)
      ≤ ∑ a : A, p a * Real.log c⁻¹ := Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (∑ a : A, p a) * Real.log c⁻¹ := (Finset.sum_mul ..).symm
    _ = Real.log c⁻¹ := by rw [hp.2, one_mul]

/-- For the negative-entropy mirror map $h(p) = \sum_{a \in \mathcal{A}} p(a) \log p(a)$, any
policy $\pi$ with strictly positive action probabilities (`HasBehaviorExploration π`) satisfies
$\|D^{\pi'}_{\pi}\|_\infty \le \log((\min_{s,a} \pi(a \mid s))^{-1})$. -/
theorem maxBregmanDiv_negEntropyMirrorMap_le_log_inv {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (π' : S → PMF A) {π : S → PMF A}
    (hπ : HasBehaviorExploration π) :
    maxBregmanDiv (negEntropyMirrorMap A) π' π ≤ Real.log (minBehaviorProb π)⁻¹ := by
  rw [maxBregmanDiv_eq]
  refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
  exact bregmanDiv_negEntropyMirrorMap_le_log_inv (pmfToVec_mem_simplex (π' s))
    (pmfToVec_mem_simplex (π s)) hπ.minBehaviorProb_pos (fun a ↦ minBehaviorProb_le π s a)

private lemma uniformPMF_toReal {A : Type*} [Fintype A] [Nonempty A] (a : A) :
    (uniformPMF A a).toReal = (Fintype.card A : ℝ)⁻¹ := by
  classical
  have h1 := expVal_uniformPMF (α := A) (fun x ↦ if x = a then (1 : ℝ) else 0)
  rw [expVal_eq_fintype_sum] at h1
  have hL : (∑ x : A, (uniformPMF A x).toReal * (if x = a then (1 : ℝ) else 0)) =
      (uniformPMF A a).toReal := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hR : (∑ x : A, if x = a then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hL, hR, mul_one] at h1
  exact h1

/-- For the negative-entropy mirror map against the uniform policy $\pi_0(\cdot \mid s) =
\mathrm{Unif}(\mathcal{A})$, any policy $\pi'$ satisfies
$\|D^{\pi'}_{\pi_0}\|_\infty \le \log |\mathcal{A}|$. -/
theorem maxBregmanDiv_negEntropyMirrorMap_uniform_le_log_card {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] (π' : S → PMF A) :
    maxBregmanDiv (negEntropyMirrorMap A) π' (fun _ ↦ uniformPMF A) ≤
      Real.log (Fintype.card A) := by
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : HasBehaviorExploration (fun _ : S ↦ uniformPMF A) := by
    intro _ a
    rw [uniformPMF_toReal a]
    exact inv_pos.mpr hcard
  have hmin : minBehaviorProb (fun _ : S ↦ uniformPMF A) = (Fintype.card A : ℝ)⁻¹ := by
    rw [minBehaviorProb_def]
    refine le_antisymm ?_ ?_
    · obtain ⟨s₀⟩ := ‹Nonempty S›
      obtain ⟨a₀⟩ := ‹Nonempty A›
      exact (Finset.inf'_le (fun sa : S × A ↦ (uniformPMF A sa.2).toReal)
        (Finset.mem_univ (s₀, a₀))).trans_eq (uniformPMF_toReal a₀)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun sa _ ↦ ?_
      rw [uniformPMF_toReal sa.2]
  calc maxBregmanDiv (negEntropyMirrorMap A) π' (fun _ ↦ uniformPMF A)
      ≤ Real.log (minBehaviorProb (fun _ ↦ uniformPMF A))⁻¹ :=
        maxBregmanDiv_negEntropyMirrorMap_le_log_inv π' hexp
    _ = Real.log (Fintype.card A) := by rw [hmin, inv_inv]

end BregmanUpperBounds

/-! ### 2. Greedy Action Set and Action-Value Gap -/

section GreedyActionSetAndGap

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- Set of greedy actions $\mathcal{A}_s(Q) := \arg\max_{a \in \mathcal{A}} Q(s, a)$ attaining the
maximum action value at state $s$. -/
noncomputable def greedyActionSet (Q : S × A → ℝ) (s : S) : Finset A :=
  @Finset.filter A
    (fun a ↦ Q (s, a) = Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q (s, b)))
    (Classical.decPred _) Finset.univ

lemma greedyActionSet_def (Q : S × A → ℝ) (s : S) :
    greedyActionSet Q s =
      @Finset.filter A
        (fun a ↦ Q (s, a) = Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q (s, b)))
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_greedyActionSet_iff {Q : S × A → ℝ} {s : S} {a : A} :
    a ∈ greedyActionSet Q s ↔
      Q (s, a) = Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q (s, b)) := by
  rw [greedyActionSet_def, @Finset.mem_filter]
  simp

/-- The greedy action set $\arg\max_{a \in \mathcal{A}} Q(s, a)$ is nonempty at every state $s$. -/
lemma nonempty_greedyActionSet (Q : S × A → ℝ) (s : S) :
    (greedyActionSet Q s).Nonempty := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b : A ↦ Q (s, b))
  exact ⟨a₀, mem_greedyActionSet_iff.mpr ha₀.symm⟩

/-- A policy $\pi$ is greedy with respect to $Q$ if and only if $\pi(a \mid s) = 0$ for every
state $s$ and every suboptimal action $a \notin \arg\max_{b \in \mathcal{A}} Q(s, b)$. -/
theorem isGreedyPolicy_iff_eq_zero_of_notMem_greedyActionSet (Q : S × A → ℝ) (π : S → PMF A) :
    IsGreedyPolicy Q π ↔ ∀ s : S, ∀ a ∉ greedyActionSet Q s, π s a = 0 := by
  rw [isGreedyPolicy_iff]
  constructor
  · intro h s a ha
    have hM := h s
    let M_s := Finset.univ.sup' Finset.univ_nonempty (fun b : A ↦ Q (s, b))
    have hsum_zero : ∑ b : A, (π s b).toReal * (M_s - Q (s, b)) = 0 := by
      calc ∑ b : A, (π s b).toReal * (M_s - Q (s, b))
          = (∑ b : A, (π s b).toReal) * M_s - ∑ b : A, (π s b).toReal * Q (s, b) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
        _ = 1 * M_s - M_s := by rw [PMF.sum_toReal_eq_one, hM]
        _ = 0 := by ring
    have hnn : ∀ b ∈ (Finset.univ : Finset A), 0 ≤ (π s b).toReal * (M_s - Q (s, b)) := by
      intro b _
      refine mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr ?_)
      exact Finset.le_sup' (fun c : A ↦ Q (s, c)) (Finset.mem_univ b)
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero a (Finset.mem_univ a)
    have hne_M : M_s - Q (s, a) ≠ 0 := by
      intro hsub
      exact ha (mem_greedyActionSet_iff.mpr (sub_eq_zero.mp hsub).symm)
    have htoReal_zero : (π s a).toReal = 0 :=
      (mul_eq_zero.mp hterm_zero).resolve_right hne_M
    exact ((ENNReal.toReal_eq_zero_iff (π s a)).mp htoReal_zero).resolve_right
      (PMF.apply_ne_top (π s) a)
  · intro h s
    let M_s := Finset.univ.sup' Finset.univ_nonempty (fun b : A ↦ Q (s, b))
    have hterm : ∀ a : A, (π s a).toReal * Q (s, a) = (π s a).toReal * M_s := by
      intro a
      by_cases ha : a ∈ greedyActionSet Q s
      · rw [mem_greedyActionSet_iff.mp ha]
      · rw [h s a ha, ENNReal.toReal_zero, zero_mul, zero_mul]
    calc ∑ a : A, (π s a).toReal * Q (s, a)
        = ∑ a : A, (π s a).toReal * M_s := Finset.sum_congr rfl fun a _ ↦ hterm a
      _ = (∑ a : A, (π s a).toReal) * M_s := (Finset.sum_mul ..).symm
      _ = M_s := by rw [PMF.sum_toReal_eq_one, one_mul]

variable [DecidableEq A]

/-- Extended-real action-value gap $\Delta_s(Q) \in (0, +\infty]$ at state $s$: equal to
$\max_{a \in \mathcal{A}} Q(s, a) - \max_{a' \notin \mathcal{A}_s(Q)} Q(s, a')$ when
$\mathcal{A}_s(Q) \neq \mathcal{A}$, and $+\infty$ (`⊤`) when $\mathcal{A}_s(Q) = \mathcal{A}$. -/
noncomputable def actionValueGap (Q : S × A → ℝ) (s : S) : ℝ≥0∞ :=
  if h : (Finset.univ \ greedyActionSet Q s).Nonempty then
    ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) -
      (Finset.univ \ greedyActionSet Q s).sup' h (fun a' ↦ Q (s, a')))
  else ⊤

lemma actionValueGap_def (Q : S × A → ℝ) (s : S) :
    actionValueGap Q s =
      if h : (Finset.univ \ greedyActionSet Q s).Nonempty then
        ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) -
          (Finset.univ \ greedyActionSet Q s).sup' h (fun a' ↦ Q (s, a')))
      else ⊤ := by rfl

private lemma sdiff_greedyActionSet_sub_pos {Q : S × A → ℝ} {s : S}
    (h : (Finset.univ \ greedyActionSet Q s).Nonempty) :
    0 < Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) -
      (Finset.univ \ greedyActionSet Q s).sup' h (fun a' ↦ Q (s, a')) := by
  rw [sub_pos, Finset.sup'_lt_iff]
  intro a' ha'
  have hnot : a' ∉ greedyActionSet Q s := (Finset.mem_sdiff.mp ha').2
  have hne : Q (s, a') ≠ Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q (s, b)) :=
    fun heq ↦ hnot (mem_greedyActionSet_iff.mpr heq)
  exact lt_of_le_of_ne (Finset.le_sup' (fun b ↦ Q (s, b)) (Finset.mem_univ a')) hne

/-- The action-value gap $\Delta_s(Q)$ is strictly positive at every state $s$. -/
theorem actionValueGap_pos (Q : S × A → ℝ) (s : S) : 0 < actionValueGap Q s := by
  rw [actionValueGap_def]
  split_ifs with h
  · exact ENNReal.ofReal_pos.mpr (sdiff_greedyActionSet_sub_pos h)
  · exact ENNReal.zero_lt_top

/-- The action-value gap $\Delta_s(Q)$ equals $\top$ if and only if every action in $\mathcal{A}$
is greedy at state $s$. -/
theorem actionValueGap_eq_top_iff (Q : S × A → ℝ) (s : S) :
    actionValueGap Q s = ⊤ ↔ greedyActionSet Q s = Finset.univ := by
  rw [actionValueGap_def]
  split_ifs with h
  · constructor
    · intro htop
      exact absurd htop ENNReal.ofReal_ne_top
    · intro huniv
      rw [huniv, Finset.sdiff_self] at h
      exact absurd h Finset.not_nonempty_empty
  · simp only [true_iff]
    have hemp : Finset.univ \ greedyActionSet Q s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    exact Finset.Subset.antisymm (Finset.subset_univ _)
      (Finset.sdiff_eq_empty_iff_subset.mp hemp)

/-- Real-valued reciprocal action-value gap $(\Delta_s(Q))^{-1} \in [0, +\infty)$, equal to $0$
when $\mathcal{A}_s(Q) = \mathcal{A}$ ($\Delta_s(Q) = +\infty$). -/
noncomputable def invActionValueGap (Q : S × A → ℝ) (s : S) : ℝ :=
  ((actionValueGap Q s)⁻¹).toReal

lemma invActionValueGap_def (Q : S × A → ℝ) (s : S) :
    invActionValueGap Q s = ((actionValueGap Q s)⁻¹).toReal := by rfl

/-- The reciprocal action-value gap $(\Delta_s(Q))^{-1}$ is always nonnegative. -/
lemma invActionValueGap_nonneg (Q : S × A → ℝ) (s : S) : 0 ≤ invActionValueGap Q s := by
  rw [invActionValueGap_def]
  exact ENNReal.toReal_nonneg

/-- When all actions at state $s$ are greedy ($\mathcal{A}_s(Q) = \mathcal{A}$), the reciprocal
action-value gap vanishes: $(\Delta_s(Q))^{-1} = 0$. -/
lemma invActionValueGap_of_eq_univ {Q : S × A → ℝ} {s : S}
    (h : greedyActionSet Q s = Finset.univ) :
    invActionValueGap Q s = 0 := by
  rw [invActionValueGap_def, (actionValueGap_eq_top_iff Q s).mpr h, ENNReal.inv_top,
    ENNReal.toReal_zero]

/-- When $\mathcal{A} \setminus \mathcal{A}_s(Q)$ is nonempty, $(\Delta_s(Q))^{-1}$ equals the
real reciprocal $(\max_a Q(s, a) - \max_{a' \notin \mathcal{A}_s(Q)} Q(s, a'))^{-1}$. -/
lemma invActionValueGap_of_sdiff_nonempty {Q : S × A → ℝ} {s : S}
    (h : (Finset.univ \ greedyActionSet Q s).Nonempty) :
    invActionValueGap Q s =
      (Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q (s, a)) -
        (Finset.univ \ greedyActionSet Q s).sup' h (fun a' ↦ Q (s, a')))⁻¹ := by
  have hpos := sdiff_greedyActionSet_sub_pos h
  rw [invActionValueGap_def, actionValueGap_def]
  simp only [h, ↓reduceDIte, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le]

end GreedyActionSetAndGap

/-! ### 3. Equivalence of Euclidean Expected TD-PMD and Batch Q-Learning -/

section BatchQEquivalence

/-- Statewise finite-step projection threshold: for the squared Euclidean mirror map
$h(p) = \frac{1}{2}\|p\|_2^2$, if $\eta \ge 2 (\Delta_s(Q))^{-1}$ at state $s$, then the PMD
policy update assigns zero probability to every suboptimal action $a' \notin \mathcal{A}_s(Q)$. -/
theorem policyMirrorStep_euclidean_eq_zero_of_notMem_greedyActionSet_of_le
    {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {Q : S × A → ℝ} (π : S → PMF A) {s : S} {η : ℝ}
    (hη : 2 * invActionValueGap Q s ≤ η) {a' : A} (ha' : a' ∉ greedyActionSet Q s) :
    policyMirrorStep (euclideanMirrorMap A) η Q π s a' = 0 := by
  let B_set : Finset A := greedyActionSet Q s
  let C_set : Finset A := Finset.univ \ B_set
  have ha'C : a' ∈ C_set := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a', ha'⟩
  have hB : B_set.Nonempty := nonempty_greedyActionSet Q s
  have hC : C_set.Nonempty := ⟨a', ha'C⟩
  have hdisj : Disjoint B_set C_set := disjoint_sdiff_self_right
  have hunion : B_set ∪ C_set = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ B_set)
  let p : A → ℝ := pmfToVec (π s) + η • (fun b ↦ Q (s, b))
  have hproj_zero : ∀ c ∈ C_set, simplexProj p c = 0 := by
    rw [simplexProj_eq_zero_on_compl_iff B_set C_set hB hC hdisj hunion p]
    obtain ⟨a₀, ha₀B⟩ := hB
    obtain ⟨c₀, hc₀C, hc₀_eq⟩ := Finset.exists_mem_eq_sup' hC p
    let Δ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q (s, b)) -
      C_set.sup' hC (fun b ↦ Q (s, b))
    have hΔ_pos : 0 < Δ := sdiff_greedyActionSet_sub_pos hC
    have hinv : invActionValueGap Q s = Δ⁻¹ := invActionValueGap_of_sdiff_nonempty hC
    have hη_nn : 0 ≤ η := by
      have : 0 ≤ 2 * Δ⁻¹ := mul_nonneg zero_le_two (inv_nonneg.mpr hΔ_pos.le)
      linarith [hinv]
    have hQ_a₀ : Q (s, a₀) = Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q (s, b)) :=
      mem_greedyActionSet_iff.mp ha₀B
    have hQ_c₀ : Q (s, c₀) ≤ C_set.sup' hC (fun b ↦ Q (s, b)) :=
      Finset.le_sup' (fun b ↦ Q (s, b)) hc₀C
    have hQ_diff : Δ ≤ Q (s, a₀) - Q (s, c₀) := by
      dsimp only [Δ]
      linarith
    have hηQ : 2 ≤ η * (Q (s, a₀) - Q (s, c₀)) := by
      calc (2 : ℝ) = (2 * Δ⁻¹) * Δ := by field_simp [hΔ_pos.ne']
        _ ≤ η * Δ := by
            rw [← hinv]
            exact mul_le_mul_of_nonneg_right hη hΔ_pos.le
        _ ≤ η * (Q (s, a₀) - Q (s, c₀)) := mul_le_mul_of_nonneg_left hQ_diff hη_nn
    have hπ_diff : -1 ≤ (π s a₀).toReal - (π s c₀).toReal := by
      linarith [ENNReal.toReal_nonneg (a := π s a₀), pmf_toReal_le_one (π s) c₀]
    have hp_a₀ : 1 ≤ p a₀ - C_set.sup' hC p := by
      rw [hc₀_eq]
      dsimp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pmfToVec_apply]
      linarith
    calc (1 : ℝ) ≤ p a₀ - C_set.sup' hC p := hp_a₀
      _ ≤ max (p a₀ - C_set.sup' hC p) 0 := le_max_left _ _
      _ ≤ ∑ a ∈ B_set, max (p a - C_set.sup' hC p) 0 :=
          Finset.single_le_sum (f := fun a ↦ max (p a - C_set.sup' hC p) 0)
            (fun a _ ↦ le_max_right _ _) ha₀B
  have htoReal : (policyMirrorStep (euclideanMirrorMap A) η Q π s a').toReal = 0 := by
    rw [← pmfToVec_apply, pmfToVec_policyMirrorStep, pmdUpdate_euclidean_eq_simplexProj]
    exact hproj_zero a' ha'C
  exact ((ENNReal.toReal_eq_zero_iff _).mp htoReal).resolve_right (PMF.apply_ne_top _ a')

/-- Under the uniform step-size threshold $\eta \ge 2 \max_{s \in \mathcal{S}} (\Delta_s(Q))^{-1}$,
the Euclidean PMD policy update assigns zero mass to all suboptimal actions across every state. -/
theorem policyMirrorStep_euclidean_eq_zero_of_stepsize
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq A]
    {Q : S × A → ℝ} (π : S → PMF A) {η : ℝ}
    (hη : 2 * Finset.univ.sup' Finset.univ_nonempty (invActionValueGap Q) ≤ η)
    (s : S) {a' : A} (ha' : a' ∉ greedyActionSet Q s) :
    policyMirrorStep (euclideanMirrorMap A) η Q π s a' = 0 := by
  have hs : 2 * invActionValueGap Q s ≤ η := by
    have hle := Finset.le_sup' (invActionValueGap Q) (Finset.mem_univ s)
    linarith
  exact policyMirrorStep_euclidean_eq_zero_of_notMem_greedyActionSet_of_le π hs ha'

/-- Under $\eta \ge 2 \max_{s \in \mathcal{S}} (\Delta_s(Q))^{-1}$, the Euclidean PMD policy update
is greedy with respect to $Q$. -/
theorem isGreedyPolicy_policyMirrorStep_euclidean_of_stepsize
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq A]
    {Q : S × A → ℝ} (π : S → PMF A) {η : ℝ}
    (hη : 2 * Finset.univ.sup' Finset.univ_nonempty (invActionValueGap Q) ≤ η) :
    IsGreedyPolicy Q (policyMirrorStep (euclideanMirrorMap A) η Q π) := by
  rw [isGreedyPolicy_iff_eq_zero_of_notMem_greedyActionSet]
  intro s a' ha'
  exact policyMirrorStep_euclidean_eq_zero_of_stepsize π hη s ha'

private lemma batchQTDError_eq {S A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A) (Q : S × A → ℝ)
    (step : S × A × S) (sa : S × A) :
    batchQTDError M Q step sa =
      if step.1 = sa.1 ∧ step.2.1 = sa.2 then
        M.r step.1 step.2.1 +
          M.γ * Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q (step.2.2, a')) -
          Q (step.1, step.2.1)
      else 0 := rfl

private lemma batchQCriticStep_eq {S A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A) (α : ℝ) {B : ℕ}
    (c : Fin B → ℝ) (Q : S × A → ℝ) (traj : Fin B → S × A × S) (sa : S × A) :
    batchQCriticStep M α c Q traj sa =
      Q sa + α * ∑ t : Fin B, c t * batchQTDError M Q (traj t) sa := rfl

/-- Whenever $\pi^+$ is greedy with respect to $Q$, the Expected TD-PMD critic update coincides
identically with the Batch Q-learning critic update. -/
theorem expectedCriticStep_eq_batchQCriticStep_of_isGreedyPolicy
    {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (α : ℝ) {B : ℕ} (c : Fin B → ℝ) {Q : S × A → ℝ}
    {π_next : S → PMF A} (hGreedy : IsGreedyPolicy Q π_next)
    (traj : Fin B → S × A × S) :
    expectedCriticStep M α c Q π_next traj = batchQCriticStep M α c Q traj := by
  ext sa
  rw [expectedCriticStep_apply, batchQCriticStep_eq]
  congr 2
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  rw [expectedTDError_def, batchQTDError_eq]
  split_ifs
  · rw [hGreedy (traj t).2.2]
  · rfl

/-- Single-step critic equivalence under $\eta \ge 2 \max_{s \in \mathcal{S}} (\Delta_s(Q))^{-1}$:
one step of Expected TD-PMD with $h(p) = \frac{1}{2}\|p\|_2^2$ produces the exact Batch Q-learning
critic update. -/
theorem expectedCriticStep_policyMirrorStep_euclidean_eq_batchQCriticStep_of_stepsize
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (α : ℝ) {B : ℕ} (c : Fin B → ℝ) (Q : S × A → ℝ) (π : S → PMF A)
    {η : ℝ} (hη : 2 * Finset.univ.sup' Finset.univ_nonempty (invActionValueGap Q) ≤ η)
    (traj : Fin B → S × A × S) :
    expectedCriticStep M α c Q (policyMirrorStep (euclideanMirrorMap A) η Q π) traj =
      batchQCriticStep M α c Q traj :=
  expectedCriticStep_eq_batchQCriticStep_of_isGreedyPolicy M α c
    (isGreedyPolicy_policyMirrorStep_euclidean_of_stepsize π hη) traj

private lemma expectedAdaptivePi_step {S A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A) (mir : MirrorMap A)
    (π₀ : S → PMF A) (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ)
    (η_fn : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ) (c : ∀ k, Fin (B k) → ℝ)
    {k : ℕ} (prev : ExpectedTrace S A B k) (traj : Fin (B k) → S × A × S) (sEnd : S) :
    expectedAdaptivePi M mir π₀ s₀ α B η_fn c (.step prev traj sEnd) =
      policyMirrorStep mir (η_fn prev) (expectedAdaptiveQ M mir π₀ s₀ α B η_fn c prev)
        (expectedAdaptivePi M mir π₀ s₀ α B η_fn c prev) := rfl

private lemma expectedAdaptiveQ_step {S A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A) (mir : MirrorMap A)
    (π₀ : S → PMF A) (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ)
    (η_fn : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ) (c : ∀ k, Fin (B k) → ℝ)
    {k : ℕ} (prev : ExpectedTrace S A B k) (traj : Fin (B k) → S × A × S) (sEnd : S) :
    expectedAdaptiveQ M mir π₀ s₀ α B η_fn c (.step prev traj sEnd) =
      expectedCriticStep M (α k) (c k) (expectedAdaptiveQ M mir π₀ s₀ α B η_fn c prev)
        (expectedAdaptivePi M mir π₀ s₀ α B η_fn c (.step prev traj sEnd)) traj := rfl

private lemma batchQQ_step {S A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A) (s₀ : S) (α : ℕ → ℝ)
    (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ)
    {k : ℕ} (prev : ExpectedTrace S A B k) (traj : Fin (B k) → S × A × S) (sEnd : S) :
    batchQQ M s₀ α B c (.step prev traj sEnd) =
      batchQCriticStep M (α k) (c k) (batchQQ M s₀ α B c prev) traj := rfl

private lemma batchQStateOfTrace_eq_pair {S A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A) (s₀ : S) (α : ℕ → ℝ)
    (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) {k : ℕ} (tr : ExpectedTrace S A B k) :
    batchQStateOfTrace M s₀ α B c tr =
      (batchQQ M s₀ α B c tr, batchQCurState M s₀ α B c tr) := rfl

private lemma batchQTracePMF_succ {S A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A) (πb : S → PMF A)
    (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    batchQTracePMF M πb s₀ α B c (k + 1) =
      (batchQTracePMF M πb s₀ α B c k).bind fun prev ↦
        (expectedRollout M πb (batchQCurState M s₀ α B c prev) (B k)).bind fun r ↦
          PMF.pure (.step prev r.1 r.2) := rfl

/-- Along any `ExpectedTrace`, the current Markov chain state $s_0^k$ of adaptive-step Expected
TD-PMD equals that of Batch Q-learning, since both roll out under behavior policy $\pi_b$. -/
theorem expectedAdaptiveCurState_eq_batchQCurState
    {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η_fn : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {k : ℕ} (tr : ExpectedTrace S A B k) :
    expectedAdaptiveCurState M mir π₀ s₀ α B η_fn c tr =
      batchQCurState M s₀ α B c tr := by
  cases tr with
  | init => rfl
  | step _ _ _ => rfl

/-- The execution-trace distribution `expectedAdaptiveTracePMF` of adaptive-step Expected TD-PMD
coincides with `batchQTracePMF` at every iteration $k$, because online sampling depends only on
the behavior policy $\pi_b$ and initial state $s_0$. -/
theorem expectedAdaptiveTracePMF_eq_batchQTracePMF
    {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η_fn : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η_fn c k =
      batchQTracePMF M πb s₀ α B c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [expectedAdaptiveTracePMF_succ, batchQTracePMF_succ, ih]
    congr 1
    funext prev
    rw [expectedAdaptiveCurState_eq_batchQCurState]

/-- Trace-level policy equivalence: along an adaptive-step Expected TD-PMD trace with Euclidean
mirror map $h(p) = \frac{1}{2}\|p\|_2^2$, if every step size satisfies
$\eta_k \ge 2 \max_{s \in \mathcal{S}} (\Delta_{k, s})^{-1}$, then every updated policy
$\pi_{k+1}$ is greedy with respect to $Q^k$. -/
theorem expectedAdaptivePi_isGreedyPolicy_of_stepsize
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η_fn : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ)
    (hStep : ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
      2 * Finset.univ.sup' Finset.univ_nonempty
        (invActionValueGap
          (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c tr)) ≤ η_fn tr)
    {k : ℕ} (prev : ExpectedTrace S A B k) (traj : Fin (B k) → S × A × S) (sEnd : S) :
    IsGreedyPolicy
      (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c prev)
      (expectedAdaptivePi M (euclideanMirrorMap A) π₀ s₀ α B η_fn c (.step prev traj sEnd)) := by
  rw [expectedAdaptivePi_step]
  exact isGreedyPolicy_policyMirrorStep_euclidean_of_stepsize _ (hStep prev)

/-- Trace-level critic equivalence: under
$\eta_k \ge 2 \max_{s \in \mathcal{S}} (\Delta_{k,s})^{-1}$ at every prefix of an adaptive-step
Expected TD-PMD trace with $h(p) = \frac{1}{2}\|p\|_2^2$, the critic iterate $Q^k$ coincides
identically with the Batch Q-learning iterate `batchQQ`. -/
theorem expectedAdaptiveQ_eq_batchQQ_of_stepsize
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η_fn : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ)
    (hStep : ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
      2 * Finset.univ.sup' Finset.univ_nonempty
        (invActionValueGap
          (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c tr)) ≤ η_fn tr) :
    ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
      expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c tr =
        batchQQ M s₀ α B c tr
  | 0, .init => rfl
  | k + 1, .step prev traj sEnd => by
    have ih := expectedAdaptiveQ_eq_batchQQ_of_stepsize M π₀ s₀ α B η_fn c hStep prev
    have hGr := expectedAdaptivePi_isGreedyPolicy_of_stepsize M π₀ s₀ α B η_fn c hStep
      prev traj sEnd
    rw [expectedAdaptiveQ_step, batchQQ_step,
      expectedCriticStep_eq_batchQCriticStep_of_isGreedyPolicy M (α k) (c k) hGr traj, ih]

/-- Joint critic-and-state equivalence of Euclidean Expected TD-PMD and Batch Q-learning along
every trace under $\eta_k \ge 2 \max_{s \in \mathcal{S}} (\Delta_{k, s})^{-1}$. -/
theorem expectedAdaptiveState_eq_batchQState_of_stepsize
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η_fn : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ)
    (hStep : ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
      2 * Finset.univ.sup' Finset.univ_nonempty
        (invActionValueGap
          (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c tr)) ≤ η_fn tr)
    {k : ℕ} (tr : ExpectedTrace S A B k) :
    (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c tr,
      expectedAdaptiveCurState M (euclideanMirrorMap A) π₀ s₀ α B η_fn c tr) =
      batchQStateOfTrace M s₀ α B c tr := by
  rw [batchQStateOfTrace_eq_pair, expectedAdaptiveQ_eq_batchQQ_of_stepsize M π₀ s₀ α B η_fn c
    hStep tr, expectedAdaptiveCurState_eq_batchQCurState]

/-- Pushforward critic-distribution equivalence: under $\eta_k \ge 2 \max_{s} (\Delta_{k,s})^{-1}$,
the probability distribution of the critic iterate $Q^k$ generated by Euclidean Expected TD-PMD
equals that generated by Batch Q-learning at every iteration $k$. -/
theorem map_expectedAdaptiveQ_eq_map_batchQQ_of_stepsize
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η_fn : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ)
    (hStep : ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
      2 * Finset.univ.sup' Finset.univ_nonempty
        (invActionValueGap
          (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c tr)) ≤ η_fn tr)
    (k : ℕ) :
    (expectedAdaptiveTracePMF M (euclideanMirrorMap A) πb π₀ s₀ α B η_fn c k).map
        (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c) =
      (batchQTracePMF M πb s₀ α B c k).map (batchQQ M s₀ α B c) := by
  rw [expectedAdaptiveTracePMF_eq_batchQTracePMF]
  congr 1
  funext tr
  exact expectedAdaptiveQ_eq_batchQQ_of_stepsize M π₀ s₀ α B η_fn c hStep tr

end BatchQEquivalence

/-! ### 4. Last-Iterate Convergence of Batch Q-Learning and Greedy Error Amplification -/

section BatchQConvergence

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
variable [DecidableEq S] [DecidableEq A]

/-- Last-iterate expected $\ell_\infty$ critic error bound for Batch Q-learning with constant
critic step size $\alpha_k = \alpha \in (0, 1]$ and uniform batch weights $c_t^k = 1 / B_k$
(`avgWeight (B k) 1`), proved by embedding Batch Q-learning into Euclidean Expected TD-PMD with
adaptive step sizes $\eta_k = \max(2 \max_s \Delta_{k,s}^{-1}, \eta)$ and letting $\eta \to \infty$.
-/
theorem batch_q_learning_convergence (M : FiniteMDP S A) {πb : S → PMF A}
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ s : S, ∀ t : ℕ,
      tvDistVec (((stateTransitionMatrix M πb) ^ t) s) (stationaryStateDist M πb hErg) ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (hB : ∀ k, 0 < B k) (K : ℕ) :
    let σ_min := minBehaviorSAProb M πb hErg
    let C₁ := Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
      (1 + m * (1 - κ)⁻¹))
    expVal (batchQTracePMF M πb s₀ (fun _ ↦ α) B (fun j ↦ avgWeight (B j) 1) K)
      (fun tr ↦ ‖optQ M - batchQQ M s₀ (fun _ ↦ α) B (fun j ↦ avgWeight (B j) 1) tr‖) ≤
      (1 - M.γ)⁻¹ * (1 - (1 - M.γ) * α * σ_min) ^ K +
        α * C₁ * expectedAdaptiveXi M α σ_min B K := by
  intro σ_min C₁
  let c : ∀ j, Fin (B j) → ℝ := fun j ↦ avgWeight (B j) 1
  let π₀ : S → PMF A := fun _ ↦ uniformPMF A
  have hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ (euclideanMirrorMap A).rintDom := by
    intro _
    rw [rintDom_euclideanMirrorMap]
    trivial
  have hfor_η : ∀ {η : ℝ}, 0 < η →
      expVal (batchQTracePMF M πb s₀ (fun _ ↦ α) B c K)
        (fun tr ↦ ‖optQ M - batchQQ M s₀ (fun _ ↦ α) B c tr‖) ≤
        (1 - M.γ)⁻¹ * (1 - (1 - M.γ) * α * σ_min) ^ K +
          α * C₁ * expectedAdaptiveXi M α σ_min B K +
          M.γ / (η * (1 - M.γ) * σ_min) := by
    intro η hη_pos
    let η_fn : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ := fun tr ↦
      max (2 * Finset.univ.sup' Finset.univ_nonempty
        (invActionValueGap (batchQQ M s₀ (fun _ ↦ α) B c tr))) η
    have hQ_eq : ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
        expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ (fun _ ↦ α) B η_fn c tr =
          batchQQ M s₀ (fun _ ↦ α) B c tr := by
      intro k tr
      induction tr with
      | init => rfl
      | @step j prev traj sEnd ih =>
        have hstep_prev :
            2 * Finset.univ.sup' Finset.univ_nonempty
              (invActionValueGap
                (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ (fun _ ↦ α) B η_fn c prev)) ≤
              η_fn prev := by
          rw [ih]
          exact le_max_left _ _
        have hGr : IsGreedyPolicy
            (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ (fun _ ↦ α) B η_fn c prev)
            (expectedAdaptivePi M (euclideanMirrorMap A) π₀ s₀ (fun _ ↦ α) B η_fn c
              (.step prev traj sEnd)) := by
          rw [expectedAdaptivePi_step]
          exact isGreedyPolicy_policyMirrorStep_euclidean_of_stepsize _ hstep_prev
        rw [expectedAdaptiveQ_step, batchQQ_step,
          expectedCriticStep_eq_batchQCriticStep_of_isGreedyPolicy M α (c j) hGr traj, ih]
    let π_tilde : ∀ {k : ℕ}, ExpectedTrace S A B k → S → PMF A := fun tr ↦
      greedyPolicy (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ (fun _ ↦ α) B η_fn c tr)
    have hGreedy : ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
        IsGreedyPolicy
          (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ (fun _ ↦ α) B η_fn c tr)
          (π_tilde tr) := fun tr ↦ isGreedyPolicy_greedyPolicy _
    have hη_adap : ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
        η * maxBregmanDiv (euclideanMirrorMap A) (π_tilde tr)
          (expectedAdaptivePi M (euclideanMirrorMap A) π₀ s₀ (fun _ ↦ α) B η_fn c tr) ≤
          η_fn tr := by
      intro k tr
      have hD_le1 := maxBregmanDiv_euclideanMirrorMap_le_one (π_tilde tr)
        (expectedAdaptivePi M (euclideanMirrorMap A) π₀ s₀ (fun _ ↦ α) B η_fn c tr)
      calc η * maxBregmanDiv (euclideanMirrorMap A) (π_tilde tr)
              (expectedAdaptivePi M (euclideanMirrorMap A) π₀ s₀ (fun _ ↦ α) B η_fn c tr)
          ≤ η * 1 := mul_le_mul_of_nonneg_left hD_le1 hη_pos.le
        _ = η := mul_one η
        _ ≤ η_fn tr := le_max_right _ _
    have hadap := expVal_norm_optQ_sub_expectedAdaptiveQ_le M (euclideanMirrorMap A) π₀ hπ₀
      hExp hErg hm hκ hmix s₀ hα0 hα1 B hB η_fn π_tilde hGreedy hη_pos hη_adap K
    dsimp only [σ_min, C₁] at hadap ⊢
    rw [expectedAdaptiveTracePMF_eq_batchQTracePMF] at hadap
    have hfun : (fun tr : ExpectedTrace S A B K ↦
          ‖optQ M - expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ (fun _ ↦ α) B η_fn c tr‖) =
        (fun tr : ExpectedTrace S A B K ↦
          ‖optQ M - batchQQ M s₀ (fun _ ↦ α) B c tr‖) := by
      funext tr
      rw [hQ_eq tr]
    rw [hfun] at hadap
    linarith [hadap]
  by_contra hlt
  push Not at hlt
  set L := expVal (batchQTracePMF M πb s₀ (fun _ ↦ α) B c K)
    (fun tr ↦ ‖optQ M - batchQQ M s₀ (fun _ ↦ α) B c tr‖)
  set R := (1 - M.γ)⁻¹ * (1 - (1 - M.γ) * α * σ_min) ^ K +
    α * C₁ * expectedAdaptiveXi M α σ_min B K
  have hε : 0 < L - R := sub_pos.mpr hlt
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hσ : 0 < σ_min := minBehaviorSAProb_pos M hExp hErg
  have hd : 0 < (1 - M.γ) * σ_min := mul_pos h1γ hσ
  have hγ1 : 0 < M.γ + 1 := by linarith [M.gamma_nonneg]
  let η : ℝ := 2 * (M.γ + 1) / ((L - R) * ((1 - M.γ) * σ_min))
  have hη_pos : 0 < η := div_pos (mul_pos zero_lt_two hγ1) (mul_pos hε hd)
  have hbound := hfor_η hη_pos
  have hrem_le : M.γ / (η * (1 - M.γ) * σ_min) ≤ (L - R) / 2 := by
    have hden_pos : 0 < η * (1 - M.γ) * σ_min := mul_pos (mul_pos hη_pos h1γ) hσ
    calc M.γ / (η * (1 - M.γ) * σ_min)
        ≤ (M.γ + 1) / (η * (1 - M.γ) * σ_min) :=
          div_le_div_of_nonneg_right (by linarith) hden_pos.le
      _ = (L - R) / 2 := by
          dsimp only [η]
          field_simp [hε.ne', h1γ.ne', hσ.ne', hγ1.ne']
  linarith [hbound, hrem_le]

/-- Specialization of `batch_q_learning_convergence` writing the uniform weights explicitly as
$c_t^k = B_k^{-1}$. -/
theorem batch_q_learning_convergence_inv_card (M : FiniteMDP S A) {πb : S → PMF A}
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ s : S, ∀ t : ℕ,
      tvDistVec (((stateTransitionMatrix M πb) ^ t) s) (stationaryStateDist M πb hErg) ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (hB : ∀ k, 0 < B k) (K : ℕ) :
    let σ_min := minBehaviorSAProb M πb hErg
    let C₁ := Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
      (1 + m * (1 - κ)⁻¹))
    expVal (batchQTracePMF M πb s₀ (fun _ ↦ α) B (fun j _ ↦ (B j : ℝ)⁻¹) K)
      (fun tr ↦ ‖optQ M - batchQQ M s₀ (fun _ ↦ α) B (fun j _ ↦ (B j : ℝ)⁻¹) tr‖) ≤
      (1 - M.γ)⁻¹ * (1 - (1 - M.γ) * α * σ_min) ^ K +
        α * C₁ * expectedAdaptiveXi M α σ_min B K := by
  have hc : (fun j (_ : Fin (B j)) ↦ (B j : ℝ)⁻¹) = (fun j ↦ avgWeight (B j) 1) := by
    funext j t
    exact (avgWeight_one t).symm
  rw [hc]
  exact batch_q_learning_convergence M hExp hErg hm hκ hmix s₀ hα0 hα1 B hB K

omit [DecidableEq S] [DecidableEq A] in
/-- Greedy policy error-amplification bound: for any action-value estimate $Q$ and any policy
$\pi$ that is greedy with respect to $Q$,
$\|Q^* - Q^\pi\|_\infty \le \frac{2\gamma}{1 - \gamma} \|Q^* - Q\|_\infty$. -/
theorem norm_optQ_sub_policyQ_le_of_isGreedyPolicy (M : FiniteMDP S A)
    {Q : S × A → ℝ} {π : S → PMF A} (hπ : IsGreedyPolicy Q π) :
    ‖optQ M - policyQ M π‖ ≤ 2 * M.γ * (1 - M.γ)⁻¹ * ‖optQ M - Q‖ := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hbell_eq := bellmanQOp_eq_optBellmanQOp_of_isGreedyPolicy M hπ
  have htri : ‖optQ M - policyQ M π‖ ≤
      M.γ * ‖optQ M - Q‖ + M.γ * (‖optQ M - Q‖ + ‖optQ M - policyQ M π‖) := by
    calc ‖optQ M - policyQ M π‖
        = ‖optBellmanQOp M (optQ M) - bellmanQOp M π (policyQ M π)‖ := by
          rw [optBellmanQOp_optQ, bellmanQOp_policyQ]
      _ = ‖(optBellmanQOp M (optQ M) - optBellmanQOp M Q) +
            (bellmanQOp M π Q - bellmanQOp M π (policyQ M π))‖ := by
          rw [hbell_eq, sub_add_sub_cancel]
      _ ≤ ‖optBellmanQOp M (optQ M) - optBellmanQOp M Q‖ +
            ‖bellmanQOp M π Q - bellmanQOp M π (policyQ M π)‖ := norm_add_le _ _
      _ ≤ M.γ * ‖optQ M - Q‖ + M.γ * ‖Q - policyQ M π‖ :=
          add_le_add (norm_optBellmanQOp_sub_le M (optQ M) Q)
            (norm_bellmanQOp_sub_le M π Q (policyQ M π))
      _ ≤ M.γ * ‖optQ M - Q‖ + M.γ * (‖optQ M - Q‖ + ‖optQ M - policyQ M π‖) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ M.gamma_nonneg)
          calc ‖Q - policyQ M π‖
              = ‖(optQ M - policyQ M π) - (optQ M - Q)‖ := by
                congr 1; ext; simp; ring
            _ ≤ ‖optQ M - policyQ M π‖ + ‖optQ M - Q‖ := norm_sub_le _ _
            _ = ‖optQ M - Q‖ + ‖optQ M - policyQ M π‖ := add_comm _ _
  have hsub : (1 - M.γ) * ‖optQ M - policyQ M π‖ ≤ 2 * M.γ * ‖optQ M - Q‖ := by linarith
  calc ‖optQ M - policyQ M π‖
      = (1 - M.γ)⁻¹ * ((1 - M.γ) * ‖optQ M - policyQ M π‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1γ.ne', one_mul]
    _ ≤ (1 - M.γ)⁻¹ * (2 * M.γ * ‖optQ M - Q‖) :=
        mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr h1γ.le)
    _ = 2 * M.γ * (1 - M.γ)⁻¹ * ‖optQ M - Q‖ := by ring

/-- Policy-value convergence for Batch Q-learning via greedy error amplification: for any
trace-indexed policy family $\pi_K$ that is greedy with respect to the Batch Q-learning output
$Q^K$ (such as `fun tr ↦ greedyPolicy (batchQQ ... tr)`),
$\mathbb{E}\|Q^* - Q^{\pi_K}\|_\infty \le \frac{2\gamma}{1-\gamma} \mathbb{E}\|Q^* - Q^K\|_\infty$.
-/
theorem batch_q_learning_greedyPolicy_convergence (M : FiniteMDP S A) {πb : S → PMF A}
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ s : S, ∀ t : ℕ,
      tvDistVec (((stateTransitionMatrix M πb) ^ t) s) (stationaryStateDist M πb hErg) ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (hB : ∀ k, 0 < B k) (K : ℕ)
    (π_K : ExpectedTrace S A B K → S → PMF A)
    (hGreedy : ∀ tr : ExpectedTrace S A B K,
      IsGreedyPolicy (batchQQ M s₀ (fun _ ↦ α) B (fun j ↦ avgWeight (B j) 1) tr) (π_K tr)) :
    let σ_min := minBehaviorSAProb M πb hErg
    let C₁ := Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
      (1 + m * (1 - κ)⁻¹))
    expVal (batchQTracePMF M πb s₀ (fun _ ↦ α) B (fun j ↦ avgWeight (B j) 1) K)
      (fun tr ↦ ‖optQ M - policyQ M (π_K tr)‖) ≤
      2 * M.γ * (1 - M.γ)⁻¹ *
        ((1 - M.γ)⁻¹ * (1 - (1 - M.γ) * α * σ_min) ^ K +
          α * C₁ * expectedAdaptiveXi M α σ_min B K) := by
  intro σ_min C₁
  let c := fun j ↦ avgWeight (B j) 1
  let p_K := batchQTracePMF M πb s₀ (fun _ ↦ α) B c K
  have hp_K : p_K.support.Finite := finite_support_batchQTracePMF M πb s₀ (fun _ ↦ α) B c K
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hcoef_nn : 0 ≤ 2 * M.γ * (1 - M.γ)⁻¹ :=
    mul_nonneg (mul_nonneg zero_le_two M.gamma_nonneg) (inv_nonneg.mpr h1γ.le)
  have hpt : ∀ tr : ExpectedTrace S A B K,
      ‖optQ M - policyQ M (π_K tr)‖ ≤
        (2 * M.γ * (1 - M.γ)⁻¹) * ‖optQ M - batchQQ M s₀ (fun _ ↦ α) B c tr‖ :=
    fun tr ↦ norm_optQ_sub_policyQ_le_of_isGreedyPolicy M (hGreedy tr)
  calc expVal p_K (fun tr ↦ ‖optQ M - policyQ M (π_K tr)‖)
      ≤ expVal p_K (fun tr ↦
          (2 * M.γ * (1 - M.γ)⁻¹) * ‖optQ M - batchQQ M s₀ (fun _ ↦ α) B c tr‖) :=
        expVal_mono_of_le hp_K hpt
    _ = (2 * M.γ * (1 - M.γ)⁻¹) *
          expVal p_K (fun tr ↦ ‖optQ M - batchQQ M s₀ (fun _ ↦ α) B c tr‖) :=
        expVal_mul_left hp_K _ _
    _ ≤ (2 * M.γ * (1 - M.γ)⁻¹) *
          ((1 - M.γ)⁻¹ * (1 - (1 - M.γ) * α * σ_min) ^ K +
            α * C₁ * expectedAdaptiveXi M α σ_min B K) :=
        mul_le_mul_of_nonneg_left
          (batch_q_learning_convergence M hExp hErg hm hκ hmix s₀ hα0 hα1 B hB K) hcoef_nn

end BatchQConvergence

end Papers.arxiv_2512_24056
