module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
   "On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
   Feedback", arXiv:2508.20997 (v1), https://arxiv.org/abs/2508.20997. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20997.CandidateTree
public import Papers.arxiv_2508_20997.SingleSlotBound

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Sensing Capacity Inner Bound (`arXiv:2508.20997`, Section III-B, Proposition 1)

Formalization of the posterior coded beam acquisition sensing-rate optimization problem, its
conditional-entropy and feedback-entropy decompositions,
memoryless single-slot ($\mathsf{Q} = 1$) exact equivalence with `singleSlotSensingRate` and
`blockSensingRate` on `closedLoopProbingPolicy` (connecting Section III-B to Section II and
Section III-A), and the general two-slot $\log 2$ upper bound on `blockSensingRate` whenever
slot-2 probing has disjoint support across $Z_1$, from Siyao Li, Shuangyang Li, and Giuseppe Caire,
*On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and Feedback*
(`arXiv:2508.20997v1`).

## Main declarations

- **Proposition 1 objective & constrained optimization**:
  - `Papers.arxiv_2508_20997.posteriorCodedSensingRate`,
    `Papers.arxiv_2508_20997.posteriorCodedMaxSensingRate`,
    `Papers.arxiv_2508_20997.sum_candidateCountSeq_div_eq_one`,
    `Papers.arxiv_2508_20997.posteriorCodedSensingRate_eq_log_sub_condEntropy`,
    `Papers.arxiv_2508_20997.posteriorCodedSensingRate_eq_feedbackEntropy_sub_condEntropy`,
    `Papers.arxiv_2508_20997.posteriorCodedSensingRate_nonneg`,
    `Papers.arxiv_2508_20997.posteriorCodedSensingRate_le_log`,
    `Papers.arxiv_2508_20997.le_posteriorCodedMaxSensingRate`.
- **Memoryless single-slot ($\mathsf{Q} = 1$) closed form & canonical bridges**:
  - `Papers.arxiv_2508_20997.posteriorCodedSensingRate_singleSlot_eq_semiBisection`,
    `Papers.arxiv_2508_20997.posteriorCodedSensingRate_singleSlot_eq`,
    `Papers.arxiv_2508_20997.blockSensingRate_closedLoopProbingPolicy_singleSlot_eq`,
    `closedLoopProbingPolicy_mem_admissibleMarginalPolicies_singleSlot_iff`,
    `Papers.arxiv_2508_20997.posteriorCodedSensingRate_singleSlot_le_sensingCapacity`,
    `Papers.arxiv_2508_20997.blockSensingRate_uniformClosedLoopProbingPolicy_singleSlot_eq`,
    `uniformClosedLoopProbingPolicy_mem_admissibleMarginalPolicies_singleSlot_iff`.
- **Two-slot closed-loop feedback revelation bound**:
  - `Papers.arxiv_2508_20997.blockSensingRate_twoSlot_le_log_two_of_disjoint_support`.

## Source correspondence

- Proposition 1 (`\label{lemma:bi-section}`, lines 817–830): `posteriorCodedSensingRate`,
  `posteriorCodedMaxSensingRate`, `posteriorCodedSensingRate_eq_log_sub_condEntropy`,
  `posteriorCodedSensingRate_eq_feedbackEntropy_sub_condEntropy`,
  `posteriorCodedSensingRate_nonneg`, `posteriorCodedSensingRate_le_log`,
  `le_posteriorCodedMaxSensingRate`.
- Memoryless $\mathsf{Q} = 1$ reduction (Abstract line 119; line 837):
  `posteriorCodedSensingRate_singleSlot_eq_semiBisection`,
  `posteriorCodedSensingRate_singleSlot_eq`,
  `blockSensingRate_closedLoopProbingPolicy_singleSlot_eq`,
  `closedLoopProbingPolicy_mem_admissibleMarginalPolicies_singleSlot_iff`,
  `posteriorCodedSensingRate_singleSlot_le_sensingCapacity`,
  `blockSensingRate_uniformClosedLoopProbingPolicy_singleSlot_eq`,
  `uniformClosedLoopProbingPolicy_mem_admissibleMarginalPolicies_singleSlot_iff`.

## Formalization Notes

None (see `Papers/arxiv_2508_20997/MultiSlotSeparation.lean` for the concrete $\mathsf{Q} = 2$
rate separation between `blockSensingRate` on `closedLoopProbingPolicy` and
`posteriorCodedSensingRate`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_20997

/-! ### 1. Proposition 1 Objective & Constrained Optimization -/

section PosteriorCodedSensingRate

/-- Sensing-rate objective of the posterior coded beam acquisition optimization problem
(`\label{lemma:bi-section}`, lines 822–825):
$\sum_{z^{\mathsf{Q}}, t^{\mathsf{Q}}} \frac{m_{t^{\mathsf{Q}}}}{M} P(z^{\mathsf{Q}} \mid
t^{\mathsf{Q}}) \log\frac{M P(z^{\mathsf{Q}} \mid t^{\mathsf{Q}})}{\sum_{t'} m_{t'}
P(z^{\mathsf{Q}} \mid t')}$. -/
def posteriorCodedSensingRate (M q : ℕ) (ν : ℝ) {Q : ℕ} (n₀ : ℕ)
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) : ℝ :=
  ∑ z : Fin Q → Bool, ∑ t : Fin Q → Bool,
    ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
      Real.log (((M : ℝ) * pathFeedbackTransition q ν b z t) /
        ∑ t' : Fin Q → Bool,
          (candidateCountSeq M n₀ t' : ℝ) * pathFeedbackTransition q ν b z t')

/-- Definitional unfolding of `posteriorCodedSensingRate`. -/
lemma posteriorCodedSensingRate_def (M q : ℕ) (ν : ℝ) {Q : ℕ} (n₀ : ℕ)
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) :
    posteriorCodedSensingRate M q ν n₀ b =
      ∑ z : Fin Q → Bool, ∑ t : Fin Q → Bool,
        ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
          Real.log (((M : ℝ) * pathFeedbackTransition q ν b z t) /
            ∑ t' : Fin Q → Bool,
              (candidateCountSeq M n₀ t' : ℝ) * pathFeedbackTransition q ν b z t') := rfl

/-- Constrained supremum of `posteriorCodedSensingRate` over all initial probing counts $n_0$ and
causal power allocations $b$ satisfying `IsPosteriorPowerFeasible`. -/
def posteriorCodedMaxSensingRate (M q Q : ℕ) (ν B : ℝ) : ℝ :=
  sSup {R : ℝ | ∃ (n₀ : ℕ) (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0),
    IsPosteriorPowerFeasible M q ν B n₀ b ∧ R = posteriorCodedSensingRate M q ν n₀ b}

/-- Definitional unfolding of `posteriorCodedMaxSensingRate`. -/
lemma posteriorCodedMaxSensingRate_def (M q Q : ℕ) (ν B : ℝ) :
    posteriorCodedMaxSensingRate M q Q ν B =
      sSup {R : ℝ | ∃ (n₀ : ℕ) (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0),
        IsPosteriorPowerFeasible M q ν B n₀ b ∧ R = posteriorCodedSensingRate M q ν n₀ b} := rfl

/-- For $M > 0$, the normalized candidate counts $m_t / M$ sum to $1$ over $t \in \{0, 1\}^Q$. -/
theorem sum_candidateCountSeq_div_eq_one {M : ℕ} (hM : 0 < M) (n₀ Q : ℕ) :
    ∑ t : Fin Q → Bool, (candidateCountSeq M n₀ t : ℝ) / (M : ℝ) = 1 := by
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_candidateCountSeq_eq,
    div_self (Nat.cast_ne_zero.2 hM.ne')]

private lemma sum_joint_candidateCount_pathFeedbackTransition {M : ℕ} (hM : 0 < M)
    (q : ℕ) (ν : ℝ) {Q : ℕ} (n₀ : ℕ) (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) :
    (∑ z : Fin Q → Bool, ∑ t : Fin Q → Bool,
      ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t) = 1 := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_pathFeedbackTransition, mul_one]
  exact sum_candidateCountSeq_div_eq_one hM n₀ Q

private lemma weighted_path_sum_pos {M q Q : ℕ} {ν : ℝ} {n₀ : ℕ}
    {b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0} {z t : Fin Q → Bool}
    (hmt : candidateCountSeq M n₀ t ≠ 0) (hp : pathFeedbackTransition q ν b z t ≠ 0) :
    0 < ∑ t' : Fin Q → Bool,
      (candidateCountSeq M n₀ t' : ℝ) * pathFeedbackTransition q ν b z t' :=
  lt_of_lt_of_le
    (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hmt))
      (lt_of_le_of_ne (pathFeedbackTransition_nonneg q ν b z t) (Ne.symm hp)))
    (Finset.single_le_sum
      (fun t' _ ↦ mul_nonneg (Nat.cast_nonneg _) (pathFeedbackTransition_nonneg q ν b z t'))
      (Finset.mem_univ t))

/-- Conditional state-entropy decomposition: for $M > 0$, `posteriorCodedSensingRate` equals the
prior state entropy $\log M$ minus the tree-weighted conditional entropy given $Z^{\mathsf{Q}}$. -/
theorem posteriorCodedSensingRate_eq_log_sub_condEntropy {M : ℕ} (hM : 0 < M)
    (q : ℕ) (ν : ℝ) {Q : ℕ} (n₀ : ℕ) (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) :
    posteriorCodedSensingRate M q ν n₀ b =
      Real.log (M : ℝ) -
        ∑ z : Fin Q → Bool, ∑ t : Fin Q → Bool,
          ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
            Real.log ((∑ t' : Fin Q → Bool,
              (candidateCountSeq M n₀ t' : ℝ) * pathFeedbackTransition q ν b z t') /
              pathFeedbackTransition q ν b z t) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hpoint : ∀ (z t : Fin Q → Bool),
      ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
        Real.log (((M : ℝ) * pathFeedbackTransition q ν b z t) /
          ∑ t' : Fin Q → Bool,
            (candidateCountSeq M n₀ t' : ℝ) * pathFeedbackTransition q ν b z t') =
      ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
        Real.log (M : ℝ) -
      ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
        Real.log ((∑ t' : Fin Q → Bool,
          (candidateCountSeq M n₀ t' : ℝ) * pathFeedbackTransition q ν b z t') /
          pathFeedbackTransition q ν b z t) := by
    intro z t
    by_cases hmt : candidateCountSeq M n₀ t = 0
    · simp [hmt]
    by_cases hp : pathFeedbackTransition q ν b z t = 0
    · simp [hp]
    have hS_pos := weighted_path_sum_pos (b := b) hmt hp
    rw [Real.log_div (mul_ne_zero hM0 hp) hS_pos.ne', Real.log_mul hM0 hp,
      Real.log_div hS_pos.ne' hp]
    ring
  rw [posteriorCodedSensingRate_def]
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_joint_candidateCount_pathFeedbackTransition hM q ν n₀ b, one_mul]

/-- Feedback-entropy minus conditional feedback-entropy decomposition of
`posteriorCodedSensingRate` for $M > 0$. -/
theorem posteriorCodedSensingRate_eq_feedbackEntropy_sub_condEntropy {M : ℕ} (hM : 0 < M)
    (q : ℕ) (ν : ℝ) {Q : ℕ} (n₀ : ℕ) (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) :
    posteriorCodedSensingRate M q ν n₀ b =
      (∑ z : Fin Q → Bool, Real.negMulLog
        (∑ t : Fin Q → Bool,
          ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t)) -
      ∑ t : Fin Q → Bool, ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) *
        ∑ z : Fin Q → Bool, Real.negMulLog (pathFeedbackTransition q ν b z t) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hpoint : ∀ (z t : Fin Q → Bool),
      ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
        Real.log (((M : ℝ) * pathFeedbackTransition q ν b z t) /
          ∑ t' : Fin Q → Bool,
            (candidateCountSeq M n₀ t' : ℝ) * pathFeedbackTransition q ν b z t') =
      -((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
        Real.log (∑ t' : Fin Q → Bool,
          ((candidateCountSeq M n₀ t' : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t') -
      ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) *
        Real.negMulLog (pathFeedbackTransition q ν b z t) := by
    intro z t
    by_cases hmt : candidateCountSeq M n₀ t = 0
    · simp [hmt]
    by_cases hp : pathFeedbackTransition q ν b z t = 0
    · simp [hp]
    have hS_pos := weighted_path_sum_pos (b := b) hmt hp
    have hratio : ((M : ℝ) * pathFeedbackTransition q ν b z t) /
        (∑ t' : Fin Q → Bool,
          (candidateCountSeq M n₀ t' : ℝ) * pathFeedbackTransition q ν b z t') =
        pathFeedbackTransition q ν b z t /
        (∑ t' : Fin Q → Bool,
          ((candidateCountSeq M n₀ t' : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t') := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [div_div_eq_mul_div, mul_comm (pathFeedbackTransition q ν b z t) (M : ℝ)]
    have hPZ_ne : (∑ t' : Fin Q → Bool,
        ((candidateCountSeq M n₀ t' : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t') ≠ 0 := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_ne_zero hS_pos.ne' hM0
    rw [hratio, Real.log_div hp hPZ_ne, Real.negMulLog]
    ring
  rw [posteriorCodedSensingRate_def]
  simp_rw [hpoint, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, Real.negMulLog]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.mul_sum]

/-- Nonnegativity of `posteriorCodedSensingRate` for all parameter choices. -/
theorem posteriorCodedSensingRate_nonneg (M q : ℕ) (ν : ℝ) {Q : ℕ} (n₀ : ℕ)
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) :
    0 ≤ posteriorCodedSensingRate M q ν n₀ b := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp [posteriorCodedSensingRate_def]
  have hM : 0 < M := Nat.pos_of_ne_zero hM0
  have hMr_pos : 0 < (M : ℝ) := Nat.cast_pos.2 hM
  rw [posteriorCodedSensingRate_def]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  set S : ℝ := ∑ t' : Fin Q → Bool,
    (candidateCountSeq M n₀ t' : ℝ) * pathFeedbackTransition q ν b z t'
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun t' _ ↦
    mul_nonneg (Nat.cast_nonneg _) (pathFeedbackTransition_nonneg q ν b z t')
  have hterm : ∀ t : Fin Q → Bool,
      ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t -
        ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * (S / (M : ℝ)) ≤
      ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
        Real.log (((M : ℝ) * pathFeedbackTransition q ν b z t) / S) := by
    intro t
    by_cases hmt : candidateCountSeq M n₀ t = 0
    · simp [hmt]
    by_cases hp : pathFeedbackTransition q ν b z t = 0
    · simp only [hp, mul_zero, zero_mul, zero_sub, neg_le_iff_add_nonneg, zero_add]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hMr_pos.le) (div_nonneg hS_nn hMr_pos.le)
    have hp_pos : 0 < pathFeedbackTransition q ν b z t :=
      lt_of_le_of_ne (pathFeedbackTransition_nonneg q ν b z t) (Ne.symm hp)
    have hS_pos : 0 < S := weighted_path_sum_pos (b := b) hmt hp
    have hlog := Real.log_le_sub_one_of_pos (div_pos hS_pos (mul_pos hMr_pos hp_pos))
    have hlog_inv : Real.log (((M : ℝ) * pathFeedbackTransition q ν b z t) / S) =
        -Real.log (S / ((M : ℝ) * pathFeedbackTransition q ν b z t)) := by
      rw [← inv_div, Real.log_inv]
    have hweight_pos :
        0 < ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t :=
      mul_pos (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hmt)) hMr_pos) hp_pos
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      1 - S / ((M : ℝ) * pathFeedbackTransition q ν b z t) ≤
        Real.log (((M : ℝ) * pathFeedbackTransition q ν b z t) / S)) hweight_pos.le
    have hsimp :
        ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
          (1 - S / ((M : ℝ) * pathFeedbackTransition q ν b z t)) =
        ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t -
          ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * (S / (M : ℝ)) := by
      field_simp [hMr_pos.ne', hp_pos.ne']
    linarith
  have hsum_lb : (∑ t : Fin Q → Bool,
      (((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t -
        ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * (S / (M : ℝ)))) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_candidateCountSeq_div_eq_one hM n₀ Q,
      one_mul]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    exact sub_self (S / (M : ℝ))
  exact hsum_lb.symm.trans_le (Finset.sum_le_sum fun t _ ↦ hterm t)

/-- Prior-entropy upper bound $R_{\mathrm{s}} \le \log M$ on `posteriorCodedSensingRate`. -/
theorem posteriorCodedSensingRate_le_log (M q : ℕ) (ν : ℝ) {Q : ℕ} (n₀ : ℕ)
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0) :
    posteriorCodedSensingRate M q ν n₀ b ≤ Real.log (M : ℝ) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp [posteriorCodedSensingRate_def]
  have hM : 0 < M := Nat.pos_of_ne_zero hM0
  have hMr_pos : 0 < (M : ℝ) := Nat.cast_pos.2 hM
  have hpoint : ∀ (z t : Fin Q → Bool),
      ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
        Real.log (((M : ℝ) * pathFeedbackTransition q ν b z t) /
          ∑ t' : Fin Q → Bool,
            (candidateCountSeq M n₀ t' : ℝ) * pathFeedbackTransition q ν b z t') ≤
      ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
        Real.log (M : ℝ) := by
    intro z t
    by_cases hmt : candidateCountSeq M n₀ t = 0
    · simp [hmt]
    by_cases hp : pathFeedbackTransition q ν b z t = 0
    · simp [hp]
    have hp_pos : 0 < pathFeedbackTransition q ν b z t :=
      lt_of_le_of_ne (pathFeedbackTransition_nonneg q ν b z t) (Ne.symm hp)
    have hS_ge : pathFeedbackTransition q ν b z t ≤
        ∑ t' : Fin Q → Bool,
          (candidateCountSeq M n₀ t' : ℝ) * pathFeedbackTransition q ν b z t' :=
      calc pathFeedbackTransition q ν b z t
          = 1 * pathFeedbackTransition q ν b z t := (one_mul _).symm
        _ ≤ (candidateCountSeq M n₀ t : ℝ) * pathFeedbackTransition q ν b z t :=
          mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hmt)) hp_pos.le
        _ ≤ _ := Finset.single_le_sum
          (fun t' _ ↦ mul_nonneg (Nat.cast_nonneg _) (pathFeedbackTransition_nonneg q ν b z t'))
          (Finset.mem_univ t)
    have hS_pos : (0 : ℝ) < _ := hp_pos.trans_le hS_ge
    have hlog_le := Real.log_le_log (div_pos (mul_pos hMr_pos hp_pos) hS_pos)
      ((div_le_iff₀ hS_pos).2 (mul_le_mul_of_nonneg_left hS_ge hMr_pos.le))
    exact mul_le_mul_of_nonneg_left hlog_le
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hMr_pos.le) hp_pos.le)
  calc posteriorCodedSensingRate M q ν n₀ b
      ≤ ∑ z : Fin Q → Bool, ∑ t : Fin Q → Bool,
          ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t *
            Real.log (M : ℝ) := by
        rw [posteriorCodedSensingRate_def]
        exact Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun t _ ↦ hpoint z t
    _ = Real.log (M : ℝ) := by
        simp_rw [← Finset.sum_mul, sum_joint_candidateCount_pathFeedbackTransition hM q ν n₀ b,
          one_mul]

/-- Any power-feasible choice $(n_0, b)$ lower-bounds `posteriorCodedMaxSensingRate`. -/
theorem le_posteriorCodedMaxSensingRate (M q : ℕ) (ν B : ℝ) {Q : ℕ} (n₀ : ℕ)
    (b : ∀ j : Fin Q, (Fin j.1 → Bool) → ℝ≥0)
    (hpow : IsPosteriorPowerFeasible M q ν B n₀ b) :
    posteriorCodedSensingRate M q ν n₀ b ≤ posteriorCodedMaxSensingRate M q Q ν B := by
  rw [posteriorCodedMaxSensingRate_def]
  refine le_csSup ⟨Real.log (M : ℝ), ?_⟩ ⟨n₀, b, hpow, rfl⟩
  rintro R ⟨n₀', b', -, rfl⟩
  exact posteriorCodedSensingRate_le_log M q ν n₀' b'

end PosteriorCodedSensingRate

/-! ### 2. Memoryless Single-Slot ($\mathsf{Q} = 1$) Closed Form & Canonical Bridges -/

section SingleSlotEquivalence

private lemma sum_fin_one_bool (G : (Fin 1 → Bool) → ℝ) :
    (∑ f : Fin 1 → Bool, G f) = G (fun _ ↦ true) + G (fun _ ↦ false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

/-- General single-slot ($\mathsf{Q} = 1$) closed-form binary-entropy expression for
`posteriorCodedSensingRate` for arbitrary $M > 0$ and $n_0 \in \mathbb{N}$ in terms of
$n_1 = \mathrm{semiBisectionBeamCount}(n_0, M)$. -/
theorem posteriorCodedSensingRate_singleSlot_eq_semiBisection {M : ℕ} (hM : 0 < M)
    (n₀ q : ℕ) (ν : ℝ) (b : ∀ j : Fin 1, (Fin j.1 → Bool) → ℝ≥0) :
    let n₁ := semiBisectionBeamCount n₀ M
    let b₀ := b ⟨0, Nat.one_pos⟩ Fin.elim0
    let pFA := binaryFeedbackTransition q ν b₀ true false
    let pMD := binaryFeedbackTransition q ν b₀ false true
    posteriorCodedSensingRate M q ν n₀ b =
      Real.binEntropy (((n₁ : ℝ) * (1 - pMD) + ((M - n₁ : ℕ) : ℝ) * pFA) / (M : ℝ)) -
        ((n₁ : ℝ) * Real.binEntropy (1 - pMD) +
          ((M - n₁ : ℕ) : ℝ) * Real.binEntropy pFA) / (M : ℝ) := by
  have hMr_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  set n₁ : ℕ := semiBisectionBeamCount n₀ M
  have hn₁_M : n₁ ≤ M := semiBisectionBeamCount_le n₀ M
  set b₀ : ℝ≥0 := b ⟨0, Nat.one_pos⟩ Fin.elim0
  set pFA : ℝ := binaryFeedbackTransition q ν b₀ true false
  set pMD : ℝ := binaryFeedbackTransition q ν b₀ false true
  have hpath : ∀ z t : Fin 1 → Bool,
      pathFeedbackTransition q ν b z t = binaryFeedbackTransition q ν b₀ (z 0) (t 0) := by
    intro z t
    rw [pathFeedbackTransition_def, Fin.prod_univ_one]
    have hz0 : (0 : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
    rw [hz0]
    congr 2
    funext k
    exact Fin.elim0 k
  have hcand : ∀ t : Fin 1 → Bool,
      candidateCountSeq M n₀ t = if t 0 then n₁ else M - n₁ := by
    intro t
    rw [candidateCountSeq_succ, Fin.last_zero, candidateCountSeq_zero]
  have h11 : binaryFeedbackTransition q ν b₀ true true = 1 - pMD :=
    binaryFeedbackTransition_self_eq_one_sub_not q ν b₀ true
  have h00 : binaryFeedbackTransition q ν b₀ false false = 1 - pFA :=
    binaryFeedbackTransition_self_eq_one_sub_not q ν b₀ false
  rw [posteriorCodedSensingRate_eq_feedbackEntropy_sub_condEntropy hM q ν n₀ b]
  have hsum1 :
      (∑ z : Fin 1 → Bool, Real.negMulLog
        (∑ t : Fin 1 → Bool,
          ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) * pathFeedbackTransition q ν b z t)) =
        Real.binEntropy (((n₁ : ℝ) * (1 - pMD) + ((M - n₁ : ℕ) : ℝ) * pFA) / (M : ℝ)) := by
    rw [sum_fin_one_bool, sum_fin_one_bool, sum_fin_one_bool]
    simp only [hpath, hcand, ↓reduceIte, Bool.false_eq_true, h11, h00]
    have hfalse_eq :
        (n₁ : ℝ) / (M : ℝ) * pMD + ((M - n₁ : ℕ) : ℝ) / (M : ℝ) * (1 - pFA) =
          1 - ((n₁ : ℝ) * (1 - pMD) + ((M - n₁ : ℕ) : ℝ) * pFA) / (M : ℝ) := by
      rw [Nat.cast_sub hn₁_M]
      field_simp [hMr_ne]
      ring
    have htrue_eq :
        (n₁ : ℝ) / (M : ℝ) * (1 - pMD) + ((M - n₁ : ℕ) : ℝ) / (M : ℝ) * pFA =
          ((n₁ : ℝ) * (1 - pMD) + ((M - n₁ : ℕ) : ℝ) * pFA) / (M : ℝ) := by
      ring
    rw [htrue_eq, hfalse_eq, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hsum2 :
      (∑ t : Fin 1 → Bool, ((candidateCountSeq M n₀ t : ℝ) / (M : ℝ)) *
        ∑ z : Fin 1 → Bool, Real.negMulLog (pathFeedbackTransition q ν b z t)) =
        ((n₁ : ℝ) * Real.binEntropy (1 - pMD) +
          ((M - n₁ : ℕ) : ℝ) * Real.binEntropy pFA) / (M : ℝ) := by
    rw [sum_fin_one_bool, sum_fin_one_bool, sum_fin_one_bool]
    simp only [hpath, hcand, ↓reduceIte, Bool.false_eq_true, h11, h00]
    have hbin1 : Real.negMulLog (1 - pMD) + Real.negMulLog pMD = Real.binEntropy (1 - pMD) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel]
    have hbin0 : Real.negMulLog pFA + Real.negMulLog (1 - pFA) = Real.binEntropy pFA := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    rw [hbin1, hbin0]
    ring
  rw [hsum1, hsum2]

/-- Memoryless single-slot reduction ($\mathsf{Q} = 1$, $1 \le n_0 \le M / 2$):
`posteriorCodedSensingRate` reduces directly to the single-slot subset-probing binary-entropy
formula in `n₀`. -/
theorem posteriorCodedSensingRate_singleSlot_eq {M n₀ : ℕ} (hn₀_pos : 1 ≤ n₀)
    (hn₀_le : n₀ ≤ M / 2) (q : ℕ) (ν : ℝ)
    (b : ∀ j : Fin 1, (Fin j.1 → Bool) → ℝ≥0) :
    let b₀ := b 0 default
    let pFA := binaryFeedbackTransition q ν b₀ true false
    let pMD := binaryFeedbackTransition q ν b₀ false true
    posteriorCodedSensingRate M q ν n₀ b =
      Real.binEntropy (((n₀ : ℝ) * (1 - pMD) + ((M - n₀ : ℕ) : ℝ) * pFA) / (M : ℝ)) -
        ((n₀ : ℝ) * Real.binEntropy (1 - pMD) +
          ((M - n₀ : ℕ) : ℝ) * Real.binEntropy pFA) / (M : ℝ) := by
  have hM : 0 < M := by omega
  have hsemi : semiBisectionBeamCount n₀ M = n₀ := semiBisectionBeamCount_eq_self hn₀_pos hn₀_le
  have hdef : (default : Fin (0 : Fin 1).1 → Bool) = Fin.elim0 := by
    funext k; exact Fin.elim0 k
  simpa [hsemi, hdef] using posteriorCodedSensingRate_singleSlot_eq_semiBisection hM n₀ q ν b

/-- **Exact $\mathsf{Q} = 1$ bridge from `closedLoopProbingPolicy` to `posteriorCodedSensingRate`**
(Abstract line 119; Section III-B line 837):
in the memoryless single-slot case $\mathsf{Q} = 1$, Definition 2's `blockSensingRate` evaluated on
`closedLoopProbingPolicy` with `probedBeamChannelKernel` equals Proposition 1's
`posteriorCodedSensingRate`. -/
theorem blockSensingRate_closedLoopProbingPolicy_singleSlot_eq {M : ℕ} [NeZero M]
    {P : Type*} [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (q : ℕ) (ν : ℝ) (n₀ : ℕ) (val : P → ℝ≥0) (b_idx : ∀ j : Fin 1, (Fin j.1 → Bool) → P) :
    blockSensingRate M (fun eb s ↦ probedBeamChannelKernel q ν (eb.1, val eb.2) s)
        (closedLoopProbingPolicy M n₀ b_idx) =
      posteriorCodedSensingRate M q ν n₀ (fun j z ↦ val (b_idx j z)) := by
  classical
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  let K : Finset (Fin M) × P → Fin M → PMF Bool :=
    fun eb s ↦ probedBeamChannelKernel q ν (eb.1, val eb.2) s
  let π := closedLoopProbingPolicy M n₀ b_idx
  let E₀ : Finset (Fin M) := selectLowestBeams (semiBisectionBeamCount n₀ M) Finset.univ
  let p₀ : P := b_idx ⟨0, Nat.one_pos⟩ Fin.elim0
  let x₀ : Finset (Fin M) × P := (E₀, p₀)
  have hπ0 : π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 = PMF.pure x₀ := by
    simp [π, x₀, E₀, p₀, trueAlignmentCandidateSet_zero]
  have hpX_sum : (∑ x : Finset (Fin M) × P, (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal) =
      1 := (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0).sum_toReal_eq_one
  have hK_eq : (fun (eb : Finset (Fin M) × P) (m : Fin M) ↦ (K eb m true).toReal) =
      fun eb m ↦ probedSetLikelihood eb.1
        (1 - binaryFeedbackTransition q ν (val eb.2) false true)
        (binaryFeedbackTransition q ν (val eb.2) true false) m := by
    ext eb m
    simp only [K, probedBeamChannelKernel_toReal, probedSetLikelihood_apply]
    by_cases hm : m ∈ eb.1
    · simp [hm, binaryFeedbackTransition_self_eq_one_sub_not q ν (val eb.2) true]
    · simp [hm]
  have hp₁ : ∀ eb : Finset (Fin M) × P,
      1 - binaryFeedbackTransition q ν (val eb.2) false true ∈ Icc (0 : ℝ) 1 := fun eb ↦
    ⟨sub_nonneg.2 (binaryFeedbackTransition_le_one q ν (val eb.2) false true),
      sub_le_self _ (binaryFeedbackTransition_nonneg q ν (val eb.2) false true)⟩
  have hp₀ : ∀ eb : Finset (Fin M) × P,
      binaryFeedbackTransition q ν (val eb.2) true false ∈ Icc (0 : ℝ) 1 := fun eb ↦
    ⟨binaryFeedbackTransition_nonneg q ν (val eb.2) true false,
      binaryFeedbackTransition_le_one q ν (val eb.2) true false⟩
  rw [blockSensingRate_singleSlot_eq_singleSlotSensingRate K π, hK_eq,
    sensingRate_singleSlot_of_probedSet _ hpX_sum (fun eb ↦ eb.1) _ _ hp₁ hp₀,
    Finset.sum_eq_single x₀]
  · have hx0_prob : (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x₀).toReal = 1 := by
      rw [hπ0, PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one]
    have hcard_E0 : E₀.card = semiBisectionBeamCount n₀ M := by
      dsimp [E₀]
      exact card_selectLowestBeams _ _ (by simpa using semiBisectionBeamCount_le n₀ M)
    have hn1_le : semiBisectionBeamCount n₀ M ≤ M := semiBisectionBeamCount_le n₀ M
    rw [hx0_prob, one_mul, posteriorCodedSensingRate_singleSlot_eq_semiBisection hM n₀ q ν]
    dsimp only [x₀, p₀]
    rw [hcard_E0, Nat.cast_sub hn1_le]
  · intro x _ hx
    have hx_prob : (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal = 0 := by
      rw [hπ0, PMF.pure_apply, ite_eq_right hx, ENNReal.toReal_zero]
    rw [hx_prob, zero_mul]
  · intro hx0
    exact absurd (Finset.mem_univ x₀) hx0

/-- **Exact $\mathsf{Q} = 1$ power-constraint equivalence**:
at $\mathsf{Q} = 1$, Definition 2's marginal power constraint `admissibleMarginalPolicies` on
`closedLoopProbingPolicy` (with cost $|E| \cdot b$ and budget $q B$) is equivalent to
Equation (19)'s `IsPosteriorPowerFeasible`. -/
theorem closedLoopProbingPolicy_mem_admissibleMarginalPolicies_singleSlot_iff {M : ℕ} [NeZero M]
    {P : Type*} [Fintype P] (q : ℕ) (ν B : ℝ) (n₀ : ℕ) (val : P → ℝ≥0)
    (b_idx : ∀ j : Fin 1, (Fin j.1 → Bool) → P) :
    closedLoopProbingPolicy M n₀ b_idx ∈
      admissibleMarginalPolicies M 1
        (fun eb s ↦ probedBeamChannelKernel q ν (eb.1, val eb.2) s)
        (fun eb ↦ (eb.1.card : ℝ) * (val eb.2 : ℝ)) ((q : ℝ) * B) ↔
      IsPosteriorPowerFeasible M q ν B n₀ (fun j z ↦ val (b_idx j z)) := by
  classical
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let K : Finset (Fin M) × P → Fin M → PMF Bool :=
    fun eb s ↦ probedBeamChannelKernel q ν (eb.1, val eb.2) s
  let cost : Finset (Fin M) × P → ℝ := fun eb ↦ (eb.1.card : ℝ) * (val eb.2 : ℝ)
  let π := closedLoopProbingPolicy M n₀ b_idx
  let E₀ : Finset (Fin M) := selectLowestBeams (semiBisectionBeamCount n₀ M) Finset.univ
  let x₀ : Finset (Fin M) × P := (E₀, b_idx ⟨0, Nat.one_pos⟩ Fin.elim0)
  have hπ0 : π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 = PMF.pure x₀ := by
    simp [π, x₀, E₀, trueAlignmentCandidateSet_zero]
  have hcard_E0 : E₀.card = semiBisectionBeamCount n₀ M :=
    card_selectLowestBeams _ _ (by simpa using semiBisectionBeamCount_le n₀ M)
  have hlhs_eq : (∑ p : Fin M × (Fin 1 → Finset (Fin M) × P) × (Fin 1 → Bool),
      (blockJointPMF M K π p).toReal * cost (p.2.1 ⟨0, Nat.one_pos⟩)) =
      (semiBisectionBeamCount n₀ M : ℝ) * (val (b_idx ⟨0, Nat.one_pos⟩ Fin.elim0) : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm, ← (Equiv.funUnique (Fin 1) (Finset (Fin M) × P)).symm.sum_comp,
      Finset.sum_eq_single x₀]
    · have h_s : ∀ s : Fin M,
          (∑ z : Fin 1 → Bool,
            (blockJointPMF M K π (s, fun _ ↦ x₀, z)).toReal * cost x₀) =
            (M : ℝ)⁻¹ * cost x₀ := fun s ↦ by
        rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
        have hprob : ∀ zb : Bool,
            (blockJointPMF M K π (s, fun _ ↦ x₀, fun _ ↦ zb)).toReal =
              (M : ℝ)⁻¹ * (K x₀ s zb).toReal := fun zb ↦ by
          rw [blockJointPMF_apply, directedPolicyProb_def, Fin.prod_univ_one, Fin.prod_univ_one]
          have hz0 : (0 : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
          rw [hz0]
          have hx_el : (fun k : Fin (⟨0, Nat.one_pos⟩ : Fin 1).1 ↦ x₀) = Fin.elim0 := by
            funext k; exact Fin.elim0 k
          have hz_el : (fun k : Fin (⟨0, Nat.one_pos⟩ : Fin 1).1 ↦ zb) = Fin.elim0 := by
            funext k; exact Fin.elim0 k
          rw [hx_el, hz_el, hπ0, PMF.pure_apply, ite_eq_left rfl, mul_one, ENNReal.toReal_mul,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
        change (blockJointPMF M K π (s, fun _ ↦ x₀, fun _ ↦ true)).toReal * cost x₀ +
            (blockJointPMF M K π (s, fun _ ↦ x₀, fun _ ↦ false)).toReal * cost x₀ = _
        rw [hprob true, hprob false]
        have hsumK : (K x₀ s true).toReal + (K x₀ s false).toReal = 1 := by
          simpa [Fintype.sum_bool] using (K x₀ s).sum_toReal_eq_one
        calc (M : ℝ)⁻¹ * (K x₀ s true).toReal * cost x₀ +
              (M : ℝ)⁻¹ * (K x₀ s false).toReal * cost x₀
            = (M : ℝ)⁻¹ * cost x₀ * ((K x₀ s true).toReal + (K x₀ s false).toReal) := by ring
          _ = (M : ℝ)⁻¹ * cost x₀ := by rw [hsumK, mul_one]
      change (∑ s : Fin M, ∑ z : Fin 1 → Bool,
          (blockJointPMF M K π (s, fun _ ↦ x₀, z)).toReal * cost x₀) = _
      simp_rw [h_s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
      dsimp [cost, x₀]
      rw [hcard_E0]
    · intro x _ hx
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
      change (blockJointPMF M K π (s, fun _ ↦ x, z)).toReal * cost x = 0
      rw [blockJointPMF_apply, directedPolicyProb_def, Fin.prod_univ_one]
      have hz0 : (0 : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
      rw [hz0]
      have hx_el : (fun k : Fin (⟨0, Nat.one_pos⟩ : Fin 1).1 ↦ x) = Fin.elim0 := by
        funext k; exact Fin.elim0 k
      have hz_el : (fun k : Fin (⟨0, Nat.one_pos⟩ : Fin 1).1 ↦
          z ⟨k.1, k.2.trans (⟨0, Nat.one_pos⟩ : Fin 1).2⟩) = Fin.elim0 := by
        funext k; exact Fin.elim0 k
      rw [hx_el, hz_el, hπ0, PMF.pure_apply, ite_eq_right hx]
      simp
    · intro hx0
      exact absurd (Finset.mem_univ x₀) hx0
  rw [mem_admissibleMarginalPolicies_iff, isPosteriorPowerFeasible_iff]
  constructor
  · intro h j
    have hj : j = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
    subst hj
    rw [slotExpectedProbingEnergy_zero hM q ν Nat.one_pos n₀]
    exact hlhs_eq ▸ h ⟨0, Nat.one_pos⟩
  · intro h j
    have hj : j = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
    subst hj
    have h0 := h ⟨0, Nat.one_pos⟩
    rw [slotExpectedProbingEnergy_zero hM q ν Nat.one_pos n₀] at h0
    rwa [hlhs_eq]

/-- **Single-slot sensing capacity inner bound**:
for $\mathsf{Q} = 1$, every power-feasible semi-bisection configuration $(n_0, b)$ whose power
lies in a finite power alphabet `val : P → ℝ≥0` upper-bounds `posteriorCodedSensingRate` by
Definition 2's `sensingCapacity`. -/
theorem posteriorCodedSensingRate_singleSlot_le_sensingCapacity {M : ℕ} [NeZero M]
    {P : Type*} [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (q : ℕ) (ν B : ℝ) (n₀ : ℕ) (val : P → ℝ≥0)
    (b_idx : ∀ j : Fin 1, (Fin j.1 → Bool) → P)
    (hpow : IsPosteriorPowerFeasible M q ν B n₀ (fun j z ↦ val (b_idx j z))) :
    posteriorCodedSensingRate M q ν n₀ (fun j z ↦ val (b_idx j z)) ≤
      sensingCapacity M 1
        (fun (eb : Finset (Fin M) × P) s ↦ probedBeamChannelKernel q ν (eb.1, val eb.2) s)
        (fun (eb : Finset (Fin M) × P) ↦ (eb.1.card : ℝ) * (val eb.2 : ℝ)) ((q : ℝ) * B) := by
  let K : Finset (Fin M) × P → Fin M → PMF Bool :=
    fun eb s ↦ probedBeamChannelKernel q ν (eb.1, val eb.2) s
  let cost : Finset (Fin M) × P → ℝ := fun eb ↦ (eb.1.card : ℝ) * (val eb.2 : ℝ)
  rw [← blockSensingRate_closedLoopProbingPolicy_singleSlot_eq q ν n₀ val b_idx]
  change blockSensingRate M K (closedLoopProbingPolicy M n₀ b_idx) ≤
    sensingCapacity M 1 K cost ((q : ℝ) * B)
  rw [sensingCapacity_def]
  have hmem : closedLoopProbingPolicy M n₀ b_idx ∈
      admissibleMarginalPolicies M 1 K cost ((q : ℝ) * B) :=
    (closedLoopProbingPolicy_mem_admissibleMarginalPolicies_singleSlot_iff
      q ν B n₀ val b_idx).2 hpow
  refine le_csSup ⟨Real.log M, ?_⟩ ⟨_, hmem, rfl⟩
  rintro _ ⟨π', -, rfl⟩
  have h1 := blockSensingRate_le_log_sub_condEntropy K π'
  have hnn := condEntropyRVReal_nonneg (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
    (blockJointPMF M K π').toMeasure
  linarith

/-- **Exact $\mathsf{Q} = 1$ equivalence for the literal randomized uniform probing policy
(Section III-B, lines 736–737)**:
at $\mathsf{Q} = 1$, Definition 2's `blockSensingRate` under `uniformClosedLoopProbingPolicy`
equals Proposition 1's `posteriorCodedSensingRate`. -/
theorem blockSensingRate_uniformClosedLoopProbingPolicy_singleSlot_eq {M : ℕ} [NeZero M]
    {P : Type*} [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (q : ℕ) (ν : ℝ) (n₀ : ℕ) (val : P → ℝ≥0)
    (b_idx : ∀ j : Fin 1, (Fin j.1 → Bool) → P) :
    blockSensingRate M
      (fun (eb : Finset (Fin M) × P) s ↦ probedBeamChannelKernel q ν (eb.1, val eb.2) s)
      (uniformClosedLoopProbingPolicy M n₀ b_idx) =
      posteriorCodedSensingRate M q ν n₀ (fun j z ↦ val (b_idx j z)) := by
  classical
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  let K : Finset (Fin M) × P → Fin M → PMF Bool :=
    fun eb s ↦ probedBeamChannelKernel q ν (eb.1, val eb.2) s
  let π := uniformClosedLoopProbingPolicy M n₀ b_idx
  let p₀ : P := b_idx ⟨0, Nat.one_pos⟩ Fin.elim0
  let n₁ : ℕ := semiBisectionBeamCount n₀ M
  have hS_ne : ((Finset.univ : Finset (Fin M)).powersetCard n₁).Nonempty :=
    Finset.powersetCard_nonempty.2 (by simpa [n₁] using semiBisectionBeamCount_le n₀ M)
  have hπ0 : π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 =
      (PaperLib.PMF.uniformOfFinset ((Finset.univ : Finset (Fin M)).powersetCard n₁) hS_ne).map
        (fun E ↦ (E, p₀)) := by
    simp [π, p₀, n₁, uniformClosedLoopProbingPolicy_apply, trueAlignmentCandidateSet_zero]
  have hpX_sum :
      (∑ x : Finset (Fin M) × P, (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 x).toReal) = 1 :=
    (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0).sum_toReal_eq_one
  have hK_eq : (fun (eb : Finset (Fin M) × P) (m : Fin M) ↦ (K eb m true).toReal) =
      fun eb m ↦ probedSetLikelihood eb.1
        (1 - binaryFeedbackTransition q ν (val eb.2) false true)
        (binaryFeedbackTransition q ν (val eb.2) true false) m := by
    ext eb m
    simp only [K, probedBeamChannelKernel_toReal, probedSetLikelihood_apply]
    by_cases hm : m ∈ eb.1
    · simp [hm, binaryFeedbackTransition_self_eq_one_sub_not q ν (val eb.2) true]
    · simp [hm]
  have hp₁ : ∀ eb : Finset (Fin M) × P,
      1 - binaryFeedbackTransition q ν (val eb.2) false true ∈ Icc (0 : ℝ) 1 := fun eb ↦
    ⟨sub_nonneg.2 (binaryFeedbackTransition_le_one q ν (val eb.2) false true),
      sub_le_self _ (binaryFeedbackTransition_nonneg q ν (val eb.2) false true)⟩
  have hp₀ : ∀ eb : Finset (Fin M) × P,
      binaryFeedbackTransition q ν (val eb.2) true false ∈ Icc (0 : ℝ) 1 := fun eb ↦
    ⟨binaryFeedbackTransition_nonneg q ν (val eb.2) true false,
      binaryFeedbackTransition_le_one q ν (val eb.2) true false⟩
  have hsupp_card : ∀ eb : Finset (Fin M) × P,
      (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal ≠ 0 →
        eb.1.card = n₁ ∧ eb.2 = p₀ := by
    intro eb hne
    have hmem : eb ∈ (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0).support := by
      rw [PMF.mem_support_iff]
      intro h0
      exact hne (by rw [h0, ENNReal.toReal_zero])
    rw [hπ0, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨E, hE, rfl⟩
    have hE' : E ∈ (Finset.univ : Finset (Fin M)).powersetCard n₁ := by
      rw [PMF.mem_support_iff, PaperLib.PMF.uniformOfFinset_def, PMF.ofFinset_apply] at hE
      by_contra hnot
      exact hE (Set.indicator_of_notMem (mt Finset.mem_coe.1 hnot) _)
    rw [Finset.mem_powersetCard] at hE'
    exact ⟨hE'.2, rfl⟩
  have hconst : ∀ eb : Finset (Fin M) × P,
      (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal *
        (Real.binEntropy (((eb.1.card : ℝ) *
            (1 - binaryFeedbackTransition q ν (val eb.2) false true) +
          ((M : ℝ) - (eb.1.card : ℝ)) *
            binaryFeedbackTransition q ν (val eb.2) true false) / (M : ℝ)) -
          ((eb.1.card : ℝ) *
            Real.binEntropy (1 - binaryFeedbackTransition q ν (val eb.2) false true) +
          ((M : ℝ) - (eb.1.card : ℝ)) *
            Real.binEntropy (binaryFeedbackTransition q ν (val eb.2) true false)) / (M : ℝ)) =
      (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal *
        posteriorCodedSensingRate M q ν n₀ (fun j z ↦ val (b_idx j z)) := fun eb ↦ by
    by_cases h0 : (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal = 0
    · rw [h0, zero_mul, zero_mul]
    · obtain ⟨hcard, hp⟩ := hsupp_card eb h0
      have hn1_le : n₁ ≤ M := semiBisectionBeamCount_le n₀ M
      rw [posteriorCodedSensingRate_singleSlot_eq_semiBisection hM n₀ q ν, hcard, hp,
        Nat.cast_sub hn1_le]
  rw [blockSensingRate_singleSlot_eq_singleSlotSensingRate K π, hK_eq,
    sensingRate_singleSlot_of_probedSet _ hpX_sum (fun eb ↦ eb.1) _ _ hp₁ hp₀]
  simp_rw [hconst, ← Finset.sum_mul, hpX_sum, one_mul]

/-- **Exact $\mathsf{Q} = 1$ power-constraint equivalence for `uniformClosedLoopProbingPolicy`**:
at $\mathsf{Q} = 1$, Definition 2's marginal power constraint `admissibleMarginalPolicies` on
`uniformClosedLoopProbingPolicy` (with cost $|E| \cdot b$ and budget $q B$) is equivalent to
Equation (19)'s `IsPosteriorPowerFeasible`. -/
theorem uniformClosedLoopProbingPolicy_mem_admissibleMarginalPolicies_singleSlot_iff
    {M : ℕ} [NeZero M] {P : Type*} [Fintype P] (q : ℕ) (ν B : ℝ) (n₀ : ℕ) (val : P → ℝ≥0)
    (b_idx : ∀ j : Fin 1, (Fin j.1 → Bool) → P) :
    uniformClosedLoopProbingPolicy M n₀ b_idx ∈
      admissibleMarginalPolicies M 1
        (fun eb s ↦ probedBeamChannelKernel q ν (eb.1, val eb.2) s)
        (fun eb ↦ (eb.1.card : ℝ) * (val eb.2 : ℝ)) ((q : ℝ) * B) ↔
      IsPosteriorPowerFeasible M q ν B n₀ (fun j z ↦ val (b_idx j z)) := by
  classical
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let K : Finset (Fin M) × P → Fin M → PMF Bool :=
    fun eb s ↦ probedBeamChannelKernel q ν (eb.1, val eb.2) s
  let cost : Finset (Fin M) × P → ℝ := fun eb ↦ (eb.1.card : ℝ) * (val eb.2 : ℝ)
  let π := uniformClosedLoopProbingPolicy M n₀ b_idx
  let p₀ : P := b_idx ⟨0, Nat.one_pos⟩ Fin.elim0
  let n₁ : ℕ := semiBisectionBeamCount n₀ M
  have hS_ne : ((Finset.univ : Finset (Fin M)).powersetCard n₁).Nonempty :=
    Finset.powersetCard_nonempty.2 (by simpa [n₁] using semiBisectionBeamCount_le n₀ M)
  have hπ0 : π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 =
      (PaperLib.PMF.uniformOfFinset ((Finset.univ : Finset (Fin M)).powersetCard n₁) hS_ne).map
        (fun E ↦ (E, p₀)) := by
    simp [π, p₀, n₁, uniformClosedLoopProbingPolicy_apply, trueAlignmentCandidateSet_zero]
  have hsupp_cost : ∀ eb : Finset (Fin M) × P,
      (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal * cost eb =
        (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal * ((n₁ : ℝ) * (val p₀ : ℝ)) := by
    intro eb
    by_cases h0 : (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal = 0
    · rw [h0, zero_mul, zero_mul]
    · have hmem : eb ∈ (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0).support := by
        rw [PMF.mem_support_iff]
        intro hzero
        exact h0 (by rw [hzero, ENNReal.toReal_zero])
      rw [hπ0, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨E, hE, rfl⟩
      have hE' : E ∈ (Finset.univ : Finset (Fin M)).powersetCard n₁ := by
        rw [PMF.mem_support_iff, PaperLib.PMF.uniformOfFinset_def, PMF.ofFinset_apply] at hE
        by_contra hnot
        exact hE (Set.indicator_of_notMem (mt Finset.mem_coe.1 hnot) _)
      rw [Finset.mem_powersetCard] at hE'
      dsimp [cost]
      rw [hE'.2]
  have hlhs_eq : (∑ p : Fin M × (Fin 1 → Finset (Fin M) × P) × (Fin 1 → Bool),
      (blockJointPMF M K π p).toReal * cost (p.2.1 ⟨0, Nat.one_pos⟩)) =
      (n₁ : ℝ) * (val p₀ : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm, ← (Equiv.funUnique (Fin 1) (Finset (Fin M) × P)).symm.sum_comp]
    have h_x : ∀ eb : Finset (Fin M) × P,
        (∑ s : Fin M, ∑ z : Fin 1 → Bool,
          (blockJointPMF M K π (s, fun _ ↦ eb, z)).toReal * cost eb) =
          (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal * cost eb := fun eb ↦ by
      have h_s : ∀ s : Fin M,
          (∑ z : Fin 1 → Bool,
            (blockJointPMF M K π (s, fun _ ↦ eb, z)).toReal * cost eb) =
            (M : ℝ)⁻¹ * ((π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal * cost eb) := by
        intro s
        rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
        have hprob : ∀ zb : Bool,
            (blockJointPMF M K π (s, fun _ ↦ eb, fun _ ↦ zb)).toReal =
              (M : ℝ)⁻¹ * (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal *
                (K eb s zb).toReal := fun zb ↦ by
          rw [blockJointPMF_apply, directedPolicyProb_def, Fin.prod_univ_one, Fin.prod_univ_one]
          have hz0 : (0 : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
          rw [hz0]
          have hx_el : (fun k : Fin (⟨0, Nat.one_pos⟩ : Fin 1).1 ↦ eb) = Fin.elim0 := by
            funext k; exact Fin.elim0 k
          have hz_el : (fun k : Fin (⟨0, Nat.one_pos⟩ : Fin 1).1 ↦ zb) = Fin.elim0 := by
            funext k; exact Fin.elim0 k
          rw [hx_el, hz_el, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ENNReal.toReal_natCast]
        change (blockJointPMF M K π (s, fun _ ↦ eb, fun _ ↦ true)).toReal * cost eb +
            (blockJointPMF M K π (s, fun _ ↦ eb, fun _ ↦ false)).toReal * cost eb = _
        rw [hprob true, hprob false]
        have hsumK : (K eb s true).toReal + (K eb s false).toReal = 1 := by
          simpa [Fintype.sum_bool] using (K eb s).sum_toReal_eq_one
        calc (M : ℝ)⁻¹ * (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal *
              (K eb s true).toReal * cost eb +
            (M : ℝ)⁻¹ * (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal *
              (K eb s false).toReal * cost eb
            = (M : ℝ)⁻¹ * ((π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal * cost eb) *
              ((K eb s true).toReal + (K eb s false).toReal) := by ring
          _ = (M : ℝ)⁻¹ * ((π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal * cost eb) := by
              rw [hsumK, mul_one]
      simp_rw [h_s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
    trans ∑ eb : Finset (Fin M) × P,
        (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0 eb).toReal * cost eb
    · refine Finset.sum_congr rfl fun eb _ ↦ h_x eb
    · simp_rw [hsupp_cost, ← Finset.sum_mul,
        (π ⟨0, Nat.one_pos⟩ Fin.elim0 Fin.elim0).sum_toReal_eq_one, one_mul]
  rw [mem_admissibleMarginalPolicies_iff, isPosteriorPowerFeasible_iff]
  constructor
  · intro h j
    have hj : j = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
    subst hj
    rw [slotExpectedProbingEnergy_zero hM q ν Nat.one_pos n₀]
    exact hlhs_eq ▸ h ⟨0, Nat.one_pos⟩
  · intro h j
    have hj : j = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
    subst hj
    have h0 := h ⟨0, Nat.one_pos⟩
    rw [slotExpectedProbingEnergy_zero hM q ν Nat.one_pos n₀] at h0
    rwa [hlhs_eq]

end SingleSlotEquivalence

/-! ### 3. Two-Slot Feedback Revelation Bound -/

section DisjointSupportBound

/-- **Upper bound $\log 2$ on two-slot `blockSensingRate` when slot-2 input reveals $Z_1$**:
for any two-slot causal policy $\pi$ (deterministic or randomized) whose slot-2 support is
disjoint between $Z_1 = \mathrm{true}$ and $Z_1 = \mathrm{false}$, conditioning on
$\underline{X}^2$ determines $Z_1$ almost surely, so
$I(\underline{S}; Z^2 \mid \underline{X}^2) \le H(Z_2) \le \log 2$. -/
theorem blockSensingRate_twoSlot_le_log_two_of_disjoint_support {M : ℕ} [NeZero M]
    {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy 2 X)
    (hdisj : ∀ x₀ x₁ : X,
      π 1 (fun _ ↦ x₀) (fun _ ↦ true) x₁ ≠ 0 → π 1 (fun _ ↦ x₀) (fun _ ↦ false) x₁ = 0) :
    blockSensingRate M K π ≤ Real.log 2 := by
  classical
  let Ω := Fin M × (Fin 2 → X) × (Fin 2 → Bool)
  let P : Measure Ω := (blockJointPMF M K π).toMeasure
  have hS : AEMeasurable (fun p : Ω ↦ p.1) P := Measurable.of_discrete.aemeasurable
  have hX : AEMeasurable (fun p : Ω ↦ p.2.1) P := Measurable.of_discrete.aemeasurable
  have hZ : AEMeasurable (fun p : Ω ↦ p.2.2) P := Measurable.of_discrete.aemeasurable
  have hZ0 : AEMeasurable (fun p : Ω ↦ p.2.2 0) P := Measurable.of_discrete.aemeasurable
  have hZ1 : AEMeasurable (fun p : Ω ↦ p.2.2 1) P := Measurable.of_discrete.aemeasurable
  have hZ1X : AEMeasurable (fun p : Ω ↦ (p.2.2 1, p.2.1)) P := Measurable.of_discrete.aemeasurable
  have hrate_le : blockSensingRate M K π ≤
      condEntropyRVReal (fun p : Ω ↦ p.2.2) (fun p : Ω ↦ p.2.1) P := by
    rw [blockSensingRate_def, condMutualInfoRVReal_comm hS hZ hX,
      condMutualInfoRVReal_eq_cond_sub hZ hS hX]
    have hnn := condEntropyRVReal_nonneg (fun p : Ω ↦ p.2.2) (fun p : Ω ↦ (p.1, p.2.1)) P
    linarith
  let e : (Bool × Bool) ≃ᵐ (Fin 2 → Bool) :=
    { toFun := fun b i ↦ if i = 0 then b.1 else b.2
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp_e : (e ∘ fun p : Ω ↦ (p.2.2 0, p.2.2 1)) = fun p : Ω ↦ p.2.2 := by
    ext p i
    fin_cases i <;> rfl
  have hcond_split : condEntropyRVReal (fun p : Ω ↦ p.2.2) (fun p : Ω ↦ p.2.1) P =
      condEntropyRVReal (fun p : Ω ↦ p.2.2 1) (fun p : Ω ↦ p.2.1) P +
        condEntropyRVReal (fun p : Ω ↦ p.2.2 0) (fun p : Ω ↦ (p.2.2 1, p.2.1)) P := by
    rw [← hcomp_e, condEntropyRVReal_comp_equiv_left e Measurable.of_discrete.aemeasurable hX,
      condEntropyRVReal_prod_left hZ0 hZ1 hX]
  let g : (Fin 2 → X) → Bool :=
    fun x ↦ decide (π 1 (fun _ ↦ x 0) (fun _ ↦ true) (x 1) ≠ 0)
  let g' : Bool × (Fin 2 → X) → Bool := fun bx ↦ g bx.2
  have hae : (fun p : Ω ↦ (p.2.2 0, (p.2.2 1, p.2.1))) =ᵐ[P]
      fun p : Ω ↦ (g' (p.2.2 1, p.2.1), (p.2.2 1, p.2.1)) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {p : Ω | ¬(p.2.2 0, (p.2.2 1, p.2.1)) = (g' (p.2.2 1, p.2.1), (p.2.2 1, p.2.1))} ⊆
        {p : Ω | blockJointPMF M K π p = 0} := by
      intro p hp
      change blockJointPMF M K π p = 0
      by_contra hne
      rcases p with ⟨s, x, z⟩
      rw [blockJointPMF_apply] at hne
      have hdir : directedPolicyProb π x z ≠ 0 :=
        fun hd ↦ hne (by rw [hd, mul_zero, zero_mul])
      rw [directedPolicyProb_def, Fin.prod_univ_two] at hdir
      have h1 : π 1 (fun k : Fin (1 : Fin 2).1 ↦ x ⟨k.1, k.2.trans (1 : Fin 2).2⟩)
          (fun k : Fin (1 : Fin 2).1 ↦ z ⟨k.1, k.2.trans (1 : Fin 2).2⟩) (x 1) ≠ 0 :=
        right_ne_zero_of_mul hdir
      have hx_pre : (fun k : Fin (1 : Fin 2).1 ↦ x ⟨k.1, k.2.trans (1 : Fin 2).2⟩) =
          fun _ ↦ x 0 := by
        funext k; fin_cases k; rfl
      have hz_pre : (fun k : Fin (1 : Fin 2).1 ↦ z ⟨k.1, k.2.trans (1 : Fin 2).2⟩) =
          fun _ ↦ z 0 := by
        funext k; fin_cases k; rfl
      rw [hx_pre, hz_pre] at h1
      have hgz : z 0 = g x := by
        rcases Bool.dichotomy (z 0) with hz0 | hz0
        · rw [hz0] at h1 ⊢
          have ht0 : π 1 (fun _ ↦ x 0) (fun _ ↦ true) (x 1) = 0 := by
            by_contra ht_ne
            exact h1 (hdisj (x 0) (x 1) ht_ne)
          symm
          rw [decide_eq_false_iff_not, not_not]
          exact ht0
        · rw [hz0] at h1 ⊢
          symm
          rw [decide_eq_true_eq]
          exact h1
      exact hp (Prod.ext hgz rfl)
    refine measure_mono_null hsub ?_
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [Set.indicator_apply]
    split_ifs with hp0
    · exact hp0
    · rfl
  have hcond0 : condEntropyRVReal (fun p : Ω ↦ p.2.2 0) (fun p : Ω ↦ (p.2.2 1, p.2.1)) P = 0 := by
    rw [condEntropyRVReal_def, Measure.map_congr hae]
    exact condEntropyRVReal_comp_self (g := g') Measurable.of_discrete hZ1X
  have hcond1 : condEntropyRVReal (fun p : Ω ↦ p.2.2 1) (fun p : Ω ↦ p.2.1) P ≤ Real.log 2 := by
    calc condEntropyRVReal (fun p : Ω ↦ p.2.2 1) (fun p : Ω ↦ p.2.1) P
        ≤ shannonEntropyRVReal (fun p : Ω ↦ p.2.2 1) P :=
          condEntropyRVReal_le_shannonEntropyRVReal hZ1 hX
      _ = pmfShannonEntropyReal ((blockJointPMF M K π).map fun p : Ω ↦ p.2.2 1) := by
          rw [shannonEntropyRVReal_def, PMF.toMeasure_map (hf := Measurable.of_discrete),
            shannonEntropyReal_toMeasure]
      _ ≤ Real.log (Fintype.card Bool) := pmfShannonEntropyReal_le_log_card _
      _ = Real.log 2 := by simp
  linarith

end DisjointSupportBound

end Papers.arxiv_2508_20997

end
