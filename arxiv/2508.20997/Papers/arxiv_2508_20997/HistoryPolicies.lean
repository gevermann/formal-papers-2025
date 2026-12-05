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

public import Papers.arxiv_2508_20997.ChannelIdentities
public import Papers.arxiv_2508_20997.DynamicProgramming

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# History-Dependent vs. Belief-Markov Policies (`arXiv:2508.20997`, Section III-A)

Formalization of general history-dependent causal policies (`HistoryPolicy`), embedding of
belief-Markov policies via `iteratedBayesStep`, dynamic programming verification for history and
belief-Markov policies (`\label{lemma:input-dis-replace}`, Part 2, and
`\label{alg:dynamic-programming}`), canonical bridges to `blockJointPMF` and `blockSensingRate`,
and comparison between marginal and per-belief power constraints from Siyao Li, Shuangyang Li,
and Giuseppe
Caire, *On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
Feedback* (`arXiv:2508.20997v1`).

## Main declarations

- `Papers.arxiv_2508_20997.HistoryPolicy`, `Papers.arxiv_2508_20997.shiftHistoryPolicy`,
  `Papers.arxiv_2508_20997.markovToHistoryPolicy`,
  `Papers.arxiv_2508_20997.dpHistoryPolicyValue`,
  `Papers.arxiv_2508_20997.dpHistoryTerminalCondEntropy`,
  `Papers.arxiv_2508_20997.dpHistoryPolicyValue_eq_initial_sub_terminal_entropy`.
- `Papers.arxiv_2508_20997.admissibleMarkovPolicies`,
  `Papers.arxiv_2508_20997.admissibleHistoryPolicies`,
  `Papers.arxiv_2508_20997.dpHistoryPolicyValue_le_dpBellmanValue`,
  `Papers.arxiv_2508_20997.sSup_dpMarkovPolicyValue_eq_dpBellmanValue`,
  `Papers.arxiv_2508_20997.sSup_dpHistoryPolicyValue_eq_dpBellmanValue`,
  `Papers.arxiv_2508_20997.sSup_dpHistoryPolicyValue_eq_sSup_dpMarkovPolicyValue`,
  `Papers.arxiv_2508_20997.exists_optimal_markovPolicy_eq_dpBellmanValue`.
- `Papers.arxiv_2508_20997.dpHistoryTerminalCondEntropy_eq_condEntropyRVReal`,
  `Papers.arxiv_2508_20997.dpHistoryPolicyValue_eq_log_sub_condEntropy`,
  `Papers.arxiv_2508_20997.blockSensingRate_le_dpHistoryPolicyValue`,
  `Papers.arxiv_2508_20997.blockSensingRate_eq_dpHistoryPolicyValue_of_indep`.
- `Papers.arxiv_2508_20997.admissibleHistoryPolicies_subset_admissibleMarginalPolicies`.

## Source correspondence

- Lemma 1 (`\label{lemma:input-dis-replace}`, Part 2, lines 551–560):
  `sSup_dpHistoryPolicyValue_eq_sSup_dpMarkovPolicyValue`.
- Algorithm 1 (`\label{alg:dynamic-programming}`, lines 610–663): `dpHistoryPolicyValue`,
  `sSup_dpMarkovPolicyValue_eq_dpBellmanValue`, `sSup_dpHistoryPolicyValue_eq_dpBellmanValue`,
  `exists_optimal_markovPolicy_eq_dpBellmanValue`.
- Definition 2 (`\label{def:sensing-rate}`, line 262) vs. Algorithm 1 (lines 613, 624):
  `admissibleHistoryPolicies_subset_admissibleMarginalPolicies` (see
  `Papers/arxiv_2508_20997/PowerConstraints.lean` for the strict $\mathsf{Q} \ge 2$ separation).

## Formalization Notes

None (see `Papers/arxiv_2508_20997/PowerConstraints.lean` for the marginal vs. per-belief power
constraint separation).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_20997

/-! ### 1. History-Dependent Policies & Bellman Verification -/

section HistoryDependentPolicies

variable {M : ℕ} {X : Type*}

/-- General history-dependent causal policy sequence over $Q$ slots, identified directly with
`CausalInputPolicy Q X`. -/
abbrev HistoryPolicy (Q : ℕ) (X : Type*) : Type _ := CausalInputPolicy Q X

/-- Residual $Q$-slot history-dependent causal policy after observing $(x_0, z_0)$ at slot $0$. -/
def shiftHistoryPolicy {Q : ℕ} (π : HistoryPolicy (Q + 1) X) (x₀ : X) (z₀ : Bool) :
    HistoryPolicy Q X :=
  fun t x_prev z_prev ↦ π t.succ (Fin.cons x₀ x_prev) (Fin.cons z₀ z_prev)

/-- Pointwise evaluation of `shiftHistoryPolicy`. -/
@[simp, grind =]
lemma shiftHistoryPolicy_apply {Q : ℕ} (π : HistoryPolicy (Q + 1) X) (x₀ : X) (z₀ : Bool)
    (t : Fin Q) (x_prev : Fin t.val → X) (z_prev : Fin t.val → Bool) :
    shiftHistoryPolicy π x₀ z₀ t x_prev z_prev =
      π t.succ (Fin.cons x₀ x_prev) (Fin.cons z₀ z_prev) := rfl

/-- Canonical embedding of a belief-Markov policy $\underline{\pi}$ starting from belief $k$ into a
history-dependent causal policy via `iteratedBayesStep`. -/
def markovToHistoryPolicy {Q : ℕ} (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ)
    (π : Fin Q → (Fin M → ℝ) → PMF X) : HistoryPolicy Q X :=
  fun t x_prev z_prev ↦ π t (iteratedBayesStep W k x_prev z_prev)

/-- Shifting `markovToHistoryPolicy` after $(x_0, z_0)$ coincides with `markovToHistoryPolicy` for
`Fin.tail π` from `bayesStepFunc W k x₀ z₀`. -/
lemma shiftHistoryPolicy_markovToHistoryPolicy {Q : ℕ} (W : Bool → X → Fin M → ℝ)
    (k : Fin M → ℝ) (π : Fin (Q + 1) → (Fin M → ℝ) → PMF X) (x₀ : X) (z₀ : Bool) :
    shiftHistoryPolicy (markovToHistoryPolicy W k π) x₀ z₀ =
      markovToHistoryPolicy W (bayesStepFunc W k x₀ z₀) (Fin.tail π) := by
  funext t x_prev z_prev
  simp only [shiftHistoryPolicy_apply, markovToHistoryPolicy, Fin.tail, iteratedBayesStep_cons]

/-- Total expected sensing reward $J(\underline{\pi}_{\mathrm{hist}}, k)$ of a general
history-dependent causal policy sequence starting from belief $k$ (line 606). -/
def dpHistoryPolicyValue [Fintype X] (W : Bool → X → Fin M → ℝ) :
    {Q : ℕ} → HistoryPolicy Q X → (Fin M → ℝ) → ℝ
  | 0, _, _ => 0
  | Q + 1, π, k =>
    stageMutualInfoReward W k (π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0) +
      ∑ x : X, (π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 x).toReal * ∑ z : Bool,
        stageFeedbackProb W k x z *
          dpHistoryPolicyValue W (shiftHistoryPolicy π x z) (bayesStepFunc W k x z)

/-- At $Q = 0$, `dpHistoryPolicyValue` is $0$. -/
@[simp, grind =]
lemma dpHistoryPolicyValue_zero [Fintype X] (W : Bool → X → Fin M → ℝ)
    (π : HistoryPolicy 0 X) (k : Fin M → ℝ) : dpHistoryPolicyValue W π k = 0 := rfl

/-- At $Q + 1$, `dpHistoryPolicyValue` unfolds into slot-$0$ reward plus expected future reward. -/
@[simp, grind =]
lemma dpHistoryPolicyValue_succ [Fintype X] {Q : ℕ} (W : Bool → X → Fin M → ℝ)
    (π : HistoryPolicy (Q + 1) X) (k : Fin M → ℝ) :
    dpHistoryPolicyValue W π k =
      stageMutualInfoReward W k (π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0) +
        ∑ x : X, (π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 x).toReal * ∑ z : Bool,
          stageFeedbackProb W k x z *
            dpHistoryPolicyValue W (shiftHistoryPolicy π x z) (bayesStepFunc W k x z) := rfl

/-- Evaluating `dpHistoryPolicyValue` on `markovToHistoryPolicy W k π` yields `dpPolicyValue W π k`
(lines 606–607). -/
@[simp, grind =]
theorem dpHistoryPolicyValue_markovToHistoryPolicy [Fintype X] {Q : ℕ}
    (W : Bool → X → Fin M → ℝ) (π : Fin Q → (Fin M → ℝ) → PMF X) (k : Fin M → ℝ) :
    dpHistoryPolicyValue W (markovToHistoryPolicy W k π) k = dpPolicyValue W π k := by
  induction Q generalizing k with
  | zero => rfl
  | succ Q ih =>
    rw [dpHistoryPolicyValue_succ, dpPolicyValue_succ, dpActionValue_def]
    have h0 : markovToHistoryPolicy W k π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 = π 0 k := rfl
    rw [h0]
    refine congrArg (stageMutualInfoReward W k (π 0 k) + ·)
      (Finset.sum_congr rfl fun x _ ↦ congrArg ((π 0 k x).toReal * ·)
        (Finset.sum_congr rfl fun z _ ↦ ?_))
    rw [shiftHistoryPolicy_markovToHistoryPolicy, ih]

/-- Expected terminal conditional state entropy under a history-dependent causal policy. -/
def dpHistoryTerminalCondEntropy [Fintype X] (W : Bool → X → Fin M → ℝ) :
    {Q : ℕ} → HistoryPolicy Q X → (Fin M → ℝ) → ℝ
  | 0, _, k => beliefEntropy k
  | Q + 1, π, k =>
    ∑ x : X, (π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 x).toReal * ∑ z : Bool,
      stageFeedbackProb W k x z *
        dpHistoryTerminalCondEntropy W (shiftHistoryPolicy π x z) (bayesStepFunc W k x z)

/-- At $Q = 0$, `dpHistoryTerminalCondEntropy` equals `beliefEntropy k`. -/
@[simp, grind =]
lemma dpHistoryTerminalCondEntropy_zero [Fintype X] (W : Bool → X → Fin M → ℝ)
    (π : HistoryPolicy 0 X) (k : Fin M → ℝ) :
    dpHistoryTerminalCondEntropy W π k = beliefEntropy k := rfl

/-- At $Q + 1$, `dpHistoryTerminalCondEntropy` averages remaining terminal entropy over $(x, z)$. -/
@[simp, grind =]
lemma dpHistoryTerminalCondEntropy_succ [Fintype X] {Q : ℕ} (W : Bool → X → Fin M → ℝ)
    (π : HistoryPolicy (Q + 1) X) (k : Fin M → ℝ) :
    dpHistoryTerminalCondEntropy W π k =
      ∑ x : X, (π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 x).toReal * ∑ z : Bool,
        stageFeedbackProb W k x z *
          dpHistoryTerminalCondEntropy W (shiftHistoryPolicy π x z)
            (bayesStepFunc W k x z) := rfl

/-- **Telescoping entropy identity for general history-dependent causal policies** (line 603):
$J(\underline{\pi}_{\mathrm{hist}}, k) =
H(k) - H(\underline{S} \mid \underline{X}^{\mathsf{Q}}, Z^{\mathsf{Q}})$. -/
theorem dpHistoryPolicyValue_eq_initial_sub_terminal_entropy [Fintype X] {Q : ℕ}
    (W : Bool → X → Fin M → ℝ) (π : HistoryPolicy Q X) (k : Fin M → ℝ) :
    dpHistoryPolicyValue W π k = beliefEntropy k - dpHistoryTerminalCondEntropy W π k := by
  induction Q generalizing k with
  | zero => simp
  | succ Q ih =>
    rw [dpHistoryPolicyValue_succ, stageMutualInfoReward_def, dpHistoryTerminalCondEntropy_succ]
    have hsum : (∑ x : X, (π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 x).toReal * ∑ z : Bool,
        stageFeedbackProb W k x z *
          dpHistoryPolicyValue W (shiftHistoryPolicy π x z) (bayesStepFunc W k x z)) =
      (∑ x : X, (π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 x).toReal * ∑ z : Bool,
        stageFeedbackProb W k x z * beliefEntropy (bayesStepFunc W k x z)) -
      (∑ x : X, (π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 x).toReal * ∑ z : Bool,
        stageFeedbackProb W k x z *
          dpHistoryTerminalCondEntropy W (shiftHistoryPolicy π x z)
            (bayesStepFunc W k x z)) := by
      simp_rw [ih, mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    linarith

/-- Set of admissible belief-Markov policy sequences over $Q$ slots taking values in $A$. -/
def admissibleMarkovPolicies (Q : ℕ) (A : Set (PMF X)) : Set (Fin Q → (Fin M → ℝ) → PMF X) :=
  {π | ∀ (t : Fin Q) (k : Fin M → ℝ), π t k ∈ A}

/-- Membership characterization for `admissibleMarkovPolicies`. -/
@[simp, grind =]
lemma mem_admissibleMarkovPolicies_iff (Q : ℕ) (A : Set (PMF X))
    (π : Fin Q → (Fin M → ℝ) → PMF X) :
    π ∈ admissibleMarkovPolicies Q A ↔ ∀ (t : Fin Q) (k : Fin M → ℝ), π t k ∈ A := Iff.rfl

/-- Set of admissible history-dependent causal policy sequences over $Q$ slots in $A$. -/
def admissibleHistoryPolicies (Q : ℕ) (A : Set (PMF X)) : Set (HistoryPolicy Q X) :=
  {π | ∀ (t : Fin Q) (x_prev : Fin t.val → X) (z_prev : Fin t.val → Bool), π t x_prev z_prev ∈ A}

/-- Membership characterization for `admissibleHistoryPolicies`. -/
@[simp, grind =]
lemma mem_admissibleHistoryPolicies_iff (Q : ℕ) (A : Set (PMF X)) (π : HistoryPolicy Q X) :
    π ∈ admissibleHistoryPolicies Q A ↔
      ∀ (t : Fin Q) (x_prev : Fin t.val → X) (z_prev : Fin t.val → Bool),
        π t x_prev z_prev ∈ A := Iff.rfl

/-- Every admissible belief-Markov policy embeds into `admissibleHistoryPolicies Q A`. -/
theorem markovToHistoryPolicy_mem_admissibleHistoryPolicies {Q : ℕ}
    (W : Bool → X → Fin M → ℝ) (k : Fin M → ℝ) {A : Set (PMF X)}
    {π : Fin Q → (Fin M → ℝ) → PMF X} (hπ : π ∈ admissibleMarkovPolicies Q A) :
    markovToHistoryPolicy W k π ∈ admissibleHistoryPolicies Q A :=
  fun t x_prev z_prev ↦ hπ t (iteratedBayesStep W k x_prev z_prev)

/-- **Bellman upper bound for general history-dependent causal policies**:
Every history-dependent causal policy in `admissibleHistoryPolicies Q A` has total expected sensing
reward at most `dpBellmanValue W A Q k`. -/
theorem dpHistoryPolicyValue_le_dpBellmanValue [Fintype X] {Q : ℕ}
    (W : Bool → X → Fin M → ℝ) (hW_nonneg : ∀ z x m, 0 ≤ W z x m)
    (A : Set (PMF X)) {π : HistoryPolicy Q X} (hπ : π ∈ admissibleHistoryPolicies Q A)
    {k : Fin M → ℝ} (hk : ∀ m, 0 ≤ k m) :
    dpHistoryPolicyValue W π k ≤ dpBellmanValue W A Q k := by
  induction Q generalizing k with
  | zero => simp
  | succ Q ih =>
    rw [dpHistoryPolicyValue_succ, dpBellmanValue_succ]
    have h0 : π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 ∈ A :=
      hπ ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0
    have hshift : ∀ (x : X) (z : Bool), shiftHistoryPolicy π x z ∈ admissibleHistoryPolicies Q A :=
      fun x z t x_prev z_prev ↦ hπ t.succ (Fin.cons x x_prev) (Fin.cons z z_prev)
    have h_step : dpHistoryPolicyValue W π k ≤
        dpActionValue W (dpBellmanValue W A Q) k (π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0) := by
      rw [dpHistoryPolicyValue_succ, dpActionValue_def]
      refine add_le_add_right (Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left
            (ih (hshift x z) (bayesStepFunc_nonneg W k x z hk (hW_nonneg z x)))
            (stageFeedbackProb_nonneg W k x z hk (hW_nonneg z x)))
          ENNReal.toReal_nonneg) _
    exact h_step.trans (dpActionValue_le_dpBellmanStep W A (dpBellmanValue W A Q) k h0)

/-- Every admissible belief-Markov policy in `admissibleMarkovPolicies Q A` has total expected
sensing reward at most `dpBellmanValue W A Q k`. -/
theorem dpPolicyValue_le_dpBellmanValue [Fintype X] {Q : ℕ}
    (W : Bool → X → Fin M → ℝ) (hW_nonneg : ∀ z x m, 0 ≤ W z x m)
    (A : Set (PMF X)) {π : Fin Q → (Fin M → ℝ) → PMF X}
    (hπ : π ∈ admissibleMarkovPolicies Q A) {k : Fin M → ℝ} (hk : ∀ m, 0 ≤ k m) :
    dpPolicyValue W π k ≤ dpBellmanValue W A Q k := by
  rw [← dpHistoryPolicyValue_markovToHistoryPolicy W π k]
  exact dpHistoryPolicyValue_le_dpBellmanValue W hW_nonneg A
    (markovToHistoryPolicy_mem_admissibleHistoryPolicies W k hπ) hk

/-- Existence of an $\varepsilon$-optimal belief-Markov policy in `admissibleMarkovPolicies Q A`
attaining `dpBellmanValue W A Q k` within $Q \cdot \delta$ simultaneously for all simplex
beliefs. -/
theorem exists_markovPolicy_ge_dpBellmanValue_sub [Fintype X] (Q : ℕ)
    (W : Bool → X → Fin M → ℝ) (hW_nonneg : ∀ z x m, 0 ≤ W z x m)
    (hW_sum : ∀ x m, W true x m + W false x m = 1)
    {A : Set (PMF X)} (hA : A.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ π ∈ admissibleMarkovPolicies Q A, ∀ k : Fin M → ℝ, IsProbDist k →
      dpBellmanValue W A Q k - (Q : ℝ) * δ ≤ dpPolicyValue W π k := by
  induction Q with
  | zero => exact ⟨fun t _ ↦ Fin.elim0 t, fun t _ ↦ Fin.elim0 t, fun k _ ↦ by simp⟩
  | succ Q ih =>
    obtain ⟨π_tail, hπ_tail_mem, hπ_tail⟩ := ih
    have h_stage0 : ∀ k : Fin M → ℝ, ∃ π₀ ∈ A,
        dpBellmanValue W A (Q + 1) k - δ ≤
          dpActionValue W (dpBellmanValue W A Q) k π₀ := fun k ↦ by
      have hlt : dpBellmanValue W A (Q + 1) k - δ <
          sSup (dpActionValue W (dpBellmanValue W A Q) k '' A) := by
        rw [← dpBellmanStep_def, ← dpBellmanValue_succ]; linarith
      obtain ⟨_, ⟨π₀, hπ₀, rfl⟩, hle⟩ :=
        exists_lt_of_lt_csSup (hA.image (dpActionValue W (dpBellmanValue W A Q) k)) hlt
      exact ⟨π₀, hπ₀, hle.le⟩
    choose π₀ hπ₀_mem hπ₀_val using h_stage0
    let π : Fin (Q + 1) → (Fin M → ℝ) → PMF X := Fin.cons π₀ π_tail
    have hπ_mem : π ∈ admissibleMarkovPolicies (Q + 1) A := fun t k ↦
      Fin.cases (hπ₀_mem k) (fun i ↦ hπ_tail_mem i k) t
    refine ⟨π, hπ_mem, fun k hk ↦ ?_⟩
    rw [dpPolicyValue_succ]
    have h0 : π 0 k = π₀ k := rfl
    have htail : Fin.tail π = π_tail := by ext i k'; rfl
    rw [h0, htail]
    have h_step : dpActionValue W (dpBellmanValue W A Q) k (π₀ k) - (Q : ℝ) * δ ≤
        dpActionValue W (dpPolicyValue W π_tail) k (π₀ k) := by
      rw [dpActionValue_def, dpActionValue_def]
      have h_prob_sum :
          (∑ x : X, (π₀ k x).toReal * ∑ z : Bool, stageFeedbackProb W k x z) = 1 := by
        have h_z : ∀ x : X, (∑ z : Bool, stageFeedbackProb W k x z) = 1 := fun x ↦ by
          rw [sum_bool_stageFeedbackProb W k x (hW_sum x), hk.2]
        simp_rw [h_z, mul_one, PMF.sum_toReal_eq_one]
      have h_diff : (∑ x : X, (π₀ k x).toReal * ∑ z : Bool,
          stageFeedbackProb W k x z * dpBellmanValue W A Q (bayesStepFunc W k x z)) -
          (Q : ℝ) * δ =
        ∑ x : X, (π₀ k x).toReal * ∑ z : Bool,
          stageFeedbackProb W k x z *
            (dpBellmanValue W A Q (bayesStepFunc W k x z) - (Q : ℝ) * δ) := by
        calc (∑ x : X, (π₀ k x).toReal * ∑ z : Bool,
              stageFeedbackProb W k x z * dpBellmanValue W A Q (bayesStepFunc W k x z)) -
              (Q : ℝ) * δ
            = (∑ x : X, (π₀ k x).toReal * ∑ z : Bool,
                stageFeedbackProb W k x z * dpBellmanValue W A Q (bayesStepFunc W k x z)) -
              (∑ x : X, (π₀ k x).toReal * ∑ z : Bool, stageFeedbackProb W k x z) *
                ((Q : ℝ) * δ) := by rw [h_prob_sum, one_mul]
          _ = ∑ x : X, (π₀ k x).toReal * ∑ z : Bool,
                stageFeedbackProb W k x z *
                  (dpBellmanValue W A Q (bayesStepFunc W k x z) - (Q : ℝ) * δ) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [mul_assoc, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact congrArg ((π₀ k x).toReal * ·) (Finset.sum_congr rfl fun z _ ↦ by ring)
      have h_mono : (∑ x : X, (π₀ k x).toReal * ∑ z : Bool,
          stageFeedbackProb W k x z *
            (dpBellmanValue W A Q (bayesStepFunc W k x z) - (Q : ℝ) * δ)) ≤
        ∑ x : X, (π₀ k x).toReal * ∑ z : Bool,
          stageFeedbackProb W k x z * dpPolicyValue W π_tail (bayesStepFunc W k x z) := by
        refine Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ ?_) ENNReal.toReal_nonneg
        by_cases hPz : stageFeedbackProb W k x z = 0
        · rw [hPz, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            (hπ_tail (bayesStepFunc W k x z)
              (isProbDist_bayesStepFunc hk W x z (hW_nonneg z x) hPz))
            (stageFeedbackProb_nonneg W k x z hk.1 (hW_nonneg z x))
      linarith
    have hcast : ((Q + 1 : ℕ) : ℝ) * δ = (Q : ℝ) * δ + δ := by push_cast; ring
    linarith [hπ₀_val k]

/-- **Dynamic Programming Verification Theorem for Belief-Markov Policies
(Algorithm 1)**:
The supremum of $J(\underline{\pi}, k)$ over all admissible belief-Markov policy sequences equals
`dpBellmanValue W A Q k`. -/
theorem sSup_dpMarkovPolicyValue_eq_dpBellmanValue [Fintype X] (Q : ℕ)
    (W : Bool → X → Fin M → ℝ) (hW_nonneg : ∀ z x m, 0 ≤ W z x m)
    (hW_sum : ∀ x m, W true x m + W false x m = 1)
    {A : Set (PMF X)} (hA : A.Nonempty) {k : Fin M → ℝ} (hk : IsProbDist k) :
    sSup ((fun π ↦ dpPolicyValue W π k) '' admissibleMarkovPolicies Q A) =
      dpBellmanValue W A Q k := by
  have ⟨π_const, hπ_const⟩ := hA
  have hM_nonempty : (admissibleMarkovPolicies Q A : Set (Fin Q → (Fin M → ℝ) → PMF X)).Nonempty :=
    ⟨fun _ _ ↦ π_const, fun _ _ ↦ hπ_const⟩
  have h_bdd : BddAbove ((fun π ↦ dpPolicyValue W π k) '' admissibleMarkovPolicies Q A) := by
    refine ⟨dpBellmanValue W A Q k, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩; exact dpPolicyValue_le_dpBellmanValue W hW_nonneg A hπ hk.1
  refine le_antisymm (csSup_le (hM_nonempty.image _) ?_) ?_
  · rintro _ ⟨π, hπ, rfl⟩; exact dpPolicyValue_le_dpBellmanValue W hW_nonneg A hπ hk.1
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hQ1 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    have hδ : 0 < ε / ((Q : ℝ) + 1) := div_pos hε hQ1
    obtain ⟨π, hπ_mem, hπ_ge⟩ :=
      exists_markovPolicy_ge_dpBellmanValue_sub Q W hW_nonneg hW_sum hA hδ
    have hle_sup : dpPolicyValue W π k ≤
        sSup ((fun π ↦ dpPolicyValue W π k) '' admissibleMarkovPolicies Q A) :=
      le_csSup h_bdd ⟨π, hπ_mem, rfl⟩
    have hQ_le : (Q : ℝ) * (ε / ((Q : ℝ) + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hQ1]; nlinarith [Nat.cast_nonneg (α := ℝ) Q]
    linarith [hπ_ge k hk]

/-- **Dynamic Programming Verification Theorem for History-Dependent Causal Policies**:
The supremum of $J(\underline{\pi}_{\mathrm{hist}}, k)$ over all admissible history-dependent causal
policies equals `dpBellmanValue W A Q k`. -/
theorem sSup_dpHistoryPolicyValue_eq_dpBellmanValue [Fintype X] (Q : ℕ)
    (W : Bool → X → Fin M → ℝ) (hW_nonneg : ∀ z x m, 0 ≤ W z x m)
    (hW_sum : ∀ x m, W true x m + W false x m = 1)
    {A : Set (PMF X)} (hA : A.Nonempty) {k : Fin M → ℝ} (hk : IsProbDist k) :
    sSup ((fun π ↦ dpHistoryPolicyValue W π k) '' admissibleHistoryPolicies Q A) =
      dpBellmanValue W A Q k := by
  have ⟨π_const, hπ_const⟩ := hA
  have hH_nonempty : (admissibleHistoryPolicies Q A : Set (HistoryPolicy Q X)).Nonempty :=
    ⟨fun _ _ _ ↦ π_const, fun _ _ _ ↦ hπ_const⟩
  have h_bdd :
      BddAbove ((fun π ↦ dpHistoryPolicyValue W π k) '' admissibleHistoryPolicies Q A) := by
    refine ⟨dpBellmanValue W A Q k, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩; exact dpHistoryPolicyValue_le_dpBellmanValue W hW_nonneg A hπ hk.1
  refine le_antisymm (csSup_le (hH_nonempty.image _) ?_) ?_
  · rintro _ ⟨π, hπ, rfl⟩; exact dpHistoryPolicyValue_le_dpBellmanValue W hW_nonneg A hπ hk.1
  · rw [← sSup_dpMarkovPolicyValue_eq_dpBellmanValue Q W hW_nonneg hW_sum hA hk]
    have hM_nonempty :
        (admissibleMarkovPolicies Q A : Set (Fin Q → (Fin M → ℝ) → PMF X)).Nonempty :=
      ⟨fun _ _ ↦ π_const, fun _ _ ↦ hπ_const⟩
    refine csSup_le (hM_nonempty.image _) ?_
    rintro _ ⟨π, hπ, rfl⟩
    dsimp only
    rw [← dpHistoryPolicyValue_markovToHistoryPolicy W π k]
    exact le_csSup h_bdd
      ⟨markovToHistoryPolicy W k π,
        markovToHistoryPolicy_mem_admissibleHistoryPolicies W k hπ, rfl⟩

/-- **Lemma 1 (`\label{lemma:input-dis-replace}`, Part 2: Optimality of Belief-Markov Policies
Among All History-Dependent Causal Policies)**.
Replacing $(\underline{x}^{t-1}, z^{t-1})$ by the posterior belief $\underline{k}_{t-1}$ incurs zero
loss of optimality: the supremum over all history-dependent causal policies in $A$ equals the
supremum over belief-Markov policies in $A$. -/
theorem sSup_dpHistoryPolicyValue_eq_sSup_dpMarkovPolicyValue [Fintype X] (Q : ℕ)
    (W : Bool → X → Fin M → ℝ) (hW_nonneg : ∀ z x m, 0 ≤ W z x m)
    (hW_sum : ∀ x m, W true x m + W false x m = 1)
    {A : Set (PMF X)} (hA : A.Nonempty) {k : Fin M → ℝ} (hk : IsProbDist k) :
    sSup ((fun π ↦ dpHistoryPolicyValue W π k) '' admissibleHistoryPolicies Q A) =
      sSup ((fun π ↦ dpPolicyValue W π k) '' admissibleMarkovPolicies Q A) := by
  rw [sSup_dpHistoryPolicyValue_eq_dpBellmanValue Q W hW_nonneg hW_sum hA hk,
    sSup_dpMarkovPolicyValue_eq_dpBellmanValue Q W hW_nonneg hW_sum hA hk]

/-- **Exact Optimal Policy Sequence Attainment (Algorithm 1,
lines 610–611, 644–661)**: on a finite signal alphabet `X`, whenever `admissibleStagePolicies b B`
is nonempty, there exists an admissible belief-Markov policy sequence
$\underline{\pi}^\star = \{\pi_1^\star, \dots, \pi_{\mathsf{Q}}^\star\}$ attaining
`dpBellmanValue W (admissibleStagePolicies b B) Q k` exactly at every belief $k$ on the simplex. -/
theorem exists_optimal_markovPolicy_eq_dpBellmanValue [Fintype X] (Q : ℕ)
    (W : Bool → X → Fin M → ℝ) (hW_nonneg : ∀ z x m, 0 ≤ W z x m)
    (b : X → ℝ) (B : ℝ) (hA : (admissibleStagePolicies b B).Nonempty) :
    ∃ π ∈ admissibleMarkovPolicies Q (admissibleStagePolicies b B),
      ∀ k : Fin M → ℝ, IsProbDist k →
        dpPolicyValue W π k = dpBellmanValue W (admissibleStagePolicies b B) Q k := by
  induction Q with
  | zero => exact ⟨fun t _ ↦ Fin.elim0 t, fun t _ ↦ Fin.elim0 t, fun _ _ ↦ rfl⟩
  | succ Q ih =>
    obtain ⟨π_tail, hπ_tail_mem, hπ_tail_eq⟩ := ih
    have hstage : ∀ k : Fin M → ℝ, ∃ π₀ ∈ admissibleStagePolicies b B,
        dpActionValue W (dpBellmanValue W (admissibleStagePolicies b B) Q) k π₀ =
          dpBellmanValue W (admissibleStagePolicies b B) (Q + 1) k := fun k ↦
      exists_optimal_stagePolicy_of_admissibleStagePolicies W
        (dpBellmanValue W (admissibleStagePolicies b B) Q) k b B hA
    choose π₀ hπ₀_mem hπ₀_eq using hstage
    let π : Fin (Q + 1) → (Fin M → ℝ) → PMF X := Fin.cons π₀ π_tail
    have hπ_mem : π ∈ admissibleMarkovPolicies (Q + 1) (admissibleStagePolicies b B) := fun t k ↦
      Fin.cases (hπ₀_mem k) (fun i ↦ hπ_tail_mem i k) t
    refine ⟨π, hπ_mem, fun k hk ↦ ?_⟩
    rw [dpPolicyValue_succ]
    have h0 : π 0 k = π₀ k := rfl
    have htail : Fin.tail π = π_tail := by ext i k'; rfl
    rw [h0, htail, ← hπ₀_eq k, dpActionValue_def, dpActionValue_def]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ congrArg ((π₀ k x).toReal * ·)
      (Finset.sum_congr rfl fun z _ ↦ ?_)
    by_cases hPz : stageFeedbackProb W k x z = 0
    · rw [hPz, zero_mul, zero_mul]
    · rw [hπ_tail_eq (bayesStepFunc W k x z)
        (isProbDist_bayesStepFunc hk W x z (hW_nonneg z x) hPz)]

end HistoryDependentPolicies

/-! ### 2. Canonical Bridges to `SystemModel` and `PosteriorBelief` -/

section CanonicalHistoryBridges

private lemma directedPolicyProb_cons {Q : ℕ} {X : Type*} (π : HistoryPolicy (Q + 1) X)
    (x₀ : X) (z₀ : Bool) (x : Fin Q → X) (z : Fin Q → Bool) :
    directedPolicyProb π (Fin.cons (α := fun _ ↦ X) x₀ x)
        (Fin.cons (α := fun _ ↦ Bool) z₀ z) =
      π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 x₀ *
        directedPolicyProb (shiftHistoryPolicy π x₀ z₀) x z := by
  rw [directedPolicyProb_def, Fin.prod_univ_succ, directedPolicyProb_def]
  congr 1
  · have hzero : (0 : Fin (Q + 1)) = ⟨0, Nat.succ_pos Q⟩ := rfl
    rw [hzero]
    have hx0 : (fun k : Fin (⟨0, Nat.succ_pos Q⟩ : Fin (Q + 1)).1 ↦
        Fin.cons (α := fun _ ↦ X) x₀ x ⟨k.1, k.2.trans (Nat.succ_pos Q)⟩) = Fin.elim0 := by
      funext k; exact Fin.elim0 k
    have hz0 : (fun k : Fin (⟨0, Nat.succ_pos Q⟩ : Fin (Q + 1)).1 ↦
        Fin.cons (α := fun _ ↦ Bool) z₀ z ⟨k.1, k.2.trans (Nat.succ_pos Q)⟩) = Fin.elim0 := by
      funext k; exact Fin.elim0 k
    have hc0 : Fin.cons (α := fun _ ↦ X) x₀ x ⟨0, Nat.succ_pos Q⟩ = x₀ := rfl
    rw [hx0, hz0, hc0]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hx : (fun k : Fin j.succ.1 ↦
          Fin.cons (α := fun _ ↦ X) x₀ x ⟨k.1, k.2.trans j.succ.2⟩) =
        Fin.cons (α := fun _ ↦ X) x₀ (fun k : Fin j.1 ↦ x ⟨k.1, k.2.trans j.2⟩) := by
      funext k; refine Fin.cases rfl (fun _ ↦ rfl) k
    have hz : (fun k : Fin j.succ.1 ↦
          Fin.cons (α := fun _ ↦ Bool) z₀ z ⟨k.1, k.2.trans j.succ.2⟩) =
        Fin.cons (α := fun _ ↦ Bool) z₀ (fun k : Fin j.1 ↦ z ⟨k.1, k.2.trans j.2⟩) := by
      funext k; refine Fin.cases rfl (fun _ ↦ rfl) k
    rw [shiftHistoryPolicy_apply, Fin.cons_succ, hx, hz]

private lemma pathLikelihood_cons {M Q : ℕ} {X : Type*} (W : Bool → X → Fin M → ℝ)
    (x₀ : X) (z₀ : Bool) (x : Fin Q → X) (z : Fin Q → Bool) (m : Fin M) :
    pathLikelihood W (Fin.cons (α := fun _ ↦ X) x₀ x)
        (Fin.cons (α := fun _ ↦ Bool) z₀ z) m =
      W z₀ x₀ m * pathLikelihood W x z m := by
  rw [pathLikelihood_def, Fin.prod_univ_succ, Fin.cons_zero]
  congr 1

private lemma dpHistoryTerminalCondEntropy_eq_sum {M Q : ℕ} {X : Type*} [Fintype X]
    (W : Bool → X → Fin M → ℝ) (hW_nonneg : ∀ z x m, 0 ≤ W z x m)
    (π : HistoryPolicy Q X) (k₀ : Fin M → ℝ) (hk₀ : IsProbDist k₀) :
    dpHistoryTerminalCondEntropy W π k₀ =
      ∑ x : Fin Q → X, ∑ z : Fin Q → Bool,
        (directedPolicyProb π x z).toReal * (∑ m' : Fin M, k₀ m' * pathLikelihood W x z m') *
          beliefEntropy (fun m ↦ (k₀ m * pathLikelihood W x z m) /
            ∑ m' : Fin M, k₀ m' * pathLikelihood W x z m') := by
  induction Q generalizing k₀ with
  | zero =>
    rw [dpHistoryTerminalCondEntropy_zero, Fintype.sum_unique, Fintype.sum_unique]
    change beliefEntropy k₀ =
      (directedPolicyProb π Fin.elim0 Fin.elim0).toReal *
        (∑ m' : Fin M, k₀ m' * pathLikelihood W Fin.elim0 Fin.elim0 m') *
        beliefEntropy (fun m ↦ (k₀ m * pathLikelihood W Fin.elim0 Fin.elim0 m) /
          ∑ m' : Fin M, k₀ m' * pathLikelihood W Fin.elim0 Fin.elim0 m')
    simp_rw [pathLikelihood_zero, mul_one, hk₀.2, div_one, directedPolicyProb_zero,
      ENNReal.toReal_one, one_mul]
  | succ Q ih =>
    rw [dpHistoryTerminalCondEntropy_succ]
    rw [← (Fin.consEquiv fun _ : Fin (Q + 1) ↦ X).sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    rw [Finset.mul_sum]
    have hb_sum : ∀ x' : Fin Q → X,
        (∑ z : Fin (Q + 1) → Bool,
          (directedPolicyProb π ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ X) (x₀, x')) z).toReal *
            (∑ m' : Fin M, k₀ m' *
              pathLikelihood W ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ X) (x₀, x')) z m') *
            beliefEntropy (fun m ↦
              (k₀ m * pathLikelihood W ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ X) (x₀, x')) z m) /
                ∑ m' : Fin M, k₀ m' *
                  pathLikelihood W ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ X) (x₀, x')) z m')) =
        ∑ z : Bool × (Fin Q → Bool),
          (directedPolicyProb π ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ X) (x₀, x'))
            ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ Bool) z)).toReal *
            (∑ m' : Fin M, k₀ m' *
              pathLikelihood W ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ X) (x₀, x'))
                ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ Bool) z) m') *
            beliefEntropy (fun m ↦
              (k₀ m * pathLikelihood W ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ X) (x₀, x'))
                ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ Bool) z) m) /
                ∑ m' : Fin M, k₀ m' *
                  pathLikelihood W ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ X) (x₀, x'))
                    ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ Bool) z) m') :=
      fun _ ↦ ((Fin.consEquiv fun _ : Fin (Q + 1) ↦ Bool).sum_comp _).symm
    simp_rw [hb_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
    change (π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 x₀).toReal *
        (stageFeedbackProb W k₀ x₀ z₀ *
          dpHistoryTerminalCondEntropy W (shiftHistoryPolicy π x₀ z₀) (bayesStepFunc W k₀ x₀ z₀)) =
      ∑ x' : Fin Q → X, ∑ z' : Fin Q → Bool,
        (directedPolicyProb π (Fin.cons x₀ x') (Fin.cons z₀ z')).toReal *
          (∑ m' : Fin M, k₀ m' * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m') *
          beliefEntropy (fun m ↦ (k₀ m * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m) /
            ∑ m' : Fin M, k₀ m' * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m')
    set c : ℝ := stageFeedbackProb W k₀ x₀ z₀
    have hc_def : c = ∑ m' : Fin M, k₀ m' * W z₀ x₀ m' := rfl
    by_cases hc : c = 0
    · have hkmW : ∀ m' : Fin M, k₀ m' * W z₀ x₀ m' = 0 := fun m' ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun m'' _ ↦
          mul_nonneg (hk₀.1 m'') (hW_nonneg z₀ x₀ m'')).1 hc m' (Finset.mem_univ m')
      have hterm0 : ∀ (x' : Fin Q → X) (z' : Fin Q → Bool),
          (∑ m' : Fin M, k₀ m' * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m') = 0 :=
        fun x' z' ↦ Finset.sum_eq_zero fun m' _ ↦ by
          rw [pathLikelihood_cons, ← mul_assoc, hkmW m', zero_mul]
      simp_rw [hc, zero_mul, mul_zero, hterm0, mul_zero, zero_mul, Finset.sum_const_zero]
    · have hk₁ : IsProbDist (bayesStepFunc W k₀ x₀ z₀) :=
        isProbDist_bayesStepFunc hk₀ W x₀ z₀ (hW_nonneg z₀ x₀) hc
      rw [ih (shiftHistoryPolicy π x₀ z₀) (bayesStepFunc W k₀ x₀ z₀) hk₁, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ ↦ ?_
      rw [directedPolicyProb_cons, ENNReal.toReal_mul]
      have hsum_k1 : (∑ m' : Fin M, bayesStepFunc W k₀ x₀ z₀ m' * pathLikelihood W x' z' m') =
          (∑ m' : Fin M, k₀ m' * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m') / c := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        rw [bayesStepFunc_apply, ← hc_def, pathLikelihood_cons]; ring
      have hvec_k1 : (fun m : Fin M ↦
          (bayesStepFunc W k₀ x₀ z₀ m * pathLikelihood W x' z' m) /
            ∑ m' : Fin M, bayesStepFunc W k₀ x₀ z₀ m' * pathLikelihood W x' z' m') =
          fun m : Fin M ↦
            (k₀ m * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m) /
              ∑ m' : Fin M, k₀ m' * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m' := by
        funext m
        rw [hsum_k1, bayesStepFunc_apply, ← hc_def, pathLikelihood_cons]
        have hnum : k₀ m * W z₀ x₀ m / c * pathLikelihood W x' z' m =
            (k₀ m * (W z₀ x₀ m * pathLikelihood W x' z' m)) / c := by ring
        rw [hnum, div_div_div_cancel_right₀ hc]
      rw [hvec_k1, hsum_k1]
      have hmul_c : (π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 x₀).toReal *
          (c * ((directedPolicyProb (shiftHistoryPolicy π x₀ z₀) x' z').toReal *
            ((∑ m' : Fin M,
              k₀ m' * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m') / c) *
            beliefEntropy (fun m ↦
              (k₀ m * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m) /
                ∑ m' : Fin M, k₀ m' * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m'))) =
          ((π ⟨0, Nat.succ_pos Q⟩ Fin.elim0 Fin.elim0 x₀).toReal *
            (directedPolicyProb (shiftHistoryPolicy π x₀ z₀) x' z').toReal) *
          (∑ m' : Fin M, k₀ m' * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m') *
          beliefEntropy (fun m ↦
            (k₀ m * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m) /
              ∑ m' : Fin M, k₀ m' * pathLikelihood W (Fin.cons x₀ x') (Fin.cons z₀ z') m') := by
        field_simp [hc]
      exact hmul_c

/-- **Exact terminal conditional entropy bridge to `blockJointPMF`**:
for any finite input alphabet $X$, `dpHistoryTerminalCondEntropy` from `uniformInitialBelief M`
equals `condEntropyRVReal S (X^Q, Z^Q)` under `blockJointPMF M K π`. -/
theorem dpHistoryTerminalCondEntropy_eq_condEntropyRVReal {M Q : ℕ} [NeZero M] {X : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (π : HistoryPolicy Q X) :
    dpHistoryTerminalCondEntropy (fun z x m ↦ (K x m z).toReal) π (uniformInitialBelief M) =
      condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
        (blockJointPMF M K π).toMeasure := by
  let W : Bool → X → Fin M → ℝ := fun z x m ↦ (K x m z).toReal
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hM_inv : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero hM
  rw [condEntropyRVReal_blockJointPMF_eq_blockCondEntropyExpansion K π]
  rw [blockCondEntropyExpansion_eq_sum_negMulLog W _ (fun _ _ _ _ ↦ ENNReal.toReal_nonneg)]
  rw [dpHistoryTerminalCondEntropy_eq_sum W (fun _ _ _ ↦ ENNReal.toReal_nonneg) π
    (uniformInitialBelief M) (isProbDist_uniformInitialBelief M)]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hsum : (∑ m' : Fin M, uniformInitialBelief M m' * pathLikelihood W x z m') =
      (M : ℝ)⁻¹ * ∑ m' : Fin M, pathLikelihood W x z m' := by
    simp only [uniformInitialBelief_apply, ← Finset.mul_sum]
  have hpost : (fun m : Fin M ↦
      (uniformInitialBelief M m * pathLikelihood W x z m) /
        ((M : ℝ)⁻¹ * ∑ m' : Fin M, pathLikelihood W x z m')) =
      posteriorStateSimplified W x z := by
    funext m
    rw [uniformInitialBelief_apply, mul_div_mul_left _ _ hM_inv, posteriorStateSimplified_def]
  rw [hsum, hpost, beliefEntropy_def]
  ring

/-- **Exact value bridge (`dpHistoryPolicyValue` on `blockJointPMF`)**:
for any causal policy $\pi$, `dpHistoryPolicyValue` from `uniformInitialBelief M` equals
$\log M - H(\underline{S} \mid \underline{X}^{\mathsf{Q}}, Z^{\mathsf{Q}})$. -/
theorem dpHistoryPolicyValue_eq_log_sub_condEntropy {M Q : ℕ} [NeZero M] {X : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (π : HistoryPolicy Q X) :
    dpHistoryPolicyValue (fun z x m ↦ (K x m z).toReal) π (uniformInitialBelief M) =
      Real.log M - condEntropyRVReal (fun p ↦ p.1) (fun p ↦ (p.2.1, p.2.2))
        (blockJointPMF M K π).toMeasure := by
  rw [dpHistoryPolicyValue_eq_initial_sub_terminal_entropy,
    beliefEntropy_uniformInitialBelief,
    dpHistoryTerminalCondEntropy_eq_condEntropyRVReal K π]

/-- **Upper bound of `blockSensingRate` by `dpHistoryPolicyValue`**:
for every causal policy $\pi$, `blockSensingRate M K π ≤ dpHistoryPolicyValue ...`, with strict
inequality possible when adaptive feedback induces correlation between $S$ and $X^Q$. -/
theorem blockSensingRate_le_dpHistoryPolicyValue {M Q : ℕ} [NeZero M] {X : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (π : HistoryPolicy Q X) :
    blockSensingRate M K π ≤
      dpHistoryPolicyValue (fun z x m ↦ (K x m z).toReal) π (uniformInitialBelief M) := by
  rw [dpHistoryPolicyValue_eq_log_sub_condEntropy]
  exact blockSensingRate_le_log_sub_condEntropy K π

/-- **Equality between `blockSensingRate` and `dpHistoryPolicyValue` when `S ⟂ X^Q`**:
for open-loop policies or single-slot blocks ($\mathsf{Q} = 1$), the dynamic programming value
equals `blockSensingRate` exactly. -/
theorem blockSensingRate_eq_dpHistoryPolicyValue_of_indep {M Q : ℕ} [NeZero M] {X : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (K : X → Fin M → PMF Bool) (π : HistoryPolicy Q X)
    (hindep : (fun p : Fin M × (Fin Q → X) × (Fin Q → Bool) ↦ p.1)
      ⟂ᵢ[(blockJointPMF M K π).toMeasure] (fun p ↦ p.2.1)) :
    blockSensingRate M K π =
      dpHistoryPolicyValue (fun z x m ↦ (K x m z).toReal) π (uniformInitialBelief M) := by
  rw [dpHistoryPolicyValue_eq_log_sub_condEntropy]
  exact blockSensingRate_eq_log_sub_condEntropy_of_indep K π hindep

end CanonicalHistoryBridges

/-! ### 3. Marginal vs. Per-Belief Power Constraints -/

section MarginalVsPerBeliefConstraint

private lemma blockJointPMF_drop_last_sum {M Q : ℕ} [NeZero M] {X : Type*} [Fintype X]
    (K : X → Fin M → PMF Bool) (π : CausalInputPolicy (Q + 1) X)
    (f : Fin M × (Fin Q → X) × (Fin Q → Bool) → ℝ) :
    (∑ p : Fin M × (Fin (Q + 1) → X) × (Fin (Q + 1) → Bool),
        (blockJointPMF M K π p).toReal * f (p.1, Fin.init p.2.1, Fin.init p.2.2)) =
      ∑ p : Fin M × (Fin Q → X) × (Fin Q → Bool),
        (blockJointPMF M K (fun t ↦ π t.castSucc) p).toReal * f p := by
  classical
  let proj : Fin M × (Fin (Q + 1) → X) × (Fin (Q + 1) → Bool) →
      Fin M × (Fin Q → X) × (Fin Q → Bool) :=
    fun p ↦ (p.1, Fin.init p.2.1, Fin.init p.2.2)
  have hfib : ∀ q : Fin M × (Fin Q → X) × (Fin Q → Bool),
      (∑ p ∈ Finset.univ.filter (fun p ↦ proj p = q),
        (blockJointPMF M K π p).toReal * f (proj p)) =
        (blockJointPMF M K (fun t ↦ π t.castSucc) q).toReal * f q := by
    intro q
    have hpull : (∑ p ∈ Finset.univ.filter (fun p ↦ proj p = q),
        (blockJointPMF M K π p).toReal * f (proj p)) =
        (∑ p ∈ Finset.univ.filter (fun p ↦ proj p = q),
          (blockJointPMF M K π p).toReal) * f q := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpq : proj p = q := (Finset.mem_filter.1 hp).2
      rw [hpq]
    have hmap_sum : (∑ p ∈ Finset.univ.filter (fun p ↦ proj p = q),
        (blockJointPMF M K π p).toReal) =
        (blockJointPMF M K (fun t ↦ π t.castSucc) q).toReal := by
      have hmap : ((blockJointPMF M K π).map proj q).toReal =
          (blockJointPMF M K (fun t ↦ π t.castSucc) q).toReal := by
        rw [← blockJointPMF_bind_drop_last K π]
      rw [← hmap, PMF.map_apply,
        tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx),
        ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : proj p = q
      · rw [ite_eq_left hp, ite_eq_left hp.symm]
      · rw [ite_eq_right hp, ite_eq_right (Ne.symm hp), ENNReal.toReal_zero]
    rw [hpull, hmap_sum]
  rw [← Finset.sum_fiberwise Finset.univ proj
    (fun p ↦ (blockJointPMF M K π p).toReal * f (proj p))]
  exact Finset.sum_congr rfl fun q _ ↦ hfib q

private lemma expected_cost_slot_le_of_admissible {M Q : ℕ} [NeZero M] {X : Type*} [Fintype X]
    (K : X → Fin M → PMF Bool) (b : X → ℝ) (B : ℝ)
    {π : CausalInputPolicy Q X} (hπ : π ∈ admissibleHistoryPolicies Q (admissibleStagePolicies b B))
    (j : Fin Q) :
    ∑ p : Fin M × (Fin Q → X) × (Fin Q → Bool),
      (blockJointPMF M K π p).toReal * b (p.2.1 j) ≤ B := by
  induction Q with
  | zero => exact Fin.elim0 j
  | succ Q ih =>
    refine Fin.lastCases ?_ ?_ j
    · let e : (Fin M × (Fin (Q + 1) → X) × (Fin (Q + 1) → Bool)) ≃
          (Fin M × (Fin Q → X) × (Fin Q → Bool)) × (X × Bool) :=
        { toFun := fun ⟨s, x, z⟩ ↦ ((s, Fin.init x, Fin.init z), (x (Fin.last Q), z (Fin.last Q)))
          invFun := fun ⟨⟨s, xi, zi⟩, ⟨xl, zl⟩⟩ ↦ (s, Fin.snoc xi xl, Fin.snoc zi zl)
          left_inv := fun ⟨s, x, z⟩ ↦ by simp
          right_inv := fun ⟨⟨s, xi, zi⟩, ⟨xl, zl⟩⟩ ↦ by simp }
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (q : Fin M × (Fin Q → X) × (Fin Q → Bool)),
          (∑ xz : X × Bool, (blockJointPMF M K π (e.symm (q, xz))).toReal *
            b ((e.symm (q, xz)).2.1 (Fin.last Q))) ≤
            (blockJointPMF M K (fun t ↦ π t.castSucc) q).toReal * B := by
        rintro ⟨s, xi, zi⟩
        rw [Fintype.sum_prod_type]
        have hstep : ∀ (xl : X) (zl : Bool),
            (blockJointPMF M K π (s, Fin.snoc xi xl, Fin.snoc zi zl)).toReal *
                b ((Fin.snoc (α := fun _ ↦ X) xi xl) (Fin.last Q)) =
              (blockJointPMF M K (fun t ↦ π t.castSucc) (s, xi, zi)).toReal *
                ((π (Fin.last Q) xi zi xl).toReal * b xl) * (K xl s zl).toReal := fun xl zl ↦ by
          rw [blockJointPMF_apply, directedPolicyProb_snoc, Fin.prod_univ_castSucc,
            Fin.snoc_last, Fin.snoc_last]
          have hinit_prod : (∏ t : Fin Q, K (Fin.snoc (α := fun _ ↦ X) xi xl t.castSucc) s
                (Fin.snoc (α := fun _ ↦ Bool) zi zl t.castSucc)) =
              ∏ t : Fin Q, K (xi t) s (zi t) :=
            Finset.prod_congr rfl fun t _ ↦ by simp
          rw [hinit_prod, blockJointPMF_apply]
          simp only [ENNReal.toReal_mul]
          ring
        have hsum_z : ∀ xl : X,
            (∑ zl : Bool,
              (blockJointPMF M K π (s, Fin.snoc xi xl, Fin.snoc zi zl)).toReal *
                b ((Fin.snoc (α := fun _ ↦ X) xi xl) (Fin.last Q))) =
              (blockJointPMF M K (fun t ↦ π t.castSucc) (s, xi, zi)).toReal *
                ((π (Fin.last Q) xi zi xl).toReal * b xl) := fun xl ↦ by
          simp_rw [hstep, ← Finset.mul_sum]
          have hK1 : (∑ zl : Bool, (K xl s zl).toReal) = 1 := by
            simpa using (K xl s).sum_toReal_eq_one
          rw [hK1, mul_one]
        simp only [e, Equiv.coe_fn_symm_mk]
        simp_rw [hsum_z, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact hπ (Fin.last Q) xi zi
      calc (∑ q : Fin M × (Fin Q → X) × (Fin Q → Bool),
            ∑ xz : X × Bool, (blockJointPMF M K π (e.symm (q, xz))).toReal *
              b ((e.symm (q, xz)).2.1 (Fin.last Q)))
          ≤ ∑ q : Fin M × (Fin Q → X) × (Fin Q → Bool),
              (blockJointPMF M K (fun t ↦ π t.castSucc) q).toReal * B :=
            Finset.sum_le_sum fun q _ ↦ hterm q
        _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    · intro k
      have hcast : ∀ p : Fin M × (Fin (Q + 1) → X) × (Fin (Q + 1) → Bool),
          b (p.2.1 k.castSucc) = b ((Fin.init p.2.1) k) := fun _ ↦ rfl
      simp_rw [hcast]
      rw [blockJointPMF_drop_last_sum K π (fun p ↦ b (p.2.1 k))]
      exact ih (fun t x_prev z_prev ↦ hπ t.castSucc x_prev z_prev) k

/-- **Per-belief admissibility implies marginal admissibility**: every policy satisfying the
per-belief constraint at all causal histories satisfies Definition 2's marginal expected-cost
constraint (`admissibleMarginalPolicies`). -/
theorem admissibleHistoryPolicies_subset_admissibleMarginalPolicies {M Q : ℕ} [NeZero M]
    {X : Type*} [Fintype X] (K : X → Fin M → PMF Bool) (b : X → ℝ) (B : ℝ) :
    admissibleHistoryPolicies Q (admissibleStagePolicies b B) ⊆
      admissibleMarginalPolicies M Q K b B :=
  fun _ hπ j ↦ expected_cost_slot_le_of_admissible K b B hπ j

end MarginalVsPerBeliefConstraint

end Papers.arxiv_2508_20997

end
