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

public import Papers.arxiv_2512_24056.Rollouts

/-!
# Algorithms 1–3 and Bounded Q-Value Lemmas

Constructive `PMF`-based formalization of the three algorithms and critic boundedness in Sections 3
and 4 of *Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online
Markov Data* (`arXiv:2512.24056v1`):

- **Average weights & Algorithms 1–3**: average weights $c_t^k$, Expected TD-PMD, Batch
  Q-learning, and
  Approximate TD-PMD.
- **Bounded Q-values**: `\label{lem:Expected-TD-AC-PMD:bounded-value}` and
  `\label{lem:Approximated-TD-AC-PMD:bounded-value}`.

## Source correspondence

- `manuscript.tex`:
  - Algorithm 1: `expectedTracePMF`, `expectedCriticStep`.
  - Algorithm 2: `batchQTracePMF`, `batchQCriticStep`.
  - Algorithm 3: `approxTracePMF`, `approxCriticStep`.
  - Lemmas `\label{lem:Expected-TD-AC-PMD:bounded-value}` and
    `\label{lem:Approximated-TD-AC-PMD:bounded-value}`:
    `expectedTrace_Q_mem_Icc`, `approxTrace_Q_mem_Icc`, `batchQTrace_Q_mem_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators Matrix NNReal Topology
open Finset ProbabilityTheory Set

/-! ### 1. Average Weights, Algorithms 1–3, and
Boundedness -/

section Algorithms

/-- Average weight $c_t^k = \vartheta^{B - 1 - t} / \sum_{\ell=0}^{B - 1} \vartheta^\ell$, using
Lean's $0^0 = 1$ at $\vartheta = 0$. -/
noncomputable def avgWeight (B : ℕ) (ϑ : ℝ) (t : Fin B) : ℝ :=
  ϑ ^ (B - 1 - t.1) / ∑ l ∈ Finset.range B, ϑ ^ l

lemma avgWeight_def (B : ℕ) (ϑ : ℝ) (t : Fin B) :
    avgWeight B ϑ t = ϑ ^ (B - 1 - t.1) / ∑ l ∈ Finset.range B, ϑ ^ l := rfl

lemma avgWeight_nonneg {B : ℕ} {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (t : Fin B) : 0 ≤ avgWeight B ϑ t :=
  div_nonneg (pow_nonneg hϑ _) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hϑ _)

lemma sum_range_pow_pos {B : ℕ} (hB : 0 < B) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    0 < ∑ l ∈ Finset.range B, ϑ ^ l := by
  obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
  rw [Finset.sum_range_succ']
  have hnn : 0 ≤ ∑ l ∈ Finset.range B', ϑ ^ (l + 1) :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hϑ _
  linarith [pow_zero ϑ]

lemma sum_avgWeight_eq_one {B : ℕ} (hB : 0 < B) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    ∑ t : Fin B, avgWeight B ϑ t = 1 := by
  simp only [avgWeight, ← Finset.sum_div]
  have hden : 0 < ∑ l ∈ Finset.range B, ϑ ^ l := sum_range_pow_pos hB hϑ
  have hnum : ∑ t : Fin B, ϑ ^ (B - 1 - t.1) = ∑ l ∈ Finset.range B, ϑ ^ l := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ϑ ^ (B - 1 - i))]
    exact Finset.sum_range_reflect (fun i ↦ ϑ ^ i) B
  rw [hnum, div_self hden.ne']

lemma avgWeight_one {B : ℕ} (t : Fin B) :
    avgWeight B 1 t = (B : ℝ)⁻¹ := by
  simp [avgWeight]

lemma avgWeight_zero {B : ℕ} (hB : 0 < B) (t : Fin B) :
    avgWeight B 0 t = if t.1 = B - 1 then 1 else 0 := by
  have hden : ∑ l ∈ Finset.range B, (0 : ℝ) ^ l = 1 := by
    obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
    rw [Finset.sum_range_succ']
    simp
  rw [avgWeight, hden, div_one]
  split_ifs with ht
  · rw [show B - 1 - t.1 = 0 by omega, pow_zero]
  · exact zero_pow (by omega)

variable {S A : Type*}

/-- Expected TD-PMD single-step TD error $\delta_t(s, a)$ from trajectory sample
`(s_t, a_t, s_{t+1})`. -/
noncomputable def expectedTDError [Fintype A] [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A)
    (π_next : S → PMF A) (Q : S × A → ℝ) (step : S × A × S) (sa : S × A) : ℝ :=
  if step.1 = sa.1 ∧ step.2.1 = sa.2 then
    M.r step.1 step.2.1 + M.γ * (∑ a' : A, (π_next step.2.2 a').toReal * Q (step.2.2, a')) -
      Q (step.1, step.2.1)
  else 0

/-- Expected TD-PMD critic update $Q^{k+1}(s,a) = Q^k(s,a) + \alpha_k \sum_{t=0}^{B-1} c_t^k
\delta_t^k(s,a)$. -/
lemma expectedTDError_def [Fintype A] [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A)
    (π_next : S → PMF A) (Q : S × A → ℝ) (step : S × A × S) (sa : S × A) :
    expectedTDError M π_next Q step sa =
      if step.1 = sa.1 ∧ step.2.1 = sa.2 then
        M.r step.1 step.2.1 + M.γ * (∑ a' : A, (π_next step.2.2 a').toReal * Q (step.2.2, a')) -
          Q (step.1, step.2.1)
      else 0 := rfl

/-- Expected TD-PMD critic update $Q^{k+1}(s,a) = Q^k(s,a) + \alpha_k \sum_{t=0}^{B-1} c_t^k
\delta_t^k(s,a)$. -/
noncomputable def expectedCriticStep [Fintype A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (α : ℝ) {B : ℕ} (c : Fin B → ℝ) (Q : S × A → ℝ) (π_next : S → PMF A)
    (traj : Fin B → S × A × S) : S × A → ℝ :=
  fun sa ↦ Q sa + α * ∑ t : Fin B, c t * expectedTDError M π_next Q (traj t) sa

lemma expectedCriticStep_apply [Fintype A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (α : ℝ) {B : ℕ} (c : Fin B → ℝ) (Q : S × A → ℝ) (π_next : S → PMF A)
    (traj : Fin B → S × A × S) (sa : S × A) :
    expectedCriticStep M α c Q π_next traj sa =
      Q sa + α * ∑ t : Fin B, c t * expectedTDError M π_next Q (traj t) sa := rfl

/-- Approximate TD-PMD single-step TD error $\delta_t(s, a)$ from mixed-policy sample
`(s_t, a_t, s'_t, a'_t, s_{t+1})`. -/
noncomputable def approxTDError [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A)
    (Q : S × A → ℝ) (step : S × A × S × A × S) (sa : S × A) : ℝ :=
  if step.1 = sa.1 ∧ step.2.1 = sa.2 then
    M.r step.1 step.2.1 + M.γ * Q (step.2.2.1, step.2.2.2.1) - Q (step.1, step.2.1)
  else 0

lemma approxTDError_def [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A)
    (Q : S × A → ℝ) (step : S × A × S × A × S) (sa : S × A) :
    approxTDError M Q step sa =
      if step.1 = sa.1 ∧ step.2.1 = sa.2 then
        M.r step.1 step.2.1 + M.γ * Q (step.2.2.1, step.2.2.2.1) - Q (step.1, step.2.1)
      else 0 := rfl

/-- Approximate TD-PMD critic update $Q^{k+1}(s,a) = Q^k(s,a) + \alpha_k \sum_{t=0}^{B-1} c_t^k
\delta_t^k(s,a)$. -/
noncomputable def approxCriticStep [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A)
    (α : ℝ) {B : ℕ} (c : Fin B → ℝ) (Q : S × A → ℝ)
    (traj : Fin B → S × A × S × A × S) : S × A → ℝ :=
  fun sa ↦ Q sa + α * ∑ t : Fin B, c t * approxTDError M Q (traj t) sa

lemma approxCriticStep_apply [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (α : ℝ) {B : ℕ} (c : Fin B → ℝ) (Q : S × A → ℝ)
    (traj : Fin B → S × A × S × A × S) (sa : S × A) :
    approxCriticStep M α c Q traj sa =
      Q sa + α * ∑ t : Fin B, c t * approxTDError M Q (traj t) sa := rfl

/-- Batch Q-learning single-step TD error $\delta_t(s, a)$. -/
noncomputable def batchQTDError [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (Q : S × A → ℝ) (step : S × A × S) (sa : S × A) : ℝ :=
  if step.1 = sa.1 ∧ step.2.1 = sa.2 then
    M.r step.1 step.2.1 +
      M.γ * Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q (step.2.2, a')) -
      Q (step.1, step.2.1)
  else 0

/-- Batch Q-learning critic update. -/
noncomputable def batchQCriticStep [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (α : ℝ) {B : ℕ} (c : Fin B → ℝ) (Q : S × A → ℝ)
    (traj : Fin B → S × A × S) : S × A → ℝ :=
  fun sa ↦ Q sa + α * ∑ t : Fin B, c t * batchQTDError M Q (traj t) sa

private lemma convex_critic_step_bound {γ : ℝ} (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {B : ℕ} (c : Fin B → ℝ) (hc0 : ∀ t, 0 ≤ c t)
    (hc1 : ∑ t : Fin B, c t = 1) (Q : S × A → ℝ) (hQ : ∀ sa, Q sa ∈ Set.Icc 0 (1 - γ)⁻¹)
    (ind : Fin B → Prop) [DecidablePred ind] (y : Fin B → ℝ)
    (hy : ∀ t, y t ∈ Set.Icc 0 (1 - γ)⁻¹) (sa : S × A) :
    Q sa + α * ∑ t : Fin B, c t * (if ind t then y t - Q sa else 0) ∈
      Set.Icc 0 (1 - γ)⁻¹ := by
  let w : ℝ := α * ∑ t : Fin B, if ind t then c t else 0
  have hw0 : 0 ≤ w := mul_nonneg hα0 (Finset.sum_nonneg fun t _ ↦ by split_ifs <;> simp [hc0 t])
  have hw1 : w ≤ 1 := by
    have hsum : ∑ t : Fin B, (if ind t then c t else 0) ≤ ∑ t : Fin B, c t :=
      Finset.sum_le_sum fun t _ ↦ by split_ifs <;> simp [hc0 t]
    rw [hc1] at hsum
    exact (mul_le_mul_of_nonneg_left hsum hα0).trans (by linarith)
  have hrew : Q sa + α * ∑ t : Fin B, c t * (if ind t then y t - Q sa else 0) =
      (1 - w) * Q sa + α * ∑ t : Fin B, (if ind t then c t * y t else 0) := by
    simp only [w, mul_ite, mul_zero, mul_sub]
    have h1 : ∑ t : Fin B, (if ind t then c t * y t - c t * Q sa else 0) =
        (∑ t : Fin B, if ind t then c t * y t else 0) -
        (∑ t : Fin B, if ind t then c t else 0) * Q sa := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
    rw [h1]
    ring
  rw [hrew]
  constructor
  · refine add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (hQ sa).1) ?_
    refine mul_nonneg hα0 (Finset.sum_nonneg fun t _ ↦ ?_)
    split_ifs
    · exact mul_nonneg (hc0 t) (hy t).1
    · exact le_rfl
  · have hsum_y : ∑ t : Fin B, (if ind t then c t * y t else 0) ≤
        (∑ t : Fin B, if ind t then c t else 0) * (1 - γ)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_left (hy t).2 (hc0 t)
      · simp
    calc (1 - w) * Q sa + α * ∑ t : Fin B, (if ind t then c t * y t else 0)
        ≤ (1 - w) * (1 - γ)⁻¹ + w * (1 - γ)⁻¹ := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hQ sa).2 (sub_nonneg.mpr hw1)) ?_
          simpa [w, mul_assoc] using mul_le_mul_of_nonneg_left hsum_y hα0
      _ = (1 - γ)⁻¹ := by ring

lemma expectedCriticStep_mem_Icc [Fintype A] [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {B : ℕ} (c : Fin B → ℝ) (hc0 : ∀ t, 0 ≤ c t)
    (hc1 : ∑ t : Fin B, c t = 1) {Q : S × A → ℝ}
    (hQ : ∀ sa, Q sa ∈ Set.Icc 0 (1 - M.γ)⁻¹) (π_next : S → PMF A)
    (traj : Fin B → S × A × S) (sa : S × A) :
    expectedCriticStep M α c Q π_next traj sa ∈ Set.Icc 0 (1 - M.γ)⁻¹ := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hy : ∀ t : Fin B,
      M.r (traj t).1 (traj t).2.1 +
        M.γ * (∑ a' : A, (π_next (traj t).2.2 a').toReal * Q ((traj t).2.2, a')) ∈
        Set.Icc 0 (1 - M.γ)⁻¹ := by
    intro t
    have hsum_nn : 0 ≤ ∑ a' : A, (π_next (traj t).2.2 a').toReal * Q ((traj t).2.2, a') :=
      Finset.sum_nonneg fun a' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hQ _).1
    have hsum_le : ∑ a' : A, (π_next (traj t).2.2 a').toReal * Q ((traj t).2.2, a') ≤
        (1 - M.γ)⁻¹ := by
      calc ∑ a' : A, (π_next (traj t).2.2 a').toReal * Q ((traj t).2.2, a')
          ≤ ∑ a' : A, (π_next (traj t).2.2 a').toReal * (1 - M.γ)⁻¹ :=
            Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left (hQ _).2 ENNReal.toReal_nonneg
        _ = (1 - M.γ)⁻¹ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    constructor
    · exact add_nonneg (M.r_nonneg _ _) (mul_nonneg M.gamma_nonneg hsum_nn)
    · calc M.r (traj t).1 (traj t).2.1 +
              M.γ * (∑ a' : A, (π_next (traj t).2.2 a').toReal * Q ((traj t).2.2, a'))
          ≤ 1 + M.γ * (1 - M.γ)⁻¹ :=
            add_le_add (M.r_le_one _ _) (mul_le_mul_of_nonneg_left hsum_le M.gamma_nonneg)
        _ = (1 - M.γ)⁻¹ := by field_simp [h1γ.ne']; ring
  have heq : expectedCriticStep M α c Q π_next traj sa =
      Q sa + α * ∑ t : Fin B, c t *
        (if (traj t).1 = sa.1 ∧ (traj t).2.1 = sa.2 then
          M.r (traj t).1 (traj t).2.1 +
            M.γ * (∑ a' : A, (π_next (traj t).2.2 a').toReal * Q ((traj t).2.2, a')) - Q sa
        else 0) := by
    simp only [expectedCriticStep, expectedTDError]
    congr 2
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with h
    · rw [h.1, h.2]
    · rfl
  rw [heq]
  exact convex_critic_step_bound α hα0 hα1 c hc0 hc1 Q hQ
    (fun t ↦ (traj t).1 = sa.1 ∧ (traj t).2.1 = sa.2) _ hy sa

lemma approxCriticStep_mem_Icc [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {B : ℕ} (c : Fin B → ℝ) (hc0 : ∀ t, 0 ≤ c t)
    (hc1 : ∑ t : Fin B, c t = 1) {Q : S × A → ℝ}
    (hQ : ∀ sa, Q sa ∈ Set.Icc 0 (1 - M.γ)⁻¹)
    (traj : Fin B → S × A × S × A × S) (sa : S × A) :
    approxCriticStep M α c Q traj sa ∈ Set.Icc 0 (1 - M.γ)⁻¹ := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hy : ∀ t : Fin B,
      M.r (traj t).1 (traj t).2.1 + M.γ * Q ((traj t).2.2.1, (traj t).2.2.2.1) ∈
        Set.Icc 0 (1 - M.γ)⁻¹ := by
    intro t
    constructor
    · exact add_nonneg (M.r_nonneg _ _) (mul_nonneg M.gamma_nonneg (hQ _).1)
    · calc M.r (traj t).1 (traj t).2.1 + M.γ * Q ((traj t).2.2.1, (traj t).2.2.2.1)
          ≤ 1 + M.γ * (1 - M.γ)⁻¹ :=
            add_le_add (M.r_le_one _ _) (mul_le_mul_of_nonneg_left (hQ _).2 M.gamma_nonneg)
        _ = (1 - M.γ)⁻¹ := by field_simp [h1γ.ne']; ring
  have heq : approxCriticStep M α c Q traj sa =
      Q sa + α * ∑ t : Fin B, c t *
        (if (traj t).1 = sa.1 ∧ (traj t).2.1 = sa.2 then
          M.r (traj t).1 (traj t).2.1 + M.γ * Q ((traj t).2.2.1, (traj t).2.2.2.1) - Q sa
        else 0) := by
    simp only [approxCriticStep, approxTDError]
    congr 2
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with h
    · rw [h.1, h.2]
    · rfl
  rw [heq]
  exact convex_critic_step_bound α hα0 hα1 c hc0 hc1 Q hQ
    (fun t ↦ (traj t).1 = sa.1 ∧ (traj t).2.1 = sa.2) _ hy sa

lemma batchQCriticStep_mem_Icc [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {B : ℕ} (c : Fin B → ℝ)
    (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∑ t : Fin B, c t = 1) {Q : S × A → ℝ}
    (hQ : ∀ sa, Q sa ∈ Set.Icc 0 (1 - M.γ)⁻¹)
    (traj : Fin B → S × A × S) (sa : S × A) :
    batchQCriticStep M α c Q traj sa ∈ Set.Icc 0 (1 - M.γ)⁻¹ := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hy : ∀ t : Fin B,
      M.r (traj t).1 (traj t).2.1 +
        M.γ * Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q ((traj t).2.2, a')) ∈
        Set.Icc 0 (1 - M.γ)⁻¹ := by
    intro t
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hsup0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q ((traj t).2.2, a')) :=
      (hQ _).1.trans (Finset.le_sup' (fun a' : A ↦ Q ((traj t).2.2, a')) (Finset.mem_univ a₀))
    have hsup1 : Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q ((traj t).2.2, a')) ≤
        (1 - M.γ)⁻¹ :=
      Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ (hQ _).2
    constructor
    · exact add_nonneg (M.r_nonneg _ _) (mul_nonneg M.gamma_nonneg hsup0)
    · calc M.r (traj t).1 (traj t).2.1 +
              M.γ * Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q ((traj t).2.2, a'))
          ≤ 1 + M.γ * (1 - M.γ)⁻¹ :=
            add_le_add (M.r_le_one _ _) (mul_le_mul_of_nonneg_left hsup1 M.gamma_nonneg)
        _ = (1 - M.γ)⁻¹ := by field_simp [h1γ.ne']; ring
  have heq : batchQCriticStep M α c Q traj sa =
      Q sa + α * ∑ t : Fin B, c t *
        (if (traj t).1 = sa.1 ∧ (traj t).2.1 = sa.2 then
          M.r (traj t).1 (traj t).2.1 +
            M.γ * Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q ((traj t).2.2, a')) -
            Q sa
        else 0) := by
    simp only [batchQCriticStep, batchQTDError]
    congr 2
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with h
    · rw [h.1, h.2]
    · rfl
  rw [heq]
  exact convex_critic_step_bound α hα0 hα1 c hc0 hc1 Q hQ
    (fun t ↦ (traj t).1 = sa.1 ∧ (traj t).2.1 = sa.2) _ hy sa

/-- Execution trace of **Expected TD-PMD** through iteration $k$.
-/
inductive ExpectedTrace (S A : Type*) (B : ℕ → ℕ) : ℕ → Type _
  | init : ExpectedTrace S A B 0
  | step {k : ℕ} (prev : ExpectedTrace S A B k) (traj : Fin (B k) → S × A × S) (sEnd : S) :
      ExpectedTrace S A B (k + 1)

/-- Truncate an `ExpectedTrace` from step $k$ to any earlier step $j \le k$. -/
def ExpectedTrace.truncate {B : ℕ → ℕ} :
    ∀ {k j : ℕ}, j ≤ k → ExpectedTrace S A B k → ExpectedTrace S A B j
  | _, _, h, .init => by
    have : _ = 0 := Nat.eq_zero_of_le_zero h
    subst this
    exact .init
  | k + 1, j, h, .step prev traj sEnd =>
    if hj : j = k + 1 then by subst hj; exact .step prev traj sEnd
    else prev.truncate (by omega)

lemma ExpectedTrace.truncate_refl {B : ℕ → ℕ} :
    ∀ {k : ℕ} (t : ExpectedTrace S A B k), t.truncate (le_refl k) = t
  | 0, .init => rfl
  | _ + 1, .step _ _ _ => by simp [ExpectedTrace.truncate]

lemma ExpectedTrace.truncate_step_le {B : ℕ → ℕ} {k j : ℕ} (hj : j ≤ k)
    (prev : ExpectedTrace S A B k) (traj : Fin (B k) → S × A × S) (sEnd : S) :
    (ExpectedTrace.step prev traj sEnd).truncate (Nat.le_succ_of_le hj) = prev.truncate hj := by
  rw [ExpectedTrace.truncate]
  split_ifs with h
  · omega
  · rfl

lemma ExpectedTrace.truncate_trans {B : ℕ → ℕ} :
    ∀ {k j i : ℕ} (hi : i ≤ j) (hj : j ≤ k) (t : ExpectedTrace S A B k),
      (t.truncate hj).truncate hi = t.truncate (hi.trans hj)
  | 0, _, _, hi, hj, .init => by
    obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero hj
    obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero hi
    rfl
  | k + 1, j, i, hi, hj, .step prev traj sEnd => by
    by_cases hjk : j = k + 1
    · subst hjk
      rw [ExpectedTrace.truncate_refl]
    · have hj_le : j ≤ k := by omega
      have hik : i ≤ k := by omega
      rw [ExpectedTrace.truncate_step_le hj_le, ExpectedTrace.truncate_step_le hik]
      exact ExpectedTrace.truncate_trans hi hj_le prev

/-- Current state `(Q^k, π_k, s_0^k)` extracted from an `ExpectedTrace` at step $k$. -/
noncomputable def expectedStateOfTrace [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k : ℕ}, ExpectedTrace S A B k → (S × A → ℝ) × (S → PMF A) × S
  | 0, .init => (0, π₀, s₀)
  | k + 1, .step prev traj sEnd =>
    let st := expectedStateOfTrace M mir π₀ s₀ α η B c prev
    let π_next := policyMirrorStep mir (η k) st.1 st.2.1
    let Q_next := expectedCriticStep M (α k) (c k) st.1 π_next traj
    (Q_next, π_next, sEnd)

/-- Critic estimate $Q^k$ at step $k$ of an **Expected TD-PMD** trace. -/
noncomputable def expectedQ [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) {k : ℕ}
    (t : ExpectedTrace S A B k) : S × A → ℝ :=
  (expectedStateOfTrace M mir π₀ s₀ α η B c t).1

/-- Policy $\pi_k$ at step $k$ of an **Expected TD-PMD** trace. -/
noncomputable def expectedPi [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) {k : ℕ}
    (t : ExpectedTrace S A B k) : S → PMF A :=
  (expectedStateOfTrace M mir π₀ s₀ α η B c t).2.1

/-- Current Markov chain state $s_0^k$ at step $k$ of an **Expected TD-PMD** trace. -/
noncomputable def expectedCurState [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) {k : ℕ}
    (t : ExpectedTrace S A B k) : S :=
  (expectedStateOfTrace M mir π₀ s₀ α η B c t).2.2

/-- Distribution of the **Expected TD-PMD** execution trace up
to step $k$. -/
noncomputable def expectedTracePMF [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) :
    (k : ℕ) → PMF (ExpectedTrace S A B k)
  | 0 => PMF.pure .init
  | k + 1 =>
    (expectedTracePMF M mir πb π₀ s₀ α η B c k).bind fun prev ↦
      (expectedRollout M πb (expectedCurState M mir π₀ s₀ α η B c prev) (B k)).bind fun r ↦
        PMF.pure (.step prev r.1 r.2)

lemma expectedTracePMF_succ [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    expectedTracePMF M mir πb π₀ s₀ α η B c (k + 1) =
      (expectedTracePMF M mir πb π₀ s₀ α η B c k).bind fun prev ↦
        (expectedRollout M πb (expectedCurState M mir π₀ s₀ α η B c prev) (B k)).bind fun r ↦
          PMF.pure (.step prev r.1 r.2) := rfl

lemma expectedPi_truncate_succ [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) {K k : ℕ}
    (hk1 : k + 1 ≤ K) (t : ExpectedTrace S A B K) :
    expectedPi M mir π₀ s₀ α η B c (t.truncate hk1) =
      policyMirrorStep mir (η k)
        (expectedQ M mir π₀ s₀ α η B c (t.truncate (Nat.le_of_lt hk1)))
        (expectedPi M mir π₀ s₀ α η B c (t.truncate (Nat.le_of_lt hk1))) := by
  cases ht : t.truncate hk1 with
  | step prev traj sEnd =>
    have hprev : t.truncate (Nat.le_of_lt hk1) = prev := by
      rw [← ExpectedTrace.truncate_trans (Nat.le_succ k) hk1 t, ht,
        ExpectedTrace.truncate_step_le (le_refl k), ExpectedTrace.truncate_refl]
    rw [hprev]
    rfl

lemma finite_support_expectedTracePMF [Finite S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    (expectedTracePMF M mir πb π₀ s₀ α η B c k).support.Finite := by
  induction k with
  | zero => exact finite_support_pure _
  | succ k ih =>
    exact finite_support_bind ih fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) fun _ _ ↦ finite_support_pure _

lemma map_truncate_expectedTracePMF [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k j : ℕ} (hj : j ≤ k),
      (expectedTracePMF M mir πb π₀ s₀ α η B c k).map (ExpectedTrace.truncate hj) =
        expectedTracePMF M mir πb π₀ s₀ α η B c j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst this
    rw [expectedTracePMF, PMF.map, PMF.pure_bind]
    rfl
  | succ k ih =>
    intro j hj
    by_cases hjk : j = k + 1
    · subst hjk
      have htr : (ExpectedTrace.truncate (le_refl (k + 1)) :
          ExpectedTrace S A B (k + 1) → ExpectedTrace S A B (k + 1)) = id := by
        ext t
        cases t
        simp [ExpectedTrace.truncate]
      rw [htr, PMF.map_id]
    · have hj_le : j ≤ k := by omega
      have htr : ExpectedTrace.truncate hj =
          fun t : ExpectedTrace S A B (k + 1) ↦ match t with
            | .step prev _ _ => prev.truncate hj_le := by
        ext t
        cases t
        simp [ExpectedTrace.truncate, hjk]
      rw [htr, expectedTracePMF, PMF.map_bind]
      have hbind : (expectedTracePMF M mir πb π₀ s₀ α η B c k).bind (fun prev ↦
          ((expectedRollout M πb (expectedCurState M mir π₀ s₀ α η B c prev) (B k)).bind fun r ↦
            PMF.pure (ExpectedTrace.step prev r.1 r.2)).map fun t ↦ match t with
              | .step prev _ _ => prev.truncate hj_le) =
          (expectedTracePMF M mir πb π₀ s₀ α η B c k).map (ExpectedTrace.truncate hj_le) := by
        rw [PMF.map]
        congr 1
        funext prev
        rw [PMF.map_bind]
        simp only [PMF.map, PMF.pure_bind, Function.comp_apply, PMF.bind_const]
      rw [hbind, ih hj_le]

lemma expVal_expectedTracePMF_truncate [Finite S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) {k j : ℕ} (hj : j ≤ k)
    (f : ExpectedTrace S A B j → ℝ) :
    expVal (expectedTracePMF M mir πb π₀ s₀ α η B c k) (fun t ↦ f (t.truncate hj)) =
      expVal (expectedTracePMF M mir πb π₀ s₀ α η B c j) f := by
  rw [← expVal_map (finite_support_expectedTracePMF M mir πb π₀ s₀ α η B c k),
    map_truncate_expectedTracePMF]

/-- **Lemma `\label{lem:Expected-TD-AC-PMD:bounded-value}`**: under $\alpha_k \in [0, 1]$ and
$Q^0 = 0$, every iterate satisfies $0 \le Q^k(s,a) \le (1-\gamma)^{-1}$. -/
theorem expectedTrace_Q_mem_Icc [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hc0 : ∀ k t, 0 ≤ c k t) (hc1 : ∀ k, ∑ t, c k t = 1) :
    ∀ {k : ℕ} (t : ExpectedTrace S A B k) (sa : S × A),
      expectedQ M mir π₀ s₀ α η B c t sa ∈ Set.Icc 0 (1 - M.γ)⁻¹ := by
  intro k t
  induction t with
  | init =>
    intro sa
    have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
    exact ⟨le_rfl, inv_nonneg.mpr h1γ.le⟩
  | @step k prev traj sEnd ih =>
    intro sa
    exact expectedCriticStep_mem_Icc M (hα k).1 (hα k).2 (c k) (hc0 k) (hc1 k) ih _ traj sa

/-- Execution trace of **Approximate TD-PMD** through
iteration $k$. -/
inductive ApproxTrace (S A : Type*) (B : ℕ → ℕ) : ℕ → Type _
  | init : ApproxTrace S A B 0
  | step {k : ℕ} (prev : ApproxTrace S A B k) (traj : Fin (B k) → S × A × S × A × S) (sEnd : S) :
      ApproxTrace S A B (k + 1)

/-- Truncate an `ApproxTrace` of length $k$ to its prefix of length $j \le k$. -/
def ApproxTrace.truncate {B : ℕ → ℕ} :
    ∀ {k j : ℕ}, j ≤ k → ApproxTrace S A B k → ApproxTrace S A B j
  | _, _, h, .init => by
    have : _ = 0 := Nat.eq_zero_of_le_zero h
    subst this
    exact .init
  | k + 1, j, h, .step prev traj sEnd =>
    if hj : j = k + 1 then by subst hj; exact .step prev traj sEnd
    else prev.truncate (by omega)

lemma ApproxTrace.truncate_refl {B : ℕ → ℕ} :
    ∀ {k : ℕ} (t : ApproxTrace S A B k), t.truncate (le_refl k) = t
  | 0, .init => rfl
  | _ + 1, .step _ _ _ => by simp [ApproxTrace.truncate]

lemma ApproxTrace.truncate_step_le {B : ℕ → ℕ} {k j : ℕ} (hj : j ≤ k)
    (prev : ApproxTrace S A B k) (traj : Fin (B k) → S × A × S × A × S) (sEnd : S) :
    (ApproxTrace.step prev traj sEnd).truncate (Nat.le_succ_of_le hj) = prev.truncate hj := by
  rw [ApproxTrace.truncate]
  split_ifs with h
  · omega
  · rfl

lemma ApproxTrace.truncate_trans {B : ℕ → ℕ} :
    ∀ {k j i : ℕ} (hi : i ≤ j) (hj : j ≤ k) (t : ApproxTrace S A B k),
      (t.truncate hj).truncate hi = t.truncate (hi.trans hj)
  | 0, _, _, hi, hj, .init => by
    obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero hj
    obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero hi
    rfl
  | k + 1, j, i, hi, hj, .step prev traj sEnd => by
    by_cases hjk : j = k + 1
    · subst hjk
      rw [ApproxTrace.truncate_refl]
    · have hj_le : j ≤ k := by omega
      have hik : i ≤ k := by omega
      rw [ApproxTrace.truncate_step_le hj_le, ApproxTrace.truncate_step_le hik]
      exact ApproxTrace.truncate_trans hi hj_le prev

/-- Current state `(Q^k, \pi_k, s_0^k)` extracted from an `ApproxTrace` under **Approximate
TD-PMD**. -/
noncomputable def approxStateOfTrace [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k : ℕ}, ApproxTrace S A B k → (S × A → ℝ) × (S → PMF A) × S
  | 0, .init => (0, π₀, s₀)
  | k + 1, .step prev traj sEnd =>
    let st := approxStateOfTrace M mir π₀ s₀ α η B c prev
    let π_next := policyMirrorStep mir (η k) st.1 st.2.1
    let Q_next := approxCriticStep M (α k) (c k) st.1 traj
    (Q_next, π_next, sEnd)

/-- Critic estimate $Q^k$ at step $k$ of an **Approximate TD-PMD** trace. -/
noncomputable def approxQ [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) {k : ℕ}
    (t : ApproxTrace S A B k) : S × A → ℝ :=
  (approxStateOfTrace M mir π₀ s₀ α η B c t).1

/-- Policy $\pi_k$ at step $k$ of an **Approximate TD-PMD** trace. -/
noncomputable def approxPi [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) {k : ℕ}
    (t : ApproxTrace S A B k) : S → PMF A :=
  (approxStateOfTrace M mir π₀ s₀ α η B c t).2.1

/-- Current Markov chain state $s_0^k$ at step $k$ of an **Approximate TD-PMD** trace. -/
noncomputable def approxCurState [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) {k : ℕ}
    (t : ApproxTrace S A B k) : S :=
  (approxStateOfTrace M mir π₀ s₀ α η B c t).2.2

/-- Distribution of the **Approximate TD-PMD** execution
trace up to step $k$. -/
noncomputable def approxTracePMF [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) :
    (k : ℕ) → PMF (ApproxTrace S A B k)
  | 0 => PMF.pure .init
  | k + 1 =>
    (approxTracePMF M mir πb π₀ s₀ α η B c k).bind fun prev ↦
      let π_next := policyMirrorStep mir (η k)
        (approxQ M mir π₀ s₀ α η B c prev) (approxPi M mir π₀ s₀ α η B c prev)
      (approxRollout M πb π_next (approxCurState M mir π₀ s₀ α η B c prev) (B k)).bind fun r ↦
        PMF.pure (.step prev r.1 r.2)

lemma approxTracePMF_succ [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    approxTracePMF M mir πb π₀ s₀ α η B c (k + 1) =
      (approxTracePMF M mir πb π₀ s₀ α η B c k).bind fun prev ↦
        let π_next := policyMirrorStep mir (η k)
          (approxQ M mir π₀ s₀ α η B c prev) (approxPi M mir π₀ s₀ α η B c prev)
        (approxRollout M πb π_next (approxCurState M mir π₀ s₀ α η B c prev) (B k)).bind fun r ↦
          PMF.pure (.step prev r.1 r.2) := rfl

lemma approxPi_truncate_succ [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) {K k : ℕ}
    (hk1 : k + 1 ≤ K) (t : ApproxTrace S A B K) :
    approxPi M mir π₀ s₀ α η B c (t.truncate hk1) =
      policyMirrorStep mir (η k)
        (approxQ M mir π₀ s₀ α η B c (t.truncate (Nat.le_of_lt hk1)))
        (approxPi M mir π₀ s₀ α η B c (t.truncate (Nat.le_of_lt hk1))) := by
  cases ht : t.truncate hk1 with
  | step prev traj sEnd =>
    have hprev : t.truncate (Nat.le_of_lt hk1) = prev := by
      rw [← ApproxTrace.truncate_trans (Nat.le_succ k) hk1 t, ht,
        ApproxTrace.truncate_step_le (le_refl k), ApproxTrace.truncate_refl]
    rw [hprev]
    rfl

lemma finite_support_approxTracePMF [Finite S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    (approxTracePMF M mir πb π₀ s₀ α η B c k).support.Finite := by
  induction k with
  | zero => exact finite_support_pure _
  | succ k ih =>
    exact finite_support_bind ih fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) fun _ _ ↦ finite_support_pure _

lemma map_truncate_approxTracePMF [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k j : ℕ} (hj : j ≤ k),
      (approxTracePMF M mir πb π₀ s₀ α η B c k).map (ApproxTrace.truncate hj) =
        approxTracePMF M mir πb π₀ s₀ α η B c j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst this
    rw [approxTracePMF, PMF.map, PMF.pure_bind]
    rfl
  | succ k ih =>
    intro j hj
    by_cases hjk : j = k + 1
    · subst hjk
      have htr : (ApproxTrace.truncate (le_refl (k + 1)) :
          ApproxTrace S A B (k + 1) → ApproxTrace S A B (k + 1)) = id := by
        ext t
        cases t
        simp [ApproxTrace.truncate]
      rw [htr, PMF.map_id]
    · have hj_le : j ≤ k := by omega
      have htr : ApproxTrace.truncate hj =
          fun t : ApproxTrace S A B (k + 1) ↦ match t with
            | .step prev _ _ => prev.truncate hj_le := by
        ext t
        cases t
        simp [ApproxTrace.truncate, hjk]
      rw [htr, approxTracePMF, PMF.map_bind]
      have hbind : (approxTracePMF M mir πb π₀ s₀ α η B c k).bind (fun prev ↦
          ((approxRollout M πb (policyMirrorStep mir (η k)
              (approxQ M mir π₀ s₀ α η B c prev) (approxPi M mir π₀ s₀ α η B c prev))
            (approxCurState M mir π₀ s₀ α η B c prev) (B k)).bind fun r ↦
            PMF.pure (ApproxTrace.step prev r.1 r.2)).map fun t ↦ match t with
              | .step prev _ _ => prev.truncate hj_le) =
          (approxTracePMF M mir πb π₀ s₀ α η B c k).map (ApproxTrace.truncate hj_le) := by
        rw [PMF.map]
        congr 1
        funext prev
        rw [PMF.map_bind]
        simp only [PMF.map, PMF.pure_bind, Function.comp_apply, PMF.bind_const]
      rw [hbind, ih hj_le]

lemma expVal_approxTracePMF_truncate [Finite S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) {k j : ℕ} (hj : j ≤ k)
    (f : ApproxTrace S A B j → ℝ) :
    expVal (approxTracePMF M mir πb π₀ s₀ α η B c k) (fun t ↦ f (t.truncate hj)) =
      expVal (approxTracePMF M mir πb π₀ s₀ α η B c j) f := by
  rw [← expVal_map (finite_support_approxTracePMF M mir πb π₀ s₀ α η B c k),
    map_truncate_approxTracePMF]

/-- **Lemma `\label{lem:Approximated-TD-AC-PMD:bounded-value}`**: under $\alpha_k \in [0, 1]$ and
$Q^0 = 0$, every iterate satisfies $0 \le Q^k(s,a) \le (1-\gamma)^{-1}$. -/
theorem approxTrace_Q_mem_Icc [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hc0 : ∀ k t, 0 ≤ c k t) (hc1 : ∀ k, ∑ t, c k t = 1) :
    ∀ {k : ℕ} (t : ApproxTrace S A B k) (sa : S × A),
      approxQ M mir π₀ s₀ α η B c t sa ∈ Set.Icc 0 (1 - M.γ)⁻¹ := by
  intro k t
  induction t with
  | init =>
    intro sa
    have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
    exact ⟨le_rfl, inv_nonneg.mpr h1γ.le⟩
  | @step k prev traj sEnd ih =>
    intro sa
    exact approxCriticStep_mem_Icc M (hα k).1 (hα k).2 (c k) (hc0 k) (hc1 k) ih traj sa

/-- Current state `(Q^k, s_0^k)` extracted from an `ExpectedTrace` under **Batch Q-learning**. -/
noncomputable def batchQStateOfTrace [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k : ℕ}, ExpectedTrace S A B k → (S × A → ℝ) × S
  | 0, .init => (0, s₀)
  | k + 1, .step prev traj sEnd =>
    let st := batchQStateOfTrace M s₀ α B c prev
    (batchQCriticStep M (α k) (c k) st.1 traj, sEnd)

/-- Critic estimate $Q^k$ at step $k$ of a **Batch Q-learning** trace. -/
noncomputable def batchQQ [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ)
    {k : ℕ} (t : ExpectedTrace S A B k) : S × A → ℝ :=
  (batchQStateOfTrace M s₀ α B c t).1

/-- Current Markov chain state $s_0^k$ at step $k$ of a **Batch Q-learning** trace. -/
noncomputable def batchQCurState [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ)
    {k : ℕ} (t : ExpectedTrace S A B k) : S :=
  (batchQStateOfTrace M s₀ α B c t).2

/-- Distribution of **Batch Q-learning** up to step $k$. -/
noncomputable def batchQTracePMF [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (πb : S → PMF A) (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ)
    (c : ∀ k, Fin (B k) → ℝ) : (k : ℕ) → PMF (ExpectedTrace S A B k)
  | 0 => PMF.pure .init
  | k + 1 =>
    (batchQTracePMF M πb s₀ α B c k).bind fun prev ↦
      (expectedRollout M πb (batchQCurState M s₀ α B c prev) (B k)).bind fun r ↦
        PMF.pure (.step prev r.1 r.2)

lemma finite_support_batchQTracePMF [Finite S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (πb : S → PMF A) (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ)
    (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    (batchQTracePMF M πb s₀ α B c k).support.Finite := by
  induction k with
  | zero => exact finite_support_pure _
  | succ k ih =>
    exact finite_support_bind ih fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) fun _ _ ↦ finite_support_pure _

theorem batchQTrace_Q_mem_Icc [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (M : FiniteMDP S A) (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hc0 : ∀ k t, 0 ≤ c k t) (hc1 : ∀ k, ∑ t, c k t = 1) :
    ∀ {k : ℕ} (t : ExpectedTrace S A B k) (sa : S × A),
      batchQQ M s₀ α B c t sa ∈ Set.Icc 0 (1 - M.γ)⁻¹ := by
  intro k t
  induction t with
  | init =>
    intro sa
    have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
    exact ⟨le_rfl, inv_nonneg.mpr h1γ.le⟩
  | @step k prev traj sEnd ih =>
    intro sa
    exact batchQCriticStep_mem_Icc M (hα k).1 (hα k).2 (c k) (hc0 k) (hc1 k) ih traj sa

end Algorithms

end Papers.arxiv_2512_24056
