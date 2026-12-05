module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Krishna
   Jagannathan, "Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate
   Feedback", arXiv:2507.08599 (v3), https://arxiv.org/abs/2507.08599v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08599.NormalApprox

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Estimate-then-Transmit Finite-Blocklength Bounds and Step Error Rate

Formalization of the finite-blocklength Estimate-then-Transmit throughput bounds and the
quantitative Berry–Esseen step-function error rate analysis in Section 3.1 and Appendix A of
*Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate Feedback*
(`arXiv:2507.08599v3`):

1. **Exact finite-blocklength throughput bounds**: monotonicity of `effectiveErrProb`,
   anti-monotonicity of `expectedSuccessBits`, the exact identity
   `1 - empiricalRate Te k b = min 1 (k / Te + b)`, exact coincidence of `paperFractionLowerBound`
   with `expectedSuccessBits ppvUpperBound` and of `expectedSuccessBits ppvLowerBound` with
   `paperFractionUpperBound` for all backoffs $b \in \mathbb{R}$, and valid finite-blocklength
   lower and upper bounds for general error functions as well as explicit instantiations for
   `becOptAvgErrProb` and `becOptMaxErrProb`.
2. **Step-function effective error probability and Berry–Esseen rate**: threshold characterizations
   of `stepErrProb`, summation formulas for `stepEffectiveErrProb`, comparison with
   `cdfEffectiveErrProb`, and explicit $O(1 / \sqrt{T_e})$ Berry–Esseen bounds connecting both
   `cdfEffectiveErrProb` and `stepEffectiveErrProb` to `gaussianEffectiveErrProb`.

## Main declarations

- `Papers.arxiv_2507_08599.effectiveErrProb_mono`,
  `Papers.arxiv_2507_08599.expectedSuccessBits_anti`,
  `Papers.arxiv_2507_08599.paperFractionLowerBound`,
  `Papers.arxiv_2507_08599.paperFractionLowerBound_def`,
  `Papers.arxiv_2507_08599.one_sub_empiricalRate_eq_of_pos`,
  `Papers.arxiv_2507_08599.one_sub_empiricalRate_eq_min`,
  `Papers.arxiv_2507_08599.paperFractionLowerBound_eq_expectedSuccessBits_ppvUpperBound`,
  `Papers.arxiv_2507_08599.paperFractionLowerBound_le_expectedSuccessBits_ppvUpperBound`,
  `Papers.arxiv_2507_08599.expectedSuccessBits_ppvUpperBound_le`,
  `Papers.arxiv_2507_08599.paperFractionLowerBound_le_expectedSuccessBits`,
  `Papers.arxiv_2507_08599.paperFractionLowerBound_le_expectedSuccessBits_becOptAvgErrProb`,
  `Papers.arxiv_2507_08599.paperFractionLowerBound_le_expectedSuccessBits_becOptMaxErrProb`,
  `Papers.arxiv_2507_08599.expectedSuccessBits_le_ppvLowerBound`,
  `Papers.arxiv_2507_08599.expectedSuccessBits_becOptAvgErrProb_le_ppvLowerBound`,
  `Papers.arxiv_2507_08599.expectedSuccessBits_becOptMaxErrProb_le_ppvLowerBound`,
  `Papers.arxiv_2507_08599.expectedSuccessBits_ppvLowerBound_eq_paperFractionUpperBound`,
  `Papers.arxiv_2507_08599.expectedSuccessBits_le_paperFractionUpperBound`,
  `Papers.arxiv_2507_08599.expectedSuccessBits_becOptMaxErrProb_le_paperFractionUpperBound`,
  `Papers.arxiv_2507_08599.expectedSuccessBits_becOptAvgErrProb_le_paperFractionUpperBound`
- `Papers.arxiv_2507_08599.stepErrProb_empiricalRate_eq_one_iff`,
  `Papers.arxiv_2507_08599.stepErrProb_empiricalRate_eq_zero_iff`,
  `Papers.arxiv_2507_08599.stepEffectiveErrProb_eq_sum_lt`,
  `Papers.arxiv_2507_08599.stepEffectiveErrProb_le_cdfEffectiveErrProb`,
  `Papers.arxiv_2507_08599.abs_cdfEffectiveErrProb_sub_gaussianEffectiveErrProb_le`,
  `Papers.arxiv_2507_08599.abs_stepEffectiveErrProb_sub_gaussianEffectiveErrProb_le`

## Source correspondence

- `3.1_exploration_exploitation.tex`:
  `\label{eqn:NNN_eff_exact_expr}`, `\label{thm:epsilon_eff(B)}`.
- `appendix_proof_of_theorems.tex`:
  `\label{appendix:appendix_1}`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2507_08599

/-! ### 1. Exact Finite-Blocklength Estimate-then-Transmit Bounds -/

/-- Monotonicity of `effectiveErrProb` with respect to the block error function $\epsilon$. -/
theorem effectiveErrProb_mono {ε₁ ε₂ : unitInterval → ℕ → ℝ → ℝ} (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) (hε : ∀ r, ε₁ δ (T - Te) r ≤ ε₂ δ (T - Te) r) :
    effectiveErrProb ε₁ δ T Te b ≤ effectiveErrProb ε₂ δ T Te b := by
  rw [effectiveErrProb_def, effectiveErrProb_def]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (hε (empiricalRate Te k b)) (binomialPMF_nonneg Te δ k)

/-- Anti-monotonicity of `expectedSuccessBits` with respect to the block error function
$\epsilon$. -/
theorem expectedSuccessBits_anti {ε₁ ε₂ : unitInterval → ℕ → ℝ → ℝ} (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) (hε : ∀ r, ε₁ δ (T - Te) r ≤ ε₂ δ (T - Te) r) :
    expectedSuccessBits ε₂ δ T Te b ≤ expectedSuccessBits ε₁ δ T Te b := by
  rw [expectedSuccessBits_def, expectedSuccessBits_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ (empiricalRate_nonneg Te k b)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hε (empiricalRate Te k b)) 1)
    (binomialPMF_nonneg Te δ k)

/-- Displayed random-coding lower bound on the expected number of successfully-decoded information
bits in the Estimate-then-Transmit strategy, using $s_k = \min(1, \frac{k}{T_e} + b)$ inside the
inner exponent. -/
@[expose]
def paperFractionLowerBound (δ : unitInterval) (T Te : ℕ) (b : ℝ) : ℝ :=
  ((T - Te : ℕ) : ℝ) *
    ∑ k ∈ Finset.range (Te + 1),
      binomialPMF Te δ k *
        (1 - ∑ t ∈ Finset.range (T - Te + 1),
          binomialPMF (T - Te) δ t *
            (2 : ℝ) ^
              (-max (((T - Te : ℕ) : ℝ) * min 1 ((k : ℝ) / (Te : ℝ) + b) - (t : ℝ)) 0)) *
        empiricalRate Te k b

/-- Definitional unfolding of `paperFractionLowerBound`. -/
theorem paperFractionLowerBound_def (δ : unitInterval) (T Te : ℕ) (b : ℝ) :
    paperFractionLowerBound δ T Te b =
      ((T - Te : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (Te + 1),
          binomialPMF Te δ k *
            (1 - ∑ t ∈ Finset.range (T - Te + 1),
              binomialPMF (T - Te) δ t *
                (2 : ℝ) ^
                  (-max (((T - Te : ℕ) : ℝ) * min 1 ((k : ℝ) / (Te : ℝ) + b) - (t : ℝ)) 0)) *
            empiricalRate Te k b := rfl

/-- Whenever `empiricalRate Te k b > 0`, $1 - r = k / T_e + b$. -/
theorem one_sub_empiricalRate_eq_of_pos {Te k : ℕ} {b : ℝ}
    (hr : 0 < empiricalRate Te k b) :
    1 - empiricalRate Te k b = (k : ℝ) / (Te : ℝ) + b := by
  rw [empiricalRate_def] at hr ⊢
  have hpos : 0 < 1 - (k : ℝ) / (Te : ℝ) - b := by
    by_contra hle
    push Not at hle
    rw [max_eq_left hle] at hr
    exact lt_irrefl 0 hr
  rw [max_eq_right hpos.le]
  ring

/-- For all $T_e, k \in \mathbb{N}$ and $b \in \mathbb{R}$,
$1 - \mathrm{empiricalRate}(T_e, k, b) = \min(1, k / T_e + b)$. -/
theorem one_sub_empiricalRate_eq_min (Te k : ℕ) (b : ℝ) :
    1 - empiricalRate Te k b = min 1 ((k : ℝ) / (Te : ℝ) + b) := by
  rw [empiricalRate_def]
  rcases le_total 0 (1 - (k : ℝ) / (Te : ℝ) - b) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_left (by linarith)]
    ring

/-- For every backoff $b \in \mathbb{R}$, `paperFractionLowerBound` equals
`expectedSuccessBits ppvUpperBound`. -/
theorem paperFractionLowerBound_eq_expectedSuccessBits_ppvUpperBound (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) :
    paperFractionLowerBound δ T Te b = expectedSuccessBits ppvUpperBound δ T Te b := by
  rw [paperFractionLowerBound_def, expectedSuccessBits_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ppvUpperBound_def, one_sub_empiricalRate_eq_min]
  simp only [← binomialPMF_def]

/-- For every backoff $b \in \mathbb{R}$, `paperFractionLowerBound` is at most
`expectedSuccessBits ppvUpperBound`. -/
theorem paperFractionLowerBound_le_expectedSuccessBits_ppvUpperBound (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) :
    paperFractionLowerBound δ T Te b ≤ expectedSuccessBits ppvUpperBound δ T Te b :=
  (paperFractionLowerBound_eq_expectedSuccessBits_ppvUpperBound δ T Te b).le

/-- Sharp random-coding lower bound on `expectedSuccessBits` whenever $\epsilon$ is bounded above by
`ppvUpperBound`. -/
theorem expectedSuccessBits_ppvUpperBound_le {ε : unitInterval → ℕ → ℝ → ℝ} (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) (hε : ∀ r, ε δ (T - Te) r ≤ ppvUpperBound δ (T - Te) r) :
    expectedSuccessBits ppvUpperBound δ T Te b ≤ expectedSuccessBits ε δ T Te b :=
  expectedSuccessBits_anti δ T Te b hε

/-- For any backoff $b \in \mathbb{R}$ and any block error function $\epsilon$ bounded above by
`ppvUpperBound`, `paperFractionLowerBound` is a valid lower bound on `expectedSuccessBits ε`. -/
theorem paperFractionLowerBound_le_expectedSuccessBits {ε : unitInterval → ℕ → ℝ → ℝ}
    (δ : unitInterval) (T Te : ℕ) (b : ℝ)
    (hε : ∀ r, ε δ (T - Te) r ≤ ppvUpperBound δ (T - Te) r) :
    paperFractionLowerBound δ T Te b ≤ expectedSuccessBits ε δ T Te b := by
  rw [paperFractionLowerBound_eq_expectedSuccessBits_ppvUpperBound]
  exact expectedSuccessBits_ppvUpperBound_le δ T Te b hε

/-- For every backoff $b \in \mathbb{R}$, `paperFractionLowerBound` is a valid lower bound on
`expectedSuccessBits becOptAvgErrProb`. -/
theorem paperFractionLowerBound_le_expectedSuccessBits_becOptAvgErrProb (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) :
    paperFractionLowerBound δ T Te b ≤ expectedSuccessBits becOptAvgErrProb δ T Te b :=
  paperFractionLowerBound_le_expectedSuccessBits δ T Te b fun r ↦
    becOptAvgErrProb_le_ppvUpperBound δ (T - Te) r

/-- For every backoff $b \in \mathbb{R}$ such that all positive empirical rates are integer
multiples of $1 / (T - T_e)$ (with $T - T_e > 0$), `paperFractionLowerBound` is a valid lower bound
on `expectedSuccessBits becOptMaxErrProb`. -/
theorem paperFractionLowerBound_le_expectedSuccessBits_becOptMaxErrProb (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) (hTt : 0 < T - Te)
    (hdy : ∀ k ≤ Te, 0 < empiricalRate Te k b →
      ∃ m : ℕ, empiricalRate Te k b = (m : ℝ) / ((T - Te : ℕ) : ℝ)) :
    paperFractionLowerBound δ T Te b ≤ expectedSuccessBits becOptMaxErrProb δ T Te b := by
  rw [paperFractionLowerBound_eq_expectedSuccessBits_ppvUpperBound, expectedSuccessBits_def,
    expectedSuccessBits_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (Nat.cast_nonneg _)
  rcases eq_or_lt_of_le (empiricalRate_nonneg Te k b) with hr0 | hr_pos
  · rw [← hr0, mul_zero, mul_zero]
  · obtain ⟨m, hm⟩ := hdy k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hr_pos
    refine mul_le_mul_of_nonneg_right ?_ hr_pos.le
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (binomialPMF_nonneg Te δ k)
    rw [hm]
    exact becOptMaxErrProb_div_nat_le_ppvUpperBound δ (T - Te) m hTt

/-- Sharp converse upper bound on `expectedSuccessBits` whenever $\epsilon$ is bounded below by
`ppvLowerBound`. -/
theorem expectedSuccessBits_le_ppvLowerBound {ε : unitInterval → ℕ → ℝ → ℝ} (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) (hε : ∀ r, ppvLowerBound δ (T - Te) r ≤ ε δ (T - Te) r) :
    expectedSuccessBits ε δ T Te b ≤ expectedSuccessBits ppvLowerBound δ T Te b :=
  expectedSuccessBits_anti δ T Te b hε

/-- Converse upper bound on `expectedSuccessBits becOptAvgErrProb`:
`expectedSuccessBits becOptAvgErrProb δ T Te b ≤ expectedSuccessBits ppvLowerBound δ T Te b`. -/
theorem expectedSuccessBits_becOptAvgErrProb_le_ppvLowerBound (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) :
    expectedSuccessBits becOptAvgErrProb δ T Te b ≤
      expectedSuccessBits ppvLowerBound δ T Te b :=
  expectedSuccessBits_le_ppvLowerBound δ T Te b fun r ↦
    ppvLowerBound_le_becOptAvgErrProb δ (T - Te) r

/-- Converse upper bound on `expectedSuccessBits becOptMaxErrProb`:
`expectedSuccessBits becOptMaxErrProb δ T Te b ≤ expectedSuccessBits ppvLowerBound δ T Te b`. -/
theorem expectedSuccessBits_becOptMaxErrProb_le_ppvLowerBound (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) :
    expectedSuccessBits becOptMaxErrProb δ T Te b ≤
      expectedSuccessBits ppvLowerBound δ T Te b :=
  expectedSuccessBits_le_ppvLowerBound δ T Te b fun r ↦
    ppvLowerBound_le_becOptMaxErrProb δ (T - Te) r

/-- For every backoff $b \in \mathbb{R}$, `expectedSuccessBits ppvLowerBound` coincides with
`paperFractionUpperBound`. -/
theorem expectedSuccessBits_ppvLowerBound_eq_paperFractionUpperBound (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) :
    expectedSuccessBits ppvLowerBound δ T Te b = paperFractionUpperBound δ T Te b := by
  rw [expectedSuccessBits_def, paperFractionUpperBound_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ppvLowerBound_def, one_sub_empiricalRate_eq_min]
  simp only [← binomialPMF_def]

/-- For every backoff $b \in \mathbb{R}$, `paperFractionUpperBound` is a valid upper bound on
`expectedSuccessBits ε` for every $\epsilon \ge \mathrm{ppvLowerBound}$. -/
theorem expectedSuccessBits_le_paperFractionUpperBound {ε : unitInterval → ℕ → ℝ → ℝ}
    (δ : unitInterval) (T Te : ℕ) (b : ℝ)
    (hε : ∀ r, ppvLowerBound δ (T - Te) r ≤ ε δ (T - Te) r) :
    expectedSuccessBits ε δ T Te b ≤ paperFractionUpperBound δ T Te b := by
  rw [← expectedSuccessBits_ppvLowerBound_eq_paperFractionUpperBound]
  exact expectedSuccessBits_le_ppvLowerBound δ T Te b hε

/-- For every backoff $b \in \mathbb{R}$, `paperFractionUpperBound` is a valid upper bound on
`expectedSuccessBits becOptMaxErrProb`. -/
theorem expectedSuccessBits_becOptMaxErrProb_le_paperFractionUpperBound (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) :
    expectedSuccessBits becOptMaxErrProb δ T Te b ≤ paperFractionUpperBound δ T Te b :=
  expectedSuccessBits_le_paperFractionUpperBound δ T Te b fun r ↦
    ppvLowerBound_le_becOptMaxErrProb δ (T - Te) r

/-- For every backoff $b \in \mathbb{R}$, `paperFractionUpperBound` is a valid upper bound on
`expectedSuccessBits becOptAvgErrProb`. -/
theorem expectedSuccessBits_becOptAvgErrProb_le_paperFractionUpperBound (δ : unitInterval)
    (T Te : ℕ) (b : ℝ) :
    expectedSuccessBits becOptAvgErrProb δ T Te b ≤ paperFractionUpperBound δ T Te b :=
  expectedSuccessBits_le_paperFractionUpperBound δ T Te b fun r ↦
    ppvLowerBound_le_becOptAvgErrProb δ (T - Te) r

/-! ### 2. Step Function Approximation and Quantitative Berry–Esseen Error Bound -/

/-- Under the step function approximation with $\delta < 1$ and $T_e > 0$, a block error occurs
($\epsilon_{\mathrm{step}} = 1$) if and only if $k < T_e(\delta - b)$. -/
theorem stepErrProb_empiricalRate_eq_one_iff {δ : unitInterval} (hδ1 : (δ : ℝ) < 1) {Te : ℕ}
    (hTe : 0 < Te) (n k : ℕ) (b : ℝ) :
    stepErrProb δ n (empiricalRate Te k b) = 1 ↔ (k : ℝ) < (Te : ℝ) * ((δ : ℝ) - b) := by
  have hTe_pos : (0 : ℝ) < (Te : ℝ) := Nat.cast_pos.mpr hTe
  rw [stepErrProb_def, empiricalRate_def]
  split_ifs with hle
  · refine ⟨fun h ↦ absurd h zero_ne_one, fun hlt ↦ False.elim ?_⟩
    have hgt : 1 - (δ : ℝ) < 1 - (k : ℝ) / (Te : ℝ) - b := by
      have : (k : ℝ) / (Te : ℝ) < (δ : ℝ) - b := (div_lt_iff₀ hTe_pos).mpr (by linarith)
      linarith
    exact not_lt_of_ge hle (hgt.trans_le (le_max_right 0 _))
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    push Not at hle
    rw [lt_max_iff] at hle
    rcases hle with hneg | hgt
    · linarith
    · have : (k : ℝ) / (Te : ℝ) < (δ : ℝ) - b := by linarith
      have := (div_lt_iff₀ hTe_pos).mp this
      linarith

/-- Under the step function approximation with $\delta < 1$ and $T_e > 0$, decoding succeeds
($\epsilon_{\mathrm{step}} = 0$) if and only if $T_e(\delta - b) \le k$. -/
theorem stepErrProb_empiricalRate_eq_zero_iff {δ : unitInterval} (hδ1 : (δ : ℝ) < 1) {Te : ℕ}
    (hTe : 0 < Te) (n k : ℕ) (b : ℝ) :
    stepErrProb δ n (empiricalRate Te k b) = 0 ↔ (Te : ℝ) * ((δ : ℝ) - b) ≤ (k : ℝ) := by
  rw [← not_lt, ← stepErrProb_empiricalRate_eq_one_iff hδ1 hTe n k b]
  rw [stepErrProb_def]
  split_ifs <;> simp

/-- Under the step function approximation with $\delta < 1$ and $T_e > 0$,
`stepEffectiveErrProb` equals the binomial tail sum over $k < T_e(\delta - b)$. -/
theorem stepEffectiveErrProb_eq_sum_lt {δ : unitInterval} (hδ1 : (δ : ℝ) < 1) (T : ℕ) {Te : ℕ}
    (hTe : 0 < Te) (b : ℝ) :
    stepEffectiveErrProb δ T Te b =
      ∑ k ∈ (Finset.range (Te + 1)).filter (fun k : ℕ ↦ (k : ℝ) < (Te : ℝ) * ((δ : ℝ) - b)),
        binomialPMF Te δ k := by
  rw [stepEffectiveErrProb_def, effectiveErrProb_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hlt
  · rw [(stepErrProb_empiricalRate_eq_one_iff hδ1 hTe (T - Te) k b).mpr hlt, mul_one]
  · rw [(stepErrProb_empiricalRate_eq_zero_iff hδ1 hTe (T - Te) k b).mpr (not_lt.mp hlt), mul_zero]

/-- For $\delta < 1$ and $T_e > 0$, `stepEffectiveErrProb` is bounded above by the cumulative
distribution form `cdfEffectiveErrProb`. -/
theorem stepEffectiveErrProb_le_cdfEffectiveErrProb {δ : unitInterval} (hδ1 : (δ : ℝ) < 1)
    (T : ℕ) {Te : ℕ} (hTe : 0 < Te) (b : ℝ) :
    stepEffectiveErrProb δ T Te b ≤ cdfEffectiveErrProb δ Te b := by
  rw [stepEffectiveErrProb_eq_sum_lt hδ1 T hTe b, cdfEffectiveErrProb_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ binomialPMF_nonneg Te δ k)
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.le⟩

private lemma binomial_real_setOf_eq_sum_filter (n : ℕ) (δ : unitInterval) (P : ℕ → Prop)
    [DecidablePred P] :
    Bin(n, δ).real {k : ℕ | P k} =
      ∑ k ∈ (Finset.range (n + 1)).filter P, binomialPMF n δ k := by
  have hind := (integral_indicator_one (μ := Bin(n, δ)) (s := {k : ℕ | P k})
    MeasurableSet.of_discrete).symm
  rw [hind, integral_binomial, ← Nat.range_succ_eq_Iic, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hP
  · rw [Set.indicator_of_mem hP, Pi.one_apply, smul_eq_mul, mul_one, binomialPMF_def]
  · rw [Set.indicator_of_notMem hP, smul_zero]

private lemma abs_binomial_cdf_sub_gaussian_cdf_le {δ : unitInterval} (hδ0 : 0 < (δ : ℝ))
    (hδ1 : (δ : ℝ) < 1) {Te : ℕ} (hTe : 1 ≤ Te) (z : ℝ) :
    |Bin(Te, δ).real {k : ℕ |
        (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * Real.sqrt (Te : ℝ))⁻¹ *
          ((k : ℝ) - (Te : ℝ) * (δ : ℝ)) ≤ z} -
        cdf (gaussianReal 0 1) z| ≤
      27 * ((δ : ℝ) ^ 2 + (1 - (δ : ℝ)) ^ 2) /
        Real.sqrt ((Te : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) := by
  let μ : Measure ℕ := Ber((1 : ℕ), 0, δ)
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let Xnat : ℕ → (ℕ → ℕ) → ℕ := fun j ω ↦ ω j
  let X : ℕ → (ℕ → ℕ) → ℝ := fun j ω ↦ (ω j : ℝ)
  have hmp_nat (j : ℕ) : MeasurePreserving (Xnat j) P μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j
  have hlaw_nat (j : ℕ) : HasLaw (Xnat j) Ber((1 : ℕ), 0, δ) P := (hmp_nat j).hasLaw
  have hlaw (j : ℕ) : HasLaw (X j) Ber((1 : ℝ), 0, δ) P :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure δ).comp (hlaw_nat j)
  have hind_nat : iIndepFun Xnat P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ (k : ℕ) ↦ k) fun _ ↦ measurable_id
  have hind : iIndepFun X P :=
    hind_nat.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦ Measurable.of_discrete
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(hlaw j).aemeasurable, (hlaw 0).aemeasurable, (hlaw j).map_eq.trans (hlaw 0).map_eq.symm⟩
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (hlaw 0).aemeasurable).mp ((hlaw 0).map_eq ▸ integrable_bernoulliMeasure _ _ _ _)
  have hmean : P[X 0] = (δ : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw 0)
  have hvar : Var[X 0; P] = (δ : ℝ) * (1 - (δ : ℝ)) :=
    TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hlaw 0)
  have hvar_pos : 0 < Var[X 0; P] := by rw [hvar]; exact mul_pos hδ0 (sub_pos.mpr hδ1)
  have hcube : ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P =
      (δ : ℝ) * (1 - (δ : ℝ)) * ((δ : ℝ) ^ 2 + (1 - (δ : ℝ)) ^ 2) := by
    rw [hmean]
    have hmap := integral_map (hlaw 0).aemeasurable
      (f := fun u : ℝ ↦ |u - (δ : ℝ)| ^ 3)
      (((continuous_abs.comp (continuous_id.sub continuous_const)).pow 3).measurable
        |>.aestronglyMeasurable)
    rw [(hlaw 0).map_eq, integral_bernoulliMeasure] at hmap
    rw [← hmap]
    simp only [smul_eq_mul, zero_sub, abs_neg, abs_of_pos hδ0, abs_of_pos (sub_pos.mpr hδ1)]
    ring
  have hsum_law : HasLaw (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range Te, Xnat j ω) Bin(Te, δ) P := by
    have h1 := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      (hind_nat.restrict (Finset.range Te)) (fun i : Finset.range Te ↦ hlaw_nat i)
    simp only [Fintype.card_coe, Finset.card_range] at h1
    exact h1.congr (ae_of_all P fun ω ↦
      (Finset.sum_coe_sort (Finset.range Te) (fun j ↦ Xnat j ω)).symm)
  have hev : Bin(Te, δ).real {k : ℕ |
      (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * Real.sqrt (Te : ℝ))⁻¹ *
        ((k : ℝ) - (Te : ℝ) * (δ : ℝ)) ≤ z} =
      P.real {ω | (Real.sqrt Var[X 0; P] * Real.sqrt (Te : ℝ))⁻¹ *
        ∑ j ∈ Finset.range Te, (X j ω - P[X 0]) ≤ z} := by
    rw [← hsum_law.measureReal_eq MeasurableSet.of_discrete, hvar, hmean]
    congr 1; ext ω
    simp [Set.mem_ofPred_eq, X, Xnat, Finset.sum_sub_distrib]
  have hbe : |P.real {ω | (Real.sqrt Var[X 0; P] * Real.sqrt (Te : ℝ))⁻¹ *
        ∑ j ∈ Finset.range Te, (X j ω - P[X 0]) ≤ z} - cdf (gaussianReal 0 1) z| ≤
      27 * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((Real.sqrt Var[X 0; P]) ^ 3 * Real.sqrt (Te : ℝ)) := by
    refine (le_csSup ?_ (Set.mem_range_self z)).trans
      (sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind hident hint3 hvar_pos hTe)
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hP0 : 0 ≤ P.real {ω | (Real.sqrt Var[X 0; P] * Real.sqrt (Te : ℝ))⁻¹ *
        ∑ j ∈ Finset.range Te, (X j ω - P[X 0]) ≤ x} := measureReal_nonneg
    have hP1 : P.real {ω | (Real.sqrt Var[X 0; P] * Real.sqrt (Te : ℝ))⁻¹ *
        ∑ j ∈ Finset.range Te, (X j ω - P[X 0]) ≤ x} ≤ 1 := measureReal_le_one
    exact abs_le.mpr ⟨by linarith [hP0, cdf_le_one (gaussianReal 0 1) x],
      by linarith [hP1, cdf_nonneg (gaussianReal 0 1) x]⟩
  rw [hev]
  refine hbe.trans_eq ?_
  have hTe_pos : (0 : ℝ) < (Te : ℝ) := Nat.cast_pos.mpr hTe
  have hσ_pos : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := mul_pos hδ0 (sub_pos.mpr hδ1)
  have hsq_σ : (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)))) ^ 3 =
      ((δ : ℝ) * (1 - (δ : ℝ))) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) := by
    calc (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)))) ^ 3
        = (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)))) ^ 2 *
            Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) := by ring
      _ = ((δ : ℝ) * (1 - (δ : ℝ))) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) := by
            rw [Real.sq_sqrt hσ_pos.le]
  rw [hcube, hvar, hsq_σ, show (Te : ℝ) * (δ : ℝ) * (1 - (δ : ℝ)) =
      ((δ : ℝ) * (1 - (δ : ℝ))) * (Te : ℝ) by ring, Real.sqrt_mul hσ_pos.le]
  have hs1 : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hσ_pos).ne'
  have hs2 : Real.sqrt (Te : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTe_pos).ne'
  field_simp [hσ_pos.ne', hs1, hs2]

/-- Quantitative Berry–Esseen bound for `cdfEffectiveErrProb`:
$|F_K(T_e(\delta - b)) - Q(b\sqrt{T_e / (\delta(1 - \delta))})| \le
27 \frac{\delta^2 + (1 - \delta)^2}{\sqrt{T_e \delta(1 - \delta)}}$. -/
theorem abs_cdfEffectiveErrProb_sub_gaussianEffectiveErrProb_le {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {Te : ℕ} (hTe : 1 ≤ Te) (b : ℝ) :
    |cdfEffectiveErrProb δ Te b - gaussianEffectiveErrProb δ Te b| ≤
      27 * ((δ : ℝ) ^ 2 + (1 - (δ : ℝ)) ^ 2) /
        Real.sqrt ((Te : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) := by
  have hTe_pos : (0 : ℝ) < (Te : ℝ) := Nat.cast_pos.mpr hTe
  have hσ_pos : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := mul_pos hδ0 (sub_pos.mpr hδ1)
  let z : ℝ := -(b * Real.sqrt ((Te : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ)))))
  have hbe := abs_binomial_cdf_sub_gaussian_cdf_le hδ0 hδ1 hTe z
  have hQ : cdf (gaussianReal 0 1) z = gaussianEffectiveErrProb δ Te b := by
    rw [gaussianEffectiveErrProb_def, gaussianQ_eq_cdf_neg]
  have hset : {k : ℕ |
      (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * Real.sqrt (Te : ℝ))⁻¹ *
        ((k : ℝ) - (Te : ℝ) * (δ : ℝ)) ≤ z} =
      {k : ℕ | (k : ℝ) ≤ (Te : ℝ) * ((δ : ℝ) - b)} := by
    ext k
    simp only [Set.mem_ofPred_eq, z]
    have hprod_pos : 0 < Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * Real.sqrt (Te : ℝ) := by positivity
    rw [inv_mul_le_iff₀ hprod_pos, Real.sqrt_div hTe_pos.le]
    have h1 : (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * Real.sqrt (Te : ℝ)) *
        -(b * (Real.sqrt (Te : ℝ) / Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))))) =
        -(Te : ℝ) * b := by
      have hs : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hσ_pos).ne'
      calc (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) * Real.sqrt (Te : ℝ)) *
            -(b * (Real.sqrt (Te : ℝ) / Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)))))
          = -b * (Real.sqrt (Te : ℝ) ^ 2) *
              (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) /
                Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)))) := by ring
        _ = -(Te : ℝ) * b := by rw [Real.sq_sqrt hTe_pos.le, div_self hs]; ring
    rw [h1]
    constructor <;> intro h <;> linarith
  rw [hset, binomial_real_setOf_eq_sum_filter, ← cdfEffectiveErrProb_def, hQ] at hbe
  exact hbe

/-- Quantitative Berry–Esseen bound for `stepEffectiveErrProb`:
$|\epsilon_{\mathrm{eff}}(b) - Q(b\sqrt{T_e / (\delta(1 - \delta))})| \le
27 \frac{\delta^2 + (1 - \delta)^2}{\sqrt{T_e \delta(1 - \delta)}}$. -/
theorem abs_stepEffectiveErrProb_sub_gaussianEffectiveErrProb_le {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) (T : ℕ) {Te : ℕ} (hTe : 1 ≤ Te) (b : ℝ) :
    |stepEffectiveErrProb δ T Te b - gaussianEffectiveErrProb δ Te b| ≤
      27 * ((δ : ℝ) ^ 2 + (1 - (δ : ℝ)) ^ 2) /
        Real.sqrt ((Te : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) := by
  have hTe0 : 0 < Te := hTe
  have hTe_pos : (0 : ℝ) < (Te : ℝ) := Nat.cast_pos.mpr hTe
  let bSeq : ℕ → ℝ := fun n ↦ b + 1 / ((Te : ℝ) * ((n : ℝ) + 1))
  have hb_tend : Tendsto bSeq atTop (𝓝 b) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((Te : ℝ) * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ ↦ (Te : ℝ) * ((n : ℝ) + 1)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hTe_pos
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop h2
    have hb0 := (tendsto_const_nhds (x := b)).add h1
    rwa [add_zero] at hb0
  have hQ_tend : Tendsto (fun n : ℕ ↦ gaussianEffectiveErrProb δ Te (bSeq n)) atTop
      (𝓝 (gaussianEffectiveErrProb δ Te b)) := by
    simp only [gaussianEffectiveErrProb_def]
    exact (continuous_gaussianQ.comp (continuous_id.mul continuous_const)).tendsto b |>.comp hb_tend
  have hcdf_ev : ∀ᶠ n : ℕ in atTop,
      cdfEffectiveErrProb δ Te (bSeq n) = stepEffectiveErrProb δ T Te b := by
    have hall : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range (Te + 1),
        ((k : ℝ) ≤ (Te : ℝ) * ((δ : ℝ) - bSeq n) ↔ (k : ℝ) < (Te : ℝ) * ((δ : ℝ) - b)) := by
      rw [Finset.eventually_all]
      intro k _
      by_cases hlt : (k : ℝ) < (Te : ℝ) * ((δ : ℝ) - b)
      · have hdiff_pos : 0 < (Te : ℝ) * ((δ : ℝ) - b) - (k : ℝ) := sub_pos.mpr hlt
        filter_upwards [eventually_gt_atTop ⌈1 / ((Te : ℝ) * ((δ : ℝ) - b) - (k : ℝ))⌉₊] with n hn
        have hn1 : 1 / ((Te : ℝ) * ((δ : ℝ) - b) - (k : ℝ)) < (n : ℝ) + 1 := by
          have : (⌈1 / ((Te : ℝ) * ((δ : ℝ) - b) - (k : ℝ))⌉₊ : ℝ) < (n : ℝ) :=
            Nat.cast_lt.mpr hn
          linarith [Nat.le_ceil (1 / ((Te : ℝ) * ((δ : ℝ) - b) - (k : ℝ)))]
        have hinv : 1 / ((n : ℝ) + 1) ≤ (Te : ℝ) * ((δ : ℝ) - b) - (k : ℝ) :=
          (one_div_le (by positivity) hdiff_pos).mpr hn1.le
        have hle : (k : ℝ) ≤ (Te : ℝ) * ((δ : ℝ) - bSeq n) := by
          dsimp only [bSeq]
          have : (Te : ℝ) * ((δ : ℝ) - (b + 1 / ((Te : ℝ) * ((n : ℝ) + 1)))) =
              (Te : ℝ) * ((δ : ℝ) - b) - 1 / ((n : ℝ) + 1) := by
            field_simp [hTe_pos.ne']; ring
          linarith
        exact ⟨fun _ ↦ hlt, fun _ ↦ hle⟩
      · filter_upwards with n
        have hnot : ¬ (k : ℝ) ≤ (Te : ℝ) * ((δ : ℝ) - bSeq n) := by
          dsimp only [bSeq]
          have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
          have : (Te : ℝ) * ((δ : ℝ) - (b + 1 / ((Te : ℝ) * ((n : ℝ) + 1)))) =
              (Te : ℝ) * ((δ : ℝ) - b) - 1 / ((n : ℝ) + 1) := by
            field_simp [hTe_pos.ne']; ring
          linarith [not_lt.mp hlt]
        exact ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h hlt⟩
    filter_upwards [hall] with n hn
    rw [cdfEffectiveErrProb_def, stepEffectiveErrProb_eq_sum_lt hδ1 T hTe0 b,
      Finset.filter_congr hn]
  have hcdf_tend : Tendsto (fun n : ℕ ↦ cdfEffectiveErrProb δ Te (bSeq n)) atTop
      (𝓝 (stepEffectiveErrProb δ T Te b)) :=
    tendsto_const_nhds.congr' (hcdf_ev.mono fun _ h ↦ h.symm)
  exact le_of_tendsto (hcdf_tend.sub hQ_tend).abs (Eventually.of_forall fun n ↦
    abs_cdfEffectiveErrProb_sub_gaussianEffectiveErrProb_le hδ0 hδ1 hTe (bSeq n))

end Papers.arxiv_2507_08599

end
