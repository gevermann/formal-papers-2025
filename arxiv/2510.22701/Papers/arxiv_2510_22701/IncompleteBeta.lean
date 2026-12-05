module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2510_22701.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.HasLaw
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Incomplete Beta Bounds and Bulk Variance Proxy Moments

Exponential increment moments, cumulative-mean bounds, incomplete beta integral properties,
positivity and finiteness of $\gamma(d)$, weight sum $\Xi_k$ bounds (Lemma 3.4), and variance
proxy $V_{n,k}$ moments and independence (Lemma 3.5) under standard Lean axioms
(`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.integral_expStep`,
  `Papers.arxiv_2510_22701.integral_expMatchedCost`,
  `Papers.arxiv_2510_22701.integrable_pow_expStep`,
  `Papers.arxiv_2510_22701.integral_pow_expStep`,
  `Papers.arxiv_2510_22701.integral_sub_mean_sq_expStep`,
  `Papers.arxiv_2510_22701.expMean_eq_sum_Icc`, `Papers.arxiv_2510_22701.expMean_lower_bound`,
  `Papers.arxiv_2510_22701.expMean_upper_bound`,
  `Papers.arxiv_2510_22701.expMean_le_pi_sq_div_six`: moments and bounds for $X_k$ and
  $\mathbb{E}Y_k$.
* `Papers.arxiv_2510_22701.intervalIntegrable_incompleteBeta_integrand`,
  `Papers.arxiv_2510_22701.integrableOn_Icc_incompleteBeta_integrand`,
  `Papers.arxiv_2510_22701.incompleteBeta_nonneg`,
  `Papers.arxiv_2510_22701.incompleteBeta_zero_add`,
  `Papers.arxiv_2510_22701.incompleteBeta_mono_right`,
  `Papers.arxiv_2510_22701.incompleteBeta_anti_left`,
  `Papers.arxiv_2510_22701.incompleteBeta_zero_one`,
  `Papers.arxiv_2510_22701.incompleteBeta_zero_one_eq_pi_div_sin`,
  `Papers.arxiv_2510_22701.incompleteBeta_zero_le_near_zero`,
  `Papers.arxiv_2510_22701.betaConst`, `Papers.arxiv_2510_22701.incompleteBeta_zero_le_all`,
  `Papers.arxiv_2510_22701.gammaIntegrand_le_all`,
  `Papers.arxiv_2510_22701.integrableOn_gammaConst_integrand`,
  `Papers.arxiv_2510_22701.gammaConst_pos`: properties of $I_a(t)$ and positivity/finiteness of
  $\gamma(d)$ for $d > 2$.
* `Papers.arxiv_2510_22701.xiSum_le`, `Papers.arxiv_2510_22701.incompleteBeta_le_xiSum`,
  `Papers.arxiv_2510_22701.xiSum_le_incompleteBeta`,
  `Papers.arxiv_2510_22701.integral_varianceProxy`,
  `Papers.arxiv_2510_22701.integral_pow_varianceProxy_le`,
  `Papers.arxiv_2510_22701.iIndepFun_varianceProxy`: $\Xi_k$ and $V_{n,k}$ estimates.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
`\label{gam}` (Section 1), equations (2.1)–(2.2), equations
(3.13)–(3.14), Lemmas 3.4 and 3.5.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Exponential Step Law, Moments, and Cumulative Mean Bounds -/

private theorem measurePreserving_fst_expResample (n : ℕ) :
    MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
  rw [expResampleMeasure_def]; exact measurePreserving_fst

private theorem measurePreserving_eval_expIncrement {n : ℕ} (i : Fin n) :
    MeasurePreserving (Function.eval i) (expIncrementMeasure n)
      (expMeasure (((n - i.1 : ℝ)) ^ 2)) := by
  rw [expIncrementMeasure_def]
  have hprob : ∀ j : Fin n, IsProbabilityMeasure (expMeasure (((n - j.1 : ℝ)) ^ 2)) := fun j ↦
    isProbabilityMeasure_expMeasure (by have := Nat.cast_lt (α := ℝ).mpr j.2; positivity)
  exact measurePreserving_eval _ i

private theorem integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_cons _]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest := integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_cons _, Finset.sum_cons,
      integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private theorem sum_Icc_reflect {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b m : ℕ}
    (ham : a ≤ m) (hbm : b ≤ m) :
    ∑ i ∈ Finset.Icc a b, f (m - i) = ∑ j ∈ Finset.Icc (m - b) (m - a), f j := by
  refine Finset.sum_bij (fun i _ ↦ m - i) (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
    (fun j hj ↦ ⟨m - j, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
      by rw [Finset.mem_Icc] at hj; omega⟩, by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ rfl)

private theorem sum_Icc_sub {G : Type*} [AddCommGroup G] (f : ℕ → G) {a b : ℕ}
    (hab : a ≤ b + 1) :
    ∑ j ∈ Finset.Icc a b, (f j - f (j + 1)) = f a - f (b + 1) := by
  rw [show Finset.Icc a b = Finset.Ico a (b + 1) by ext x; simp]
  set m := b + 1; clear_value m
  induction m with
  | zero => rw [Nat.le_zero.mp hab]; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega), sub_add_sub_cancel]

private theorem sum_Icc_sub' {G : Type*} [AddCommGroup G] (f : ℕ → G) {a b : ℕ}
    (hab : a ≤ b + 1) :
    ∑ j ∈ Finset.Icc a b, (f (j + 1) - f j) = f (b + 1) - f a := by
  simpa [neg_sub] using congrArg Neg.neg (sum_Icc_sub f hab)

private theorem sum_Icc_shift_pred {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ j ∈ Finset.Icc a b, f (j - 1) = ∑ m ∈ Finset.Icc (a - 1) (b - 1), f m := by
  refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
    (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hm; omega,
      by rw [Finset.mem_Icc] at hm; omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)

private theorem hasLaw_expStep {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    HasLaw (expStep (n := n) k) (expMeasure (((n - k + 1 : ℕ) : ℝ) ^ 2))
      (expResampleMeasure n) := by
  let idx : Fin n := ⟨k - 1, by omega⟩
  have hmp := (measurePreserving_eval_expIncrement idx).comp (measurePreserving_fst_expResample n)
  have hfn : expStep (n := n) k = (Function.eval idx) ∘ Prod.fst := by
    ext ω; simp [expStep_def, hk1, hkn, idx]
  have hcast : (n : ℝ) - ((k - 1 : ℕ) : ℝ) = ((n - k + 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sub (by omega : k - 1 ≤ n), show n - (k - 1) = n - k + 1 by omega]
  rw [hfn, ← hcast]; exact hmp.hasLaw

/-- Integer powers $X_k^r$ of the exponential step are integrable under `expResampleMeasure n`. -/
theorem integrable_pow_expStep (n k r : ℕ) :
    Integrable (fun ω ↦ (expStep k ω) ^ r) (expResampleMeasure n) := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · have hr : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    exact (hasLaw_expStep hk.1 hk.2).integrable_comp
      (TauCeti.Probability.integrable_pow_expMeasure hr r)
  · rw [show (fun ω : ExpResampleSample n ↦ (expStep k ω) ^ r) = fun _ ↦ (0 : ℝ) ^ r from
      funext fun _ ↦ by simp [expStep_def, hk]]
    exact integrable_const _

/-- Every exponential greedy step $X_k$ is integrable under `expResampleMeasure n`. -/
theorem integrable_expStep (n k : ℕ) :
    Integrable (expStep (n := n) k) (expResampleMeasure n) := by
  simpa using integrable_pow_expStep n k 1

/-- Expectation of the $k$-th exponential greedy step: $\mathbb{E} X_k = (n - k + 1)^{-2}$ for
$1 \le k \le n$ and $0$ outside $[1, n]$. -/
theorem integral_expStep (n k : ℕ) :
    ∫ ω, expStep k ω ∂expResampleMeasure n = expStepMean n k := by
  rw [expStepMean_def]; split_ifs with hk
  · have hr : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
    rw [(hasLaw_expStep hk.1 hk.2).integral_eq, TauCeti.Probability.integral_id_expMeasure hr]
  · simp [expStep_def, hk]

/-- Every cumulative exponential cost $Y_k$ is integrable under `expResampleMeasure n`. -/
theorem integrable_expMatchedCost (n k : ℕ) :
    Integrable (expMatchedCost (n := n) k) (expResampleMeasure n) := by
  rw [show expMatchedCost (n := n) k = fun ω ↦ ∑ i ∈ Finset.Icc 1 k, expStep i ω from
    funext (expMatchedCost_def k)]
  exact integrable_finset_sum_fun _ fun i _ ↦ integrable_expStep n i

/-- Expectation of the $k$-th cumulative exponential cost: $\mathbb{E} Y_k = \sum_{i=1}^k
\mathbb{E} X_i$. -/
theorem integral_expMatchedCost (n k : ℕ) :
    ∫ ω, expMatchedCost k ω ∂expResampleMeasure n = expMean n k := by
  simp_rw [expMatchedCost_def, expMean_def]
  rw [integral_finset_sum_fun _ fun i _ ↦ integrable_expStep n i]
  exact Finset.sum_congr rfl fun i _ ↦ integral_expStep n i

/-- Raw $r$-th moment of $X_k \sim \mathrm{Exp}((n - k + 1)^2)$ for $1 \le k \le n$:
$\mathbb{E} X_k^r = r! / (n - k + 1)^{2r}$. -/
theorem integral_pow_expStep {n k : ℕ} (r : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∫ ω, (expStep k ω) ^ r ∂expResampleMeasure n =
      (Nat.factorial r : ℝ) / (((n - k + 1 : ℕ) : ℝ) ^ (2 * r)) := by
  have hr : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) ^ 2 := by
    have : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have hcomp := (hasLaw_expStep hk1 hkn).integral_comp (f := fun x : ℝ ↦ x ^ r)
    (continuous_pow r).aestronglyMeasurable
  change ∫ ω, (expStep k ω) ^ r ∂expResampleMeasure n = _ at hcomp
  rw [hcomp, TauCeti.Probability.integral_pow_expMeasure hr r, pow_mul]

/-- Centered second moment of $X_k$ for $1 \le k \le n$:
$\mathbb{E}[(X_k - \mathbb{E}X_k)^2] = (n - k + 1)^{-4}$. -/
theorem integral_sub_mean_sq_expStep {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∫ ω, (expStep k ω - expStepMean n k) ^ 2 ∂expResampleMeasure n =
      (((n - k + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
  set a : ℝ := ((n - k + 1 : ℕ) : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (by omega)
  have hmean : expStepMean n k = (a ^ 2)⁻¹ := by simp [expStepMean_def, hk1, hkn, a]
  have hint1 : Integrable (fun ω : ExpResampleSample n ↦ (expStep k ω) ^ 2)
      (expResampleMeasure n) := integrable_pow_expStep n k 2
  have hint2 : Integrable (fun ω : ExpResampleSample n ↦ 2 * expStepMean n k * expStep k ω)
      (expResampleMeasure n) := (integrable_expStep n k).const_mul _
  have hint12 : Integrable
      (fun ω : ExpResampleSample n ↦ (expStep k ω) ^ 2 - 2 * expStepMean n k * expStep k ω)
      (expResampleMeasure n) := hint1.sub hint2
  rw [show (fun ω : ExpResampleSample n ↦ (expStep k ω - expStepMean n k) ^ 2) =
      fun ω ↦ ((expStep k ω) ^ 2 - 2 * expStepMean n k * expStep k ω) + (expStepMean n k) ^ 2 from
    funext fun _ ↦ by ring,
    integral_add hint12 (integrable_const _), integral_sub hint1 hint2,
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_pow_expStep 2 hk1 hkn,
    integral_expStep, hmean, show (Nat.factorial 2 : ℝ) = 2 by norm_num]
  field_simp; ring

/-- Non-negativity of the cumulative exponential mean $\mathbb{E} Y_k \ge 0$. -/
theorem expMean_nonneg (n k : ℕ) : 0 ≤ expMean n k := by
  rw [expMean_def]
  exact Finset.sum_nonneg fun i _ ↦ by rw [expStepMean_def]; split_ifs <;> positivity

/-- Reindexed harmonic-square representation $\mathbb{E} Y_k = \sum_{j = n - k + 1}^n j^{-2}$ for
$k \le n$. -/
theorem expMean_eq_sum_Icc {n k : ℕ} (hkn : k ≤ n) :
    expMean n k = ∑ j ∈ Finset.Icc (n - k + 1) n, ((j : ℝ) ^ 2)⁻¹ := by
  rw [expMean_def]
  have hcongr : ∑ i ∈ Finset.Icc 1 k, expStepMean n i =
      ∑ i ∈ Finset.Icc 1 k, (((n + 1 - i : ℕ) : ℝ) ^ 2)⁻¹ :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      simp [expStepMean_def, hi.1, le_trans hi.2 hkn, show n - i + 1 = n + 1 - i by omega]
  rw [hcongr, sum_Icc_reflect (fun j ↦ ((j : ℝ) ^ 2)⁻¹) (by omega) (by omega),
    show n + 1 - k = n - k + 1 by omega, show n + 1 - 1 = n by omega]

/-- Lower bound in equation (2.1): for $1 \le k < n$,
$(n - k + 1)^{-1} - n^{-1} \le \mathbb{E} Y_k$. -/
theorem expMean_lower_bound {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    1 / ((n - k + 1 : ℕ) : ℝ) - 1 / (n : ℝ) ≤ expMean n k := by
  rw [expMean_eq_sum_Icc hkn.le]
  have htel := sum_Icc_sub (fun j : ℕ ↦ 1 / (j : ℝ)) (a := n - k + 1) (b := n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at htel; rw [← htel]
  refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun _ _ _ ↦ by positivity)
  rw [Finset.mem_Icc] at hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_add_one, div_sub_div _ _ hj_pos.ne' (by linarith), one_mul, mul_one,
    add_sub_cancel_left, one_div]
  exact inv_anti₀ (sq_pos_of_pos hj_pos) (by nlinarith)

/-- Upper bound in equation (2.1): for $1 \le k < n$,
$\mathbb{E} Y_k \le (n - k)^{-1} - n^{-1}$. -/
theorem expMean_upper_bound {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    expMean n k ≤ 1 / ((n - k : ℕ) : ℝ) - 1 / (n : ℝ) := by
  rw [expMean_eq_sum_Icc hkn.le]
  have htel := sum_Icc_sub (fun t : ℕ ↦ 1 / (t : ℝ)) (a := n - k) (b := n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at htel; rw [← htel]
  have hshift : ∑ j ∈ Finset.Icc (n - k + 1) n, ((j : ℝ) ^ 2)⁻¹ =
      ∑ t ∈ Finset.Icc (n - k) (n - 1), (((t + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have h := sum_Icc_shift_pred (fun t ↦ (((t + 1 : ℕ) : ℝ) ^ 2)⁻¹)
      (a := n - k + 1) (b := n) (by omega) (by omega)
    rw [show n - k + 1 - 1 = n - k by omega] at h
    exact (Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]).symm.trans h
  rw [hshift]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  rw [Finset.mem_Icc] at ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_add_one, div_sub_div _ _ ht_pos.ne' (by linarith), one_mul, mul_one,
    add_sub_cancel_left, one_div]
  exact inv_anti₀ (mul_pos ht_pos (by linarith)) (by nlinarith)

/-- Uniform Basel upper bound in equation (2.2): $\mathbb{E} Y_k \le \pi^2 / 6$
for all $n, k \in \mathbb{N}$. -/
theorem expMean_le_pi_sq_div_six (n k : ℕ) : expMean n k ≤ Real.pi ^ 2 / 6 := by
  have htrunc : expMean n k = expMean n (min k n) := by
    rw [expMean_def, expMean_def]
    rcases le_total k n with hkn | hnk
    · rw [min_eq_left hkn]
    · rw [min_eq_right hnk]
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hnk) fun i hi hni ↦ ?_).symm
      rw [Finset.mem_Icc] at hi hni; rw [expStepMean_def]; split_ifs with h
      · omega
      · rfl
  rw [htrunc, expMean_eq_sum_Icc (min_le_right k n), ← hasSum_zeta_two.tsum_eq]
  simpa [one_div] using hasSum_zeta_two.summable.sum_le_tsum
    (Finset.Icc (n - min k n + 1) n) fun _ _ ↦ by positivity

/-! ### Incomplete Beta Integral $I_a(t)$ and Variance Constant $\gamma(d)$ -/

/-- Interval integrability of the incomplete beta integrand $x^{1 - 1/d}(1 - x)^{1/d - 1}$ on any
subinterval of $[0, 1]$ when $d > 1$. -/
theorem intervalIntegrable_incompleteBeta_integrand {d a t : ℝ} (hd : 1 < d)
    (ha : a ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (1 - 1 / d) * (1 - x) ^ (1 / d - 1)) volume a t := by
  have h1d_pos : 0 < 1 / d := div_pos one_pos (by linarith)
  have h1d_lt : 1 / d < 1 := (div_lt_one (by linarith)).mpr hd
  have hint := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by linarith : 0 < 2 - 1 / d)
    h1d_pos ha ht
  rwa [show (fun x : ℝ ↦ x ^ ((2 - 1 / d) - 1) * (1 - x) ^ (1 / d - 1)) =
      fun x : ℝ ↦ x ^ (1 - 1 / d) * (1 - x) ^ (1 / d - 1) from funext fun _ ↦ by ring_nf] at hint

/-- Lebesgue integrability of $x^{1 - 1/d}(1 - x)^{1/d - 1}$ on $[a, t] \subseteq [0, 1]$ when
$d > 1$. -/
theorem integrableOn_Icc_incompleteBeta_integrand {d a t : ℝ} (hd : 1 < d)
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 1) :
    IntegrableOn (fun x : ℝ ↦ x ^ (1 - 1 / d) * (1 - x) ^ (1 / d - 1)) (Icc a t) volume :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mp
    (intervalIntegrable_incompleteBeta_integrand hd ⟨ha, le_trans hat ht⟩ ⟨le_trans ha hat, ht⟩)

/-- Non-negativity of $I_a(t)$ for $0 \le a \le t \le 1$. -/
theorem incompleteBeta_nonneg (d : ℝ) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 1) :
    0 ≤ incompleteBeta d a t := by
  rw [incompleteBeta_def]
  exact intervalIntegral.integral_nonneg hat fun _ hx ↦
    mul_nonneg (Real.rpow_nonneg (le_trans ha hx.1) _)
      (Real.rpow_nonneg (sub_nonneg.mpr (le_trans hx.2 ht)) _)

/-- Interval additivity $I_a(b) + I_b(t) = I_a(t)$ for $d > 1$ and $a, b, t \in [0, 1]$. -/
theorem incompleteBeta_add_adjacent {d a b t : ℝ} (hd : 1 < d)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    incompleteBeta d a b + incompleteBeta d b t = incompleteBeta d a t := by
  simp_rw [incompleteBeta_def]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_incompleteBeta_integrand hd ha hb)
    (intervalIntegrable_incompleteBeta_integrand hd hb ht)

/-- Splitting identity $I_0(a) + I_a(t) = I_0(t)$ for $d > 1$ and $a, t \in [0, 1]$. -/
theorem incompleteBeta_zero_add {d a t : ℝ} (hd : 1 < d)
    (ha : a ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    incompleteBeta d 0 a + incompleteBeta d a t = incompleteBeta d 0 t :=
  incompleteBeta_add_adjacent hd ⟨le_rfl, zero_le_one⟩ ha ht

/-- Monotonicity of $t \mapsto I_a(t)$ on $[0, 1]$ for $d > 1$. -/
theorem incompleteBeta_mono_right {d a t₁ t₂ : ℝ} (hd : 1 < d)
    (ha : a ∈ Icc (0 : ℝ) 1) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    incompleteBeta d a t₁ ≤ incompleteBeta d a t₂ := by
  rw [← incompleteBeta_add_adjacent hd ha ⟨ht₁, le_trans ht₁₂ ht₂⟩ ⟨le_trans ht₁ ht₁₂, ht₂⟩]
  linarith [incompleteBeta_nonneg d ht₁ ht₁₂ ht₂]

/-- Anti-monotonicity of $a \mapsto I_a(t)$ on $[0, 1]$ for $d > 1$. -/
theorem incompleteBeta_anti_left {d a₁ a₂ t : ℝ} (hd : 1 < d)
    (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    incompleteBeta d a₂ t ≤ incompleteBeta d a₁ t := by
  rw [← incompleteBeta_add_adjacent hd ⟨ha₁, le_trans ha₁₂ ha₂⟩ ⟨le_trans ha₁ ha₁₂, ha₂⟩ ht]
  linarith [incompleteBeta_nonneg d ha₁ ha₁₂ ha₂]

/-- Full-interval beta evaluation in equation (3.14):
$I_0(1) = \Gamma(2 - 1/d)\,\Gamma(1/d)$ for $d > 1$. -/
theorem incompleteBeta_zero_one {d : ℝ} (hd : 1 < d) :
    incompleteBeta d 0 1 = Real.Gamma (2 - 1 / d) * Real.Gamma (1 / d) := by
  have h1d_pos : 0 < 1 / d := div_pos one_pos (by linarith)
  have hα : 0 < 2 - 1 / d := by linarith [(div_lt_one (by linarith)).mpr hd]
  rw [incompleteBeta_def, show (fun x : ℝ ↦ x ^ (1 - 1 / d) * (1 - x) ^ (1 / d - 1)) =
      fun x : ℝ ↦ x ^ ((2 - 1 / d) - 1) * (1 - x) ^ (1 / d - 1) from funext fun _ ↦ by ring_nf,
    TauCeti.integral_rpow_mul_one_sub_rpow hα h1d_pos,
    beta_eq_betaIntegralReal (2 - 1 / d) (1 / d) hα h1d_pos,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hα) (by simpa using h1d_pos)]
  have hsum : ((2 - 1 / d : ℝ) : ℂ) + ((1 / d : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by norm_cast; ring
  have hg2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hsum, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, hg2]; norm_cast; simp

/-- Euler reflection identity form of $I_0(1)$:
$I_0(1) = (1 - 1/d)\pi / \sin(\pi / d)$ for $d > 1$. -/
theorem incompleteBeta_zero_one_eq_pi_div_sin {d : ℝ} (hd : 1 < d) :
    incompleteBeta d 0 1 = (1 - 1 / d) * Real.pi / Real.sin (Real.pi / d) := by
  have h1d_lt : 1 / d < 1 := (div_lt_one (by linarith)).mpr hd
  rw [incompleteBeta_zero_one hd, show 2 - 1 / d = (1 - 1 / d) + 1 by ring,
    Real.Gamma_add_one (by linarith), mul_assoc, mul_comm (Real.Gamma (1 - 1 / d)),
    Real.Gamma_mul_Gamma_one_sub (1 / d), show Real.pi * (1 / d) = Real.pi / d by ring,
    mul_div_assoc]

/-- Near-zero power bound on $I_0(t)$: for $d > 1$ and $t \in [0, 1/2]$,
$I_0(t) \le \frac{2^{1 - 1/d}}{2 - 1/d}\, t^{2 - 1/d}$. -/
theorem incompleteBeta_zero_le_near_zero {d t : ℝ} (hd : 1 < d) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    incompleteBeta d 0 t ≤ (2 : ℝ) ^ (1 - 1 / d) / (2 - 1 / d) * t ^ (2 - 1 / d) := by
  have h1d_lt : 1 / d < 1 := (div_lt_one (by linarith)).mpr hd
  have h2p_pos : 0 < 2 - 1 / d := by linarith
  rw [incompleteBeta_def]
  have hint_lhs := intervalIntegrable_incompleteBeta_integrand hd ⟨le_rfl, zero_le_one⟩
    ⟨ht.1, le_trans ht.2 (by norm_num)⟩
  have hint_rhs : IntervalIntegrable (fun x : ℝ ↦ (2 : ℝ) ^ (1 - 1 / d) * x ^ (1 - 1 / d))
      volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 1 / d)).const_mul _
  refine le_trans (intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs fun x hx ↦ ?_) ?_
  · have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [hx.2, ht.2] : (1 : ℝ) / 2 ≤ 1 - x) (by linarith : 1 / d - 1 ≤ 0)
    rw [show ((1 : ℝ) / 2) ^ (1 / d - 1) = (2 : ℝ) ^ (1 - 1 / d) by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf] at hle
    exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hx.1 _)).trans_eq (mul_comm _ _)
  · rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < 1 - 1 / d)),
      show 1 - 1 / d + 1 = 2 - 1 / d by ring, Real.zero_rpow h2p_pos.ne', sub_zero]
    ring_nf; exact le_rfl

/-- Uniform prefactor bounding $I_0(t) \le C t^{2 - 1/d}$ for all $t \in [0, 1]$. -/
noncomputable def betaConst (d : ℝ) : ℝ :=
  max ((2 : ℝ) ^ (1 - 1 / d) / (2 - 1 / d)) ((2 : ℝ) ^ (2 - 1 / d) * incompleteBeta d 0 1)

theorem betaConst_def (d : ℝ) :
    betaConst d =
      max ((2 : ℝ) ^ (1 - 1 / d) / (2 - 1 / d))
        ((2 : ℝ) ^ (2 - 1 / d) * incompleteBeta d 0 1) := by rfl

/-- Strict positivity of `betaConst d` for $d > 1$. -/
theorem betaConst_pos {d : ℝ} (hd : 1 < d) : 0 < betaConst d := by
  have : 0 < 2 - 1 / d := by linarith [(div_lt_one (by linarith)).mpr hd]
  exact lt_max_of_lt_left (div_pos (Real.rpow_pos_of_pos (by norm_num) _) this)

/-- Global power bound $I_0(t) \le \mathrm{betaConst}(d)\, t^{2 - 1/d}$ on $[0, 1]$ for $d > 1$. -/
theorem incompleteBeta_zero_le_all {d t : ℝ} (hd : 1 < d) (ht : t ∈ Icc (0 : ℝ) 1) :
    incompleteBeta d 0 t ≤ betaConst d * t ^ (2 - 1 / d) := by
  have h2p : 0 < 2 - 1 / d := by linarith [(div_lt_one (by linarith)).mpr hd]
  rcases le_or_gt t (1 / 2) with hle | hgt
  · exact (incompleteBeta_zero_le_near_zero hd ⟨ht.1, hle⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.1 _))
  · have hhalf : (1 : ℝ) ≤ (2 : ℝ) ^ (2 - 1 / d) * t ^ (2 - 1 / d) := by
      have h1 := Real.rpow_le_rpow (by norm_num) hgt.le h2p.le
      rw [← Real.mul_rpow (by norm_num) ht.1]
      simpa using Real.rpow_le_rpow (by norm_num) (by linarith : (1 : ℝ) ≤ 2 * t) h2p.le
    calc incompleteBeta d 0 t
        ≤ incompleteBeta d 0 1 :=
          incompleteBeta_mono_right hd ⟨le_rfl, zero_le_one⟩ ht.1 ht.2 le_rfl
      _ ≤ incompleteBeta d 0 1 * ((2 : ℝ) ^ (2 - 1 / d) * t ^ (2 - 1 / d)) := by
          simpa using mul_le_mul_of_nonneg_left hhalf
            (incompleteBeta_nonneg d le_rfl zero_le_one le_rfl)
      _ = ((2 : ℝ) ^ (2 - 1 / d) * incompleteBeta d 0 1) * t ^ (2 - 1 / d) := by ring
      _ ≤ betaConst d * t ^ (2 - 1 / d) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.1 _)

private theorem continuousOn_incompleteBeta_zero {d : ℝ} (hd : 1 < d) :
    ContinuousOn (fun t : ℝ ↦ incompleteBeta d 0 t) (Icc 0 1) := by
  rw [show (fun t : ℝ ↦ incompleteBeta d 0 t) =
      fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, x ^ (1 - 1 / d) * (1 - x) ^ (1 / d - 1) from
    funext (incompleteBeta_def d 0)]
  simpa [uIcc_of_le (zero_le_one' ℝ)] using intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_incompleteBeta_integrand hd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
    left_mem_uIcc

/-- Pointwise integrable power bound $t^{-4} I_0(t)^2 \le \mathrm{betaConst}(d)^2 t^{-2/d}$ on
$(0, 1]$ for $d > 2$. -/
theorem gammaIntegrand_le_all {d t : ℝ} (hd : 2 < d) (ht : t ∈ Ioc (0 : ℝ) 1) :
    t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2 ≤ (betaConst d) ^ 2 * t ^ (-(2 / d)) := by
  calc t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2
      ≤ t ^ (-4 : ℝ) * (betaConst d * t ^ (2 - 1 / d)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (incompleteBeta_nonneg d le_rfl ht.1.le ht.2)
          (incompleteBeta_zero_le_all (by linarith) ⟨ht.1.le, ht.2⟩) 2) (Real.rpow_nonneg ht.1.le _)
    _ = (betaConst d) ^ 2 * (t ^ (-4 : ℝ) * (t ^ (2 - 1 / d)) ^ 2) := by ring
    _ = (betaConst d) ^ 2 * t ^ (-(2 / d)) := by
        congr 1; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1]
        congr 1; push_cast; ring

/-- Integrability of $t^{-4} I_0(t)^2$ on $(0, 1)$ when $d > 2$, ensuring $\gamma(d) < \infty$. -/
theorem integrableOn_gammaConst_integrand {d : ℝ} (hd : 2 < d) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2) (Ioo 0 1) volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2) (Ioo 0 1) :=
    ContinuousOn.mul (fun t ht ↦
        (Real.continuousAt_rpow_const t (-4) (Or.inl ht.1.ne')).continuousWithinAt)
      (((continuousOn_incompleteBeta_zero (by linarith)).mono Ioo_subset_Icc_self).pow 2)
  have hexp : -1 < -(2 / d) := by linarith [(div_lt_one (by linarith)).mpr hd]
  refine (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hexp).const_mul
    ((betaConst d) ^ 2)).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (sq_nonneg _))]
  exact gammaIntegrand_le_all hd ⟨ht.1, ht.2.le⟩

/-- Strict positivity $\gamma(d) > 0$ of the limiting variance constant for $d > 2$. -/
theorem gammaConst_pos {d : ℝ} (hd : 2 < d) : 0 < gammaConst d := by
  have hd1 : 1 < d := by linarith
  have h1d_lt : 1 / d < 1 := (div_lt_one (by linarith)).mpr hd1
  have h2p_pos : 0 < 2 - 1 / d := by linarith
  rw [gammaConst_def]; refine mul_pos (by positivity) ?_
  have hIq : 0 < incompleteBeta d 0 (1 / 4) := by
    rw [incompleteBeta_def]
    have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 1 / d))
      (intervalIntegrable_incompleteBeta_integrand hd1 ⟨le_rfl, zero_le_one⟩
        ⟨by norm_num, by norm_num⟩) fun x hx ↦ by
      have h1 := Real.rpow_le_rpow_of_nonpos (by linarith [hx.2] : 0 < 1 - x)
        (by linarith [hx.1] : 1 - x ≤ 1) (by linarith : 1 / d - 1 ≤ 0)
      rw [Real.one_rpow] at h1
      simpa using mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx.1 _)
    refine lt_of_lt_of_le ?_ hle
    rw [integral_rpow (Or.inl (by linarith : -1 < 1 - 1 / d)),
      show 1 - 1 / d + 1 = 2 - 1 / d by ring, Real.zero_rpow h2p_pos.ne', sub_zero]
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) h2p_pos
  set c : ℝ := (incompleteBeta d 0 (1 / 4)) ^ 2
  have hsub : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Ioo 0 1 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hint_full := integrableOn_gammaConst_integrand hd
  have hmono_set := setIntegral_mono_set hint_full
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (sq_nonneg _))
    (Filter.Eventually.of_forall fun _ h ↦ hsub h)
  have hmono_const : ∫ _ in Ioo (1 / 4 : ℝ) (3 / 4), c ≤
      ∫ t in Ioo (1 / 4 : ℝ) (3 / 4), t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_full.mono_set hsub)
      measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have ht4 := Real.rpow_le_rpow_of_nonpos ht0 (by linarith [ht.2] : t ≤ 1)
      (by norm_num : (-4 : ℝ) ≤ 0)
    rw [Real.one_rpow] at ht4
    simpa [c] using mul_le_mul ht4 (pow_le_pow_left₀ hIq.le
      (incompleteBeta_mono_right hd1 ⟨le_rfl, zero_le_one⟩ (by norm_num) ht.1.le
        (by linarith [ht.2])) 2) (sq_nonneg _) (Real.rpow_nonneg ht0.le _)
  have hconst_pos : 0 < ∫ _ in Ioo (1 / 4 : ℝ) (3 / 4), c := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num)]
    linarith [sq_pos_of_pos hIq]
  exact lt_of_lt_of_le hconst_pos (le_trans hmono_const hmono_set)

/-! ### Weight Sum $\Xi_k$ Bounds (Lemma 3.4) -/

/-- Non-negativity of the deterministic weight sum $\Xi_k \ge 0$. -/
theorem xiSum_nonneg (n κ : ℕ) (d : ℝ) (k : ℕ) : 0 ≤ xiSum n κ d k := by
  rw [xiSum_def]; exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (expMean_nonneg n i) _

private theorem incompleteBeta_integrand_mono {d x y : ℝ} (hd : 1 < d)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    x ^ (1 - 1 / d) * (1 - x) ^ (1 / d - 1) ≤ y ^ (1 - 1 / d) * (1 - y) ^ (1 / d - 1) := by
  have h1d_lt : 1 / d < 1 := (div_lt_one (by linarith)).mpr hd
  exact mul_le_mul (Real.rpow_le_rpow hx hxy (by linarith))
    (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy) (sub_le_sub_left hxy 1) (by linarith))
    (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (le_trans hx hxy) _)

private theorem inv_sub_inv_rpow_eq {d : ℝ} {n j : ℕ} (hj_pos : 1 ≤ j) (hjn : j < n) :
    (1 / (j : ℝ) - 1 / (n : ℝ)) ^ (1 / d - 1) =
      (n : ℝ) ^ (1 - 1 / d) *
        (((j : ℝ) / (n : ℝ)) ^ (1 - 1 / d) * (1 - (j : ℝ) / (n : ℝ)) ^ (1 / d - 1)) := by
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjn_pos : 0 < (j : ℝ) / (n : ℝ) := div_pos hjR hnR
  have h1_pos : 0 < 1 - (j : ℝ) / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hnR).mpr (Nat.cast_lt.mpr hjn))
  have hfac : 1 / (j : ℝ) - 1 / (n : ℝ) =
      (n : ℝ)⁻¹ * (((j : ℝ) / (n : ℝ))⁻¹ * (1 - (j : ℝ) / (n : ℝ))) := by field_simp
  rw [hfac, Real.mul_rpow (inv_nonneg.mpr hnR.le)
    (mul_nonneg (inv_nonneg.mpr hjn_pos.le) h1_pos.le),
    Real.mul_rpow (inv_nonneg.mpr hjn_pos.le) h1_pos.le, Real.inv_rpow hnR.le,
    ← Real.rpow_neg hnR.le, Real.inv_rpow hjn_pos.le, ← Real.rpow_neg hjn_pos.le,
    show -(1 / d - 1) = 1 - 1 / d by ring]

private theorem sum_Icc_incompleteBeta {d : ℝ} (hd : 1 < d) {n a b : ℕ}
    (hab : a ≤ b + 1) (hbn : b + 1 ≤ n) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc a b,
        incompleteBeta d ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)) =
      incompleteBeta d ((a : ℝ) / (n : ℝ)) (((b + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmem : ∀ m ≤ n, ((m : ℝ) / (n : ℝ)) ∈ Icc (0 : ℝ) 1 := fun m hm ↦
    ⟨by positivity, (div_le_one hnR).mpr (Nat.cast_le.mpr hm)⟩
  have hcongr : ∑ j ∈ Finset.Icc a b,
        incompleteBeta d ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)) =
      ∑ j ∈ Finset.Icc a b, (incompleteBeta d 0 (((j + 1 : ℕ) : ℝ) / (n : ℝ)) -
        incompleteBeta d 0 ((j : ℝ) / (n : ℝ))) :=
    Finset.sum_congr rfl fun j hj ↦ eq_sub_of_add_eq'
      (incompleteBeta_zero_add hd (hmem j (by rw [Finset.mem_Icc] at hj; omega))
        (hmem (j + 1) (by rw [Finset.mem_Icc] at hj; omega)))
  rw [hcongr, sum_Icc_sub' (fun m ↦ incompleteBeta d 0 ((m : ℝ) / (n : ℝ))) hab]
  exact (eq_sub_of_add_eq' (incompleteBeta_zero_add hd (hmem a (by omega))
    (hmem (b + 1) hbn))).symm

/-- Lower bound in equation (3.16) (`\label{XiB1}`, Lemma 3.4): for $d > 1$, $\kappa \ge 1$, and
$2 \le k \le m_n$, $n^{2 - 1/d} I_{(\kappa - 1)/n}((n - k)/n) \le \Xi_k$. -/
theorem incompleteBeta_le_xiSum {n κ k : ℕ} {d : ℝ} (hd : 1 < d)
    (hκ : 1 ≤ κ) (hk2 : 2 ≤ k) (hkm : k ≤ bulkCutoff n κ) :
    (n : ℝ) ^ (2 - 1 / d) *
        incompleteBeta d (((κ - 1 : ℕ) : ℝ) / (n : ℝ)) (((n - k : ℕ) : ℝ) / (n : ℝ)) ≤
      xiSum n κ d k := by
  rw [bulkCutoff_def] at hkm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1d_lt : 1 / d < 1 := (div_lt_one (by linarith)).mpr hd
  rw [xiSum_def, bulkCutoff_def]
  have hcongr : ∑ i ∈ Finset.Icc k (n - κ), (expMean n i) ^ (1 / d - 1) =
      ∑ i ∈ Finset.Icc k (n - κ), (expMean n (n - (n - i))) ^ (1 / d - 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [show n - (n - i) = i by omega]
  rw [hcongr, sum_Icc_reflect (fun j ↦ (expMean n (n - j)) ^ (1 / d - 1)) (by omega) (by omega),
    show n - (n - κ) = κ by omega]
  have hterm : ∀ j ∈ Finset.Icc κ (n - k),
      (n : ℝ) ^ (2 - 1 / d) *
          incompleteBeta d (((j - 1 : ℕ) : ℝ) / (n : ℝ)) ((j : ℝ) / (n : ℝ)) ≤
        (expMean n (n - j)) ^ (1 / d - 1) := by
    intro j hj; rw [Finset.mem_Icc] at hj
    have hmean_pos : 0 < expMean n (n - j) := by
      rw [expMean_eq_sum_Icc (by omega)]
      exact lt_of_lt_of_le (by positivity : (0 : ℝ) < ((n : ℝ) ^ 2)⁻¹)
        (Finset.single_le_sum (f := fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) (fun _ _ ↦ by positivity)
          (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    have hup := expMean_upper_bound (by omega : 1 ≤ n - j) (by omega : n - j < n)
    rw [show n - (n - j) = j by omega] at hup
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hmean_pos hup (by linarith))
    rw [inv_sub_inv_rpow_eq (by omega) (by omega)]
    have ha_mem : ((j - 1 : ℕ) : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))⟩
    have hb_mem : (j : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))⟩
    have hmono := intervalIntegral.integral_mono_on
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le)
      (intervalIntegrable_incompleteBeta_integrand hd ha_mem hb_mem)
      intervalIntegrable_const fun _ hx ↦
        incompleteBeta_integrand_mono hd (le_trans ha_mem.1 hx.1) hx.2
          ((div_lt_one hnR).mpr (Nat.cast_lt.mpr (by omega)))
    rw [← incompleteBeta_def, intervalIntegral.integral_const, smul_eq_mul,
      show (j : ℝ) / (n : ℝ) - ((j - 1 : ℕ) : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ by
        rw [show (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (show j = j - 1 + 1 by omega)]
        ring] at hmono
    have hpow_n : (n : ℝ) ^ (2 - 1 / d) * (n : ℝ)⁻¹ = (n : ℝ) ^ (1 - 1 / d) := by
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnR]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hnR.le (2 - 1 / d))
    rwa [← mul_assoc, hpow_n] at hmul
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hnR.le _)
  have hshift := sum_Icc_shift_pred
    (fun m ↦ incompleteBeta d ((m : ℝ) / (n : ℝ)) (((m + 1 : ℕ) : ℝ) / (n : ℝ)))
    (a := κ) (b := n - k) hκ (by omega)
  have hcongr2 : ∑ j ∈ Finset.Icc κ (n - k),
        incompleteBeta d (((j - 1 : ℕ) : ℝ) / (n : ℝ)) ((j : ℝ) / (n : ℝ)) =
      ∑ j ∈ Finset.Icc κ (n - k),
        incompleteBeta d (((j - 1 : ℕ) : ℝ) / (n : ℝ)) (((j - 1 + 1 : ℕ) : ℝ) / (n : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]
  rw [hcongr2, hshift, sum_Icc_incompleteBeta hd (by omega) (by omega) (by omega),
    show n - k - 1 + 1 = n - k by omega]

/-- Upper bound in equation (3.16) (`\label{XiB1}`, Lemma 3.4): for $d > 1$, $\kappa \ge 1$, and
$2 \le k \le m_n$, $\Xi_k \le n^{2 - 1/d} I_0((n - k + 2)/n)$. -/
theorem xiSum_le_incompleteBeta {n κ k : ℕ} {d : ℝ} (hd : 1 < d)
    (hκ : 1 ≤ κ) (hk2 : 2 ≤ k) (hkm : k ≤ bulkCutoff n κ) :
    xiSum n κ d k ≤
      (n : ℝ) ^ (2 - 1 / d) * incompleteBeta d 0 (((n - k + 2 : ℕ) : ℝ) / (n : ℝ)) := by
  rw [bulkCutoff_def] at hkm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1d_lt : 1 / d < 1 := (div_lt_one (by linarith)).mpr hd
  rw [xiSum_def, bulkCutoff_def]
  have hcongr : ∑ i ∈ Finset.Icc k (n - κ), (expMean n i) ^ (1 / d - 1) =
      ∑ i ∈ Finset.Icc k (n - κ), (expMean n (n + 1 - (n + 1 - i))) ^ (1 / d - 1) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [show n + 1 - (n + 1 - i) = i by omega]
  rw [hcongr, sum_Icc_reflect (fun j ↦ (expMean n (n + 1 - j)) ^ (1 / d - 1)) (by omega) (by omega),
    show n + 1 - (n - κ) = κ + 1 by omega, show n + 1 - k = n - k + 1 by omega]
  have hterm : ∀ j ∈ Finset.Icc (κ + 1) (n - k + 1),
      (expMean n (n + 1 - j)) ^ (1 / d - 1) ≤
        (n : ℝ) ^ (2 - 1 / d) *
          incompleteBeta d ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    intro j hj; rw [Finset.mem_Icc] at hj
    have hlow := expMean_lower_bound (by omega : 1 ≤ n + 1 - j) (by omega : n + 1 - j < n)
    rw [show n - (n + 1 - j) + 1 = j by omega] at hlow
    have hlow_pos : 0 < 1 / (j : ℝ) - 1 / (n : ℝ) :=
      sub_pos.mpr (one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by omega))
        (Nat.cast_lt.mpr (by omega)))
    refine le_trans (Real.rpow_le_rpow_of_nonpos hlow_pos hlow (by linarith)) ?_
    rw [inv_sub_inv_rpow_eq (by omega) (by omega)]
    set a := (j : ℝ) / (n : ℝ); set b := ((j + 1 : ℕ) : ℝ) / (n : ℝ)
    have ha_mem : a ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))⟩
    have hb_mem : b ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))⟩
    have hae : (fun _ : ℝ ↦ a ^ (1 - 1 / d) * (1 - a) ^ (1 / d - 1)) ≤ᵐ[volume.restrict (Icc a b)]
        fun x : ℝ ↦ x ^ (1 - 1 / d) * (1 - x) ^ (1 / d - 1) := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ b by rw [ae_iff]; simp] with x hx_ne hx_mem
      exact incompleteBeta_integrand_mono hd ha_mem.1 hx_mem.1
        (lt_of_lt_of_le (lt_of_le_of_ne hx_mem.2 hx_ne) hb_mem.2)
    have hmono := intervalIntegral.integral_mono_ae_restrict
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le) intervalIntegrable_const
      (intervalIntegrable_incompleteBeta_integrand hd ha_mem hb_mem) hae
    rw [← incompleteBeta_def, intervalIntegral.integral_const, smul_eq_mul,
      show b - a = (n : ℝ)⁻¹ by dsimp [a, b]; rw [Nat.cast_add_one]; ring] at hmono
    have hpow_n : (n : ℝ) ^ (2 - 1 / d) * (n : ℝ)⁻¹ = (n : ℝ) ^ (1 - 1 / d) := by
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnR]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hnR.le (2 - 1 / d))
    rwa [← mul_assoc, hpow_n] at hmul
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum, sum_Icc_incompleteBeta hd (by omega) (by omega) (by omega),
    show n - k + 1 + 1 = n - k + 2 by omega]
  exact mul_le_mul_of_nonneg_left
    (incompleteBeta_anti_left hd le_rfl (by positivity)
      ((div_le_one hnR).mpr (Nat.cast_le.mpr (by omega)))
      ⟨by positivity, (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))⟩)
    (Real.rpow_nonneg hnR.le _)

/-- Uniform growth bound in equation (3.15) (`\label{XiB}`, Lemma 3.4): for $d > 1$, there exists
$C > 0$ such that $\Xi_k \le C (n - k + 1)^{2 - 1/d}$ for all $\kappa \ge 1$ and $1 \le k \le m_n$.
-/
theorem xiSum_le {d : ℝ} (hd : 1 < d) :
    ∃ C > 0, ∀ (n κ k : ℕ), 1 ≤ κ → 1 ≤ k → k ≤ bulkCutoff n κ →
      xiSum n κ d k ≤ C * ((n - k + 1 : ℕ) : ℝ) ^ (2 - 1 / d) := by
  have h2p : 0 < 2 - 1 / d := by linarith [(div_lt_one (by linarith)).mpr hd]
  set C₁ : ℝ := betaConst d * (2 : ℝ) ^ (2 - 1 / d)
  have hC₁_pos : 0 < C₁ := mul_pos (betaConst_pos hd) (Real.rpow_pos_of_pos (by norm_num) _)
  have hge2 : ∀ (n κ k : ℕ), 1 ≤ κ → 2 ≤ k → k ≤ bulkCutoff n κ →
      xiSum n κ d k ≤ C₁ * ((n - k + 1 : ℕ) : ℝ) ^ (2 - 1 / d) := by
    intro n κ k hκ hk2 hkm
    have hkm' : k ≤ n - κ := by rwa [bulkCutoff_def] at hkm
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2le : ((n - k + 2 : ℕ) : ℝ) ≤ 2 * ((n - k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n - k + 2 ≤ 2 * (n - k + 1) by omega)
    calc xiSum n κ d k
        ≤ (n : ℝ) ^ (2 - 1 / d) * incompleteBeta d 0 (((n - k + 2 : ℕ) : ℝ) / (n : ℝ)) :=
          xiSum_le_incompleteBeta hd hκ hk2 hkm
      _ ≤ (n : ℝ) ^ (2 - 1 / d) *
            (betaConst d * (((n - k + 2 : ℕ) : ℝ) / (n : ℝ)) ^ (2 - 1 / d)) :=
          mul_le_mul_of_nonneg_left (incompleteBeta_zero_le_all hd
            ⟨by positivity, (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))⟩)
            (Real.rpow_nonneg hnR.le _)
      _ = betaConst d * ((n - k + 2 : ℕ) : ℝ) ^ (2 - 1 / d) := by
          rw [mul_left_comm, ← Real.mul_rpow hnR.le (by positivity),
            mul_div_cancel₀ _ hnR.ne']
      _ ≤ betaConst d * (2 * ((n - k + 1 : ℕ) : ℝ)) ^ (2 - 1 / d) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2le h2p.le)
            (betaConst_pos hd).le
      _ = C₁ * ((n - k + 1 : ℕ) : ℝ) ^ (2 - 1 / d) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
  refine ⟨1 + C₁, by linarith, fun n κ k hκ hk1 hkm ↦ ?_⟩
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hkm' : 1 ≤ n - κ := by rwa [bulkCutoff_def] at hkm
    have hn1 : 1 ≤ n := by omega
    rw [show n - 1 + 1 = n by omega]
    have hsplit : xiSum n κ d 1 = (expMean n 1) ^ (1 / d - 1) + xiSum n κ d 2 := by
      rw [xiSum_def, xiSum_def, bulkCutoff_def,
        show Finset.Icc 1 (n - κ) = insert 1 (Finset.Icc 2 (n - κ)) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
    have hterm1 : (expMean n 1) ^ (1 / d - 1) ≤ (n : ℝ) ^ (2 - 1 / d) := by
      have hm1 : expMean n 1 = ((n : ℝ) ^ 2)⁻¹ := by
        rw [expMean_eq_sum_Icc hn1, show n - 1 + 1 = n by omega, Finset.Icc_self,
          Finset.sum_singleton]
      rw [hm1, Real.inv_rpow (by positivity), ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n)]
      refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) ?_
      push_cast; linarith [div_pos one_pos (by linarith : 0 < d)]
    have hterm2 : xiSum n κ d 2 ≤ C₁ * (n : ℝ) ^ (2 - 1 / d) := by
      by_cases h2 : 2 ≤ bulkCutoff n κ
      · exact (hge2 n κ 2 hκ le_rfl h2).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (by omega)) h2p.le) hC₁_pos.le)
      · rw [xiSum_def, Finset.Icc_eq_empty_of_lt (lt_of_not_ge h2), Finset.sum_empty]; positivity
    linarith
  · exact (hge2 n κ k hκ hk2 hkm).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _))

/-! ### Variance Proxy $V_{n,k}$ Moments and Independence (Lemma 3.5) -/

/-- Expectation of the quadratic-variation proxy $V_{n,k}$ for $1 \le k \le n$:
$\mathbb{E} V_{n,k} = \Xi_k^2 / (d^2 (n - k + 1)^4)$. -/
theorem integral_varianceProxy {n κ k : ℕ} (d : ℝ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∫ ω, varianceProxy d κ k ω ∂expResampleMeasure n =
      (xiSum n κ d k) ^ 2 / (d ^ 2 * ((n - k + 1 : ℕ) : ℝ) ^ 4) := by
  simp_rw [varianceProxy_def]
  rw [integral_const_mul, integral_sub_mean_sq_expStep hk1 hkn, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv]; ring

private theorem measurable_expStep (n k : ℕ) : Measurable (expStep (n := n) k) := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [show expStep (n := n) k = (Function.eval ⟨k - 1, by omega⟩) ∘ Prod.fst from
      funext fun _ ↦ by simp [expStep_def, hk]]
    exact (measurable_pi_apply _).comp measurable_fst
  · rw [show expStep (n := n) k = 0 from funext fun _ ↦ by simp [expStep_def, hk]]
    exact measurable_const

private theorem even_pow_sub_le (x y : ℝ) (r : ℕ) :
    (x - y) ^ (2 * r) ≤ (4 : ℝ) ^ r * (x ^ (2 * r) + y ^ (2 * r)) := by
  rw [pow_mul, pow_mul, pow_mul]
  have hsq : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x + y)]
  rcases le_total (x ^ 2) (y ^ 2) with hxy | hyx
  · calc ((x - y) ^ 2) ^ r ≤ (4 * y ^ 2) ^ r := pow_le_pow_left₀ (sq_nonneg _) (by linarith) r
      _ = (4 : ℝ) ^ r * (y ^ 2) ^ r := mul_pow _ _ _
      _ ≤ (4 : ℝ) ^ r * ((x ^ 2) ^ r + (y ^ 2) ^ r) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · calc ((x - y) ^ 2) ^ r ≤ (4 * x ^ 2) ^ r := pow_le_pow_left₀ (sq_nonneg _) (by linarith) r
      _ = (4 : ℝ) ^ r * (x ^ 2) ^ r := mul_pow _ _ _
      _ ≤ (4 : ℝ) ^ r * ((x ^ 2) ^ r + (y ^ 2) ^ r) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

private theorem integrable_even_pow_sub_expStep (n k r : ℕ) :
    Integrable (fun ω ↦ (expStep k ω - expStepMean n k) ^ (2 * r)) (expResampleMeasure n) := by
  have hdom : Integrable (fun ω : ExpResampleSample n ↦
      (4 : ℝ) ^ r * ((expStep k ω) ^ (2 * r) + (expStepMean n k) ^ (2 * r)))
      (expResampleMeasure n) :=
    ((integrable_pow_expStep n k (2 * r)).add (integrable_const _)).const_mul _
  refine hdom.mono'
    (((measurable_expStep n k).sub measurable_const).pow_const (2 * r)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r)]
  exact even_pow_sub_le _ _ r

/-- Higher-moment bound for $V_{n,k}$ (Lemma 3.5): for $d > 1$ and $r \in \mathbb{N}$,
there exists $C > 0$ such that $V_{n,k}^r$ is integrable and
$\mathbb{E} V_{n,k}^r \le C (n - k + 1)^{-2r/d}$ for all $\kappa \ge 1$ and $1 \le k \le n$. -/
theorem integral_pow_varianceProxy_le {d : ℝ} (hd : 1 < d) (r : ℕ) :
    ∃ C > 0, ∀ (n κ k : ℕ), 1 ≤ κ → 1 ≤ k → k ≤ n →
      Integrable (fun ω ↦ (varianceProxy d κ k ω) ^ r) (expResampleMeasure n) ∧
        ∫ ω, (varianceProxy d κ k ω) ^ r ∂expResampleMeasure n ≤
          C * ((n - k + 1 : ℕ) : ℝ) ^ (-(2 * (r : ℝ)) / d) := by
  have hd_pos : 0 < d := by linarith
  obtain ⟨C₁, hC₁_pos, hxi⟩ := xiSum_le hd
  set M : ℝ := (C₁ / d) ^ (2 * r) * ((4 : ℝ) ^ r * ((Nat.factorial (2 * r) : ℝ) + 1))
  refine ⟨max 1 M, lt_max_of_lt_left one_pos, fun n κ k hκ hk1 hkn ↦ ?_⟩
  have hfn : (fun ω : ExpResampleSample n ↦ (varianceProxy d κ k ω) ^ r) =
      fun ω ↦ ((xiSum n κ d k) ^ 2 / d ^ 2) ^ r *
        (expStep k ω - expStepMean n k) ^ (2 * r) := funext fun _ ↦ by
    rw [varianceProxy_def, mul_pow, ← pow_mul]
  refine ⟨by rw [hfn]; exact (integrable_even_pow_sub_expStep n k r).const_mul _, ?_⟩
  set a : ℝ := ((n - k + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · by_cases hkm : k ≤ bulkCutoff n κ
    · rw [hfn, integral_const_mul]
      have hsub_int : ∫ ω, (expStep k ω - expStepMean n k) ^ (2 * r) ∂expResampleMeasure n ≤
          ((4 : ℝ) ^ r * ((Nat.factorial (2 * r) : ℝ) + 1)) / a ^ (4 * r) := by
        have hdom : Integrable (fun ω : ExpResampleSample n ↦
            (4 : ℝ) ^ r * ((expStep k ω) ^ (2 * r) + (expStepMean n k) ^ (2 * r)))
            (expResampleMeasure n) :=
          ((integrable_pow_expStep n k (2 * r)).add (integrable_const _)).const_mul _
        have hle := integral_mono (integrable_even_pow_sub_expStep n k r) hdom
          fun _ ↦ even_pow_sub_le _ _ r
        rw [integral_const_mul, integral_add (integrable_pow_expStep n k (2 * r))
          (integrable_const _), integral_pow_expStep (2 * r) hk1 hkn, integral_const,
          probReal_univ, one_smul, show (expStepMean n k) ^ (2 * r) = (a ^ (4 * r))⁻¹ by
            rw [show expStepMean n k = (a ^ 2)⁻¹ by simp [expStepMean_def, hk1, hkn, a],
              inv_pow, ← pow_mul, show 2 * (2 * r) = 4 * r by omega],
          show ((n - k + 1 : ℕ) : ℝ) ^ (2 * (2 * r)) = a ^ (4 * r) by
            rw [show 2 * (2 * r) = 4 * r by omega]] at hle
        exact hle.trans_eq (by rw [inv_eq_one_div, ← add_div, mul_div_assoc])
      have hxi_pow : ((xiSum n κ d k) ^ 2 / d ^ 2) ^ r ≤
          (C₁ / d) ^ (2 * r) * a ^ ((2 - 1 / d) * (2 * (r : ℝ))) := by
        rw [← div_pow, ← pow_mul]
        have hdiv : xiSum n κ d k / d ≤ (C₁ / d) * a ^ (2 - 1 / d) := by
          have := div_le_div_of_nonneg_right (hxi n κ k hκ hk1 hkm) hd_pos.le
          rwa [mul_div_right_comm] at this
        calc (xiSum n κ d k / d) ^ (2 * r)
            ≤ ((C₁ / d) * a ^ (2 - 1 / d)) ^ (2 * r) :=
              pow_le_pow_left₀ (div_nonneg (xiSum_nonneg _ _ _ _) hd_pos.le) hdiv (2 * r)
          _ = (C₁ / d) ^ (2 * r) * a ^ ((2 - 1 / d) * (2 * (r : ℝ))) := by
              rw [mul_pow, ← Real.rpow_natCast (a ^ (2 - 1 / d)) (2 * r),
                ← Real.rpow_mul ha_pos.le]; push_cast; rfl
      calc ((xiSum n κ d k) ^ 2 / d ^ 2) ^ r *
            ∫ ω, (expStep k ω - expStepMean n k) ^ (2 * r) ∂expResampleMeasure n
          ≤ ((C₁ / d) ^ (2 * r) * a ^ ((2 - 1 / d) * (2 * (r : ℝ)))) *
              (((4 : ℝ) ^ r * ((Nat.factorial (2 * r) : ℝ) + 1)) / a ^ (4 * r)) :=
            mul_le_mul hxi_pow hsub_int
              (integral_nonneg fun _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r)
              (by positivity)
        _ = M * a ^ (-(2 * (r : ℝ)) / d) := by
            have hdiv : a ^ ((2 - 1 / d) * (2 * (r : ℝ))) / a ^ (4 * r) =
                a ^ (-(2 * (r : ℝ)) / d) := by
              rw [← Real.rpow_natCast a (4 * r), ← Real.rpow_sub ha_pos]; congr 1; push_cast; ring
            dsimp [M]; rw [← hdiv]; ring
        _ ≤ max 1 M * a ^ (-(2 * (r : ℝ)) / d) :=
            mul_le_mul_of_nonneg_right (le_max_right 1 M) (Real.rpow_nonneg ha_pos.le _)
    · have hxi0 : xiSum n κ d k = 0 := by
        rw [xiSum_def, Finset.Icc_eq_empty_of_lt (lt_of_not_ge hkm), Finset.sum_empty]
      rw [show (fun ω : ExpResampleSample n ↦ (varianceProxy d κ k ω) ^ r) = 0 from funext fun _ ↦
        by simp [varianceProxy_def, hxi0, hr_pos.ne'], Pi.zero_def, integral_zero]
      exact mul_nonneg (le_trans zero_le_one (le_max_left 1 M)) (Real.rpow_nonneg ha_pos.le _)

private theorem iIndepFun_expStep (n : ℕ) :
    iIndepFun (fun k : Fin n ↦ expStep (n := n) (k.1 + 1)) (expResampleMeasure n) := by
  let μ : Fin n → Measure ℝ := fun k ↦ expMeasure (((n - k.1 : ℝ)) ^ 2)
  rw [show (fun (k : Fin n) (ω : ExpResampleSample n) ↦ expStep (n := n) (k.1 + 1) ω) =
      fun k ω ↦ ω.1 k from by
    ext k ω; simp [expStep_def, show 1 ≤ k.1 + 1 by omega, show k.1 + 1 ≤ n by omega]]
  have hX : ∀ k : Fin n, HasLaw (fun ω : ExpResampleSample n ↦ ω.1 k) (μ k)
      (expResampleMeasure n) := fun k ↦
    ((measurePreserving_eval_expIncrement k).comp (measurePreserving_fst_expResample n)).hasLaw
  rw [iIndepFun_iff_hasLaw_pi_pi hX, show Measure.pi μ = expIncrementMeasure n from
    (expIncrementMeasure_def n).symm]
  exact (measurePreserving_fst_expResample n).hasLaw

/-- Mutual independence of the quadratic-variation proxies $(V_{n,1}, \dots, V_{n,n})$ under
`expResampleMeasure n`. -/
theorem iIndepFun_varianceProxy (n κ : ℕ) (d : ℝ) :
    iIndepFun (fun k : Fin n ↦ varianceProxy (n := n) d κ (k.1 + 1)) (expResampleMeasure n) := by
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ _).mp (iIndepFun_expStep n)) fun k ↦ ?_
  rintro _ ⟨t, ht, rfl⟩
  let g : ℝ → ℝ := fun x ↦ (xiSum n κ d (k.1 + 1)) ^ 2 / d ^ 2 *
    (x - expStepMean n (k.1 + 1)) ^ 2
  refine ⟨g ⁻¹' t,
    (measurable_const.mul ((measurable_id.sub measurable_const).pow_const 2)) ht, ?_⟩
  ext ω; simp [varianceProxy_def, g]


end Papers.arxiv_2510_22701
