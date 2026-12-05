module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Nonexpansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806,
   https://arxiv.org/abs/2501.10806, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial Step-Size Schedules for Non-Expansive Two-Time-Scale SA

Step-size schedule predicates `IsMainStepSize` and `IsGradStepSize`, Robbins–Monro properties,
exponent separation `3 * a ≤ 2 * b`, ratio monotonicity and decay, cumulative sum lower bounds,
optimal-rate parameter families `a = 1 / 2 + (2 / 3) * ε`, `b = 3 / 4 + ε`, and positive/negative
witnesses.

## Main declarations

* `Papers.arxiv_2501_10806.IsMainStepSize`, `Papers.arxiv_2501_10806.isMainStepSize_def`,
  `Papers.arxiv_2501_10806.isMainStepSize_iff`
* `Papers.arxiv_2501_10806.IsGradStepSize`, `Papers.arxiv_2501_10806.isGradStepSize_def`,
  `Papers.arxiv_2501_10806.isGradStepSize_iff`
* `Papers.arxiv_2501_10806.IsMainStepSize.three_mul_le_two_mul`,
  `Papers.arxiv_2501_10806.IsMainStepSize.antitone_ratio`,
  `Papers.arxiv_2501_10806.IsMainStepSize.tendsto_ratio_zero`,
  `Papers.arxiv_2501_10806.isMainStepSize_of_three_mul_le`,
  `Papers.arxiv_2501_10806.isMainStepSize_optimal`,
  `Papers.arxiv_2501_10806.exists_optimal_isMainStepSize`,
  `Papers.arxiv_2501_10806.isMainStepSize_optimal_66`
* `Papers.arxiv_2501_10806.IsGradStepSize.antitone_ratio`
* `Papers.arxiv_2501_10806.exists_isMainStepSize_and_not_isMainStepSize`,
  `Papers.arxiv_2501_10806.exists_isGradStepSize_and_not_isGradStepSize`

## Source correspondence

All references are to `article_arXiv.tex`:

* `\label{assu:stepsize}`: `IsMainStepSize` and its structural properties, including
  `exists_optimal_isMainStepSize` and `exists_isMainStepSize_and_not_isMainStepSize`.
* `\label{assu:grad-all}` (part d): `IsGradStepSize`, `IsGradStepSize.antitone_ratio`, and
  `exists_isGradStepSize_and_not_isGradStepSize`.

## Formalization Notes

* In `\label{assu:grad-all}` (part d), the source omits positivity of `α`, `β`, `a` and `1 ≤ K₁`;
  `IsGradStepSize` includes `0 < α`, `0 < β`, `0 < a`, and `1 ≤ K₁` so the polynomial schedules
  are positive, antitone, and avoid division by zero.
* In the proof of `\label{thm:main}` (line 860), the prose writes `$2\bfrak \le 3\afrak$` as a
  typographical reversal of `$3\afrak \le 2\bfrak$` (stated correctly on line 186);
  `IsMainStepSize.three_mul_le_two_mul` proves the true direction `3 * a ≤ 2 * b`.
-/

public section

open Filter Finset ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2501_10806

/-! ### 1. Step-Size Schedules -/

section StepSizes

/-- Step-size schedule predicate for two-time-scale non-expansive stochastic approximation with
polynomial step sizes `α_k = α / (k + K₁)^a` and `β_k = β / (k + K₁)^b`. -/
@[expose] def IsMainStepSize (α β a b K₁ : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 / 2 ∧ 0 < β ∧ β ≤ 1 / 2 ∧
  1 / 2 < a ∧ a < b ∧ b < 1 ∧ 1 ≤ K₁ ∧
  ∀ k : ℕ, (polyStepSize β K₁ b k) ^ 2 / (polyStepSize α K₁ a k) ^ 3 ≤ 1

/-- Definitional equality for `IsMainStepSize`. -/
lemma isMainStepSize_def (α β a b K₁ : ℝ) :
    IsMainStepSize α β a b K₁ =
      (0 < α ∧ α ≤ 1 / 2 ∧ 0 < β ∧ β ≤ 1 / 2 ∧
      1 / 2 < a ∧ a < b ∧ b < 1 ∧ 1 ≤ K₁ ∧
      ∀ k : ℕ, (polyStepSize β K₁ b k) ^ 2 / (polyStepSize α K₁ a k) ^ 3 ≤ 1) :=
  rfl

/-- Characterization of `IsMainStepSize`. -/
@[simp, grind =]
lemma isMainStepSize_iff {α β a b K₁ : ℝ} :
    IsMainStepSize α β a b K₁ ↔
      0 < α ∧ α ≤ 1 / 2 ∧ 0 < β ∧ β ≤ 1 / 2 ∧
      1 / 2 < a ∧ a < b ∧ b < 1 ∧ 1 ≤ K₁ ∧
      ∀ k : ℕ, (polyStepSize β K₁ b k) ^ 2 / (polyStepSize α K₁ a k) ^ 3 ≤ 1 :=
  Iff.rfl

/-- Repaired step-size schedule predicate for non-convex gradient descent on the slower time-scale,
relaxing square-summability of the fast step size while keeping `0 < α`, `0 < β`, `0 < a`,
`a < b < 1`, `1 / 2 < b`, `1 ≤ K₁`, `β_k ^ 2 ≤ α_k ^ 3`, and `β_k * α_k ≤ (β * α) / (k + K₁)`. -/
@[expose] def IsGradStepSize (α β a b K₁ : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 < a ∧ a < b ∧ b < 1 ∧ 1 / 2 < b ∧ 1 ≤ K₁ ∧
  (∀ k : ℕ, (polyStepSize β K₁ b k) ^ 2 ≤ (polyStepSize α K₁ a k) ^ 3) ∧
  ∀ k : ℕ, polyStepSize β K₁ b k * polyStepSize α K₁ a k ≤ (β * α) / ((k : ℝ) + K₁)

/-- Definitional equality for `IsGradStepSize`. -/
lemma isGradStepSize_def (α β a b K₁ : ℝ) :
    IsGradStepSize α β a b K₁ =
      (0 < α ∧ 0 < β ∧ 0 < a ∧ a < b ∧ b < 1 ∧ 1 / 2 < b ∧ 1 ≤ K₁ ∧
      (∀ k : ℕ, (polyStepSize β K₁ b k) ^ 2 ≤ (polyStepSize α K₁ a k) ^ 3) ∧
      ∀ k : ℕ, polyStepSize β K₁ b k * polyStepSize α K₁ a k ≤ (β * α) / ((k : ℝ) + K₁)) :=
  rfl

/-- Characterization of `IsGradStepSize`. -/
@[simp, grind =]
lemma isGradStepSize_iff {α β a b K₁ : ℝ} :
    IsGradStepSize α β a b K₁ ↔
      0 < α ∧ 0 < β ∧ 0 < a ∧ a < b ∧ b < 1 ∧ 1 / 2 < b ∧ 1 ≤ K₁ ∧
      (∀ k : ℕ, (polyStepSize β K₁ b k) ^ 2 ≤ (polyStepSize α K₁ a k) ^ 3) ∧
      ∀ k : ℕ, polyStepSize β K₁ b k * polyStepSize α K₁ a k ≤ (β * α) / ((k : ℝ) + K₁) :=
  Iff.rfl

private lemma polyStepSize_ratio_eq {α β a b K₁ : ℝ} (hα : 0 < α) (hK₁ : 0 < K₁) (k : ℕ) :
    polyStepSize β K₁ b k / polyStepSize α K₁ a k =
      (β / α) / ((k : ℝ) + K₁) ^ (b - a) := by
  have hbase : 0 < (k : ℝ) + K₁ := by positivity
  rw [polyStepSize_apply, polyStepSize_apply, Real.rpow_sub hbase, div_div_div_eq]
  have ha_ne : ((k : ℝ) + K₁) ^ a ≠ 0 := (Real.rpow_pos_of_pos hbase a).ne'
  have hb_ne : ((k : ℝ) + K₁) ^ b ≠ 0 := (Real.rpow_pos_of_pos hbase b).ne'
  field_simp [hα.ne', ha_ne, hb_ne]

private lemma antitone_polyStepSize_ratio {α β a b K₁ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hab : a ≤ b) (hK₁ : 0 < K₁) :
    Antitone (fun k : ℕ ↦ polyStepSize β K₁ b k / polyStepSize α K₁ a k) := by
  have heq : (fun k : ℕ ↦ polyStepSize β K₁ b k / polyStepSize α K₁ a k) =
      polyStepSize (β / α) K₁ (b - a) := by
    ext k
    rw [polyStepSize_ratio_eq hα hK₁ k, polyStepSize_apply]
  rw [heq]
  exact polyStepSize_antitone (div_nonneg hβ.le hα.le) hK₁ (sub_nonneg.mpr hab)

namespace IsMainStepSize

variable {α β a b K₁ : ℝ}

lemma alpha_pos (h : IsMainStepSize α β a b K₁) : 0 < α := h.1
lemma alpha_le_half (h : IsMainStepSize α β a b K₁) : α ≤ 1 / 2 := h.2.1
lemma beta_pos (h : IsMainStepSize α β a b K₁) : 0 < β := h.2.2.1
lemma beta_le_half (h : IsMainStepSize α β a b K₁) : β ≤ 1 / 2 := h.2.2.2.1
lemma half_lt_a (h : IsMainStepSize α β a b K₁) : 1 / 2 < a := h.2.2.2.2.1
lemma a_lt_b (h : IsMainStepSize α β a b K₁) : a < b := h.2.2.2.2.2.1
lemma b_lt_one (h : IsMainStepSize α β a b K₁) : b < 1 := h.2.2.2.2.2.2.1
lemma one_le_K₁ (h : IsMainStepSize α β a b K₁) : 1 ≤ K₁ := h.2.2.2.2.2.2.2.1
lemma K₁_pos (h : IsMainStepSize α β a b K₁) : 0 < K₁ := lt_of_lt_of_le zero_lt_one h.one_le_K₁

lemma ratio_sq_cube_le_one (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    (polyStepSize β K₁ b k) ^ 2 / (polyStepSize α K₁ a k) ^ 3 ≤ 1 :=
  h.2.2.2.2.2.2.2.2 k

/-- Under `IsMainStepSize`, the fast step size is strictly positive at every iteration. -/
lemma alpha_seq_pos (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    0 < polyStepSize α K₁ a k :=
  polyStepSize_pos h.alpha_pos h.K₁_pos k

/-- Under `IsMainStepSize`, the slow step size is strictly positive at every iteration. -/
lemma beta_seq_pos (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    0 < polyStepSize β K₁ b k :=
  polyStepSize_pos h.beta_pos h.K₁_pos k

/-- Under `IsMainStepSize`, the fast step size is bounded above by `1 / 2`. -/
lemma alpha_seq_le_half (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    polyStepSize α K₁ a k ≤ 1 / 2 := by
  rw [polyStepSize_apply]
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + K₁) ^ a :=
    Real.one_le_rpow (by linarith [h.one_le_K₁, Nat.cast_nonneg (α := ℝ) k])
      (by linarith [h.half_lt_a])
  calc
    α / ((k : ℝ) + K₁) ^ a ≤ α / 1 := div_le_div_of_nonneg_left h.alpha_pos.le zero_lt_one h1
    _ = α := div_one α
    _ ≤ 1 / 2 := h.alpha_le_half

/-- Under `IsMainStepSize`, the slow step size is bounded above by `1 / 2`. -/
lemma beta_seq_le_half (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    polyStepSize β K₁ b k ≤ 1 / 2 := by
  rw [polyStepSize_apply]
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + K₁) ^ b :=
    Real.one_le_rpow (by linarith [h.one_le_K₁, Nat.cast_nonneg (α := ℝ) k])
      (by linarith [h.half_lt_a, h.a_lt_b])
  calc
    β / ((k : ℝ) + K₁) ^ b ≤ β / 1 := div_le_div_of_nonneg_left h.beta_pos.le zero_lt_one h1
    _ = β := div_one β
    _ ≤ 1 / 2 := h.beta_le_half

/-- Under `IsMainStepSize`, the fast step-size sequence lies in `(0, 1 / 2]`. -/
lemma alpha_seq_mem_Ioc (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    polyStepSize α K₁ a k ∈ Set.Ioc 0 (1 / 2) :=
  ⟨h.alpha_seq_pos k, h.alpha_seq_le_half k⟩

/-- Under `IsMainStepSize`, the slow step-size sequence lies in `(0, 1 / 2]`. -/
lemma beta_seq_mem_Ioc (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    polyStepSize β K₁ b k ∈ Set.Ioc 0 (1 / 2) :=
  ⟨h.beta_seq_pos k, h.beta_seq_le_half k⟩

/-- Under `IsMainStepSize`, the fast step-size sequence is antitone. -/
lemma antitone_alpha_seq (h : IsMainStepSize α β a b K₁) :
    Antitone (polyStepSize α K₁ a) :=
  polyStepSize_antitone h.alpha_pos.le h.K₁_pos (by linarith [h.half_lt_a])

/-- Under `IsMainStepSize`, the slow step-size sequence is antitone. -/
lemma antitone_beta_seq (h : IsMainStepSize α β a b K₁) :
    Antitone (polyStepSize β K₁ b) :=
  polyStepSize_antitone h.beta_pos.le h.K₁_pos (by linarith [h.half_lt_a, h.a_lt_b])

/-- Under `IsMainStepSize`, the fast step-size sequence is Robbins–Monro. -/
theorem isRobbinsMonro_alpha_seq (h : IsMainStepSize α β a b K₁) :
    IsRobbinsMonroStepSize (polyStepSize α K₁ a) :=
  (isRobbinsMonroStepSize_polyStepSize_iff h.alpha_pos h.K₁_pos).mpr
    ⟨h.half_lt_a, by linarith [h.a_lt_b, h.b_lt_one]⟩

/-- Under `IsMainStepSize`, the slow step-size sequence is Robbins–Monro. -/
theorem isRobbinsMonro_beta_seq (h : IsMainStepSize α β a b K₁) :
    IsRobbinsMonroStepSize (polyStepSize β K₁ b) :=
  (isRobbinsMonroStepSize_polyStepSize_iff h.beta_pos h.K₁_pos).mpr
    ⟨by linarith [h.half_lt_a, h.a_lt_b], h.b_lt_one.le⟩

/-- Under `IsMainStepSize`, the squares of the fast step sizes are summable. -/
lemma summable_alpha_sq (h : IsMainStepSize α β a b K₁) :
    Summable (fun k : ℕ ↦ (polyStepSize α K₁ a k) ^ 2) :=
  h.isRobbinsMonro_alpha_seq.summable_sq

/-- Under `IsMainStepSize`, the squares of the slow step sizes are summable. -/
lemma summable_beta_sq (h : IsMainStepSize α β a b K₁) :
    Summable (fun k : ℕ ↦ (polyStepSize β K₁ b k) ^ 2) :=
  h.isRobbinsMonro_beta_seq.summable_sq

/-- Under `IsMainStepSize`, `β_k ^ 2 ≤ α_k ^ 3` holds for all `k`. -/
lemma beta_sq_le_alpha_cube (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    (polyStepSize β K₁ b k) ^ 2 ≤ (polyStepSize α K₁ a k) ^ 3 := by
  have hpos : 0 < (polyStepSize α K₁ a k) ^ 3 := pow_pos (h.alpha_seq_pos k) 3
  simpa only [one_mul] using (div_le_iff₀ hpos).mp (h.ratio_sq_cube_le_one k)

/-- Under `IsMainStepSize`, `β_k ^ 2 ≤ α_k ^ 2` holds for all `k`. -/
lemma beta_sq_le_alpha_sq (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    (polyStepSize β K₁ b k) ^ 2 ≤ (polyStepSize α K₁ a k) ^ 2 := by
  have hα_pos : 0 < polyStepSize α K₁ a k := h.alpha_seq_pos k
  have hα_le1 : polyStepSize α K₁ a k ≤ 1 := by linarith [h.alpha_seq_le_half k]
  calc
    (polyStepSize β K₁ b k) ^ 2 ≤ (polyStepSize α K₁ a k) ^ 3 := h.beta_sq_le_alpha_cube k
    _ = (polyStepSize α K₁ a k) ^ 2 * polyStepSize α K₁ a k := by ring
    _ ≤ (polyStepSize α K₁ a k) ^ 2 * 1 := by gcongr
    _ = (polyStepSize α K₁ a k) ^ 2 := mul_one _

/-- Under `IsMainStepSize`, `β_k ≤ α_k` holds for all `k`. -/
lemma beta_le_alpha (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    polyStepSize β K₁ b k ≤ polyStepSize α K₁ a k := by
  have hsq : (polyStepSize β K₁ b k) ^ 2 ≤ (polyStepSize α K₁ a k) ^ 2 := h.beta_sq_le_alpha_sq k
  have h1 := sq_le_sq.mp hsq
  rwa [abs_of_pos (h.beta_seq_pos k), abs_of_pos (h.alpha_seq_pos k)] at h1

/-- Under `IsMainStepSize`, the condition `∀ k, β_k ^ 2 / α_k ^ 3 ≤ 1` forces `3 * a ≤ 2 * b`. -/
theorem three_mul_le_two_mul (h : IsMainStepSize α β a b K₁) :
    3 * a ≤ 2 * b := by
  by_contra hlt
  push Not at hlt
  have hexp : 0 < 3 * a - 2 * b := sub_pos.mpr hlt
  have hbase_top : Tendsto (fun k : ℕ ↦ (k : ℝ) + K₁) atTop atTop :=
    tendsto_atTop_add_const_right atTop K₁ tendsto_natCast_atTop_atTop
  have hrpow_top : Tendsto (fun k : ℕ ↦ ((k : ℝ) + K₁) ^ (3 * a - 2 * b)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp hbase_top
  have hc_pos : 0 < β ^ 2 / α ^ 3 := div_pos (sq_pos_of_pos h.beta_pos) (pow_pos h.alpha_pos 3)
  have hprod_top :
      Tendsto (fun k : ℕ ↦ (β ^ 2 / α ^ 3) * ((k : ℝ) + K₁) ^ (3 * a - 2 * b)) atTop atTop :=
    hrpow_top.const_mul_atTop hc_pos
  obtain ⟨k, hk⟩ := (hprod_top.eventually (eventually_gt_atTop (1 : ℝ))).exists
  have hpos : 0 < (k : ℝ) + K₁ := by linarith [h.K₁_pos, Nat.cast_nonneg (α := ℝ) k]
  have heq : (polyStepSize β K₁ b k) ^ 2 / (polyStepSize α K₁ a k) ^ 3 =
      (β ^ 2 / α ^ 3) * ((k : ℝ) + K₁) ^ (3 * a - 2 * b) := by
    rw [polyStepSize_apply, polyStepSize_apply, div_pow, div_pow, div_div_div_eq]
    have hpow2 : (((k : ℝ) + K₁) ^ b) ^ 2 = ((k : ℝ) + K₁) ^ (2 * b) := by
      rw [← Real.rpow_natCast (((k : ℝ) + K₁) ^ b) 2, ← Real.rpow_mul hpos.le, mul_comm]
      norm_num
    have hpow3 : (((k : ℝ) + K₁) ^ a) ^ 3 = ((k : ℝ) + K₁) ^ (3 * a) := by
      rw [← Real.rpow_natCast (((k : ℝ) + K₁) ^ a) 3, ← Real.rpow_mul hpos.le, mul_comm]
      norm_num
    rw [hpow2, hpow3, Real.rpow_sub hpos]
    have h3ne : ((k : ℝ) + K₁) ^ (3 * a) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    have h2ne : ((k : ℝ) + K₁) ^ (2 * b) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    field_simp [h.alpha_pos.ne', h3ne, h2ne]
  have hle := h.ratio_sq_cube_le_one k
  linarith

/-- Under `IsMainStepSize`, the ratio `β_k / α_k` is antitone. -/
theorem antitone_ratio (h : IsMainStepSize α β a b K₁) :
    Antitone (fun k : ℕ ↦ polyStepSize β K₁ b k / polyStepSize α K₁ a k) :=
  antitone_polyStepSize_ratio h.alpha_pos h.beta_pos h.a_lt_b.le h.K₁_pos

/-- Under `IsMainStepSize`, the ratio `β_k / α_k` converges to `0`. -/
theorem tendsto_ratio_zero (h : IsMainStepSize α β a b K₁) :
    Tendsto (fun k : ℕ ↦ polyStepSize β K₁ b k / polyStepSize α K₁ a k) atTop (𝓝 0) := by
  have hsub : 0 < b - a := sub_pos.mpr h.a_lt_b
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ) + K₁) atTop atTop :=
    tendsto_atTop_add_const_right atTop K₁ tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + K₁) ^ (-(b - a))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hsub).comp htop
  have hmul : Tendsto (fun k : ℕ ↦ (β / α) * ((k : ℝ) + K₁) ^ (-(b - a))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrpow.const_mul (β / α)
  refine hmul.congr fun k ↦ ?_
  have hpos : 0 < (k : ℝ) + K₁ := by linarith [h.K₁_pos, Nat.cast_nonneg (α := ℝ) k]
  rw [polyStepSize_ratio_eq h.alpha_pos h.K₁_pos k, Real.rpow_neg hpos.le]
  ring

/-- Under `IsMainStepSize`, `(k + 1) * β_k ≤ ∑ i ∈ Finset.range (k + 1), β_i`. -/
lemma mul_beta_le_sum_beta (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    ((k : ℝ) + 1) * polyStepSize β K₁ b k ≤
      ∑ i ∈ Finset.range (k + 1), polyStepSize β K₁ b i := by
  have hsum :
      ∑ _i ∈ Finset.range (k + 1), polyStepSize β K₁ b k ≤
        ∑ i ∈ Finset.range (k + 1), polyStepSize β K₁ b i :=
    Finset.sum_le_sum fun i hi ↦
      h.antitone_beta_seq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    using hsum

/-- Under `IsMainStepSize`, `1 / ((k + 1) * β_k) ≤ (K₁ ^ b / β) / (k + 1) ^ (1 - b)`. -/
lemma one_div_mul_beta_le (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    1 / (((k : ℝ) + 1) * polyStepSize β K₁ b k) ≤
      (K₁ ^ b / β) / ((k : ℝ) + 1) ^ (1 - b) := by
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hK₁_pos : 0 < K₁ := h.K₁_pos
  have hb_nonneg : 0 ≤ b := by linarith [h.half_lt_a, h.a_lt_b]
  have hbase_le : (k : ℝ) + K₁ ≤ K₁ * ((k : ℝ) + 1) := by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hK1 : 1 ≤ K₁ := h.one_le_K₁
    nlinarith
  have hrpow_le : ((k : ℝ) + K₁) ^ b ≤ K₁ ^ b * ((k : ℝ) + 1) ^ b := by
    calc
      ((k : ℝ) + K₁) ^ b ≤ (K₁ * ((k : ℝ) + 1)) ^ b :=
        Real.rpow_le_rpow (by positivity) hbase_le hb_nonneg
      _ = K₁ ^ b * ((k : ℝ) + 1) ^ b := Real.mul_rpow hK₁_pos.le hk1.le
  have hsplit : ((k : ℝ) + 1) ^ b / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) ^ (1 - b) := by
    rw [Real.rpow_sub hk1, Real.rpow_one, one_div_div]
  rw [polyStepSize_apply]
  calc
    1 / (((k : ℝ) + 1) * (β / ((k : ℝ) + K₁) ^ b))
        = ((k : ℝ) + K₁) ^ b / (β * ((k : ℝ) + 1)) := by
          have hpos : ((k : ℝ) + K₁) ^ b ≠ 0 := (Real.rpow_pos_of_pos (by positivity) b).ne'
          field_simp [hk1.ne', h.beta_pos.ne', hpos]
    _ ≤ (K₁ ^ b * ((k : ℝ) + 1) ^ b) / (β * ((k : ℝ) + 1)) := by
          exact div_le_div_of_nonneg_right hrpow_le (mul_nonneg h.beta_pos.le hk1.le)
    _ = (K₁ ^ b / β) * (((k : ℝ) + 1) ^ b / ((k : ℝ) + 1)) := by
          field_simp [hk1.ne', h.beta_pos.ne']
    _ = (K₁ ^ b / β) / ((k : ℝ) + 1) ^ (1 - b) := by rw [hsplit, mul_one_div]

/-- Under `IsMainStepSize`, `α_k ≤ α / (k + 1) ^ a`. -/
lemma alpha_seq_le_div_rpow (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    polyStepSize α K₁ a k ≤ α / ((k : ℝ) + 1) ^ a := by
  rw [polyStepSize_apply]
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have ha_nn : 0 ≤ a := by linarith [h.half_lt_a]
  exact div_le_div_of_nonneg_left h.alpha_pos.le (Real.rpow_pos_of_pos hk1 a)
    (Real.rpow_le_rpow hk1.le (by linarith [h.one_le_K₁]) ha_nn)

/-- Under `IsMainStepSize`, `β_k ≤ β / (k + 1) ^ (1 - b)`. -/
lemma beta_seq_le_div_rpow_one_sub (h : IsMainStepSize α β a b K₁) (k : ℕ) :
    polyStepSize β K₁ b k ≤ β / ((k : ℝ) + 1) ^ (1 - b) := by
  rw [polyStepSize_apply]
  have hk1 : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1b_le_b : 1 - b ≤ b := by linarith [h.half_lt_a, h.a_lt_b]
  have hpow1 : ((k : ℝ) + 1) ^ (1 - b) ≤ ((k : ℝ) + 1) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hk1 h1b_le_b
  have hpow2 : ((k : ℝ) + 1) ^ b ≤ ((k : ℝ) + K₁) ^ b :=
    Real.rpow_le_rpow (by positivity) (by linarith [h.one_le_K₁])
      (by linarith [h.half_lt_a, h.a_lt_b])
  exact div_le_div_of_nonneg_left h.beta_pos.le (Real.rpow_pos_of_pos (by positivity) (1 - b))
    (hpow1.trans hpow2)

end IsMainStepSize

/-- Sufficient condition for `IsMainStepSize` when `3 * a ≤ 2 * b` and `β ^ 2 ≤ α ^ 3`. -/
theorem isMainStepSize_of_three_mul_le {α β a b K₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (ha : 1 / 2 < a) (hab : a < b) (hb : b < 1) (hK₁ : 1 ≤ K₁)
    (h32 : 3 * a ≤ 2 * b) (hβα : β ^ 2 ≤ α ^ 3) :
    IsMainStepSize α β a b K₁ := by
  refine ⟨hα0, hα1, hβ0, hβ1, ha, hab, hb, hK₁, fun k ↦ ?_⟩
  have h1 : 1 ≤ (k : ℝ) + K₁ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos : 0 < (k : ℝ) + K₁ := by linarith
  have hα_pos : 0 < polyStepSize α K₁ a k := polyStepSize_pos hα0 (by linarith) k
  rw [div_le_one (pow_pos hα_pos 3), polyStepSize_apply, polyStepSize_apply, div_pow, div_pow]
  have hpow2 : (((k : ℝ) + K₁) ^ b) ^ 2 = ((k : ℝ) + K₁) ^ (2 * b) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le, mul_comm]; norm_num
  have hpow3 : (((k : ℝ) + K₁) ^ a) ^ 3 = ((k : ℝ) + K₁) ^ (3 * a) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le, mul_comm]; norm_num
  rw [hpow2, hpow3]
  calc
    β ^ 2 / ((k : ℝ) + K₁) ^ (2 * b)
        ≤ α ^ 3 / ((k : ℝ) + K₁) ^ (2 * b) :=
          div_le_div_of_nonneg_right hβα (Real.rpow_nonneg hpos.le _)
    _ ≤ α ^ 3 / ((k : ℝ) + K₁) ^ (3 * a) :=
          div_le_div_of_nonneg_left (pow_nonneg hα0.le 3) (Real.rpow_pos_of_pos hpos _)
            (Real.rpow_le_rpow_of_exponent_le h1 h32)

/-- Optimal-rate parameters `a = 1 / 2 + (2 / 3) * ε`, `b = 3 / 4 + ε` satisfy `IsMainStepSize`
for any `0 < ε < 1 / 4`, `0 < α ≤ 1 / 2`, `0 < β ≤ 1 / 2`, `β ^ 2 ≤ α ^ 3`, and `1 ≤ K₁`. -/
theorem isMainStepSize_optimal {ε α β K₁ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hβα : β ^ 2 ≤ α ^ 3) (hK₁ : 1 ≤ K₁) :
    IsMainStepSize α β (1 / 2 + (2 / 3) * ε) (3 / 4 + ε) K₁ :=
  isMainStepSize_of_three_mul_le hα0 hα1 hβ0 hβ1 (by linarith) (by linarith) (by linarith) hK₁
    (by linarith) hβα

/-- Existence of concrete parameters achieving the rate `(1 / 4) - ε` with `a = 1 / 2 + (2 / 3) * ε`
and `b = 3 / 4 + ε` for any `0 < ε < 1 / 4`. -/
theorem exists_optimal_isMainStepSize {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ α β K₁ : ℝ, IsMainStepSize α β (1 / 2 + (2 / 3) * ε) (3 / 4 + ε) K₁ :=
  ⟨1 / 2, 1 / 4, 1, isMainStepSize_optimal hε0 hε1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl⟩

/-- Optimal-rate parameters with `a = 1 / 2 + (66 / 100) * ε` and `b = 3 / 4 + ε` satisfy
`IsMainStepSize` for any `0 < ε < 1 / 4`, `0 < α ≤ 1 / 2`, `0 < β ≤ 1 / 2`, `β ^ 2 ≤ α ^ 3`,
and `1 ≤ K₁`. -/
theorem isMainStepSize_optimal_66 {ε α β K₁ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hβα : β ^ 2 ≤ α ^ 3) (hK₁ : 1 ≤ K₁) :
    IsMainStepSize α β (1 / 2 + (66 / 100) * ε) (3 / 4 + ε) K₁ :=
  isMainStepSize_of_three_mul_le hα0 hα1 hβ0 hβ1 (by linarith) (by linarith) (by linarith) hK₁
    (by linarith) hβα

namespace IsGradStepSize

variable {α β a b K₁ : ℝ}

lemma alpha_pos (h : IsGradStepSize α β a b K₁) : 0 < α := h.1
lemma beta_pos (h : IsGradStepSize α β a b K₁) : 0 < β := h.2.1
lemma a_pos (h : IsGradStepSize α β a b K₁) : 0 < a := h.2.2.1
lemma a_lt_b (h : IsGradStepSize α β a b K₁) : a < b := h.2.2.2.1
lemma b_lt_one (h : IsGradStepSize α β a b K₁) : b < 1 := h.2.2.2.2.1
lemma half_lt_b (h : IsGradStepSize α β a b K₁) : 1 / 2 < b := h.2.2.2.2.2.1
lemma one_le_K₁ (h : IsGradStepSize α β a b K₁) : 1 ≤ K₁ := h.2.2.2.2.2.2.1
lemma K₁_pos (h : IsGradStepSize α β a b K₁) : 0 < K₁ := lt_of_lt_of_le zero_lt_one h.one_le_K₁

lemma beta_sq_le_alpha_cube (h : IsGradStepSize α β a b K₁) (k : ℕ) :
    (polyStepSize β K₁ b k) ^ 2 ≤ (polyStepSize α K₁ a k) ^ 3 :=
  h.2.2.2.2.2.2.2.1 k

lemma mul_le_div (h : IsGradStepSize α β a b K₁) (k : ℕ) :
    polyStepSize β K₁ b k * polyStepSize α K₁ a k ≤ (β * α) / ((k : ℝ) + K₁) :=
  h.2.2.2.2.2.2.2.2 k

/-- Under `IsGradStepSize`, the ratio `β_k / α_k` is antitone. -/
theorem antitone_ratio (h : IsGradStepSize α β a b K₁) :
    Antitone (fun k : ℕ ↦ polyStepSize β K₁ b k / polyStepSize α K₁ a k) :=
  antitone_polyStepSize_ratio h.alpha_pos h.beta_pos h.a_lt_b.le h.K₁_pos


/-- Under `IsGradStepSize`, the fast step size is strictly positive at every iteration. -/
lemma alpha_seq_pos (h : IsGradStepSize α β a b K₁) (k : ℕ) :
    0 < polyStepSize α K₁ a k := polyStepSize_pos h.alpha_pos h.K₁_pos k

/-- Under `IsGradStepSize`, the slow step size is strictly positive at every iteration. -/
lemma beta_seq_pos (h : IsGradStepSize α β a b K₁) (k : ℕ) :
    0 < polyStepSize β K₁ b k := polyStepSize_pos h.beta_pos h.K₁_pos k

/-- Under `IsGradStepSize`, the slow step-size sequence is antitone. -/
lemma antitone_beta_seq (h : IsGradStepSize α β a b K₁) :
    Antitone (polyStepSize β K₁ b) :=
  polyStepSize_antitone h.beta_pos.le h.K₁_pos (by linarith [h.half_lt_b])

/-- Under `IsGradStepSize`, the fast step size is bounded above by `α`. -/
lemma alpha_seq_le_alpha (h : IsGradStepSize α β a b K₁) (k : ℕ) :
    polyStepSize α K₁ a k ≤ α := by
  rw [polyStepSize_apply]
  exact div_le_self h.alpha_pos.le
    (Real.one_le_rpow (by linarith [h.one_le_K₁, Nat.cast_nonneg (α := ℝ) k]) h.a_pos.le)

/-- Under `IsGradStepSize` with `α ≤ 1`, `β_k ≤ α_k` holds at every iteration. -/
lemma beta_seq_le_alpha_seq (h : IsGradStepSize α β a b K₁) (hα1 : α ≤ 1) (k : ℕ) :
    polyStepSize β K₁ b k ≤ polyStepSize α K₁ a k := by
  have hα_pos := h.alpha_seq_pos k
  have hα_le1 := (h.alpha_seq_le_alpha k).trans hα1
  have hsq : (polyStepSize β K₁ b k) ^ 2 ≤ (polyStepSize α K₁ a k) ^ 2 := by
    nlinarith only [h.beta_sq_le_alpha_cube k, hα_le1, sq_nonneg (polyStepSize α K₁ a k)]
  have h1 := sq_le_sq.mp hsq
  rwa [abs_of_pos (h.beta_seq_pos k), abs_of_pos hα_pos] at h1

/-- Under `IsGradStepSize` with `α ≤ 1`, `β_k ^ 2 ≤ β_k * α_k` holds at every iteration. -/
lemma beta_seq_sq_le_beta_seq_mul_alpha_seq (h : IsGradStepSize α β a b K₁)
    (hα1 : α ≤ 1) (k : ℕ) :
    (polyStepSize β K₁ b k) ^ 2 ≤ polyStepSize β K₁ b k * polyStepSize α K₁ a k := by
  rw [sq]; exact mul_le_mul_of_nonneg_left (h.beta_seq_le_alpha_seq hα1 k) (h.beta_seq_pos k).le

/-- Under `IsGradStepSize`, the initial ratio satisfies `β_0 / α_0 ≤ β / α`. -/
lemma ratio_zero_le (h : IsGradStepSize α β a b K₁) :
    polyStepSize β K₁ b 0 / polyStepSize α K₁ a 0 ≤ β / α := by
  have hK₁_pos := h.K₁_pos
  have hpow : 1 ≤ K₁ ^ (b - a) := Real.one_le_rpow h.one_le_K₁ (sub_nonneg.mpr h.a_lt_b.le)
  have hr : polyStepSize β K₁ b 0 / polyStepSize α K₁ a 0 = (β / α) / K₁ ^ (b - a) := by
    rw [polyStepSize_apply, polyStepSize_apply, Nat.cast_zero, zero_add,
      Real.rpow_sub hK₁_pos, div_div_div_eq]
    have ha_ne : K₁ ^ a ≠ 0 := (Real.rpow_pos_of_pos hK₁_pos a).ne'
    have hb_ne : K₁ ^ b ≠ 0 := (Real.rpow_pos_of_pos hK₁_pos b).ne'
    field_simp [h.alpha_pos.ne', ha_ne, hb_ne]
  rw [hr]; exact div_le_self (div_nonneg h.beta_pos.le h.alpha_pos.le) hpow

/-- Under `IsGradStepSize`, `(k + 1) * β_k ≤ ∑ i ∈ Finset.range (k + 1), β_i`. -/
lemma mul_beta_le_sum_beta (h : IsGradStepSize α β a b K₁) (k : ℕ) :
    ((k : ℝ) + 1) * polyStepSize β K₁ b k ≤
      ∑ i ∈ Finset.range (k + 1), polyStepSize β K₁ b i := by
  have hsum : ∑ _i ∈ Finset.range (k + 1), polyStepSize β K₁ b k ≤
      ∑ i ∈ Finset.range (k + 1), polyStepSize β K₁ b i :=
    Finset.sum_le_sum fun i hi ↦
      h.antitone_beta_seq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    using hsum

/-- Under `IsGradStepSize`, `1 / ((k + 1) * β_k) ≤ (K₁ ^ b / β) / (k + 1) ^ (1 - b)`. -/
lemma one_div_mul_beta_le (h : IsGradStepSize α β a b K₁) (k : ℕ) :
    1 / (((k : ℝ) + 1) * polyStepSize β K₁ b k) ≤
      (K₁ ^ b / β) / ((k : ℝ) + 1) ^ (1 - b) := by
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hK₁_pos := h.K₁_pos
  have hb_nn : 0 ≤ b := by linarith [h.half_lt_b]
  have hbase_le : (k : ℝ) + K₁ ≤ K₁ * ((k : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k, h.one_le_K₁]
  have hrpow_le : ((k : ℝ) + K₁) ^ b ≤ K₁ ^ b * ((k : ℝ) + 1) ^ b :=
    (Real.rpow_le_rpow (by positivity) hbase_le hb_nn).trans_eq (Real.mul_rpow hK₁_pos.le hk1.le)
  have hsplit : ((k : ℝ) + 1) ^ b / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) ^ (1 - b) := by
    rw [Real.rpow_sub hk1, Real.rpow_one, one_div_div]
  rw [polyStepSize_apply]
  calc
    1 / (((k : ℝ) + 1) * (β / ((k : ℝ) + K₁) ^ b))
        = ((k : ℝ) + K₁) ^ b / (β * ((k : ℝ) + 1)) := by
          have hpos : ((k : ℝ) + K₁) ^ b ≠ 0 := (Real.rpow_pos_of_pos (by positivity) b).ne'
          field_simp [hk1.ne', h.beta_pos.ne', hpos]
    _ ≤ (K₁ ^ b * ((k : ℝ) + 1) ^ b) / (β * ((k : ℝ) + 1)) :=
          div_le_div_of_nonneg_right hrpow_le (mul_nonneg h.beta_pos.le hk1.le)
    _ = (K₁ ^ b / β) * (((k : ℝ) + 1) ^ b / ((k : ℝ) + 1)) := by
          field_simp [hk1.ne', h.beta_pos.ne']
    _ = (K₁ ^ b / β) / ((k : ℝ) + 1) ^ (1 - b) := by rw [hsplit, mul_one_div]

end IsGradStepSize

/-- Positive and negative witnesses for `IsMainStepSize`. -/
theorem exists_isMainStepSize_and_not_isMainStepSize :
    (∃ α β a b K₁ : ℝ, IsMainStepSize α β a b K₁) ∧
      (∃ α β a b K₁ : ℝ, ¬ IsMainStepSize α β a b K₁) := by
  constructor
  · obtain ⟨α, β, K₁, h⟩ := exists_optimal_isMainStepSize (ε := 1 / 8) (by norm_num) (by norm_num)
    exact ⟨α, β, 1 / 2 + (2 / 3) * (1 / 8), 3 / 4 + 1 / 8, K₁, h⟩
  · refine ⟨1 / 2, 1 / 4, 2 / 3, 3 / 4, 1, fun h ↦ ?_⟩
    have h32 := h.three_mul_le_two_mul
    norm_num at h32

/-- Positive and negative witnesses for `IsGradStepSize` (with the optimal `(2 / 5, 3 / 5)`
exponents as the positive witness). -/
theorem exists_isGradStepSize_and_not_isGradStepSize :
    (∃ α β a b K₁ : ℝ, IsGradStepSize α β a b K₁) ∧
      (∃ α β a b K₁ : ℝ, ¬ IsGradStepSize α β a b K₁) := by
  constructor
  · refine ⟨1 / 2, 1 / 4, 2 / 5, 3 / 5, 1,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
      fun k ↦ ?_, fun k ↦ ?_⟩
    · have hpos : 0 < (k : ℝ) + 1 := by positivity
      rw [polyStepSize_apply, polyStepSize_apply, div_pow (1 / 4 : ℝ), div_pow (1 / 2 : ℝ)]
      have hpow2 : (((k : ℝ) + 1) ^ (3 / 5 : ℝ)) ^ 2 = ((k : ℝ) + 1) ^ (6 / 5 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]
        norm_num
      have hpow3 : (((k : ℝ) + 1) ^ (2 / 5 : ℝ)) ^ 3 = ((k : ℝ) + 1) ^ (6 / 5 : ℝ) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]
        norm_num
      rw [hpow2, hpow3]
      exact div_le_div_of_nonneg_right (by norm_num) (Real.rpow_nonneg hpos.le _)
    · have hpos : 0 < (k : ℝ) + 1 := by positivity
      rw [polyStepSize_apply, polyStepSize_apply, div_mul_div_comm, ← Real.rpow_add hpos]
      have hsum : (3 / 5 : ℝ) + 2 / 5 = 1 := by norm_num
      rw [hsum, Real.rpow_one]
  · refine ⟨1 / 2, 1 / 4, 3 / 5, 2 / 5, 1, fun h ↦ ?_⟩
    have hlt := h.a_lt_b
    norm_num at hlt

end StepSizes

end Papers.arxiv_2501_10806
