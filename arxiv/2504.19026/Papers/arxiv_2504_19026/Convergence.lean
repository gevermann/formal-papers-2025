module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Smooth Approximations
   of the Rounding Function", arXiv:2504.19026 (v1), https://arxiv.org/abs/2504.19026v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19026.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Smooth Approximations of the Rounding Function: Pointwise Convergence

This module formalizes Section 3.1 of Stanislav Semenov, *Smooth Approximations of the Rounding
Function* (`arXiv:2504.19026v1`), under standard Lean axioms. It establishes quantitative
exponential convergence rates as the sharpness parameter `k → ∞` for both `roundSigma` and
`roundNorm`, characterizes their exact pointwise limits everywhere on `ℝ` (including under any
nearest-integer rounding rule away from half-integers), and proves that half-integers converge to
midpoints rather than integers.

## Main declarations

- `Papers.arxiv_2504_19026.abs_roundSigma_le_exp_of_mem_Ioo` and
  `Papers.arxiv_2504_19026.abs_roundNorm_le_exp_of_mem_Ioo`: explicit exponential decay
  bounds on `(-1 / 2, 1 / 2)` as `k → ∞`.
- `Papers.arxiv_2504_19026.tendsto_roundSigma_classicalRound` and
  `Papers.arxiv_2504_19026.tendsto_roundNorm_classicalRound`: pointwise convergence to
  `classicalRound x` away from half-integers `¬IsHalfInt x`.
- `Papers.arxiv_2504_19026.tendsto_roundSigma_of_nearestInt` and
  `Papers.arxiv_2504_19026.tendsto_roundNorm_of_nearestInt`: tie-breaker-independent
  convergence away from half-integers for any nearest-integer rule `r : ℝ → ℤ`.
- `Papers.arxiv_2504_19026.tendsto_roundSigma_midpointRound` and
  `Papers.arxiv_2504_19026.tendsto_roundNorm_midpointRound`: unified pointwise convergence to
  `midpointRound x` across all of `ℝ`.
- `Papers.arxiv_2504_19026.not_tendsto_roundSigma_int_add_half`,
  `Papers.arxiv_2504_19026.not_tendsto_roundNorm_int_add_half`,
  `Papers.arxiv_2504_19026.not_forall_tendsto_roundSigma_int`,
  `Papers.arxiv_2504_19026.not_forall_tendsto_roundNorm_int`,
  `Papers.arxiv_2504_19026.not_forall_tendsto_roundSigma_classicalRound`, and
  `Papers.arxiv_2504_19026.not_forall_tendsto_roundNorm_classicalRound`: counterexamples
  refuting the literal `∀ x ∈ ℝ` integer-rounding limit statement at half-integers `m + 1 / 2`.

## Source correspondence

- Section 3.1 (`rounding_function.tex`, lines 200–207): pointwise
  convergence of `roundSigma` and `roundNorm` as `k → ∞` (`tendsto_roundSigma_classicalRound`,
  `tendsto_roundNorm_classicalRound`, `tendsto_roundSigma_of_nearestInt`,
  `tendsto_roundNorm_of_nearestInt`, `tendsto_roundSigma_midpointRound`,
  `tendsto_roundNorm_midpointRound`).

## Formalization Notes

- At half-integers `x = m + 1 / 2` (`m : ℤ`), `roundSigma` and `roundNorm` converge to `m + 1 / 2`
  rather than any integer (`not_tendsto_roundSigma_int_add_half`,
  `not_tendsto_roundNorm_int_add_half`, `not_forall_tendsto_roundSigma_int`,
  `not_forall_tendsto_roundNorm_int`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_19026

open Filter Real Set
open scoped Topology

/-! ### Section 3.1: Pointwise Convergence as `k → ∞` -/

private lemma one_le_abs_intCast {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by
  rw [← Int.cast_abs, ← Int.cast_one]
  exact Int.cast_le.mpr (Int.one_le_abs hn)

private lemma exponent_gap_of_ne_zero {y : ℝ} (hy : y ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
    {n : ℤ} (hn : n ≠ 0) {k : ℝ} (hk : 1 ≤ k) :
    k * (1 / 2 - |y|) + (|(n : ℝ)| - 1) ≤ k * |y - (n : ℝ)| - k / 2 := by
  have hy_abs : |y| < 1 / 2 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := one_le_abs_intCast hn
  have htri : |(n : ℝ)| - |y| ≤ |y - (n : ℝ)| := by
    have h := abs_sub_abs_le_abs_sub (n : ℝ) y
    rwa [abs_sub_comm] at h
  have hdist : |(n : ℝ)| - 1 + (1 - |y|) ≤ |y - (n : ℝ)| := by linarith
  have hmul : 1 * (|(n : ℝ)| - 1) ≤ k * (|y - (n : ℝ)| - (1 - |y|)) :=
    mul_le_mul hk (by linarith) (by linarith) (by linarith)
  linarith

private lemma summable_abs_int_mul_exp_neg_add_one :
    Summable (fun n : ℤ ↦ |(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)) := by
  refine (summable_int_mul_exp_neg_abs (Real.exp 1) 0 zero_lt_one).congr fun n ↦ ?_
  rw [zero_sub, abs_neg, neg_one_mul, mul_comm (Real.exp 1), mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- On `(-1 / 2, 1 / 2)`, `roundSigma y k` decays exponentially with rate `1 / 2 - |y|` for
all `k ≥ 1`. -/
theorem abs_roundSigma_le_exp_of_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
    {k : ℝ} (hk : 1 ≤ k) :
    |roundSigma y k| ≤
      (∑' n : ℤ, |(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)) * Real.exp (-k * (1 / 2 - |y|)) := by
  have hk_pos : 0 < k := by linarith
  have h_term : ∀ n : ℤ, ‖roundSigmaTerm n y k‖ ≤
      Real.exp (-k * (1 / 2 - |y|)) * (|(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [roundSigmaTerm_def]
    · rw [roundSigmaTerm_def, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (sigmoidWindow_nonneg n y hk_pos.le)]
      have hgap := exponent_gap_of_ne_zero hy hn hk
      calc |(n : ℝ)| * sigmoidWindow n y k
          ≤ |(n : ℝ)| * (Real.exp (k / 2) * Real.exp (-k * |y - (n : ℝ)|)) :=
            mul_le_mul_of_nonneg_left (sigmoidWindow_le_exp_abs n y k) (abs_nonneg _)
        _ = |(n : ℝ)| * Real.exp (k / 2 + (-k * |y - (n : ℝ)|)) := by
            rw [Real.exp_add]
        _ ≤ |(n : ℝ)| * Real.exp (-k * (1 / 2 - |y|) + (-|(n : ℝ)| + 1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
        _ = Real.exp (-k * (1 / 2 - |y|)) * (|(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)) := by
            rw [Real.exp_add]
            ring
  have h_rhs_sum : Summable (fun n : ℤ ↦
      Real.exp (-k * (1 / 2 - |y|)) * (|(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1))) :=
    summable_abs_int_mul_exp_neg_add_one.mul_left _
  have h_norm_sum : Summable (fun n : ℤ ↦ ‖roundSigmaTerm n y k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term h_rhs_sum
  rw [roundSigma_def, ← Real.norm_eq_abs]
  calc ‖∑' n : ℤ, roundSigmaTerm n y k‖
      ≤ ∑' n : ℤ, ‖roundSigmaTerm n y k‖ := norm_tsum_le_tsum_norm h_norm_sum
    _ ≤ ∑' n : ℤ,
          Real.exp (-k * (1 / 2 - |y|)) * (|(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)) :=
        h_norm_sum.tsum_le_tsum h_term h_rhs_sum
    _ = (∑' n : ℤ, |(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)) * Real.exp (-k * (1 / 2 - |y|)) := by
        rw [tsum_mul_left, mul_comm]

/-- For every `y ∈ (-1 / 2, 1 / 2)`, `roundSigma y k → 0` as `k → ∞`. -/
theorem tendsto_roundSigma_zero_of_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    Tendsto (fun k ↦ roundSigma y k) atTop (𝓝 0) := by
  have hy_abs : |y| < 1 / 2 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  have hdelta : 0 < 1 / 2 - |y| := by linarith
  set C := ∑' n : ℤ, |(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)
  have h_exp : Tendsto (fun k : ℝ ↦ Real.exp (-k * (1 / 2 - |y|))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_neg_atTop_atBot.atBot_mul_const hdelta
  have h_bound : Tendsto (fun k : ℝ ↦ C * Real.exp (-k * (1 / 2 - |y|))) atTop (𝓝 0) := by
    rw [← mul_zero C]
    exact h_exp.const_mul C
  refine squeeze_zero_norm' ?_ h_bound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  rw [Real.norm_eq_abs]
  exact abs_roundSigma_le_exp_of_mem_Ioo hy hk

/-- On `(-1 / 2, 1 / 2)`, `roundNorm y k` decays exponentially with rate `2 * (1 / 2 - |y|)` for
all `k ≥ 1`. -/
theorem abs_roundNorm_le_exp_of_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
    {k : ℝ} (hk : 1 ≤ k) :
    |roundNorm y k| ≤
      (4 * ∑' n : ℤ, |(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)) *
        Real.exp (-2 * k * (1 / 2 - |y|)) := by
  have hk_pos : 0 < k := by linarith
  set C := ∑' n : ℤ, |(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)
  have h_term : ∀ n : ℤ, ‖(n : ℝ) * rho n y k‖ ≤
      ((k * Real.exp (-k * |y|)) * Real.exp (-2 * k * (1 / 2 - |y|))) *
        (|(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (rho_nonneg n y hk_pos.le)]
      have hgap := exponent_gap_of_ne_zero hy hn hk
      calc |(n : ℝ)| * rho n y k
          ≤ |(n : ℝ)| * (k * Real.exp (-k * |y - (n : ℝ)|)) :=
            mul_le_mul_of_nonneg_left (rho_le_exp n y hk_pos.le) (abs_nonneg _)
        _ ≤ |(n : ℝ)| *
              (k * Real.exp (-k * |y| + (-2 * k * (1 / 2 - |y|)) + (-|(n : ℝ)| + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hk_pos.le)
              (abs_nonneg _)
        _ = ((k * Real.exp (-k * |y|)) * Real.exp (-2 * k * (1 / 2 - |y|))) *
              (|(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)) := by
            rw [Real.exp_add, Real.exp_add]
            ring
  have h_rhs_sum : Summable (fun n : ℤ ↦
      ((k * Real.exp (-k * |y|)) * Real.exp (-2 * k * (1 / 2 - |y|))) *
        (|(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1))) :=
    summable_abs_int_mul_exp_neg_add_one.mul_left _
  have h_norm_sum : Summable (fun n : ℤ ↦ ‖(n : ℝ) * rho n y k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term h_rhs_sum
  have h_num : |roundNormNum y k| ≤
      ((k * Real.exp (-k * |y|)) * Real.exp (-2 * k * (1 / 2 - |y|))) * C := by
    rw [roundNormNum_def, ← Real.norm_eq_abs]
    calc ‖∑' n : ℤ, (n : ℝ) * rho n y k‖
        ≤ ∑' n : ℤ, ‖(n : ℝ) * rho n y k‖ := norm_tsum_le_tsum_norm h_norm_sum
      _ ≤ ∑' n : ℤ, ((k * Real.exp (-k * |y|)) * Real.exp (-2 * k * (1 / 2 - |y|))) *
            (|(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)) :=
          h_norm_sum.tsum_le_tsum h_term h_rhs_sum
      _ = ((k * Real.exp (-k * |y|)) * Real.exp (-2 * k * (1 / 2 - |y|))) * C := by
          rw [tsum_mul_left]
  have h_den_low : (k / 4) * Real.exp (-k * |y|) ≤ roundNormDen y k := by
    have h0 := quarter_mul_exp_le_rho 0 y hk_pos.le
    rw [Int.cast_zero, sub_zero] at h0
    exact h0.trans (rho_le_roundNormDen 0 y hk_pos)
  have h_low_pos : 0 < (k / 4) * Real.exp (-k * |y|) := by positivity
  have h_den_pos : 0 < roundNormDen y k := h_low_pos.trans_le h_den_low
  rw [roundNorm_def, abs_div, abs_of_pos h_den_pos]
  calc |roundNormNum y k| / roundNormDen y k
      ≤ (((k * Real.exp (-k * |y|)) * Real.exp (-2 * k * (1 / 2 - |y|))) * C) /
          ((k / 4) * Real.exp (-k * |y|)) :=
        div_le_div₀ (by positivity) h_num h_low_pos h_den_low
    _ = (4 * C) * Real.exp (-2 * k * (1 / 2 - |y|)) := by
        have hk_ne : k ≠ 0 := hk_pos.ne'
        have hexp_ne : Real.exp (-k * |y|) ≠ 0 := Real.exp_ne_zero _
        field_simp [hk_ne, hexp_ne]

/-- For every `y ∈ (-1 / 2, 1 / 2)`, `roundNorm y k → 0` as `k → ∞`. -/
theorem tendsto_roundNorm_zero_of_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    Tendsto (fun k ↦ roundNorm y k) atTop (𝓝 0) := by
  have hy_abs : |y| < 1 / 2 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  have hdelta : 0 < 2 * (1 / 2 - |y|) := by linarith
  set C := 4 * ∑' n : ℤ, |(n : ℝ)| * Real.exp (-|(n : ℝ)| + 1)
  have h_exp : Tendsto (fun k : ℝ ↦ Real.exp (-2 * k * (1 / 2 - |y|))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : Tendsto (fun k : ℝ ↦ -k * (2 * (1 / 2 - |y|))) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_mul_const hdelta
    exact h1.congr fun k ↦ by ring
  have h_bound : Tendsto (fun k : ℝ ↦ C * Real.exp (-2 * k * (1 / 2 - |y|))) atTop (𝓝 0) := by
    rw [← mul_zero C]
    exact h_exp.const_mul C
  refine squeeze_zero_norm' ?_ h_bound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  rw [Real.norm_eq_abs]
  exact abs_roundNorm_le_exp_of_mem_Ioo hy hk

/-- Away from half-integers, `roundSigma x k` converges to `classicalRound x` as `k → ∞`. -/
theorem tendsto_roundSigma_classicalRound {x : ℝ} (hx : ¬IsHalfInt x) :
    Tendsto (fun k ↦ roundSigma x k) atTop (𝓝 (classicalRound x)) := by
  have hlt : |x - classicalRound x| < 1 / 2 := abs_sub_classicalRound_lt_half hx
  have hy : x - (round x : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    rw [classicalRound_def] at hlt
    simpa [neg_div] using abs_lt.mp hlt
  have h_shift : Tendsto (fun k ↦ roundSigma (x - (round x : ℝ)) k + (round x : ℝ))
      atTop (𝓝 (0 + (round x : ℝ))) :=
    (tendsto_roundSigma_zero_of_mem_Ioo hy).add tendsto_const_nhds
  rw [zero_add] at h_shift
  rw [classicalRound_def]
  refine h_shift.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  have h1 := roundSigma_add_intCast (x - (round x : ℝ)) (round x) hk
  rw [sub_add_cancel] at h1
  exact h1.symm

/-- Away from half-integers, `roundNorm x k` converges to `classicalRound x` as `k → ∞`. -/
theorem tendsto_roundNorm_classicalRound {x : ℝ} (hx : ¬IsHalfInt x) :
    Tendsto (fun k ↦ roundNorm x k) atTop (𝓝 (classicalRound x)) := by
  have hlt : |x - classicalRound x| < 1 / 2 := abs_sub_classicalRound_lt_half hx
  have hy : x - (round x : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
    rw [classicalRound_def] at hlt
    simpa [neg_div] using abs_lt.mp hlt
  have h_shift : Tendsto (fun k ↦ roundNorm (x - (round x : ℝ)) k + (round x : ℝ))
      atTop (𝓝 (0 + (round x : ℝ))) :=
    (tendsto_roundNorm_zero_of_mem_Ioo hy).add tendsto_const_nhds
  rw [zero_add] at h_shift
  rw [classicalRound_def]
  refine h_shift.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  have h1 := roundNorm_add_intCast (x - (round x : ℝ)) (round x) hk
  rw [sub_add_cancel] at h1
  exact h1.symm

/-- Across all of `ℝ`, `roundSigma x k` converges pointwise to `midpointRound x` as `k → ∞`. -/
theorem tendsto_roundSigma_midpointRound (x : ℝ) :
    Tendsto (fun k ↦ roundSigma x k) atTop (𝓝 (midpointRound x)) := by
  by_cases hx : IsHalfInt x
  · rcases hx with ⟨m, rfl⟩
    rw [midpointRound_add_half]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    exact (roundSigma_add_half m hk).symm
  · rw [midpointRound_of_not_isHalfInt hx]
    exact tendsto_roundSigma_classicalRound hx

/-- Across all of `ℝ`, `roundNorm x k` converges pointwise to `midpointRound x` as `k → ∞`. -/
theorem tendsto_roundNorm_midpointRound (x : ℝ) :
    Tendsto (fun k ↦ roundNorm x k) atTop (𝓝 (midpointRound x)) := by
  by_cases hx : IsHalfInt x
  · rcases hx with ⟨m, rfl⟩
    rw [midpointRound_add_half]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    exact (roundNorm_add_half m hk).symm
  · rw [midpointRound_of_not_isHalfInt hx]
    exact tendsto_roundNorm_classicalRound hx

/-- At every half-integer `m + 1 / 2`, `roundSigma` does not converge to any integer `z : ℤ`. -/
theorem not_tendsto_roundSigma_int_add_half (m z : ℤ) :
    ¬Tendsto (fun k ↦ roundSigma ((m : ℝ) + 1 / 2) k) atTop (𝓝 (z : ℝ)) := by
  intro hlim
  have hmid : Tendsto (fun k ↦ roundSigma ((m : ℝ) + 1 / 2) k) atTop
      (𝓝 ((m : ℝ) + 1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    exact (roundSigma_add_half m hk).symm
  have heq : (m : ℝ) + 1 / 2 = (z : ℝ) := tendsto_nhds_unique hmid hlim
  have hint : ((2 * m + 1 : ℤ) : ℝ) = ((2 * z : ℤ) : ℝ) := by
    push_cast
    linarith
  have hcontra : 2 * m + 1 = 2 * z := Int.cast_inj.mp hint
  omega

/-- At every half-integer `m + 1 / 2`, `roundNorm` does not converge to any integer `z : ℤ`. -/
theorem not_tendsto_roundNorm_int_add_half (m z : ℤ) :
    ¬Tendsto (fun k ↦ roundNorm ((m : ℝ) + 1 / 2) k) atTop (𝓝 (z : ℝ)) := by
  intro hlim
  have hmid : Tendsto (fun k ↦ roundNorm ((m : ℝ) + 1 / 2) k) atTop
      (𝓝 ((m : ℝ) + 1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    exact (roundNorm_add_half m hk).symm
  have heq : (m : ℝ) + 1 / 2 = (z : ℝ) := tendsto_nhds_unique hmid hlim
  have hint : ((2 * m + 1 : ℤ) : ℝ) = ((2 * z : ℤ) : ℝ) := by
    push_cast
    linarith
  have hcontra : 2 * m + 1 = 2 * z := Int.cast_inj.mp hint
  omega

/-- Away from half-integers, `roundSigma x k` converges to `(r x : ℝ)` for any nearest-integer
rounding rule `r : ℝ → ℤ`. -/
theorem tendsto_roundSigma_of_nearestInt (r : ℝ → ℤ)
    (hr : ∀ (y : ℝ) (z : ℤ), |y - (r y : ℝ)| ≤ |y - (z : ℝ)|)
    {x : ℝ} (hx : ¬IsHalfInt x) :
    Tendsto (fun k ↦ roundSigma x k) atTop (𝓝 (r x : ℝ)) := by
  have hz : r x = round x := unique_nearest_int_of_not_isHalfInt hx (hr x)
  rw [hz, ← classicalRound_def]
  exact tendsto_roundSigma_classicalRound hx

/-- Away from half-integers, `roundNorm x k` converges to `(r x : ℝ)` for any nearest-integer
rounding rule `r : ℝ → ℤ`. -/
theorem tendsto_roundNorm_of_nearestInt (r : ℝ → ℤ)
    (hr : ∀ (y : ℝ) (z : ℤ), |y - (r y : ℝ)| ≤ |y - (z : ℝ)|)
    {x : ℝ} (hx : ¬IsHalfInt x) :
    Tendsto (fun k ↦ roundNorm x k) atTop (𝓝 (r x : ℝ)) := by
  have hz : r x = round x := unique_nearest_int_of_not_isHalfInt hx (hr x)
  rw [hz, ← classicalRound_def]
  exact tendsto_roundNorm_classicalRound hx

/-- Counterexample refuting the universal integer-valued limit claim for `roundSigma`: at
`x = 1 / 2`, `roundSigma (1 / 2) k` converges to `1 / 2 ∉ ℤ`, not any integer `z`. -/
theorem not_forall_tendsto_roundSigma_int :
    ¬∀ x : ℝ, ∃ z : ℤ, Tendsto (fun k ↦ roundSigma x k) atTop (𝓝 (z : ℝ)) := by
  intro h
  obtain ⟨z, hz⟩ := h (1 / 2)
  exact not_tendsto_roundSigma_int_add_half 0 z (by simpa using hz)

/-- Counterexample refuting the universal integer-valued limit claim for `roundNorm`: at
`x = 1 / 2`, `roundNorm (1 / 2) k` converges to `1 / 2 ∉ ℤ`, not any integer `z`. -/
theorem not_forall_tendsto_roundNorm_int :
    ¬∀ x : ℝ, ∃ z : ℤ, Tendsto (fun k ↦ roundNorm x k) atTop (𝓝 (z : ℝ)) := by
  intro h
  obtain ⟨z, hz⟩ := h (1 / 2)
  exact not_tendsto_roundNorm_int_add_half 0 z (by simpa using hz)

/-- The literal statement `∀ x : ℝ, roundSigma x k → classicalRound x` fails at `x = 1 / 2`. -/
theorem not_forall_tendsto_roundSigma_classicalRound :
    ¬∀ x : ℝ, Tendsto (fun k ↦ roundSigma x k) atTop (𝓝 (classicalRound x)) := by
  intro h
  exact not_forall_tendsto_roundSigma_int fun x ↦
    ⟨round x, by simpa [classicalRound_def] using h x⟩

/-- The literal statement `∀ x : ℝ, roundNorm x k → classicalRound x` fails at `x = 1 / 2`. -/
theorem not_forall_tendsto_roundNorm_classicalRound :
    ¬∀ x : ℝ, Tendsto (fun k ↦ roundNorm x k) atTop (𝓝 (classicalRound x)) := by
  intro h
  exact not_forall_tendsto_roundNorm_int fun x ↦
    ⟨round x, by simpa [classicalRound_def] using h x⟩

/-- For any integer-valued rounding rule `r : ℝ → ℤ`, `∀ x : ℝ, roundSigma x k → (r x : ℝ)` is
false at `x = 1 / 2`. -/
theorem not_forall_tendsto_roundSigma_nearestInt (r : ℝ → ℤ) :
    ¬∀ x : ℝ, Tendsto (fun k ↦ roundSigma x k) atTop (𝓝 (r x : ℝ)) := by
  intro h
  exact not_forall_tendsto_roundSigma_int fun x ↦ ⟨r x, h x⟩

/-- For any integer-valued rounding rule `r : ℝ → ℤ`, `∀ x : ℝ, roundNorm x k → (r x : ℝ)` is
false at `x = 1 / 2`. -/
theorem not_forall_tendsto_roundNorm_nearestInt (r : ℝ → ℤ) :
    ¬∀ x : ℝ, Tendsto (fun k ↦ roundNorm x k) atTop (𝓝 (r x : ℝ)) := by
  intro h
  exact not_forall_tendsto_roundNorm_int fun x ↦ ⟨r x, h x⟩

end Papers.arxiv_2504_19026
