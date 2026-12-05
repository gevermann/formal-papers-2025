/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Melbourne, Michael Roysdon, Colin
   Tang, Tomasz Tkocz, "From simplex slicing to sharp reverse Hölder inequalities",
   arXiv:2505.00944v2, https://arxiv.org/abs/2505.00944v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.TwoSidedExponential.PhaseTransition
public import Papers.arxiv_2505_00944.FradeliziConvexBound
public import Papers.arxiv_2505_00944.SimplexDensity
public import Papers.arxiv_2505_00944.TwoSidedExpSign
import PaperLib.Analysis.Calculus.RadialPotential
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.InformationTheory.Renyi.LogConcave
import PaperLib.Probability.Distributions.TwoSidedExponential.HalfLine
import PaperLib.Probability.Distributions.TwoSidedExponential.SubUnitBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Sharp Reverse Hölder Inequalities and Phase Transition Exponent

This module formalizes the main reverse Hölder theorems, corollaries, and tight phase-transition
localization of Melbourne–Roysdon–Tang–Tkocz (`arXiv:2505.00944`):

- **Lemma `lm:Cp` (tight numerical localization of `p₀`)**:
  `twoSidedExpPhaseTransition ∈ Set.Ioo (29414 / 10000) (29415 / 10000)`, proved via the explicit
  two-term Stirling–Binet enclosure (`Real.abs_log_Gamma_sub_stirling_sum_le`) and Taylor bounds
  on `∫_0^1 x^p e^x dx`.
- **Theorem `thm:Lp-L1` (`L_p`–`L_1` reverse Hölder inequalities)**:
  - For `-1 < p ≤ 1`: `expLpConst p * ‖X‖_1 ≤ ‖X‖_p` (`reverseHolder_Lp_L1_le_one`), sharp for
    `laplaceMeasure 0 1` (`E - E'`).
  - For `1 ≤ p`: `‖X‖_p ≤ twoSidedExpOptConst p * ‖X‖_1` (`reverseHolder_Lp_L1_ge_one`), where
    `twoSidedExpOptConst p = expLpConst p` on `[1, p₀]` (sharp for `laplaceMeasure 0 1`) and
    `twoSidedExpOptConst p = ‖bar E_0‖_p` on `[p₀, ∞)` (sharp for `twoSidedExpMeasure 1 0`).
- **Corollary `cor:Lp-Lq` (`L_p`–`L_q` reverse Hölder inequality)**:
  for `-1 < p ≤ 1 ≤ q ≤ p₀`, `‖X‖_q / expLpConst q ≤ ‖X‖_p / expLpConst p`
  (`reverseHolder_Lp_Lq`), sharp for `laplaceMeasure 0 1`.
- **Theorem `thm:Lp-L2` (`L_p`–`L_2` reverse Hölder inequality)**:
  for `-1 < p ≤ 1`, `(expLpConst p / √2) * ‖X‖_2 ≤ ‖X‖_p` (`reverseHolder_Lp_L2`), sharp for
  `laplaceMeasure 0 1`.
- **Negative-moment & origin-density corollaries (`simplex-slicing.tex`, lines 206–214 & 511–519)**:
  for any centered log-concave density `f` of unit variance,
  `∫ |x|^p f(x) dx ≤ 2 ^ (-p / 2) * Γ(p + 1)`
  (`negative_moment_le_of_centered_logConcave_unit_var`), and `openSupportDensity f 0 ≤ 1 / √2`
  proved both by letting `p → -1⁺` (`origin_density_le_inv_sqrt_two`) and directly from
  Fradelizi's convex bound `cor:Fra` (`origin_density_le_inv_sqrt_two_of_fradelizi`).

## Main declarations

- **Tight phase-transition bound (`lm:Cp`)**: `twoSidedExpPhaseTransition_mem_tight_Ioo`.
- **Main reverse Hölder inequalities (`thm:Lp-L1`, `cor:Lp-Lq`, `thm:Lp-L2`)**:
  `reverseHolder_Lp_L1_le_one`, `reverseHolder_Lp_L1_ge_one`, `reverseHolder_Lp_Lq`,
  `reverseHolder_Lp_L2`, and sharpness witnesses `reverseHolder_Lp_L1_le_one_sharp`,
  `reverseHolder_Lp_L1_ge_one_sharp_le`, `reverseHolder_Lp_L1_ge_one_sharp_ge`,
  `reverseHolder_Lp_Lq_sharp`, `reverseHolder_Lp_L2_sharp`.
- **Negative moments and origin-density bound**:
  `negative_moment_le_of_centered_logConcave_unit_var`, `origin_density_le_inv_sqrt_two`,
  `origin_density_le_inv_sqrt_two_of_fradelizi`.

## Source correspondence

- `simplex-slicing.tex`: Section 1.2 (`thm:Lp-L2`, `thm:Lp-L1`,
  `cor:Lp-Lq`, lines 173–214), Section 2.3 (Fradelizi origin-density deduction, lines 511–519),
  and Section 2.4 (`lm:Cp`, lines 540–866).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_00944

private lemma measurable_abs_real_rh : Measurable (abs : ℝ → ℝ) := by fun_prop

/-! ### Section 1: Tight Localization of `p₀` (`lm:Cp`, `2.9414 < p₀ < 2.9415`) -/

private lemma exp_add_one_bound_ub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) (hn : 0 < n) :
    Real.exp (1 + t) ≤ (27182818286 / 10000000000 : ℝ) *
      ((∑ k ∈ Finset.range n, t ^ k / k.factorial) +
        t ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * n)) := by
  rw [Real.exp_add]
  have h1 : Real.exp 1 ≤ 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.exp_bound' ht0 ht1 hn
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

private lemma exp_add_one_bound_lb {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) (hn : 0 < n) :
    (27182818283 / 10000000000 : ℝ) *
      ((∑ k ∈ Finset.range n, t ^ k / k.factorial) -
        t ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * n)) ≤ Real.exp (1 + t) := by
  rw [Real.exp_add]
  have h1 : (27182818283 / 10000000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hb := Real.exp_bound (x := t) (by rw [abs_of_nonneg ht0]; exact ht1) hn
  rw [abs_of_nonneg ht0] at hb
  have h2 : (∑ k ∈ Finset.range n, t ^ k / k.factorial) -
      t ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * n) ≤ Real.exp t := by
    have hlo := (abs_le.mp hb).1
    have heq : t ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) =
        t ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * n) := by push_cast; ring
    linarith
  by_cases hnn : 0 ≤ (∑ k ∈ Finset.range n, t ^ k / k.factorial) -
      t ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * n)
  · exact mul_le_mul h1 h2 hnn (Real.exp_pos _).le
  · linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 27182818283 / 10000000000)
      (le_of_not_ge hnn), mul_pos (Real.exp_pos 1) (Real.exp_pos t)]

private lemma log_two_pi_bounds :
    (1837876 / 1000000 : ℝ) < Real.log (2 * Real.pi) ∧
      Real.log (2 * Real.pi) < (1837878 / 1000000 : ℝ) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  constructor
  · rw [Real.lt_log_iff_exp_lt h2pi_pos]
    have hub := exp_add_one_bound_ub (t := 837876 / 1000000) (by norm_num) (by norm_num) 10
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hub
    linarith
  · rw [Real.log_lt_iff_lt_exp h2pi_pos]
    have hlb := exp_add_one_bound_lb (t := 837878 / 1000000) (by norm_num) (by norm_num) 10
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hlb
    linarith

private lemma integral_rpow_mul_exp_zero_one_bounds {p : ℝ} (hp : 0 < p) :
    (∑ k ∈ Finset.range 8, (k.factorial : ℝ)⁻¹ / (p + 1 + k)) ≤
      ∫ x in (0 : ℝ)..1, x ^ p * Real.exp x ∧
    ∫ x in (0 : ℝ)..1, x ^ p * Real.exp x ≤
      (∑ k ∈ Finset.range 8, (k.factorial : ℝ)⁻¹ / (p + 1 + k)) +
        (9 / ((Nat.factorial 8 : ℝ) * 8)) / (p + 9) := by
  have hi_rpow : ∀ r : ℝ, -1 < r → ∫ x in (0 : ℝ)..1, x ^ r = 1 / (r + 1) := by
    intro r hr
    rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), Real.one_rpow, sub_zero]
  have hterm_int : ∀ k : ℕ,
      IntervalIntegrable (fun x : ℝ ↦ (k.factorial : ℝ)⁻¹ * x ^ (p + (k : ℝ))) volume 0 1 :=
    fun k ↦ (intervalIntegral.intervalIntegrable_rpow'
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).const_mul _
  have hsum_pair : ∀ n : ℕ,
      IntervalIntegrable
        (fun x : ℝ ↦ ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ * x ^ (p + (k : ℝ))) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1,
        (∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ * x ^ (p + (k : ℝ))) =
        ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ / (p + 1 + k) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hint_m : IntervalIntegrable
          (fun x : ℝ ↦ ∑ k ∈ Finset.range (m + 1), (k.factorial : ℝ)⁻¹ * x ^ (p + (k : ℝ)))
          volume 0 1 := by
        simp_rw [Finset.sum_range_succ]
        exact ih.1.add (hterm_int m)
      refine ⟨hint_m, ?_⟩
      simp_rw [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add ih.1 (hterm_int m), ih.2,
        intervalIntegral.integral_const_mul,
        hi_rpow (p + m) (by linarith [Nat.cast_nonneg (α := ℝ) m])]
      have hadd : p + (m : ℝ) + 1 = p + 1 + (m : ℝ) := by ring
      rw [hadd, mul_one_div]
  have hsum_int := (hsum_pair 8).1
  have hsum_val := (hsum_pair 8).2
  have hpoly_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      x ^ p * (∑ k ∈ Finset.range 8, x ^ k / k.factorial) =
      ∑ k ∈ Finset.range 8, (k.factorial : ℝ)⁻¹ * x ^ (p + (k : ℝ)) := by
    intro x hx
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.rpow_add' hx.1 (by positivity), Real.rpow_natCast]
    ring
  have hlhs_int : IntervalIntegrable (fun x : ℝ ↦ x ^ p * Real.exp x) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
      Real.continuous_exp.continuousOn
  constructor
  · rw [← hsum_val]
    refine intervalIntegral.integral_mono_on zero_le_one hsum_int hlhs_int fun x hx ↦ ?_
    rw [← hpoly_eq x hx]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx.1 8) (Real.rpow_nonneg hx.1 p)
  · have hrem_int : IntervalIntegrable
        (fun x : ℝ ↦ (9 / ((Nat.factorial 8 : ℝ) * 8)) * x ^ (p + 8)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    have hrhs_val : ∫ x in (0 : ℝ)..1,
        ((∑ k ∈ Finset.range 8, (k.factorial : ℝ)⁻¹ * x ^ (p + (k : ℝ))) +
          (9 / ((Nat.factorial 8 : ℝ) * 8)) * x ^ (p + 8)) =
        (∑ k ∈ Finset.range 8, (k.factorial : ℝ)⁻¹ / (p + 1 + k)) +
          (9 / ((Nat.factorial 8 : ℝ) * 8)) / (p + 9) := by
      rw [intervalIntegral.integral_add hsum_int hrem_int, hsum_val,
        intervalIntegral.integral_const_mul, hi_rpow (p + 8) (by linarith)]
      have h9 : p + 8 + 1 = p + 9 := by ring
      rw [h9, mul_one_div]
    rw [← hrhs_val]
    refine intervalIntegral.integral_mono_on zero_le_one hlhs_int (hsum_int.add hrem_int)
      fun x hx ↦ ?_
    rw [← hpoly_eq x hx]
    have hexp_ub := Real.exp_bound' hx.1 hx.2 (by norm_num : 0 < 8)
    have hmul := mul_le_mul_of_nonneg_left hexp_ub (Real.rpow_nonneg hx.1 p)
    have hpow8 : x ^ p * (x ^ 8 * (((8 : ℕ) : ℝ) + 1) / ((Nat.factorial 8 : ℝ) * (8 : ℕ))) =
        (9 / ((Nat.factorial 8 : ℝ) * 8)) * x ^ (p + 8) := by
      rw [Real.rpow_add' hx.1 (by linarith), show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
      ring
    rw [mul_add, hpow8] at hmul
    exact hmul

private lemma normTwoSidedExpMeasure_zero_integral_eq {p : ℝ} (hp : 0 < p) :
    ∫ x, |x| ^ p ∂normTwoSidedExpMeasure 0 =
      Real.exp (p - 1 - p * Real.log 2) *
        ((∫ x in (0 : ℝ)..1, x ^ p * Real.exp x) + Real.Gamma (p + 1)) := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  rw [integral_abs_rpow_normTwoSidedExpMeasure h0_mem,
    integral_abs_rpow_twoSidedExpMeasure_one h0_mem (by linarith)]
  have hμ0 : twoSidedExpNormFactor 0 = 2 * Real.exp (-1) := by
    simp [twoSidedExpNormFactor_def]
  have hfac : (twoSidedExpNormFactor 0) ^ (-p) * Real.exp (-1) =
      Real.exp (p - 1 - p * Real.log 2) := by
    rw [hμ0, Real.rpow_def_of_pos (by positivity),
      Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, ← Real.exp_add]
    congr 1
    ring
  simp only [sub_zero, zero_sub, add_zero, div_one, zero_mul]
  rw [← mul_assoc, hfac]

private lemma stirling_M2_bound {w : ℝ} (hw : 0 < w) :
    |Real.log (Real.Gamma w) -
        ((w - 1 / 2) * Real.log w - w + Real.log (2 * Real.pi) / 2 +
          1 / (12 * w) - 1 / (360 * w ^ 3))| ≤ 1 / (1260 * w ^ 5) := by
  have h := Real.abs_log_Gamma_sub_stirling_sum_le hw 2
  have hb6_rat : bernoulli 6 = 1 / 42 := by
    have h6 := sum_bernoulli 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h6
    have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide)
    have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by decide)
    have hb4' : bernoulli 4 = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]
    rw [bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4', hb5] at h6
    norm_num [Nat.choose] at h6
    linarith
  have hb2 : (bernoulli 2 : ℝ) = 1 / 6 := by
    rw [bernoulli_two]; norm_num
  have hb4 : (bernoulli 4 : ℝ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]; norm_num
  have hb6 : (bernoulli 6 : ℝ) = 1 / 42 := by
    rw [hb6_rat]; norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [hb2, hb4, hb6] at h
  have hrew : Real.log (Real.Gamma w) -
      ((w - 1 / 2) * Real.log w - w + Real.log (2 * Real.pi) / 2 +
        (1 / 6 / (2 * w ^ 1) + -1 / 30 / (12 * w ^ 3))) =
      Real.log (Real.Gamma w) -
        ((w - 1 / 2) * Real.log w - w + Real.log (2 * Real.pi) / 2 +
          1 / (12 * w) - 1 / (360 * w ^ 3)) := by ring
  have hrhs : |((1 : ℝ) / 42)| / (30 * w ^ 5) = 1 / (1260 * w ^ 5) := by
    rw [abs_of_pos (by positivity)]
    ring
  rw [hrew, hrhs] at h
  exact h

private lemma measureLpNorm_zero_lt_one_at_29414 :
    measureLpNorm (normTwoSidedExpMeasure 0) (29414 / 10000) <
      measureLpNorm (normTwoSidedExpMeasure 1) (29414 / 10000) := by
  set p : ℝ := 29414 / 10000
  have hp : 0 < p := by norm_num [p]
  refine measureLpNorm_lt_of_integral_lt_of_pos hp
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
  rw [normTwoSidedExpMeasure_zero_integral_eq hp]
  have h1_rhs : ∫ x, |x| ^ p ∂normTwoSidedExpMeasure 1 = Real.Gamma (p + 1) := by
    have h1 := measureLpNorm_normTwoSidedExpMeasure_one (p := p) (by linarith)
    rw [measureLpNorm_of_ne_zero _ hp.ne', expLpConst_of_ne_zero hp.ne'] at h1
    have hpow : ((∫ x, |x| ^ p ∂normTwoSidedExpMeasure 1) ^ (1 / p)) ^ p =
        (Real.Gamma (p + 1) ^ (1 / p)) ^ p := congrArg (fun u : ℝ ↦ u ^ p) h1
    rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (Real.Gamma_pos_of_pos (by linarith)).le,
      one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hpow
  rw [h1_rhs]
  have hlogw_lb : (1371535 / 1000000 : ℝ) < Real.log (p + 1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have hub := exp_add_one_bound_ub (t := 371535 / 1000000) (by norm_num) (by norm_num) 8
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial, p] at hub ⊢
    linarith
  have hgam_lb : (557690 / 100000 : ℝ) ≤ Real.Gamma (p + 1) := by
    have hst := stirling_M2_bound (w := p + 1) (by positivity)
    have h2pi := log_two_pi_bounds.1
    have hlg_lb : (1718635 / 1000000 : ℝ) ≤ Real.log (Real.Gamma (p + 1)) := by
      have hlo := (abs_le.mp hst).1
      norm_num [p] at hlo hlogw_lb ⊢
      linarith
    have hexp_lb := exp_add_one_bound_lb (t := 718635 / 1000000) (by norm_num) (by norm_num) 9
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp_lb
    have hge : Real.exp (1718635 / 1000000) ≤ Real.Gamma (p + 1) := by
      rw [← Real.exp_log (Real.Gamma_pos_of_pos (by positivity))]
      exact Real.exp_le_exp.mpr hlg_lb
    linarith
  have hR_ub : Real.exp (p - 1 - p * Real.log 2) ≤ 907175 / 1000000 := by
    have harg : p - 1 - p * Real.log 2 ≤ -97423 / 1000000 := by
      have hl2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      norm_num [p]
      linarith
    have hb := Real.exp_bound (x := -97423 / 1000000) (by norm_num) (by norm_num : 0 < 6)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have h1 := (abs_le.mp hb).2
    have h2 := Real.exp_le_exp.mpr harg
    linarith
  have hI_ub : ∫ x in (0 : ℝ)..1, x ^ p * Real.exp x ≤ 570596 / 1000000 := by
    have hb := (integral_rpow_mul_exp_zero_one_bounds hp).2
    norm_num [Finset.sum_range_succ, Nat.factorial, p] at hb
    linarith
  set R := Real.exp (p - 1 - p * Real.log 2)
  set I := ∫ x in (0 : ℝ)..1, x ^ p * Real.exp x
  have hG_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hI_nn : 0 ≤ I := by
    have h := (integral_rpow_mul_exp_zero_one_bounds hp).1
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range 8, (k.factorial : ℝ)⁻¹ / (p + 1 + k) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    exact hsum_nn.trans h
  have hstep1 : R * (I + Real.Gamma (p + 1)) ≤
      (907175 / 1000000 : ℝ) * (570596 / 1000000 + Real.Gamma (p + 1)) :=
    mul_le_mul hR_ub (by linarith) (by linarith) (by norm_num)
  have hstep2 : (907175 / 1000000 : ℝ) * (570596 / 1000000 + Real.Gamma (p + 1)) <
      Real.Gamma (p + 1) := by
    have hlin : (907175 / 1000000 : ℝ) * (570596 / 1000000) <
        (92825 / 1000000) * (557690 / 100000) := by norm_num
    have hmul : (92825 / 1000000 : ℝ) * (557690 / 100000) ≤
        (92825 / 1000000) * Real.Gamma (p + 1) :=
      mul_le_mul_of_nonneg_left hgam_lb (by norm_num)
    linarith
  exact hstep1.trans_lt hstep2

private lemma measureLpNorm_one_lt_zero_at_29415 :
    measureLpNorm (normTwoSidedExpMeasure 1) (29415 / 10000) <
      measureLpNorm (normTwoSidedExpMeasure 0) (29415 / 10000) := by
  set p : ℝ := 29415 / 10000
  have hp : 0 < p := by norm_num [p]
  refine measureLpNorm_lt_of_integral_lt_of_pos hp
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
  rw [normTwoSidedExpMeasure_zero_integral_eq hp]
  have h1_lhs : ∫ x, |x| ^ p ∂normTwoSidedExpMeasure 1 = Real.Gamma (p + 1) := by
    have h1 := measureLpNorm_normTwoSidedExpMeasure_one (p := p) (by linarith)
    rw [measureLpNorm_of_ne_zero _ hp.ne', expLpConst_of_ne_zero hp.ne'] at h1
    have hpow : ((∫ x, |x| ^ p ∂normTwoSidedExpMeasure 1) ^ (1 / p)) ^ p =
        (Real.Gamma (p + 1) ^ (1 / p)) ^ p := congrArg (fun u : ℝ ↦ u ^ p) h1
    rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (Real.Gamma_pos_of_pos (by linarith)).le,
      one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hpow
  rw [h1_lhs]
  have hlogw_ub : Real.log (p + 1) < (13715616 / 10000000 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have hlb := exp_add_one_bound_lb (t := 3715616 / 10000000) (by norm_num) (by norm_num) 8
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial, p] at hlb ⊢
    linarith
  have hgam_ub : Real.Gamma (p + 1) ≤ 557765 / 100000 := by
    have hst := stirling_M2_bound (w := p + 1) (by positivity)
    have h2pi := log_two_pi_bounds.2
    have hlg_ub : Real.log (Real.Gamma (p + 1)) ≤ 17187665 / 10000000 := by
      have hhi := (abs_le.mp hst).2
      norm_num [p] at hhi hlogw_ub ⊢
      linarith
    have hexp_ub := exp_add_one_bound_ub (t := 7187665 / 10000000) (by norm_num) (by norm_num) 9
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp_ub
    have hle : Real.Gamma (p + 1) ≤ Real.exp (17187665 / 10000000) := by
      rw [← Real.exp_log (Real.Gamma_pos_of_pos (by positivity))]
      exact Real.exp_le_exp.mpr hlg_ub
    linarith
  have hR_lb : (907198 / 1000000 : ℝ) ≤ Real.exp (p - 1 - p * Real.log 2) := by
    have harg : (-97393 / 1000000 : ℝ) ≤ p - 1 - p * Real.log 2 := by
      have hl2 : Real.log 2 < 6931471808 / 10000000000 := by linarith [Real.log_two_lt_d9]
      norm_num [p]
      linarith
    have hb := Real.exp_bound (x := -97393 / 1000000) (by norm_num) (by norm_num : 0 < 6)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have h1 := (abs_le.mp hb).1
    have h2 := Real.exp_le_exp.mpr harg
    linarith
  have hI_lb : (570578 / 1000000 : ℝ) ≤ ∫ x in (0 : ℝ)..1, x ^ p * Real.exp x := by
    have hb := (integral_rpow_mul_exp_zero_one_bounds hp).1
    norm_num [Finset.sum_range_succ, Nat.factorial, p] at hb
    linarith
  set R := Real.exp (p - 1 - p * Real.log 2)
  set I := ∫ x in (0 : ℝ)..1, x ^ p * Real.exp x
  have hG_nn : 0 ≤ Real.Gamma (p + 1) := (Real.Gamma_pos_of_pos (by positivity)).le
  have hsum_nn : (0 : ℝ) ≤ 570578 / 1000000 + Real.Gamma (p + 1) :=
    add_nonneg (by norm_num) hG_nn
  have hstep1 : (907198 / 1000000 : ℝ) * (570578 / 1000000 + Real.Gamma (p + 1)) ≤
      R * (I + Real.Gamma (p + 1)) :=
    mul_le_mul hR_lb (by linarith) hsum_nn (Real.exp_pos _).le
  have hstep2 : Real.Gamma (p + 1) <
      (907198 / 1000000 : ℝ) * (570578 / 1000000 + Real.Gamma (p + 1)) := by
    have hmul : (92802 / 1000000 : ℝ) * Real.Gamma (p + 1) ≤
        (92802 / 1000000) * (557765 / 100000) :=
      mul_le_mul_of_nonneg_left hgam_ub (by norm_num)
    have hlin : (92802 / 1000000 : ℝ) * (557765 / 100000) <
        (907198 / 1000000) * (570578 / 1000000) := by norm_num
    linarith
  exact hstep2.trans_le hstep1

/-- Tight numerical localization (`lm:Cp`, `simplex-slicing.tex`, Section 1.2 & Section 2.4):
the phase-transition exponent `p₀ = twoSidedExpPhaseTransition` satisfies `2.9414 < p₀ < 2.9415`.
-/
theorem twoSidedExpPhaseTransition_mem_tight_Ioo :
    twoSidedExpPhaseTransition ∈ Ioo (29414 / 10000 : ℝ) (29415 / 10000) := by
  constructor
  · by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · have h0 := measureLpNorm_one_eq_zero_at_phaseTransition
      rw [heq] at h0
      exact measureLpNorm_zero_lt_one_at_29414.ne h0.symm
    · exact (measureLpNorm_one_lt_zero_of_phaseTransition_lt hlt).asymm
        measureLpNorm_zero_lt_one_at_29414
  · by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · have h0 := measureLpNorm_one_eq_zero_at_phaseTransition
      rw [← heq] at h0
      exact measureLpNorm_one_lt_zero_at_29415.ne h0
    · exact (measureLpNorm_zero_lt_one_of_lt_phaseTransition ⟨by norm_num, hlt⟩).asymm
        measureLpNorm_one_lt_zero_at_29415

/-! ### Section 2: Reduction of Normalized `L_p` Moments to `normTwoSidedExpMeasure t` -/

private lemma integral_abs_rpow_normalized_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hXm : AEMeasurable X P)
    (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0)
    {p : ℝ} (hp : p ≠ 0) :
    ∫ ω, |X ω / ∫ ω', |X ω'| ∂P| ^ p ∂P =
      (measureLpNorm (P.map X) p / measureLpNorm (P.map X) 1) ^ p := by
  have hM_pos : 0 < ∫ ω, |X ω| ∂P := integral_abs_pos_of_isLogConcave hXm hX hmean
  have hM1 : measureLpNorm (P.map X) 1 = ∫ ω, |X ω| ∂P := by
    rw [measureLpNorm_of_ne_zero _ one_ne_zero, integral_map hXm (by fun_prop)]
    simp
  have hMp : measureLpNorm (P.map X) p = (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) := by
    rw [measureLpNorm_of_ne_zero _ hp,
      integral_map hXm (measurable_abs_real_rh.pow_const p).aestronglyMeasurable]
  have hfn : (fun ω ↦ |X ω / ∫ ω', |X ω'| ∂P| ^ p) =
      fun ω ↦ (∫ ω', |X ω'| ∂P) ^ (-p) * |X ω| ^ p := by
    ext ω
    rw [abs_div, abs_of_pos hM_pos, Real.div_rpow (abs_nonneg _) hM_pos.le,
      Real.rpow_neg hM_pos.le, div_eq_inv_mul]
  rw [hfn, integral_const_mul, hM1, hMp, Real.div_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hM_pos.le,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp, Real.rpow_one, Real.rpow_neg hM_pos.le, div_eq_inv_mul]

private lemma normTwoSidedExpMeasure_ratio_eq_of_params {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ,
      measureLpNorm (twoSidedExpMeasure a b) p / measureLpNorm (twoSidedExpMeasure a b) 1 =
        measureLpNorm (normTwoSidedExpMeasure t) p := by
  have hscale_ab : ∀ {a' b' : ℝ}, 0 < a' → 0 ≤ b' → b' ≤ a' →
      ∀ p : ℝ, measureLpNorm (twoSidedExpMeasure a' b') p /
          measureLpNorm (twoSidedExpMeasure a' b') 1 =
        measureLpNorm (normTwoSidedExpMeasure (b' / a')) p := by
    intro a' b' ha' hb' hba' p
    set t := b' / a'
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hb' ha'.le, (div_le_one ha').mpr hba'⟩
    have hmap_scale : twoSidedExpMeasure a' b' = (twoSidedExpMeasure 1 t).map (a' * ·) := by
      have hab' : 0 < a' + b' := by linarith
      have h1t : 0 < 1 + t := by linarith [ht.1]
      rw [twoSidedExpMeasure_eq_withDensity ha'.le hb' hab',
        twoSidedExpMeasure_eq_withDensity zero_le_one ht.1 h1t]
      have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.mulLeft₀ a' ha'.ne')
        volume (twoSidedExpPDF 1 t)
      have hvol : (volume : Measure ℝ).map (MeasurableEquiv.mulLeft₀ a' ha'.ne') =
          ENNReal.ofReal a'⁻¹ • volume := by
        simpa [← smul_eq_mul, abs_of_pos (inv_pos.mpr ha')] using
          Measure.map_addHaar_smul (volume : Measure ℝ) ha'.ne'
      have hmap_eq : (volume.withDensity (twoSidedExpPDF 1 t)).map (a' * ·) =
          (volume.withDensity (twoSidedExpPDF 1 t)).map (MeasurableEquiv.mulLeft₀ a' ha'.ne') :=
        rfl
      rw [hmap_eq, h, hvol, withDensity_smul_measure,
        ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      ext x
      rw [Pi.smul_apply, smul_eq_mul, twoSidedExpPDF_eq_ofReal, twoSidedExpPDF_eq_ofReal,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr ha'.le)]
      congr 1
      simp only [MeasurableEquiv.coe_mulLeft₀, MeasurableEquiv.symm_mulLeft₀]
      rcases le_or_gt (-(a' - b')) x with hx | hx
      · have hx' : -(1 - t) ≤ a'⁻¹ * x := by
          have : a'⁻¹ * (-(a' - b')) ≤ a'⁻¹ * x :=
            mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr ha'.le)
          have h1 : a'⁻¹ * (-(a' - b')) = -(1 - t) := by
            dsimp only [t]; field_simp [ha'.ne']
          linarith
        rw [twoSidedExpPDFReal_of_le ha' hb' hx,
          twoSidedExpPDFReal_of_le zero_lt_one ht.1 hx']
        dsimp only [t]
        have ha0 : a' ≠ 0 := ha'.ne'
        have h1b0 : 1 + b' / a' ≠ 0 := by positivity
        have hexp : -(x + a' - b') / a' = -(a'⁻¹ * x + 1 - b' / a') / 1 := by
          field_simp [ha0]
        have hcoeff : (a' + b')⁻¹ = a'⁻¹ * (1 + b' / a')⁻¹ := by
          field_simp [ha0, h1b0]
        rw [hexp, hcoeff, mul_assoc]
      · have hx' : a'⁻¹ * x < -(1 - t) := by
          have : a'⁻¹ * x < a'⁻¹ * (-(a' - b')) :=
            mul_lt_mul_of_pos_left hx (inv_pos.mpr ha')
          have h1 : a'⁻¹ * (-(a' - b')) = -(1 - t) := by
            dsimp only [t]; field_simp [ha'.ne']
          linarith
        rcases eq_or_lt_of_le hb' with rfl | hb_pos
        · have hxt : t = 0 := by simp [t]
          rw [twoSidedExpPDFReal_zero_right_of_lt ha' (by linarith),
            hxt, twoSidedExpPDFReal_zero_right_of_lt zero_lt_one (by linarith), mul_zero]
        · have ht_pos : 0 < t := div_pos hb_pos ha'
          rw [twoSidedExpPDFReal_of_lt ha'.le hb_pos hx,
            twoSidedExpPDFReal_of_lt zero_le_one ht_pos hx']
          dsimp only [t]
          have ha0 : a' ≠ 0 := ha'.ne'
          have hb0 : b' ≠ 0 := hb_pos.ne'
          have h1b0 : 1 + b' / a' ≠ 0 := by positivity
          have hexp : (x + a' - b') / b' = (a'⁻¹ * x + 1 - b' / a') / (b' / a') := by
            field_simp [ha0, hb0]
          have hcoeff : (a' + b')⁻¹ = a'⁻¹ * (1 + b' / a')⁻¹ := by
            field_simp [ha0, h1b0]
          rw [hexp, hcoeff, mul_assoc]
    have hlc_1t : IsLogConcaveMeasure (twoSidedExpMeasure 1 t) := by
      have hlc_d := isLogConcaveDensity_twoSidedExpPDFReal zero_le_one ht.1 (by linarith [ht.1])
      have hm := hlc_d.isLogConcaveMeasure_withDensity
      rwa [← funext (twoSidedExpPDF_eq_ofReal 1 t),
        ← twoSidedExpMeasure_eq_withDensity zero_le_one ht.1 (by linarith [ht.1])] at hm
    have hmean_1t : ∫ x, x ∂twoSidedExpMeasure 1 t = 0 := integral_id_twoSidedExpMeasure 1 t
    have hnorm_p : measureLpNorm (twoSidedExpMeasure a' b') p =
        a' * measureLpNorm (twoSidedExpMeasure 1 t) p := by
      rw [hmap_scale]
      exact measureLpNorm_map_const_mul_of_isLogConcave hlc_1t hmean_1t ha' p
    have hnorm_1 : measureLpNorm (twoSidedExpMeasure a' b') 1 =
        a' * measureLpNorm (twoSidedExpMeasure 1 t) 1 := by
      rw [hmap_scale]
      exact measureLpNorm_map_const_mul_of_isLogConcave hlc_1t hmean_1t ha' 1
    have hnorm_norm : measureLpNorm (normTwoSidedExpMeasure t) p =
        (twoSidedExpNormFactor t)⁻¹ * measureLpNorm (twoSidedExpMeasure 1 t) p := by
      have hdef : normTwoSidedExpMeasure t =
          (twoSidedExpMeasure 1 t).map ((twoSidedExpNormFactor t)⁻¹ * ·) := rfl
      rw [hdef]
      exact measureLpNorm_map_const_mul_of_isLogConcave hlc_1t hmean_1t
        (inv_pos.mpr (twoSidedExpNormFactor_pos (by linarith [ht.1]))) p
    have h1_val : measureLpNorm (twoSidedExpMeasure 1 t) 1 = twoSidedExpNormFactor t := by
      rw [measureLpNorm_of_ne_zero _ one_ne_zero]
      simp only [Real.rpow_one, one_div, inv_one]
      rw [integral_abs_twoSidedExpMeasure ht.1 ht.2 one_pos, twoSidedExpNormFactor_def, div_one,
        show t - 1 = -1 + t by ring, Real.exp_add]
      ring
    rw [hnorm_p, hnorm_1, mul_div_mul_left _ _ ha'.ne', h1_val, hnorm_norm, div_eq_inv_mul]
  rcases le_total b a with hba | hab_le
  · have ha_pos : 0 < a := by linarith
    exact ⟨b / a, ⟨div_nonneg hb ha_pos.le, (div_le_one ha_pos).mpr hba⟩,
      fun p ↦ hscale_ab ha_pos hb hba p⟩
  · have hb_pos : 0 < b := by linarith
    refine ⟨a / b, ⟨div_nonneg ha hb_pos.le, (div_le_one hb_pos).mpr hab_le⟩, fun p ↦ ?_⟩
    have hneg_p : measureLpNorm (twoSidedExpMeasure a b) p =
        measureLpNorm (twoSidedExpMeasure b a) p := by
      rw [← map_neg_twoSidedExpMeasure a b, measureLpNorm_map_neg]
    have hneg_1 : measureLpNorm (twoSidedExpMeasure a b) 1 =
        measureLpNorm (twoSidedExpMeasure b a) 1 := by
      rw [← map_neg_twoSidedExpMeasure a b, measureLpNorm_map_neg]
    rw [hneg_p, hneg_1]
    exact hscale_ab hb_pos ha hab_le p

/-- Core comparison between any centered log-concave random variable `X` and its matched
normalized two-sided exponential variable `bar E_t`: for `p ∈ (-1, 0) ∪ (0, ∞)`,
- if `-1 < p < 0` or `1 ≤ p`, `∫ |X / E|X||^p ≤ ∫ |bar E_t|^p`;
- if `0 < p ≤ 1`, `∫ |bar E_t|^p ≤ ∫ |X / E|X||^p`. -/
private lemma normalized_moment_compare_twoSidedExp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hXm : AEMeasurable X P)
    (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      (∀ p : ℝ, (-1 < p ∧ p < 0) ∨ 1 ≤ p →
        (measureLpNorm (P.map X) p / measureLpNorm (P.map X) 1) ^ p ≤
          ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t) ∧
      (∀ p : ℝ, 0 < p ∧ p ≤ 1 →
        ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t ≤
          (measureLpNorm (P.map X) p / measureLpNorm (P.map X) 1) ^ p) := by
  obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hIoi, habs⟩, _⟩ := existsUnique_twoSidedExp_params hXm hX hmean
  have hM_pos : 0 < ∫ ω, |X ω| ∂P := integral_abs_pos_of_isLogConcave hXm hX hmean
  have hab_pos : 0 < a + b := by
    obtain ⟨f, hf_cent, hf_lc, _, hmap⟩ := exists_openSupportDensity_of_isLogConcave hXm hX hmean
    have habs_f : ∫ x, |x| ∂twoSidedExpMeasure a b = ∫ x, |x| * f x := by
      rw [habs, ← integral_map hXm measurable_abs_real_rh.aestronglyMeasurable, hmap,
        integral_withDensity_ofReal hf_lc.isProbabilityDensity.integrable.aemeasurable
          (ae_of_all volume hf_lc.isProbabilityDensity.nonneg)]
      exact integral_congr_ae (ae_of_all volume fun x ↦ by simp [smul_eq_mul, mul_comm])
    exact twoSidedExpMeasure_pos_sum ha hb (density_firstMoment_pos hf_cent hf_lc) habs_f
  obtain ⟨t, ht, ht_eq⟩ := normTwoSidedExpMeasure_ratio_eq_of_params ha hb hab_pos
  have hlc_ab : IsLogConcaveMeasure (twoSidedExpMeasure a b) := by
    have hlc_d := isLogConcaveDensity_twoSidedExpPDFReal ha hb hab_pos
    have hm := hlc_d.isLogConcaveMeasure_withDensity
    rwa [← funext (twoSidedExpPDF_eq_ofReal a b),
      ← twoSidedExpMeasure_eq_withDensity ha hb hab_pos] at hm
  have hmean_ab : ∫ x, x ∂twoSidedExpMeasure a b = 0 := integral_id_twoSidedExpMeasure a b
  have hrhs_eq : ∀ {p : ℝ}, p ≠ 0 →
      ∫ x, |x / ∫ y, |y| ∂twoSidedExpMeasure a b| ^ p ∂twoSidedExpMeasure a b =
        ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t := fun {p} hp ↦ by
    have h := integral_abs_rpow_normalized_eq (X := fun x : ℝ ↦ x) aemeasurable_id
      (by simpa using hlc_ab) (by simpa using hmean_ab) hp
    simp only [Measure.map_id'] at h
    rw [h, ht_eq p, measureLpNorm_of_ne_zero _ hp,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp, Real.rpow_one]
  -- Helper: split `∫ |Y|^p` into `Ioi 0` and `Iio 0` parts and apply `lm:reduction` to each half
  have hsplit_apply : ∀ {p : ℝ} {s : ℝ} (hp_gt : -1 < p) (hp_ne : p ≠ 0)
      (hconv : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ s * x ^ p)),
      s * (measureLpNorm (P.map X) p / measureLpNorm (P.map X) 1) ^ p ≤
        s * ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t := by
    intro p s hp_gt hp_ne hconv
    let ψ_pos : ℝ → ℝ := fun x ↦ if 0 < x then s * x ^ p else 0
    let ψ_neg : ℝ → ℝ := fun x ↦ if x < 0 then s * (-x) ^ p else 0
    have hψp_conv : ConvexOn ℝ (Ioi 0) ψ_pos :=
      hconv.congr fun x hx ↦ (ite_eq_left hx).symm
    have hψp_zero : ∀ x ≤ 0, ψ_pos x = 0 := fun x hx ↦ ite_eq_right (not_lt.mpr hx)
    have hψp_meas : Measurable ψ_pos :=
      Measurable.ite measurableSet_Ioi (measurable_const.mul (measurable_id.pow_const p))
        measurable_const
    have hψn_conv : ConvexOn ℝ (Iio 0) ψ_neg := by
      have h1 : Iio (0 : ℝ) = (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Ioi 0 := by ext x; simp
      have h2 := hconv.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      rw [← h1] at h2
      exact h2.congr fun x hx ↦ by
        simp only [Function.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, ψ_neg]
        exact (ite_eq_left hx).symm
    have hψn_zero : ∀ x ≥ 0, ψ_neg x = 0 := fun x hx ↦ ite_eq_right (not_lt.mpr hx)
    have hψn_meas : Measurable ψ_neg :=
      Measurable.ite measurableSet_Iio
        (measurable_const.mul (measurable_neg.pow_const p)) measurable_const
    have hInt_X_all : Integrable (fun ω ↦ |X ω / ∫ ω', |X ω'| ∂P| ^ p) P := by
      have h1 := integrable_abs_rpow_of_isLogConcave hXm hX hmean hp_gt
      have hfn : (fun ω ↦ |X ω / ∫ ω', |X ω'| ∂P| ^ p) =
          fun ω ↦ (∫ ω', |X ω'| ∂P) ^ (-p) * |X ω| ^ p := by
        ext ω
        rw [abs_div, abs_of_pos hM_pos, Real.div_rpow (abs_nonneg _) hM_pos.le,
          Real.rpow_neg hM_pos.le, div_eq_inv_mul]
      rw [hfn]
      exact h1.const_mul _
    have hInt_ab_all : Integrable
        (fun x ↦ |x / ∫ y, |y| ∂twoSidedExpMeasure a b| ^ p) (twoSidedExpMeasure a b) := by
      have h1 := integrable_abs_rpow_of_isLogConcave aemeasurable_id
        (by simpa using hlc_ab) (by simpa using hmean_ab) hp_gt
      have hM_ab_pos : 0 < ∫ y, |y| ∂twoSidedExpMeasure a b := habs.symm ▸ hM_pos
      have hfn : (fun x ↦ |x / ∫ y, |y| ∂twoSidedExpMeasure a b| ^ p) =
          fun x ↦ (∫ y, |y| ∂twoSidedExpMeasure a b) ^ (-p) * |x| ^ p := by
        ext x
        rw [abs_div, abs_of_pos hM_ab_pos, Real.div_rpow (abs_nonneg _) hM_ab_pos.le,
          Real.rpow_neg hM_ab_pos.le, div_eq_inv_mul]
      rw [hfn]
      exact h1.const_mul _
    have hInt_pX : Integrable (fun ω ↦ ψ_pos (X ω / ∫ ω', |X ω'| ∂P)) P := by
      refine (hInt_X_all.const_mul |s|).mono'
        (hψp_meas.comp_aemeasurable (hXm.div_const _)).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      dsimp only [ψ_pos]
      split_ifs with h
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h.le p),
          abs_of_pos h]
      · rw [norm_zero]
        exact mul_nonneg (abs_nonneg s) (Real.rpow_nonneg (abs_nonneg _) p)
    have hInt_nX : Integrable (fun ω ↦ ψ_neg (X ω / ∫ ω', |X ω'| ∂P)) P := by
      refine (hInt_X_all.const_mul |s|).mono'
        (hψn_meas.comp_aemeasurable (hXm.div_const _)).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      dsimp only [ψ_neg]
      split_ifs with h
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr h).le p),
          abs_of_neg h]
      · rw [norm_zero]
        exact mul_nonneg (abs_nonneg s) (Real.rpow_nonneg (abs_nonneg _) p)
    have hInt_pab : Integrable
        (fun x ↦ ψ_pos (x / ∫ y, |y| ∂twoSidedExpMeasure a b)) (twoSidedExpMeasure a b) := by
      refine (hInt_ab_all.const_mul |s|).mono'
        (hψp_meas.comp (measurable_id.div_const _)).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      dsimp only [ψ_pos]
      split_ifs with h
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h.le p), abs_of_pos h]
      · rw [norm_zero]
        exact mul_nonneg (abs_nonneg s) (Real.rpow_nonneg (abs_nonneg _) p)
    have hInt_nab : Integrable
        (fun x ↦ ψ_neg (x / ∫ y, |y| ∂twoSidedExpMeasure a b)) (twoSidedExpMeasure a b) := by
      refine (hInt_ab_all.const_mul |s|).mono'
        (hψn_meas.comp (measurable_id.div_const _)).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      dsimp only [ψ_neg]
      split_ifs with h
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr h).le p),
          abs_of_neg h]
      · rw [norm_zero]
        exact mul_nonneg (abs_nonneg s) (Real.rpow_nonneg (abs_nonneg _) p)
    have hle_pos := integral_convex_Ioi_le_twoSidedExp hXm hX hmean ha hb hIoi habs
      hψp_conv hψp_zero hInt_pX hInt_pab
    have hle_neg := integral_convex_Iio_le_twoSidedExp hXm hX hmean ha hb hIoi habs
      hψn_conv hψn_zero hInt_nX hInt_nab
    have hsum_fn : ∀ u : ℝ, ψ_pos u + ψ_neg u = s * |u| ^ p := fun u ↦ by
      dsimp only [ψ_pos, ψ_neg]
      rcases lt_trichotomy u 0 with hlt | rfl | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt, zero_add, abs_of_neg hlt]
      · rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), add_zero, abs_zero,
          Real.zero_rpow hp_ne, mul_zero]
      · rw [ite_eq_left hgt, ite_eq_right (not_lt.mpr hgt.le), add_zero, abs_of_pos hgt]
    have hLHS : (∫ ω, ψ_pos (X ω / ∫ ω', |X ω'| ∂P) ∂P) +
        (∫ ω, ψ_neg (X ω / ∫ ω', |X ω'| ∂P) ∂P) =
        s * (measureLpNorm (P.map X) p / measureLpNorm (P.map X) 1) ^ p := by
      rw [← integral_add hInt_pX hInt_nX]
      simp_rw [hsum_fn]
      rw [integral_const_mul, integral_abs_rpow_normalized_eq hXm hX hmean hp_ne]
    have hRHS : (∫ x, ψ_pos (x / ∫ y, |y| ∂twoSidedExpMeasure a b) ∂twoSidedExpMeasure a b) +
        (∫ x, ψ_neg (x / ∫ y, |y| ∂twoSidedExpMeasure a b) ∂twoSidedExpMeasure a b) =
        s * ∫ x, |x| ^ p ∂normTwoSidedExpMeasure t := by
      rw [← integral_add hInt_pab hInt_nab]
      simp_rw [hsum_fn]
      rw [integral_const_mul, hrhs_eq hp_ne]
    linarith
  refine ⟨t, ht, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨hp1, hp0⟩ | hp1
    · have hconv : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ (1 : ℝ) * x ^ p) := by
        have h := (convexOn_rpow_neg (q := -p) (by linarith))
        simpa [neg_neg] using h
      simpa using hsplit_apply hp1 hp0.ne hconv
    · have hconv : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ (1 : ℝ) * x ^ p) := by
        simpa using (convexOn_rpow hp1).subset Ioi_subset_Ici_self (convex_Ioi 0)
      simpa using hsplit_apply (by linarith) (by linarith) hconv
  · intro p ⟨hp0, hp1⟩
    have hconv : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ (-1 : ℝ) * x ^ p) := by
      have hc := (Real.concaveOn_rpow hp0.le hp1).subset Ioi_subset_Ici_self (convex_Ioi 0)
      have hc' : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ -(x ^ p)) := hc.neg
      exact hc'.congr fun x _ ↦ by ring
    have h := hsplit_apply (by linarith) hp0.ne' hconv
    linarith

/-! ### Section 3: Main Reverse Hölder Inequalities (`thm:Lp-L1`, `cor:Lp-Lq`, `thm:Lp-L2`) -/

private lemma tendsto_measureLpNorm_nhdsWithin_zero_of_isLogConcave {μ : Measure ℝ}
    (hμ : IsLogConcaveMeasure μ) (hmean : ∫ x, x ∂μ = 0) :
    Tendsto (fun p : ℝ ↦ measureLpNorm μ p) (𝓝[>] 0) (𝓝 (measureLpNorm μ 0)) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨f, _, hf_lc, _, hmap⟩ := exists_openSupportDensity_of_isLogConcave aemeasurable_id
    (by simpa using hμ) (by simpa using hmean)
  rw [Measure.map_id] at hmap
  have h0 : μ {0} = 0 := by
    rw [hmap, withDensity_apply _ (measurableSet_singleton (0 : ℝ))]
    simp
  have hae0 : ∀ᵐ x ∂μ, x ≠ 0 := compl_mem_ae_iff.mpr h0
  have hint_rpow : ∀ {r : ℝ}, -1 < r → Integrable (fun x : ℝ ↦ |x| ^ r) μ := fun {r} hr ↦
    integrable_abs_rpow_of_isLogConcave aemeasurable_id (by simpa using hμ)
      (by simpa using hmean) hr
  have hb_int : Integrable (fun x : ℝ ↦
      4 * (|x| ^ (-3 / 4 : ℝ) + |x| ^ (-1 / 4 : ℝ) + |x| ^ (1 / 4 : ℝ) + |x| ^ (3 / 4 : ℝ))) μ :=
    (((hint_rpow (by norm_num)).add (hint_rpow (by norm_num))).add
      (hint_rpow (by norm_num))).add (hint_rpow (by norm_num)) |>.const_mul 4
  have habs_bound : ∀ {u p : ℝ}, 0 < u → p ∈ Icc (-1 / 2 : ℝ) (1 / 2) →
      u ^ p * |Real.log u| ≤
        4 * (u ^ (-3 / 4 : ℝ) + u ^ (-1 / 4 : ℝ) + u ^ (1 / 4 : ℝ) + u ^ (3 / 4 : ℝ)) := by
    intro u p hu hp
    have hpow : u ^ p ≤ u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ) := by
      rcases le_or_gt 1 u with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_le h1 hp.2).trans
          (le_add_of_nonneg_left (Real.rpow_pos_of_pos hu _).le)
      · exact (Real.rpow_le_rpow_of_exponent_ge hu h1.le hp.1).trans
          (le_add_of_nonneg_right (Real.rpow_pos_of_pos hu _).le)
    have habslog : |Real.log u| ≤ 4 * (u ^ (-1 / 4 : ℝ) + u ^ (1 / 4 : ℝ)) := by
      rcases le_or_gt 1 u with h1 | h1
      · rw [abs_of_nonneg (Real.log_nonneg h1)]
        have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (1 / 4 : ℝ))
        rw [Real.log_rpow hu] at hlog
        have hpos : 0 < u ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hu _
        linarith
      · rw [abs_of_neg (Real.log_neg hu h1)]
        have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (-1 / 4 : ℝ))
        rw [Real.log_rpow hu] at hlog
        have hpos : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu _
        linarith
    have hmul : u ^ p * |Real.log u| ≤
        (u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ)) * (4 * (u ^ (-1 / 4 : ℝ) + u ^ (1 / 4 : ℝ))) :=
      mul_le_mul hpow habslog (abs_nonneg _)
        (add_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hu _)).le
    have hr1 : u ^ (-1 / 2 : ℝ) * u ^ (-1 / 4 : ℝ) = u ^ (-3 / 4 : ℝ) := by
      rw [← Real.rpow_add hu]; norm_num
    have hr2 : u ^ (-1 / 2 : ℝ) * u ^ (1 / 4 : ℝ) = u ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_add hu]; norm_num
    have hr3 : u ^ (1 / 2 : ℝ) * u ^ (-1 / 4 : ℝ) = u ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hu]; norm_num
    have hr4 : u ^ (1 / 2 : ℝ) * u ^ (1 / 4 : ℝ) = u ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hu]; norm_num
    calc u ^ p * |Real.log u|
        ≤ (u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ)) * (4 * (u ^ (-1 / 4 : ℝ) + u ^ (1 / 4 : ℝ))) := hmul
      _ = 4 * (u ^ (-1 / 2 : ℝ) * u ^ (-1 / 4 : ℝ) + u ^ (-1 / 2 : ℝ) * u ^ (1 / 4 : ℝ) +
            u ^ (1 / 2 : ℝ) * u ^ (-1 / 4 : ℝ) + u ^ (1 / 2 : ℝ) * u ^ (1 / 4 : ℝ)) := by ring
      _ = 4 * (u ^ (-3 / 4 : ℝ) + u ^ (-1 / 4 : ℝ) + u ^ (1 / 4 : ℝ) + u ^ (3 / 4 : ℝ)) := by
          rw [hr1, hr2, hr3, hr4]
  have hd_pair := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun p x : ℝ ↦ |x| ^ p) (F' := fun p x : ℝ ↦ |x| ^ p * Real.log |x|) (x₀ := (0 : ℝ))
    (s := Metric.ball (0 : ℝ) (1 / 2)) (Metric.ball_mem_nhds 0 (by norm_num))
    (Eventually.of_forall fun p ↦ (continuous_abs.measurable.pow_const p).aestronglyMeasurable)
    (by simp)
    (((continuous_abs.measurable.pow_const 0).mul
      continuous_abs.measurable.log).aestronglyMeasurable)
    (by
      filter_upwards [hae0] with x hx p hp
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hp
      have hx_pos : 0 < |x| := abs_pos.mpr hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos p)]
      exact habs_bound hx_pos ⟨by linarith [hp.1], by linarith [hp.2]⟩)
    hb_int
    (by
      filter_upwards [hae0] with x hx p _
      have hx_pos : 0 < |x| := abs_pos.mpr hx
      have hfn : (fun q : ℝ ↦ |x| ^ q) = fun q : ℝ ↦ Real.exp (q * Real.log |x|) := by
        ext q
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      rw [hfn]
      have hd_in : HasDerivAt (fun q : ℝ ↦ q * Real.log |x|) (Real.log |x|) p := by
        simpa using (hasDerivAt_id' p).mul_const (Real.log |x|)
      have hd_exp : HasDerivAt (fun q : ℝ ↦ Real.exp (q * Real.log |x|))
          (Real.exp (p * Real.log |x|) * Real.log |x|) p := hd_in.exp
      refine hd_exp.congr_deriv ?_
      rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log |x|) p])
  have hd1 : HasDerivAt (fun p : ℝ ↦ ∫ x, |x| ^ p ∂μ) (∫ x, Real.log |x| ∂μ) 0 := by
    simpa using hd_pair.2
  have hI0 : ∫ x, |x| ^ (0 : ℝ) ∂μ = 1 := by simp
  have hlog : HasDerivAt (fun p : ℝ ↦ Real.log (∫ x, |x| ^ p ∂μ)) (∫ x, Real.log |x| ∂μ) 0 := by
    simpa [hI0] using hd1.log (by rw [hI0]; exact one_ne_zero)
  have htend_log : Tendsto (fun p : ℝ ↦ (1 / p) * Real.log (∫ x, |x| ^ p ∂μ))
      (𝓝[>] 0) (𝓝 (∫ x, Real.log |x| ∂μ)) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun y hy h0 ↦ by
      rw [mem_singleton_iff.mp h0] at hy; exact lt_irrefl 0 hy
    have ht0 := (hasDerivAt_iff_tendsto_slope_zero.mp hlog).mono_left (nhdsWithin_mono 0 hsub)
    exact ht0.congr fun p ↦ by simp [smul_eq_mul, one_div]
  have htend_exp : Tendsto (fun p : ℝ ↦ Real.exp ((1 / p) * Real.log (∫ x, |x| ^ p ∂μ)))
      (𝓝[>] 0) (𝓝 (Real.exp (∫ x, Real.log |x| ∂μ))) :=
    (Real.continuous_exp.tendsto _).comp htend_log
  rw [measureLpNorm_zero]
  refine htend_exp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
  have hpos : 0 < ∫ x, |x| ^ p ∂μ := by
    have hsupp : Function.support (fun x : ℝ ↦ |x| ^ p) =ᵐ[μ] univ := by
      filter_upwards [hae0] with x hx
      simp [Function.mem_support, (Real.rpow_pos_of_pos (abs_pos.mpr hx) p).ne']
    exact (integral_pos_iff_support_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (hint_rpow (by linarith [hp.1]))).mpr (by rw [measure_congr hsupp, measure_univ]; norm_num)
  rw [measureLpNorm_of_ne_zero _ hp.1.ne', Real.rpow_def_of_pos hpos, mul_comm]

/-- Theorem `thm:Lp-L1` (sub-unit regime `-1 < p ≤ 1`): for every centered log-concave random
variable `X`, `expLpConst p * ‖X‖_1 ≤ ‖X‖_p`. -/
theorem reverseHolder_Lp_L1_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0)
    {p : ℝ} (hp : p ∈ Ioc (-1 : ℝ) 1) :
    expLpConst p * measureLpNorm (P.map X) 1 ≤ measureLpNorm (P.map X) p := by
  have hM_pos : 0 < measureLpNorm (P.map X) 1 := by
    rw [measureLpNorm_of_ne_zero _ one_ne_zero, integral_map hXm (by fun_prop)]
    simpa using integral_abs_pos_of_isLogConcave hXm hX hmean
  obtain ⟨t, ht, hle_neg_ge, hge_sub⟩ := normalized_moment_compare_twoSidedExp hXm hX hmean
  have hdiv_le : ∀ {q : ℝ}, q ∈ Ioc (-1 : ℝ) 1 → q ≠ 0 →
      expLpConst q ≤ measureLpNorm (P.map X) q / measureLpNorm (P.map X) 1 := by
    intro q hq hq0
    have hEt_ge := expLpConst_le_measureLpNorm_of_le_one ht hq
    have hEt_pos : 0 < measureLpNorm (normTwoSidedExpMeasure t) q :=
      (expLpConst_pos hq.1).trans_le hEt_ge
    have hEt_int_pos : 0 < ∫ x, |x| ^ q ∂normTwoSidedExpMeasure t := by
      rw [measureLpNorm_of_ne_zero _ hq0] at hEt_pos
      by_contra! hle
      have h0 : ∫ x, |x| ^ q ∂normTwoSidedExpMeasure t = 0 :=
        le_antisymm hle (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      rw [h0, Real.zero_rpow (one_div_ne_zero hq0)] at hEt_pos
      exact lt_irrefl 0 hEt_pos
    rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
    · have hmom := hle_neg_ge q (Or.inl ⟨hq.1, hq_neg⟩)
      have hX_pos : 0 < measureLpNorm (P.map X) q / measureLpNorm (P.map X) 1 := by
        have hq_int_pos : 0 < ∫ ω, |X ω| ^ q ∂P := by
          obtain ⟨f, _, hf_lc, _, hmap⟩ :=
            exists_openSupportDensity_of_isLogConcave hXm hX hmean
          have h0 : (P.map X) {0} = 0 := by
            rw [hmap, withDensity_apply _ (measurableSet_singleton (0 : ℝ))]; simp
          have hae0 : ∀ᵐ x ∂(P.map X), x ≠ 0 := compl_mem_ae_iff.mpr h0
          have _ : IsProbabilityMeasure (P.map X) := hX.isProbabilityMeasure
          have hmean_map : ∫ x, x ∂(P.map X) = 0 := by
            rw [integral_map hXm (by fun_prop)]
            exact hmean
          have hint_q : Integrable (fun x : ℝ ↦ |x| ^ q) (P.map X) :=
            integrable_abs_rpow_of_isLogConcave (X := fun x : ℝ ↦ x) aemeasurable_id
              (by simpa using hX) hmean_map hq.1
          have hsupp : Function.support (fun x : ℝ ↦ |x| ^ q) =ᵐ[P.map X] univ := by
            filter_upwards [hae0] with x hx
            simp [Function.mem_support, (Real.rpow_pos_of_pos (abs_pos.mpr hx) q).ne']
          have hpos_map : 0 < ∫ x, |x| ^ q ∂(P.map X) :=
            (integral_pos_iff_support_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              hint_q).mpr (by rw [measure_congr hsupp, measure_univ]; norm_num)
          rwa [integral_map hXm
            (measurable_abs_real_rh.pow_const q).aestronglyMeasurable] at hpos_map
        refine div_pos ?_ hM_pos
        rw [measureLpNorm_of_ne_zero _ hq0,
          integral_map hXm (measurable_abs_real_rh.pow_const q).aestronglyMeasurable]
        exact Real.rpow_pos_of_pos hq_int_pos _
      have hpow_ge : measureLpNorm (normTwoSidedExpMeasure t) q ≤
          measureLpNorm (P.map X) q / measureLpNorm (P.map X) 1 := by
        rw [measureLpNorm_of_ne_zero _ hq0]
        have h : (∫ x, |x| ^ q ∂normTwoSidedExpMeasure t) ^ (1 / q) ≤
            ((measureLpNorm (P.map X) q / measureLpNorm (P.map X) 1) ^ q) ^ (1 / q) :=
          (Real.rpow_le_rpow_iff_of_neg hEt_int_pos (Real.rpow_pos_of_pos hX_pos q)
            (one_div_neg.mpr hq_neg)).mpr hmom
        rwa [← Real.rpow_mul hX_pos.le, mul_one_div_cancel hq0, Real.rpow_one] at h
      exact hEt_ge.trans hpow_ge
    · have hmom := hge_sub q ⟨hq_pos, hq.2⟩
      have hpow_ge : measureLpNorm (normTwoSidedExpMeasure t) q ≤
          measureLpNorm (P.map X) q / measureLpNorm (P.map X) 1 := by
        rw [measureLpNorm_of_ne_zero _ hq0]
        have h := Real.rpow_le_rpow hEt_int_pos.le hmom (one_div_pos.mpr hq_pos).le
        have hdiv_nn : 0 ≤ measureLpNorm (P.map X) q / measureLpNorm (P.map X) 1 := by
          refine div_nonneg ?_ hM_pos.le
          rw [measureLpNorm_of_ne_zero _ hq0]
          exact Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
        rwa [← Real.rpow_mul hdiv_nn, mul_one_div_cancel hq0, Real.rpow_one] at h
      exact hEt_ge.trans hpow_ge
  rcases eq_or_ne p 0 with rfl | hp0
  · have htend_lhs : Tendsto (fun q : ℝ ↦ expLpConst q * measureLpNorm (P.map X) 1)
        (𝓝[>] 0) (𝓝 (expLpConst 0 * measureLpNorm (P.map X) 1)) := by
      have h1 : Tendsto (fun q : ℝ ↦ measureLpNorm (normTwoSidedExpMeasure 1) q)
          (𝓝[>] 0) (𝓝 (measureLpNorm (normTwoSidedExpMeasure 1) 0)) := by
        have hlc1 : IsLogConcaveMeasure (normTwoSidedExpMeasure 1) := by
          have hlc_d := isLogConcaveDensity_twoSidedExpPDFReal zero_le_one zero_le_one
            (by norm_num)
          have hm := hlc_d.isLogConcaveMeasure_withDensity
          rw [← funext (twoSidedExpPDF_eq_ofReal 1 1),
            ← twoSidedExpMeasure_eq_withDensity zero_le_one zero_le_one (by norm_num),
            twoSidedExpMeasure_self one_pos, ← normTwoSidedExpMeasure_one] at hm
          exact hm
        exact tendsto_measureLpNorm_nhdsWithin_zero_of_isLogConcave hlc1
          (integral_id_normTwoSidedExpMeasure 1)
      rw [measureLpNorm_normTwoSidedExpMeasure_one (by norm_num : (-1 : ℝ) < 0)] at h1
      have h1' : Tendsto expLpConst (𝓝[>] 0) (𝓝 (expLpConst 0)) :=
        h1.congr' (eventually_nhdsWithin_of_forall fun q (hq : 0 < q) ↦
          measureLpNorm_normTwoSidedExpMeasure_one (by linarith))
      exact h1'.mul_const _
    have hmean_map : ∫ x, x ∂(P.map X) = 0 := by
      rw [integral_map hXm (by fun_prop)]
      exact hmean
    have htend_rhs : Tendsto (fun q : ℝ ↦ measureLpNorm (P.map X) q)
        (𝓝[>] 0) (𝓝 (measureLpNorm (P.map X) 0)) :=
      tendsto_measureLpNorm_nhdsWithin_zero_of_isLogConcave hX hmean_map
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
    exact (le_div_iff₀ hM_pos).mp (hdiv_le ⟨by linarith [hq.1], hq.2.le⟩ hq.1.ne')
  · exact (le_div_iff₀ hM_pos).mp (hdiv_le hp hp0)

/-- Theorem `thm:Lp-L1` (super-unit regime `1 ≤ p`): for every centered log-concave random
variable `X`, `‖X‖_p ≤ twoSidedExpOptConst p * ‖X‖_1`. -/
theorem reverseHolder_Lp_L1_ge_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0)
    {p : ℝ} (hp : 1 ≤ p) :
    measureLpNorm (P.map X) p ≤ twoSidedExpOptConst p * measureLpNorm (P.map X) 1 := by
  have hp_pos : 0 < p := by linarith
  have hM_pos : 0 < measureLpNorm (P.map X) 1 := by
    rw [measureLpNorm_of_ne_zero _ one_ne_zero, integral_map hXm (by fun_prop)]
    simpa using integral_abs_pos_of_isLogConcave hXm hX hmean
  obtain ⟨t, ht, hle_neg_ge, _⟩ := normalized_moment_compare_twoSidedExp hXm hX hmean
  have hmom := hle_neg_ge p (Or.inr hp)
  have hdiv_nn : 0 ≤ measureLpNorm (P.map X) p / measureLpNorm (P.map X) 1 := by
    refine div_nonneg ?_ hM_pos.le
    rw [measureLpNorm_of_ne_zero _ hp_pos.ne']
    exact Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hle_Et : measureLpNorm (P.map X) p / measureLpNorm (P.map X) 1 ≤
      measureLpNorm (normTwoSidedExpMeasure t) p := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hdiv_nn p) hmom (one_div_pos.mpr hp_pos).le
    rw [← Real.rpow_mul hdiv_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      ← measureLpNorm_of_ne_zero (normTwoSidedExpMeasure t) hp_pos.ne'] at h
    exact h
  exact (div_le_iff₀ hM_pos).mp (hle_Et.trans (measureLpNorm_le_twoSidedExpOptConst ht hp))

/-- Sharpness of Theorem `thm:Lp-L1` for `-1 < p ≤ 1`: attained by `laplaceMeasure 0 1`. -/
theorem reverseHolder_Lp_L1_le_one_sharp {p : ℝ} (hp : p ∈ Ioc (-1 : ℝ) 1) :
    expLpConst p * measureLpNorm (laplaceMeasure 0 1) 1 = measureLpNorm (laplaceMeasure 0 1) p := by
  rw [← normTwoSidedExpMeasure_one, measureLpNorm_normTwoSidedExpMeasure_one hp.1,
    measureLpNorm_normTwoSidedExpMeasure_one_one, mul_one]

/-- Sharpness of Theorem `thm:Lp-L1` for `1 ≤ p ≤ p₀`: attained by `laplaceMeasure 0 1` with
constant `twoSidedExpOptConst p = expLpConst p`. -/
theorem reverseHolder_Lp_L1_ge_one_sharp_le {p : ℝ}
    (hp : p ∈ Icc (1 : ℝ) twoSidedExpPhaseTransition) :
    measureLpNorm (laplaceMeasure 0 1) p =
      twoSidedExpOptConst p * measureLpNorm (laplaceMeasure 0 1) 1 ∧
      twoSidedExpOptConst p = expLpConst p := by
  have h1 := twoSidedExpOptConst_eq_expLpConst hp
  refine ⟨?_, h1⟩
  rw [h1, ← normTwoSidedExpMeasure_one,
    measureLpNorm_normTwoSidedExpMeasure_one (by linarith [hp.1]),
    measureLpNorm_normTwoSidedExpMeasure_one_one, mul_one]

/-- Sharpness of Theorem `thm:Lp-L1` for `p₀ ≤ p`: attained by `normTwoSidedExpMeasure 0`
(scaled `E - 1`) with constant `twoSidedExpOptConst p = ‖bar E_0‖_p`. -/
theorem reverseHolder_Lp_L1_ge_one_sharp_ge {p : ℝ}
    (hp : twoSidedExpPhaseTransition ≤ p) :
    measureLpNorm (normTwoSidedExpMeasure 0) p =
      twoSidedExpOptConst p * measureLpNorm (normTwoSidedExpMeasure 0) 1 ∧
      twoSidedExpOptConst p = measureLpNorm (normTwoSidedExpMeasure 0) p := by
  have h1 := twoSidedExpOptConst_eq_zero_norm hp
  refine ⟨?_, h1⟩
  have hnorm1 : measureLpNorm (normTwoSidedExpMeasure 0) 1 = 1 := by
    rw [measureLpNorm_of_ne_zero _ one_ne_zero]
    simp [integral_abs_normTwoSidedExpMeasure (left_mem_Icc.mpr zero_le_one)]
  rw [h1, hnorm1, mul_one]

/-- Corollary `cor:Lp-Lq` (`simplex-slicing.tex`, lines 191–197): for every centered log-concave
random variable `X` and all `-1 < p ≤ 1 ≤ q ≤ p₀`,
`‖X‖_q / expLpConst q ≤ ‖X‖_p / expLpConst p`. -/
theorem reverseHolder_Lp_Lq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0)
    {p q : ℝ} (hp : p ∈ Ioc (-1 : ℝ) 1) (hq : q ∈ Icc (1 : ℝ) twoSidedExpPhaseTransition) :
    measureLpNorm (P.map X) q / expLpConst q ≤ measureLpNorm (P.map X) p / expLpConst p := by
  have hcp_pos : 0 < expLpConst p := expLpConst_pos hp.1
  have hcq_pos : 0 < expLpConst q := expLpConst_pos (by linarith [hq.1])
  have h1 := reverseHolder_Lp_L1_le_one hXm hX hmean hp
  have h2 := reverseHolder_Lp_L1_ge_one hXm hX hmean hq.1
  rw [twoSidedExpOptConst_eq_expLpConst hq] at h2
  calc measureLpNorm (P.map X) q / expLpConst q
      ≤ measureLpNorm (P.map X) 1 := (div_le_iff₀ hcq_pos).mpr (by linarith)
    _ ≤ measureLpNorm (P.map X) p / expLpConst p := (le_div_iff₀ hcp_pos).mpr (by linarith)

/-- Sharpness of Corollary `cor:Lp-Lq`: attained by `laplaceMeasure 0 1`. -/
theorem reverseHolder_Lp_Lq_sharp {p q : ℝ} (hp : p ∈ Ioc (-1 : ℝ) 1)
    (hq : q ∈ Icc (1 : ℝ) twoSidedExpPhaseTransition) :
    measureLpNorm (laplaceMeasure 0 1) q / expLpConst q =
      measureLpNorm (laplaceMeasure 0 1) p / expLpConst p := by
  have hcp : expLpConst p ≠ 0 := (expLpConst_pos hp.1).ne'
  have hcq : expLpConst q ≠ 0 := (expLpConst_pos (by linarith [hq.1])).ne'
  rw [← normTwoSidedExpMeasure_one, measureLpNorm_normTwoSidedExpMeasure_one hp.1,
    measureLpNorm_normTwoSidedExpMeasure_one (by linarith [hq.1]),
    div_self hcq, div_self hcp]

/-- Theorem `thm:Lp-L2` (`simplex-slicing.tex`, lines 173–179): for every centered log-concave
random variable `X` and all `-1 < p ≤ 1`,
`(expLpConst p / Real.sqrt 2) * ‖X‖_2 ≤ ‖X‖_p`. -/
theorem reverseHolder_Lp_L2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0)
    {p : ℝ} (hp : p ∈ Ioc (-1 : ℝ) 1) :
    (expLpConst p / Real.sqrt 2) * measureLpNorm (P.map X) 2 ≤ measureLpNorm (P.map X) p := by
  have h2_mem : (2 : ℝ) ∈ Icc (1 : ℝ) twoSidedExpPhaseTransition :=
    ⟨by norm_num, by linarith [twoSidedExpPhaseTransition_mem_Ioo.1]⟩
  have hcor := reverseHolder_Lp_Lq hXm hX hmean hp h2_mem
  have hexp2 : expLpConst 2 = Real.sqrt 2 := by
    rw [← measureLpNorm_normTwoSidedExpMeasure_one (by norm_num : (-1 : ℝ) < 2),
      measureLpNorm_normTwoSidedExpMeasure_one_two]
  rw [hexp2] at hcor
  have hcp_pos : 0 < expLpConst p := expLpConst_pos hp.1
  have hmul := mul_le_mul_of_nonneg_left hcor hcp_pos.le
  rw [mul_div_cancel₀ _ hcp_pos.ne'] at hmul
  linarith [show expLpConst p * (measureLpNorm (P.map X) 2 / Real.sqrt 2) =
      expLpConst p / Real.sqrt 2 * measureLpNorm (P.map X) 2 by ring]

/-- Sharpness of Theorem `thm:Lp-L2`: attained by `laplaceMeasure 0 1`. -/
theorem reverseHolder_Lp_L2_sharp {p : ℝ} (hp : p ∈ Ioc (-1 : ℝ) 1) :
    (expLpConst p / Real.sqrt 2) * measureLpNorm (laplaceMeasure 0 1) 2 =
      measureLpNorm (laplaceMeasure 0 1) p := by
  rw [← normTwoSidedExpMeasure_one, measureLpNorm_normTwoSidedExpMeasure_one hp.1,
    measureLpNorm_normTwoSidedExpMeasure_one_two,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']

/-! ### Section 4: Negative-Moment Bound and Origin Density `f(0) ≤ 1 / √2` -/

/-- Negative-moment bound (`simplex-slicing.tex`, lines 206–210): for any centered log-concave
density `f` of unit variance (`∫ x^2 f(x) dx = 1`) and any `-1 < p < 0`,
`∫ |x|^p * f(x) dx ≤ 2 ^ (-p / 2) * Real.Gamma (p + 1)`. -/
theorem negative_moment_le_of_centered_logConcave_unit_var {f : ℝ → ℝ}
    (hcent : IsCenteredDensity f) (hlc : IsLogConcaveDensity f)
    (hvar : ∫ x, x ^ 2 * f x = 1) {p : ℝ} (hp : p ∈ Ioo (-1 : ℝ) 0) :
    ∫ x, |x| ^ p * f x ≤ (2 : ℝ) ^ (-p / 2) * Real.Gamma (p + 1) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hμ_lc : IsLogConcaveMeasure μ := hlc.isLogConcaveMeasure_withDensity
  have hf_aem : AEMeasurable f volume := hlc.isProbabilityDensity.integrable.aemeasurable
  have hf_nn : ∀ x, 0 ≤ f x := hlc.isProbabilityDensity.nonneg
  have hmean : ∫ x, x ∂μ = 0 := by
    rw [integral_withDensity_ofReal hf_aem (ae_of_all volume hf_nn)]
    simpa [InformationTheory.densityFirstMoment_def] using hcent.densityFirstMoment_eq_zero
  have hL2 : measureLpNorm μ 2 = 1 := by
    rw [measureLpNorm_of_ne_zero _ (by norm_num),
      integral_withDensity_ofReal hf_aem (ae_of_all volume hf_nn)]
    have hfn : (fun x : ℝ ↦ f x • |x| ^ (2 : ℝ)) = fun x : ℝ ↦ x ^ 2 * f x := by
      ext x
      rw [smul_eq_mul, Real.rpow_two, sq_abs, mul_comm]
    rw [hfn, hvar, Real.one_rpow]
  have hLp_eq : measureLpNorm μ p = (∫ x, |x| ^ p * f x) ^ (1 / p) := by
    rw [measureLpNorm_of_ne_zero _ hp.2.ne,
      integral_withDensity_ofReal hf_aem (ae_of_all volume hf_nn)]
    congr 1
    refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have hthm := reverseHolder_Lp_L2 (P := μ) (X := id) aemeasurable_id
    (by simpa using hμ_lc) (by simpa using hmean) ⟨hp.1, by linarith [hp.2]⟩
  simp only [Measure.map_id, hL2, mul_one, hLp_eq, expLpConst_of_ne_zero hp.2.ne] at hthm
  have hcp_pos : 0 < Real.Gamma (p + 1) ^ (1 / p) / Real.sqrt 2 :=
    div_pos (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith [hp.1])) _)
      (Real.sqrt_pos.mpr zero_lt_two)
  have hint_pos : 0 < ∫ x, |x| ^ p * f x := by
    have hpos_lp : 0 < (∫ x, |x| ^ p * f x) ^ (1 / p) := hcp_pos.trans_le hthm
    by_contra! hle
    have h0 : ∫ x, |x| ^ p * f x = 0 :=
      le_antisymm hle
        (integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg x) p) (hf_nn x))
    rw [h0, Real.zero_rpow (one_div_ne_zero hp.2.ne)] at hpos_lp
    exact lt_irrefl 0 hpos_lp
  have hpow : ((∫ x, |x| ^ p * f x) ^ (1 / p)) ^ p ≤
      (Real.Gamma (p + 1) ^ (1 / p) / Real.sqrt 2) ^ p :=
    (Real.rpow_le_rpow_iff_of_neg
      (Real.rpow_pos_of_pos hint_pos (1 / p)) hcp_pos hp.2).mpr hthm
  rw [← Real.rpow_mul hint_pos.le, one_div_mul_cancel hp.2.ne, Real.rpow_one,
    Real.div_rpow (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith [hp.1])) _).le
      (Real.sqrt_pos.mpr zero_lt_two).le,
    ← Real.rpow_mul (Real.Gamma_pos_of_pos (by linarith [hp.1])).le,
    one_div_mul_cancel hp.2.ne, Real.rpow_one, Real.sqrt_eq_rpow,
    ← Real.rpow_mul zero_le_two, div_eq_inv_mul, ← Real.rpow_neg zero_le_two] at hpow
  have hexp : -(1 / 2 * p) = -p / 2 := by ring
  rwa [hexp] at hpow

/-- Origin density upper bound via negative-moment limit (`simplex-slicing.tex`, lines 210–214):
for every centered log-concave density `f` of unit variance,
`openSupportDensity f 0 ≤ 1 / Real.sqrt 2`. -/
theorem origin_density_le_inv_sqrt_two {f : ℝ → ℝ}
    (hcent : IsCenteredDensity f) (hlc : IsLogConcaveDensity f)
    (hvar : ∫ x, x ^ 2 * f x = 1) :
    openSupportDensity f 0 ≤ 1 / Real.sqrt 2 := by
  let f₀ := openSupportDensity f
  have hf₀_cent := isCenteredDensity_openSupportDensity hcent hlc
  have hf₀_lc := isLogConcaveDensity_openSupportDensity hlc
  have hf₀_var : ∫ x, x ^ 2 * f₀ x = 1 := by
    rw [← hvar]
    exact integral_congr_ae ((openSupportDensity_ae_eq hlc).mono fun x hx ↦ by simp [f₀, hx])
  have hf₀_cont0 : ContinuousAt f₀ 0 :=
    continuousAt_openSupportDensity hlc (hlc.zero_mem_interior_support_of_isCentered hcent)
  have hlhs_tend := tendsto_negative_moment_at_zero_of_continuous_density
    hf₀_lc.isProbabilityDensity.integrable hf₀_cont0
  have hrhs_tend : Tendsto
      (fun p : ℝ ↦ (1 + p) / 2 * ((2 : ℝ) ^ (-p / 2) * Real.Gamma (p + 1)))
      (𝓝[>] (-1)) (𝓝 (1 / Real.sqrt 2)) := by
    have hfn : ∀ᶠ p : ℝ in 𝓝[>] (-1),
        (1 + p) / 2 * ((2 : ℝ) ^ (-p / 2) * Real.Gamma (p + 1)) =
          (2 : ℝ) ^ (-p / 2) * Real.Gamma (p + 2) / 2 := by
      filter_upwards [self_mem_nhdsWithin] with p (hp : -1 < p)
      have hp1 : p + 1 ≠ 0 := by linarith
      have hgam := Real.Gamma_add_one hp1
      have h2 : p + 1 + 1 = p + 2 := by ring
      rw [h2] at hgam
      rw [hgam]
      ring
    have hcont : ContinuousAt (fun p : ℝ ↦ (2 : ℝ) ^ (-p / 2) * Real.Gamma (p + 2) / 2) (-1) := by
      have hc1 : ContinuousAt (fun p : ℝ ↦ (2 : ℝ) ^ (-p / 2)) (-1) :=
        ContinuousAt.rpow continuousAt_const (continuousAt_id.neg.div_const 2) (Or.inl two_ne_zero)
      have hne_neg_nat : ∀ m : ℕ, ((-1 : ℝ) + 2) ≠ -(m : ℝ) := fun m hm ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hg_cont : ContinuousAt Real.Gamma ((-1 : ℝ) + 2) :=
        (Real.differentiableAt_Gamma hne_neg_nat).continuousAt
      have hadd_cont : ContinuousAt (fun p : ℝ ↦ p + 2) (-1) :=
        continuousAt_id.add continuousAt_const
      have hc2 : ContinuousAt (fun p : ℝ ↦ Real.Gamma (p + 2)) (-1) :=
        ContinuousAt.comp (g := Real.Gamma) (f := fun p : ℝ ↦ p + 2) hg_cont hadd_cont
      exact (hc1.mul hc2).div_const 2
    have hval : (2 : ℝ) ^ (-(-1 : ℝ) / 2) * Real.Gamma ((-1 : ℝ) + 2) / 2 = 1 / Real.sqrt 2 := by
      have hg1 : Real.Gamma ((-1 : ℝ) + 2) = 1 := by
        rw [show ((-1 : ℝ) + 2) = 1 by norm_num, Real.Gamma_one]
      have h2s : (2 : ℝ) ^ (-(-1 : ℝ) / 2) = Real.sqrt 2 := by
        rw [show (-(-1 : ℝ) / 2) = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
      rw [hg1, h2s, mul_one]
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hs]
      rw [Real.sq_sqrt zero_le_two]
    have ht1 : Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ (-p / 2) * Real.Gamma (p + 2) / 2)
        (𝓝[>] (-1)) (𝓝 (1 / Real.sqrt 2)) := by
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact ht1.congr' (hfn.mono fun _ h ↦ h.symm)
  refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with p hp
  exact mul_le_mul_of_nonneg_left
    (negative_moment_le_of_centered_logConcave_unit_var hf₀_cent hf₀_lc hf₀_var hp)
    (by linarith [hp.1])

/-- Direct Section 2.3 proof of `f(0) ≤ 1 / √2` from Fradelizi's convex bound (`cor:Fra`,
`simplex-slicing.tex`, lines 511–519): taking `φ(x) = x^2` yields
`1 = ∫ x^2 f(x) dx ≤ ∫ x^2 * f(0) * e^{-2 f(0) |x|} dx = 1 / (2 * f(0)^2)`. -/
theorem origin_density_le_inv_sqrt_two_of_fradelizi {f : ℝ → ℝ}
    (hcent : IsCenteredDensity f) (hlc : IsLogConcaveDensity f)
    (hvar : ∫ x, x ^ 2 * f x = 1) :
    openSupportDensity f 0 ≤ 1 / Real.sqrt 2 := by
  let f₀ := openSupportDensity f
  have hf₀0_pos : 0 < f₀ 0 := openSupportDensity_pos_at_zero hcent hlc
  have hconv_sq : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2) :=
    even_two.convexOn_pow (𝕜 := ℝ)
  have hInt_exp : ∀ c : ℝ, c > 0 → Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-c * |x|)) := by
    intro c hc
    have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-c * |x|)) (Ioi 0) := by
      have hg := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3)
      have hind := (integrable_indicator_iff measurableSet_Ioi).mpr hg
      have hcomp := (hind.comp_mul_left' hc.ne').const_mul (c ^ (-2 : ℤ))
      have hIoi' : IntegrableOn
          (fun x : ℝ ↦ c ^ (-2 : ℤ) * (Real.exp (-(c * x)) * (c * x) ^ ((3 : ℝ) - 1)))
          (Ioi 0) := by
        refine (integrable_indicator_iff measurableSet_Ioi).mp
          (hcomp.congr (.of_forall fun x ↦ ?_))
        by_cases hx : 0 < x
        · have hcx : 0 < c * x := mul_pos hc hx
          simp [hx, hcx]
        · have hcx : ¬ (0 < c * x) := fun h ↦ hx ((mul_pos_iff_of_pos_left hc).mp h)
          simp [hx, hcx]
      refine hIoi'.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [abs_of_pos hx, show ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        zpow_neg, zpow_two, mul_pow]
      have hc0 : c ≠ 0 := hc.ne'
      field_simp [hc0]
    have hIic : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-c * |x|)) (Iic 0) := by
      rw [integrableOn_congr_set_ae (Iio_ae_eq_Iic (μ := volume)).symm]
      have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (f := fun x : ℝ ↦ x ^ 2 * Real.exp (-c * |x|)) (s := Ioi 0)
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      have h2 := hmp.mpr hIoi
      rw [hpre] at h2
      exact h2.congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Iio
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  have hInt_f : Integrable (fun x : ℝ ↦ x ^ 2 * f x) := by
    by_contra h
    rw [integral_undef h] at hvar
    norm_num at hvar
  have hInt_sym : Integrable (fun x : ℝ ↦ x ^ 2 * (f₀ 0 * Real.exp (-2 * f₀ 0 * |x|))) :=
    ((hInt_exp (2 * f₀ 0) (by positivity)).const_mul (f₀ 0)).congr
      (.of_forall fun x ↦ by dsimp only; ring)
  have hfra := integral_convex_le_symmetricExp_openSupport hcent hlc hconv_sq hInt_f hInt_sym
  have hsym_eval : ∫ x : ℝ, x ^ 2 * (f₀ 0 * Real.exp (-2 * f₀ 0 * |x|)) =
      1 / (2 * (f₀ 0) ^ 2) := by
    set c := 2 * f₀ 0
    have hc : 0 < c := by positivity
    have hfn : (fun x : ℝ ↦ x ^ 2 * (f₀ 0 * Real.exp (-2 * f₀ 0 * |x|))) =
        fun x : ℝ ↦ f₀ 0 * (x ^ 2 * Real.exp (-c * |x|)) := by
      ext x; dsimp only [c]; ring_nf
    have hIoi_val : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-c * |x|) = 2 / c ^ 3 := by
      have hcongr : EqOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-c * |x|))
          (fun x : ℝ ↦ x ^ ((3 : ℝ) - 1) * Real.exp (-(c * x))) (Ioi 0) := by
        intro x (hx : 0 < x)
        dsimp only
        rw [abs_of_pos hx, show ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring_nf
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hc,
        show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
        show (((2 : ℕ) : ℝ) + 1) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num [Nat.factorial]
      ring
    have hIic_val : ∫ x in Iic (0 : ℝ), x ^ 2 * Real.exp (-c * |x|) = 2 / c ^ 3 := by
      rw [setIntegral_congr_set (Iio_ae_eq_Iic (μ := volume)).symm]
      have h := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun x : ℝ ↦ x ^ 2 * Real.exp (-c * |x|)) (Ioi 0)
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      rw [hpre] at h
      have hcongr : ∫ x in Iio (0 : ℝ), x ^ 2 * Real.exp (-c * |x|) =
          ∫ x in Iio (0 : ℝ), (-x) ^ 2 * Real.exp (-c * |-x|) :=
        setIntegral_congr_fun measurableSet_Iio fun x _ ↦ by simp [abs_neg]
      rw [hcongr, h, hIoi_val]
    have hsplit_int : ∫ x : ℝ, x ^ 2 * Real.exp (-c * |x|) =
        (∫ x in Iic (0 : ℝ), x ^ 2 * Real.exp (-c * |x|)) +
        (∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-c * |x|)) := by
      rw [← compl_Iic, integral_add_compl measurableSet_Iic (hInt_exp c hc)]
    rw [hfn, integral_const_mul, hsplit_int, hIic_val, hIoi_val]
    dsimp only [c]
    field_simp [hf₀0_pos.ne']
    ring
  rw [hvar, hsym_eval] at hfra
  have hsq : (f₀ 0) ^ 2 ≤ 1 / 2 := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (f₀ 0) ^ 2)).mp hfra
    linarith
  have hsqrt_le := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hf₀0_pos.le, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt_le
  exact hsqrt_le

end Papers.arxiv_2505_00944
