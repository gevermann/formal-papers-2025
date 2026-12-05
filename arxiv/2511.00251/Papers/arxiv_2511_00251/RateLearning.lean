module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Pascal Schröter, "Learning
   and Leveraging Anisotropy Parameters in ANOVA Approximation", arXiv:2511.00251,
   https://arxiv.org/abs/2511.00251, DOI: https://doi.org/10.1007/s00041-026-10256-0. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00251.Defs
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Smoothness Parameter Learning via Weighted Log-Log Least Squares (`arXiv:2511.00251`)

This module formalizes Section 3 (Part 2: Theorem `\label{learrates}`) of Felix Bartel and
Pascal Schröter, *Learning and Leveraging Anisotropy Parameters in ANOVA Approximation*
(`arXiv:2511.00251`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* Probability normalization (`sum_harmonicWeight_eq_one`), strict positivity (`harmonicWeight_pos`),
  and strictly positive weighted log-variance (`harmonicLogVar_pos`) for the harmonic weights
  `ω_i = 1 / (H_n i)` on `{1, …, n}`.
* Global weighted least-squares optimality (`weightedLogLogFit_minimizes`) of `(D, t)` for the
  objective `∑_{i=1}^n ω_i (log y_i - (log D - 2 t log i))^2`.
* Integral comparison bounds (`sum_log_div_le_integral_bound` and
  `integral_bound_le_sum_log_sq_div`) for `∑_{i=1}^n (log i) / i` and `∑_{i=1}^n (log i)^2 / i`.
* Theorem `\label{learrates}` (`weighted_log_log_fit_error_bounds`): error bounds for `|t - s|`
  and `log D` when `y_i ∈ [C₁ i^{-2s}, C₂ i^{-2s}]` for `i = 1, …, n` with `n ≥ 3`.

## Main declarations

* `Papers.arxiv_2511_00251.sum_harmonicWeight_eq_one`
* `Papers.arxiv_2511_00251.harmonicWeight_pos`
* `Papers.arxiv_2511_00251.harmonicLogVar_pos`
* `Papers.arxiv_2511_00251.weightedLogLogFit_minimizes`
* `Papers.arxiv_2511_00251.sum_log_div_le_integral_bound`
* `Papers.arxiv_2511_00251.integral_bound_le_sum_log_sq_div`
* `Papers.arxiv_2511_00251.weighted_log_log_fit_error_bounds`

## Source correspondence

* `main.tex`, Section 3:
  - Weighted least-squares derivation (lines 1741–1747): `sum_harmonicWeight_eq_one`,
    `harmonicWeight_pos`, `harmonicLogVar_pos`, `weightedLogLogFit_minimizes`.
  - Equation `\eqref{eq:overkill1}` (lines 1764–1768): `sum_log_div_le_integral_bound`.
  - Equation `\eqref{eq:overkill2}` (lines 1770–1776): `integral_bound_le_sum_log_sq_div`.
  - Theorem `\label{learrates}` (lines 1720–1739): `weighted_log_log_fit_error_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_00251

open Finset

/-! ### 1. Harmonic Probability Weights and Weighted Least-Squares Optimality -/

private lemma harmonic_cast_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (harmonic n : ℝ) := by
  have h1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 1 by omega)
  exact lt_of_lt_of_le (Real.log_pos h1) (log_add_one_le_harmonic n)

/-- The harmonic weights `ω_i = 1 / (H_n · i)` sum to `1` over `i ∈ {1, …, n}` for `n ≥ 1`. -/
theorem sum_harmonicWeight_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Icc 1 n, harmonicWeight n i = 1 := by
  simp_rw [harmonicWeight_def, one_div, mul_inv]
  rw [← mul_sum]
  have hsum : (∑ i ∈ Icc 1 n, (i : ℝ)⁻¹) = (harmonic n : ℝ) := by
    have hq := congrArg (fun q : ℚ => (q : ℝ)) (harmonic_eq_sum_Icc (n := n))
    push_cast at hq
    exact hq.symm
  rw [hsum]
  exact inv_mul_cancel₀ (ne_of_gt (harmonic_cast_pos hn))

/-- Each harmonic weight `ω_i = 1 / (H_n · i)` is strictly positive for `i ∈ {1, …, n}`. -/
theorem harmonicWeight_pos {n i : ℕ} (hn : 1 ≤ n) (hi : i ∈ Icc 1 n) :
    0 < harmonicWeight n i := by
  rw [harmonicWeight_def]
  have hipos : 0 < (i : ℝ) := by
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    exact_mod_cast (show 0 < i by omega)
  exact div_pos zero_lt_one (mul_pos (harmonic_cast_pos hn) hipos)

/-- The harmonic-weighted variance of `log i` on `{1, …, n}` is strictly positive for `n ≥ 2`. -/
theorem harmonicLogVar_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i ^ 2) -
      (∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  set μ : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i
  have hvar :
      ∑ i ∈ Icc 1 n, harmonicWeight n i * (Real.log i - μ) ^ 2 =
        (∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i ^ 2) - μ ^ 2 := by
    have hexp :
        ∀ i ∈ Icc 1 n,
          harmonicWeight n i * (Real.log i - μ) ^ 2 =
            harmonicWeight n i * Real.log i ^ 2 -
              2 * μ * (harmonicWeight n i * Real.log i) +
              μ ^ 2 * harmonicWeight n i := by
      intro i _
      ring
    rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_harmonicWeight_eq_one hn1]
    change (∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = _
    ring
  rw [← hvar]
  refine sum_pos' (fun i hi => mul_nonneg (le_of_lt (harmonicWeight_pos hn1 hi)) (sq_nonneg _)) ?_
  by_cases hμ : μ = 0
  · refine ⟨2, mem_Icc.mpr ⟨by omega, hn⟩, ?_⟩
    have hlog2 : 0 < Real.log (2 : ℕ) := by
      norm_num
      exact Real.log_pos one_lt_two
    rw [hμ, sub_zero]
    exact mul_pos (harmonicWeight_pos hn1 (mem_Icc.mpr ⟨by omega, hn⟩)) (sq_pos_of_pos hlog2)
  · refine ⟨1, mem_Icc.mpr ⟨le_rfl, hn1⟩, ?_⟩
    have hsq : 0 < (Real.log (1 : ℕ) - μ) ^ 2 := by
      simp only [Nat.cast_one, Real.log_one, zero_sub]
      exact sq_pos_of_ne_zero (neg_ne_zero.mpr hμ)
    exact mul_pos (harmonicWeight_pos hn1 (mem_Icc.mpr ⟨le_rfl, hn1⟩)) hsq

/-- Global optimality of `(D, t) = weightedLogLogFit n y` for the harmonic-weighted log-log
linear least-squares objective (Theorem `\label{learrates}`, lines 1741–1747). -/
theorem weightedLogLogFit_minimizes {n : ℕ} (hn : 2 ≤ n) {y : ℕ → ℝ}
    (_hy : ∀ i ∈ Icc 1 n, 0 < y i) (a b : ℝ) :
    0 < (weightedLogLogFit n y).1 ∧
      ∑ i ∈ Icc 1 n,
          harmonicWeight n i *
            (Real.log (y i) -
              (Real.log (weightedLogLogFit n y).1 +
                (-2 * (weightedLogLogFit n y).2) * Real.log i)) ^ 2 ≤
        ∑ i ∈ Icc 1 n,
          harmonicWeight n i * (Real.log (y i) - (a + b * Real.log i)) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hdenom_pos := harmonicLogVar_pos hn
  have hdenom_ne :
      (∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i ^ 2) -
        (∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i) ^ 2 ≠ 0 := ne_of_gt hdenom_pos
  rw [weightedLogLogFit_def]
  dsimp only
  refine ⟨Real.exp_pos _, ?_⟩
  set s1 : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i
  set s2 : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i ^ 2
  set sy : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log (y i)
  set sxy : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i * Real.log (y i)
  set denom : ℝ := s2 - s1 ^ 2
  set a₀ : ℝ := (s2 * sy - sxy * s1) / denom
  set b₀ : ℝ := (sxy - s1 * sy) / denom
  have ha₀_eq : Real.log (Real.exp a₀) = a₀ := Real.log_exp a₀
  have hb₀_eq : -2 * (-b₀ / 2) = b₀ := by ring
  rw [ha₀_eq, hb₀_eq]
  have hnorm1 : a₀ + b₀ * s1 = sy := by
    dsimp only [a₀, b₀]
    calc
      (s2 * sy - sxy * s1) / denom + (sxy - s1 * sy) / denom * s1
          = (denom * sy) / denom := by dsimp only [denom]; ring
      _ = sy := mul_div_cancel_left₀ sy hdenom_ne
  have hnorm2 : a₀ * s1 + b₀ * s2 = sxy := by
    dsimp only [a₀, b₀]
    calc
      (s2 * sy - sxy * s1) / denom * s1 + (sxy - s1 * sy) / denom * s2
          = (denom * sxy) / denom := by dsimp only [denom]; ring
      _ = sxy := mul_div_cancel_left₀ sxy hdenom_ne
  have hr1 :
      ∑ i ∈ Icc 1 n, harmonicWeight n i * (Real.log (y i) - (a₀ + b₀ * Real.log i)) = 0 := by
    have hsplit :
        ∀ i ∈ Icc 1 n,
          harmonicWeight n i * (Real.log (y i) - (a₀ + b₀ * Real.log i)) =
            harmonicWeight n i * Real.log (y i) - a₀ * harmonicWeight n i -
              b₀ * (harmonicWeight n i * Real.log i) := by
      intro i _; ring
    rw [sum_congr rfl hsplit, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_harmonicWeight_eq_one hn1]
    change sy - a₀ * 1 - b₀ * s1 = 0
    linarith
  have hr2 :
      ∑ i ∈ Icc 1 n,
        harmonicWeight n i * Real.log i * (Real.log (y i) - (a₀ + b₀ * Real.log i)) = 0 := by
    have hsplit :
        ∀ i ∈ Icc 1 n,
          harmonicWeight n i * Real.log i * (Real.log (y i) - (a₀ + b₀ * Real.log i)) =
            harmonicWeight n i * Real.log i * Real.log (y i) -
              a₀ * (harmonicWeight n i * Real.log i) -
              b₀ * (harmonicWeight n i * Real.log i ^ 2) := by
      intro i _; ring
    rw [sum_congr rfl hsplit, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    change sxy - a₀ * s1 - b₀ * s2 = 0
    linarith
  have hquad :
      ∑ i ∈ Icc 1 n, harmonicWeight n i * (Real.log (y i) - (a + b * Real.log i)) ^ 2 =
        (∑ i ∈ Icc 1 n, harmonicWeight n i * (Real.log (y i) - (a₀ + b₀ * Real.log i)) ^ 2) +
          ∑ i ∈ Icc 1 n, harmonicWeight n i * ((a₀ - a) + (b₀ - b) * Real.log i) ^ 2 := by
    have hterm :
        ∀ i ∈ Icc 1 n,
          harmonicWeight n i * (Real.log (y i) - (a + b * Real.log i)) ^ 2 =
            harmonicWeight n i * (Real.log (y i) - (a₀ + b₀ * Real.log i)) ^ 2 +
              2 * (a₀ - a) *
                (harmonicWeight n i * (Real.log (y i) - (a₀ + b₀ * Real.log i))) +
              2 * (b₀ - b) *
                (harmonicWeight n i * Real.log i *
                  (Real.log (y i) - (a₀ + b₀ * Real.log i))) +
              harmonicWeight n i * ((a₀ - a) + (b₀ - b) * Real.log i) ^ 2 := by
      intro i _; ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
      ← mul_sum, hr1, hr2]
    ring
  rw [hquad]
  have hextra_nonneg :
      0 ≤ ∑ i ∈ Icc 1 n, harmonicWeight n i * ((a₀ - a) + (b₀ - b) * Real.log i) ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (le_of_lt (harmonicWeight_pos hn1 hi)) (sq_nonneg _)
  linarith

/-! ### 2. Integral Comparison Inequalities -/

private lemma sum_Icc_one_eq_add_Ico {f : ℕ → ℝ} {k n : ℕ} (_hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Icc 1 n, f i = (∑ i ∈ Icc 1 k, f i) + ∑ i ∈ Ico k n, f (i + 1) := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, sum_Ico_succ_top hkm, add_assoc]

private lemma sum_Icc_one_eq_add_Ico_self {f : ℕ → ℝ} {k n : ℕ} (_hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Icc 1 n, f i = (∑ i ∈ Icc 1 k, f i) + ∑ i ∈ Ico (k + 1) (n + 1), f i := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih,
      sum_Ico_succ_top (by omega : k + 1 ≤ m + 1), add_assoc]

private lemma antitoneOn_log_div_self :
    AntitoneOn (fun x : ℝ => Real.log x / x) (Set.Ici 3) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 3) ?_ ?_ ?_
  · have hne : ∀ x ∈ Set.Ici (3 : ℝ), x ≠ 0 := fun x hx =>
      ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hx)
    exact (Real.continuousOn_log.mono hne).div continuousOn_id hne
  · intro x hx
    rw [interior_Ici] at hx
    have hx3 : (3 : ℝ) < x := hx
    have hx0 : x ≠ 0 := ne_of_gt (by linarith)
    exact ((Real.hasDerivAt_log hx0).div
      (hasDerivAt_id x) hx0).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx3 : (3 : ℝ) < x := hx
    have hxpos : (0 : ℝ) < x := by linarith
    have hx0 : x ≠ 0 := ne_of_gt hxpos
    have hderiv :
        HasDerivAt (fun t : ℝ => Real.log t / t) ((x⁻¹ * x - Real.log x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_log hx0).div (hasDerivAt_id x) hx0
    rw [hderiv.deriv]
    have h1log : 1 ≤ Real.log x := by
      have hexp : Real.exp 1 ≤ x := le_of_lt (lt_trans Real.exp_one_lt_three hx3)
      simpa using Real.log_le_log (Real.exp_pos 1) hexp
    have hnum : x⁻¹ * x - Real.log x * 1 ≤ 0 := by
      rw [inv_mul_cancel₀ hx0]
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg x)

private lemma integral_log_div_self {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, Real.log x / x = Real.log b ^ 2 / 2 - Real.log a ^ 2 / 2 := by
  have hu : ∀ x ∈ Set.uIcc a b, x ≠ 0 := by
    intro x hx
    have hmin : min a b ≤ x := hx.1
    have hmin_pos : 0 < min a b := lt_min ha hb
    exact ne_of_gt (lt_of_lt_of_le hmin_pos hmin)
  have hderiv :
      ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => Real.log t ^ 2 / 2) (Real.log x / x) x := by
    intro x hx
    have hx0 := hu x hx
    have hd := ((Real.hasDerivAt_log hx0).pow 2).div_const 2
    convert hd using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hx0]
  have hint : IntervalIntegrable (fun x : ℝ => Real.log x / x) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (Real.continuousOn_log.mono hu).div continuousOn_id hu
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Equation `\eqref{eq:overkill1}`: upper bound on `∑_{i=1}^n (log i) / i` for `n ≥ 3`. -/
theorem sum_log_div_le_integral_bound {n : ℕ} (hn : 3 ≤ n) :
    ∑ i ∈ Icc 1 n, Real.log i / (i : ℝ) ≤
      Real.log 2 / 2 + Real.log 3 / 3 + Real.log n ^ 2 / 2 - Real.log 3 ^ 2 / 2 := by
  rw [sum_Icc_one_eq_add_Ico (k := 3) (by omega) hn]
  have hhead :
      (∑ i ∈ Icc (1 : ℕ) 3, Real.log i / (i : ℝ)) = Real.log 2 / 2 + Real.log 3 / 3 := by
    rw [sum_Icc_succ_top (by omega : 1 ≤ 3), sum_Icc_succ_top (by omega : 1 ≤ 2), Icc_self,
      sum_singleton]
    norm_num
  have htail :
      (∑ i ∈ Ico 3 n, Real.log ((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) ≤
        ∫ x in (3 : ℝ)..(n : ℝ), Real.log x / x := by
    have hanti : AntitoneOn (fun x : ℝ => Real.log x / x) (Set.Icc (3 : ℝ) (n : ℝ)) :=
      antitoneOn_log_div_self.mono fun _ hx => hx.1
    have hcmp := AntitoneOn.sum_le_integral_Ico (a := 3) (b := n) (by exact_mod_cast hn) hanti
    simpa [Nat.cast_add, Nat.cast_one] using hcmp
  have hint :
      ∫ x in (3 : ℝ)..(n : ℝ), Real.log x / x = Real.log n ^ 2 / 2 - Real.log 3 ^ 2 / 2 :=
    integral_log_div_self (by norm_num) (by exact_mod_cast (show 0 < n by omega))
  rw [hhead]
  linarith

private lemma antitoneOn_log_sq_div_self :
    AntitoneOn (fun x : ℝ => Real.log x ^ 2 / x) (Set.Ici 8) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 8) ?_ ?_ ?_
  · have hne : ∀ x ∈ Set.Ici (8 : ℝ), x ≠ 0 := fun x hx =>
      ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) hx)
    exact ((Real.continuousOn_log.mono hne).pow 2).div continuousOn_id hne
  · intro x hx
    rw [interior_Ici] at hx
    have hx8 : (8 : ℝ) < x := hx
    have hx0 : x ≠ 0 := ne_of_gt (by linarith)
    exact (((Real.hasDerivAt_log hx0).pow 2).div
      (hasDerivAt_id x) hx0).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx8 : (8 : ℝ) < x := hx
    have hxpos : (0 : ℝ) < x := by linarith
    have hx0 : x ≠ 0 := ne_of_gt hxpos
    have hderiv :
        HasDerivAt (fun t : ℝ => Real.log t ^ 2 / t)
          ((((2 : ℕ) * Real.log x ^ 1 * x⁻¹) * x - Real.log x ^ 2 * 1) / x ^ 2) x :=
      (((Real.hasDerivAt_log hx0).pow 2).div (hasDerivAt_id x) hx0)
    rw [hderiv.deriv]
    have h2log : 2 ≤ Real.log x := by
      have hexp2 : Real.exp 2 ≤ x := by
        have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos 1]
      simpa using Real.log_le_log (Real.exp_pos 2) hexp2
    have hlog_nonneg : 0 ≤ Real.log x := by linarith
    have hnum : ((2 : ℕ) * Real.log x ^ 1 * x⁻¹) * x - Real.log x ^ 2 * 1 ≤ 0 := by
      have hsimp : ((2 : ℕ) * Real.log x ^ 1 * x⁻¹) * x - Real.log x ^ 2 * 1 =
          Real.log x * (2 - Real.log x) := by
        simp only [Nat.cast_ofNat, pow_one]
        calc
          2 * Real.log x * x⁻¹ * x - Real.log x ^ 2 * 1
              = 2 * Real.log x * (x⁻¹ * x) - Real.log x ^ 2 := by ring
          _ = 2 * Real.log x * 1 - Real.log x ^ 2 := by rw [inv_mul_cancel₀ hx0]
          _ = Real.log x * (2 - Real.log x) := by ring
      rw [hsimp]
      exact mul_nonpos_of_nonneg_of_nonpos hlog_nonneg (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg x)

private lemma integral_log_sq_div_self {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, Real.log x ^ 2 / x = Real.log b ^ 3 / 3 - Real.log a ^ 3 / 3 := by
  have hu : ∀ x ∈ Set.uIcc a b, x ≠ 0 := by
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le (lt_min ha hb) hx.1)
  have hderiv :
      ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => Real.log t ^ 3 / 3) (Real.log x ^ 2 / x) x := by
    intro x hx
    have hx0 := hu x hx
    have hd := ((Real.hasDerivAt_log hx0).pow 3).div_const 3
    convert hd using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    field_simp [hx0]
  have hint : IntervalIntegrable (fun x : ℝ => Real.log x ^ 2 / x) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((Real.continuousOn_log.mono hu).pow 2).div continuousOn_id hu
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma log_div_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y + (1 - y / x) ≤ Real.log x ∧ Real.log x ≤ Real.log y + (x / y - 1) := by
  have hdiv : Real.log (x / y) = Real.log x - Real.log y := Real.log_div hx.ne' hy.ne'
  have hlo : 1 - y / x ≤ Real.log (x / y) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rwa [inv_div] at h1
  have hhi : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  exact ⟨by linarith, by linarith⟩

private lemma log_seven_bounds :
    1.945909 < Real.log 7 ∧ Real.log 7 < 1.945912 := by
  obtain ⟨h_lo, h_hi⟩ :=
    log_div_bounds (x := (2401 : ℝ)) (y := (2400 : ℝ)) (by norm_num) (by norm_num)
  have h2401 : Real.log 2401 = 4 * Real.log 7 := by
    have : (2401 : ℝ) = (7 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have h2400 : Real.log 2400 = 5 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
    have : (2400 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * 3 * (5 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  rw [h2401, h2400] at h_lo h_hi
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9],
    by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]⟩

private lemma sum_Icc_seven_log_sq_div :
    (∑ i ∈ Icc (1 : ℕ) 7, Real.log i ^ 2 / (i : ℝ)) =
      Real.log 2 ^ 2 / 2 + Real.log 3 ^ 2 / 3 + Real.log 4 ^ 2 / 4 +
        Real.log 5 ^ 2 / 5 + Real.log 6 ^ 2 / 6 + Real.log 7 ^ 2 / 7 := by
  rw [sum_Icc_succ_top (by omega : 1 ≤ 7), sum_Icc_succ_top (by omega : 1 ≤ 6),
    sum_Icc_succ_top (by omega : 1 ≤ 5), sum_Icc_succ_top (by omega : 1 ≤ 4),
    sum_Icc_succ_top (by omega : 1 ≤ 3), sum_Icc_succ_top (by omega : 1 ≤ 2),
    Icc_self, sum_singleton]
  norm_num

private lemma log_small_primes :
    (0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808) ∧
    (1.0986122885 < Real.log 3 ∧ Real.log 3 < 1.0986122888) ∧
    (1.6094379123 < Real.log 5 ∧ Real.log 5 < 1.6094379126) ∧
    (1.945909 < Real.log 7 ∧ Real.log 7 < 1.945912) :=
  ⟨⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩,
   ⟨Real.log_three_gt_d9, Real.log_three_lt_d9⟩,
   ⟨Real.log_five_gt_d9, Real.log_five_lt_d9⟩,
   log_seven_bounds⟩

private lemma log_four_six_eight :
    Real.log 4 = 2 * Real.log 2 ∧
    Real.log 6 = Real.log 2 + Real.log 3 ∧
    Real.log 8 = 3 * Real.log 2 := by
  refine ⟨Real.log_four_eq, ?_, ?_⟩
  · have : (6 : ℝ) = 2 * 3 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  · have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num

/-- Equation `\eqref{eq:overkill2}`: lower bound on `∑_{i=1}^n (log i)^2 / i` for `n ≥ 3`. -/
theorem integral_bound_le_sum_log_sq_div {n : ℕ} (hn : 3 ≤ n) :
    Real.log (n + 1 : ℝ) ^ 3 / 3 - Real.log 8 ^ 3 / 3 +
        ∑ i ∈ Icc (1 : ℕ) 7, Real.log i ^ 2 / (i : ℝ) ≤
      ∑ i ∈ Icc 1 n, Real.log i ^ 2 / (i : ℝ) := by
  by_cases hn8 : 8 ≤ n
  · rw [sum_Icc_one_eq_add_Ico_self (k := 7) (by omega) (by omega : 7 ≤ n)]
    have hint_le :
        ∫ x in (8 : ℝ)..((n + 1 : ℕ) : ℝ), Real.log x ^ 2 / x ≤
          ∑ i ∈ Ico 8 (n + 1), Real.log i ^ 2 / (i : ℝ) := by
      have hanti :
          AntitoneOn (fun x : ℝ => Real.log x ^ 2 / x)
            (Set.Icc (8 : ℝ) ((n + 1 : ℕ) : ℝ)) :=
        antitoneOn_log_sq_div_self.mono fun _ hx => hx.1
      exact AntitoneOn.integral_le_sum_Ico (a := 8) (b := n + 1)
        (by exact_mod_cast (show 8 ≤ n + 1 by omega)) hanti
    have hint_eq :
        ∫ x in (8 : ℝ)..((n + 1 : ℕ) : ℝ), Real.log x ^ 2 / x =
          Real.log (n + 1 : ℝ) ^ 3 / 3 - Real.log 8 ^ 3 / 3 := by
      rw [integral_log_sq_div_self (by norm_num) (by exact_mod_cast (show 0 < n + 1 by omega)),
        Nat.cast_add, Nat.cast_one]
    linarith
  · obtain ⟨hlog4, hlog6, hlog8⟩ := log_four_six_eight
    obtain ⟨⟨hl2_lo, hl2_hi⟩, ⟨hl3_lo, hl3_hi⟩, ⟨hl5_lo, hl5_hi⟩, ⟨hl7_lo, hl7_hi⟩⟩ :=
      log_small_primes
    interval_cases n
    · rw [sum_Icc_seven_log_sq_div]
      have hsum3 :
          (∑ i ∈ Icc (1 : ℕ) 3, Real.log i ^ 2 / (i : ℝ)) =
            Real.log 2 ^ 2 / 2 + Real.log 3 ^ 2 / 3 := by
        rw [sum_Icc_succ_top (by omega : 1 ≤ 3), sum_Icc_succ_top (by omega : 1 ≤ 2),
          Icc_self, sum_singleton]
        norm_num
      norm_num at hsum3 ⊢
      rw [hsum3, hlog4, hlog6, hlog8]
      nlinarith [sq_nonneg (Real.log 2), sq_nonneg (Real.log 3), sq_nonneg (Real.log 5),
        sq_nonneg (Real.log 7)]
    · rw [sum_Icc_seven_log_sq_div]
      have hsum4 :
          (∑ i ∈ Icc (1 : ℕ) 4, Real.log i ^ 2 / (i : ℝ)) =
            Real.log 2 ^ 2 / 2 + Real.log 3 ^ 2 / 3 + Real.log 4 ^ 2 / 4 := by
        rw [sum_Icc_succ_top (by omega : 1 ≤ 4), sum_Icc_succ_top (by omega : 1 ≤ 3),
          sum_Icc_succ_top (by omega : 1 ≤ 2), Icc_self, sum_singleton]
        norm_num
      norm_num at hsum4 ⊢
      rw [hsum4, hlog4, hlog6, hlog8]
      nlinarith [sq_nonneg (Real.log 2), sq_nonneg (Real.log 3), sq_nonneg (Real.log 5),
        sq_nonneg (Real.log 7)]
    · rw [sum_Icc_seven_log_sq_div]
      have hsum5 :
          (∑ i ∈ Icc (1 : ℕ) 5, Real.log i ^ 2 / (i : ℝ)) =
            Real.log 2 ^ 2 / 2 + Real.log 3 ^ 2 / 3 + Real.log 4 ^ 2 / 4 + Real.log 5 ^ 2 / 5 := by
        rw [sum_Icc_succ_top (by omega : 1 ≤ 5), sum_Icc_succ_top (by omega : 1 ≤ 4),
          sum_Icc_succ_top (by omega : 1 ≤ 3), sum_Icc_succ_top (by omega : 1 ≤ 2),
          Icc_self, sum_singleton]
        norm_num
      norm_num at hsum5 ⊢
      rw [hsum5, hlog4, hlog6, hlog8]
      nlinarith [sq_nonneg (Real.log 2), sq_nonneg (Real.log 3), sq_nonneg (Real.log 5),
        sq_nonneg (Real.log 7)]
    · rw [sum_Icc_seven_log_sq_div]
      have hsum6 :
          (∑ i ∈ Icc (1 : ℕ) 6, Real.log i ^ 2 / (i : ℝ)) =
            Real.log 2 ^ 2 / 2 + Real.log 3 ^ 2 / 3 + Real.log 4 ^ 2 / 4 +
              Real.log 5 ^ 2 / 5 + Real.log 6 ^ 2 / 6 := by
        rw [sum_Icc_succ_top (by omega : 1 ≤ 6), sum_Icc_succ_top (by omega : 1 ≤ 5),
          sum_Icc_succ_top (by omega : 1 ≤ 4), sum_Icc_succ_top (by omega : 1 ≤ 3),
          sum_Icc_succ_top (by omega : 1 ≤ 2), Icc_self, sum_singleton]
        norm_num
      norm_num at hsum6 ⊢
      rw [hsum6, hlog4, hlog6, hlog8]
      nlinarith [sq_nonneg (Real.log 2), sq_nonneg (Real.log 3), sq_nonneg (Real.log 5),
        sq_nonneg (Real.log 7)]
    · norm_num

/-! ### 3. Theorem `learrates`: Error Bounds for Weighted Log-Log Smoothness Estimation -/

private def logSumUpper (n : ℕ) : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log n ^ 2 / 2 - Real.log 3 ^ 2 / 2

private def logSqSumLower (n : ℕ) : ℝ :=
  Real.log (n + 1 : ℝ) ^ 3 / 3 - Real.log 8 ^ 3 / 3 +
    ∑ i ∈ Icc (1 : ℕ) 7, Real.log i ^ 2 / (i : ℝ)

private lemma log_prime_table :
    (1.945909 < Real.log 7 ∧ Real.log 7 < 1.945912) ∧
    (2.393 < Real.log 11 ∧ Real.log 11 < 2.403) ∧
    (2.564 < Real.log 13 ∧ Real.log 13 < 2.566) ∧
    (2.831 < Real.log 17 ∧ Real.log 17 < 2.835) ∧
    (2.943 < Real.log 19 ∧ Real.log 19 < 2.946) ∧
    (3.130 < Real.log 23 ∧ Real.log 23 < 3.141) ∧
    (3.366 < Real.log 29 ∧ Real.log 29 < 3.369) := by
  obtain ⟨⟨hl2_lo, hl2_hi⟩, ⟨hl3_lo, hl3_hi⟩, ⟨hl5_lo, hl5_hi⟩, h7⟩ := log_small_primes
  have h11 : 2.393 < Real.log 11 ∧ Real.log 11 < 2.403 := by
    obtain ⟨h_lo, h_hi⟩ :=
      log_div_bounds (x := (121 : ℝ)) (y := (120 : ℝ)) (by norm_num) (by norm_num)
    have h121 : Real.log 121 = 2 * Real.log 11 := by
      have : (121 : ℝ) = (11 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h120 : Real.log 120 = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by
      have : (120 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 3 * 5 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    rw [h121, h120] at h_lo h_hi
    exact ⟨by linarith, by linarith⟩
  have h13 : 2.564 < Real.log 13 ∧ Real.log 13 < 2.566 := by
    obtain ⟨h_lo, h_hi⟩ :=
      log_div_bounds (x := (676 : ℝ)) (y := (675 : ℝ)) (by norm_num) (by norm_num)
    have h676 : Real.log 676 = 2 * Real.log 13 + 2 * Real.log 2 := by
      have : (676 : ℝ) = (13 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    have h675 : Real.log 675 = 3 * Real.log 3 + 2 * Real.log 5 := by
      have : (675 : ℝ) = (3 : ℝ) ^ (3 : ℕ) * (5 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    rw [h676, h675] at h_lo h_hi
    exact ⟨by linarith, by linarith⟩
  have h17 : 2.831 < Real.log 17 ∧ Real.log 17 < 2.835 := by
    obtain ⟨h_lo, h_hi⟩ :=
      log_div_bounds (x := (289 : ℝ)) (y := (288 : ℝ)) (by norm_num) (by norm_num)
    have h289 : Real.log 289 = 2 * Real.log 17 := by
      have : (289 : ℝ) = (17 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h288 : Real.log 288 = 5 * Real.log 2 + 2 * Real.log 3 := by
      have : (288 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * (3 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    rw [h289, h288] at h_lo h_hi
    exact ⟨by linarith, by linarith⟩
  have h19 : 2.943 < Real.log 19 ∧ Real.log 19 < 2.946 := by
    obtain ⟨h_lo, h_hi⟩ :=
      log_div_bounds (x := (361 : ℝ)) (y := (360 : ℝ)) (by norm_num) (by norm_num)
    have h361 : Real.log 361 = 2 * Real.log 19 := by
      have : (361 : ℝ) = (19 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h360 : Real.log 360 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
      have : (360 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (3 : ℝ) ^ (2 : ℕ) * 5 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    rw [h361, h360] at h_lo h_hi
    exact ⟨by linarith, by linarith⟩
  have h23 : 3.130 < Real.log 23 ∧ Real.log 23 < 3.141 := by
    obtain ⟨h_lo, h_hi⟩ :=
      log_div_bounds (x := (529 : ℝ)) (y := (528 : ℝ)) (by norm_num) (by norm_num)
    have h529 : Real.log 529 = 2 * Real.log 23 := by
      have : (529 : ℝ) = (23 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h528 : Real.log 528 = 4 * Real.log 2 + Real.log 3 + Real.log 11 := by
      have : (528 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * 3 * 11 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    rw [h529, h528] at h_lo h_hi
    exact ⟨by linarith [h11.1], by linarith [h11.2]⟩
  have h29 : 3.366 < Real.log 29 ∧ Real.log 29 < 3.369 := by
    obtain ⟨h_lo, h_hi⟩ :=
      log_div_bounds (x := (841 : ℝ)) (y := (840 : ℝ)) (by norm_num) (by norm_num)
    have h841 : Real.log 841 = 2 * Real.log 29 := by
      have : (841 : ℝ) = (29 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    have h840 : Real.log 840 = 3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
      have : (840 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 3 * 5 * 7 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    rw [h841, h840] at h_lo h_hi
    exact ⟨by linarith [h7.1], by linarith [h7.2]⟩
  exact ⟨h7, h11, h13, h17, h19, h23, h29⟩

private def logLowerApprox : ℕ → ℝ
  | 3 => 1.098 | 4 => 1.386 | 5 => 1.609 | 6 => 1.791 | 7 => 1.945 | 8 => 2.079
  | 9 => 2.197 | 10 => 2.302 | 11 => 2.393 | 12 => 2.484 | 13 => 2.564 | 14 => 2.639
  | 15 => 2.708 | 16 => 2.772 | 17 => 2.831 | 18 => 2.890 | 19 => 2.943 | 20 => 2.995
  | 21 => 3.044 | 22 => 3.086 | 23 => 3.130 | 24 => 3.178 | 25 => 3.218 | 26 => 3.257
  | 27 => 3.295 | 28 => 3.332 | 29 => 3.366 | 30 => 3.401 | _ => 0

private def logUpperApprox : ℕ → ℝ
  | 3 => 1.099 | 4 => 1.387 | 5 => 1.610 | 6 => 1.792 | 7 => 1.946 | 8 => 2.080
  | 9 => 2.198 | 10 => 2.303 | 11 => 2.403 | 12 => 2.485 | 13 => 2.566 | 14 => 2.640
  | 15 => 2.709 | 16 => 2.773 | 17 => 2.835 | 18 => 2.891 | 19 => 2.946 | 20 => 2.996
  | 21 => 3.045 | 22 => 3.097 | 23 => 3.141 | 24 => 3.179 | 25 => 3.219 | 26 => 3.260
  | 27 => 3.296 | 28 => 3.333 | 29 => 3.369 | 30 => 3.402 | _ => 0

private lemma log_approx_bounds_le16 {k : ℕ} (hk3 : 3 ≤ k) (hk16 : k ≤ 16) :
    logLowerApprox k ≤ Real.log k ∧ Real.log k ≤ logUpperApprox k := by
  obtain ⟨⟨hl2_lo, hl2_hi⟩, ⟨hl3_lo, hl3_hi⟩, ⟨hl5_lo, hl5_hi⟩, ⟨hl7_lo, hl7_hi⟩⟩ :=
    log_small_primes
  obtain ⟨_, ⟨hl11_lo, hl11_hi⟩, ⟨hl13_lo, hl13_hi⟩, _, _, _, _⟩ := log_prime_table
  obtain ⟨hlog4, hlog6, hlog8⟩ := log_four_six_eight
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    have : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := Real.log_ten_eq
  have hlog12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    have : (12 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog14 : Real.log 14 = Real.log 2 + Real.log 7 := by
    have : (14 : ℝ) = 2 * 7 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  have hlog15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    have : (15 : ℝ) = 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  interval_cases k <;> norm_num [logLowerApprox, logUpperApprox] <;>
    exact ⟨by linarith, by linarith⟩

private lemma log_approx_bounds_ge17 {k : ℕ} (hk17 : 17 ≤ k) (hk30 : k ≤ 30) :
    logLowerApprox k ≤ Real.log k ∧ Real.log k ≤ logUpperApprox k := by
  obtain ⟨⟨hl2_lo, hl2_hi⟩, ⟨hl3_lo, hl3_hi⟩, ⟨hl5_lo, hl5_hi⟩, ⟨hl7_lo, hl7_hi⟩⟩ :=
    log_small_primes
  obtain ⟨_, ⟨hl11_lo, hl11_hi⟩, ⟨hl13_lo, hl13_hi⟩,
    ⟨hl17_lo, hl17_hi⟩, ⟨hl19_lo, hl19_hi⟩, ⟨hl23_lo, hl23_hi⟩, ⟨hl29_lo, hl29_hi⟩⟩ :=
    log_prime_table
  have hlog18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    have : (18 : ℝ) = 2 * (3 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog20 : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by
    have : (20 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog21 : Real.log 21 = Real.log 3 + Real.log 7 := by
    have : (21 : ℝ) = 3 * 7 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  have hlog22 : Real.log 22 = Real.log 2 + Real.log 11 := by
    have : (22 : ℝ) = 2 * 11 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  have hlog24 : Real.log 24 = 3 * Real.log 2 + Real.log 3 := by
    have : (24 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 3 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog25 : Real.log 25 = 2 * Real.log 5 := by
    have : (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have hlog26 : Real.log 26 = Real.log 2 + Real.log 13 := by
    have : (26 : ℝ) = 2 * 13 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  have hlog27 : Real.log 27 = 3 * Real.log 3 := by
    have : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have hlog28 : Real.log 28 = 2 * Real.log 2 + Real.log 7 := by
    have : (28 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 7 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  interval_cases k <;> norm_num [logLowerApprox, logUpperApprox] <;>
    exact ⟨by linarith, by linarith⟩

private lemma log_approx_bounds {k : ℕ} (hk3 : 3 ≤ k) (hk30 : k ≤ 30) :
    logLowerApprox k ≤ Real.log k ∧ Real.log k ≤ logUpperApprox k := by
  by_cases hk16 : k ≤ 16
  · exact log_approx_bounds_le16 hk3 hk16
  · exact log_approx_bounds_ge17 (by omega) hk30

private lemma log_fit_constants_bounds :
    ((0.109 : ℝ) ≤ Real.log 2 / 2 + Real.log 3 / 3 - Real.log 3 ^ 2 / 2 ∧
      Real.log 2 / 2 + Real.log 3 / 3 - Real.log 3 ^ 2 / 2 ≤ (0.11 : ℝ)) ∧
    ((-0.281 : ℝ) ≤ (∑ i ∈ Icc (1 : ℕ) 7, Real.log i ^ 2 / (i : ℝ)) - Real.log 8 ^ 3 / 3 ∧
      (∑ i ∈ Icc (1 : ℕ) 7, Real.log i ^ 2 / (i : ℝ)) - Real.log 8 ^ 3 / 3 ≤ (-0.279 : ℝ)) := by
  obtain ⟨⟨hl2_lo, hl2_hi⟩, ⟨hl3_lo, hl3_hi⟩, ⟨hl5_lo, hl5_hi⟩, ⟨hl7_lo, hl7_hi⟩⟩ :=
    log_small_primes
  obtain ⟨hlog4, hlog6, hlog8⟩ := log_four_six_eight
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [sum_Icc_seven_log_sq_div, hlog4, hlog6, hlog8]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma poly_box_bounds {u v c₁ c₂ u_lo u_hi v_lo v_hi : ℝ}
    (hu_nonneg : 0 ≤ u_lo) (hv_nonneg : 0 ≤ v_lo)
    (hu_lo : u_lo ≤ u) (hu_hi : u ≤ u_hi)
    (hv_lo : v_lo ≤ v) (_hv_hi : v ≤ v_hi)
    (hc₁_lo : 0.109 ≤ c₁) (_hc₁_hi : c₁ ≤ 0.11)
    (hc₂_lo : -0.281 ≤ c₂) (_hc₂_hi : c₂ ≤ -0.279)
    (h1 : 0 < u_lo * (v_lo ^ 3 / 3 - 0.281) - (u_hi ^ 2 / 2 + 0.11) ^ 2)
    (h2 : u_hi ^ 2 * (u_hi ^ 2 / 2 + 0.11) ≤
      8 * (u_lo * (v_lo ^ 3 / 3 - 0.281) - (u_hi ^ 2 / 2 + 0.11) ^ 2))
    (h3 : (u_hi ^ 2 / 2 + 0.11) ^ 2 ≤
      4 * (u_lo * (v_lo ^ 3 / 3 - 0.281) - (u_hi ^ 2 / 2 + 0.11) ^ 2)) :
    0 < u * (v ^ 3 / 3 + c₂) - (u ^ 2 / 2 + c₁) ^ 2 ∧
      u ^ 2 * (u ^ 2 / 2 + c₁) ≤ 8 * (u * (v ^ 3 / 3 + c₂) - (u ^ 2 / 2 + c₁) ^ 2) ∧
      (u ^ 2 / 2 + c₁) ^ 2 ≤ 4 * (u * (v ^ 3 / 3 + c₂) - (u ^ 2 / 2 + c₁) ^ 2) := by
  have hu2_lo : u_lo ^ 2 ≤ u ^ 2 := by nlinarith
  have hu2_hi : u ^ 2 ≤ u_hi ^ 2 := by nlinarith
  have hv2_lo : v_lo ^ 2 ≤ v ^ 2 := by nlinarith
  have hv3_lo : v_lo ^ 3 ≤ v ^ 3 := by nlinarith
  have hU_lo : u_lo ^ 2 / 2 + 0.109 ≤ u ^ 2 / 2 + c₁ := by linarith
  have hU_hi : u ^ 2 / 2 + c₁ ≤ u_hi ^ 2 / 2 + 0.11 := by linarith
  have hU_pos : 0 ≤ u ^ 2 / 2 + c₁ := by nlinarith
  have hUsq_hi : (u ^ 2 / 2 + c₁) ^ 2 ≤ (u_hi ^ 2 / 2 + 0.11) ^ 2 := by nlinarith
  have hL_lo : v_lo ^ 3 / 3 - 0.281 ≤ v ^ 3 / 3 + c₂ := by linarith
  have hL_pos : 0 ≤ v_lo ^ 3 / 3 - 0.281 := by
    have : 0 ≤ (u_hi ^ 2 / 2 + 0.11) ^ 2 := sq_nonneg _
    nlinarith
  have huL_lo : u_lo * (v_lo ^ 3 / 3 - 0.281) ≤ u * (v ^ 3 / 3 + c₂) := by nlinarith
  have htop_hi : u ^ 2 * (u ^ 2 / 2 + c₁) ≤ u_hi ^ 2 * (u_hi ^ 2 / 2 + 0.11) := by nlinarith
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma rational_log_bounds_le29 {n : ℕ} (hn3 : 3 ≤ n) (hn29 : n ≤ 29) :
    0 < Real.log n * logSqSumLower n - logSumUpper n ^ 2 ∧
      Real.log n ^ 2 * logSumUpper n ≤
        8 * (Real.log n * logSqSumLower n - logSumUpper n ^ 2) ∧
      logSumUpper n ^ 2 ≤
        4 * (Real.log n * logSqSumLower n - logSumUpper n ^ 2) := by
  obtain ⟨⟨hc₁_lo, hc₁_hi⟩, ⟨hc₂_lo, hc₂_hi⟩⟩ := log_fit_constants_bounds
  obtain ⟨hu_lo, hu_hi⟩ := log_approx_bounds hn3 (by omega)
  obtain ⟨hv_lo, hv_hi⟩ := log_approx_bounds (by omega : 3 ≤ n + 1) (by omega)
  have hnp1 : Real.log (n + 1 : ℝ) = Real.log ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  set u : ℝ := Real.log n
  set v : ℝ := Real.log ((n + 1 : ℕ) : ℝ)
  set c₁ : ℝ := Real.log 2 / 2 + Real.log 3 / 3 - Real.log 3 ^ 2 / 2
  set c₂ : ℝ := (∑ i ∈ Icc (1 : ℕ) 7, Real.log i ^ 2 / (i : ℝ)) - Real.log 8 ^ 3 / 3
  have hU : logSumUpper n = u ^ 2 / 2 + c₁ := by
    dsimp only [logSumUpper, u, c₁]; ring
  have hL : logSqSumLower n = v ^ 3 / 3 + c₂ := by
    dsimp only [logSqSumLower, v, c₂]; rw [hnp1]; ring
  rw [hU, hL]
  clear_value u v c₁ c₂
  clear hnp1 hU hL
  interval_cases n <;> norm_num [logLowerApprox, logUpperApprox] at hu_lo hu_hi hv_lo hv_hi <;>
    exact poly_box_bounds (by norm_num) (by norm_num) hu_lo hu_hi hv_lo hv_hi
      hc₁_lo hc₁_hi hc₂_lo hc₂_hi (by norm_num) (by norm_num) (by norm_num)

private lemma quartic_poly_bounds {u c₁ c₂ : ℝ} (hu : 3.4 ≤ u)
    (hc₁_lo : 0.109 ≤ c₁) (hc₁_hi : c₁ ≤ 0.11)
    (hc₂_lo : -0.281 ≤ c₂) (_hc₂_hi : c₂ ≤ -0.279) :
    0 < u ^ 4 / 12 - c₁ * u ^ 2 + c₂ * u - c₁ ^ 2 ∧
      u ^ 2 * (u ^ 2 / 2 + c₁) ≤ 8 * (u ^ 4 / 12 - c₁ * u ^ 2 + c₂ * u - c₁ ^ 2) ∧
      (u ^ 2 / 2 + c₁) ^ 2 ≤ 4 * (u ^ 4 / 12 - c₁ * u ^ 2 + c₂ * u - c₁ ^ 2) := by
  have hu2 : (11.56 : ℝ) ≤ u ^ 2 := by nlinarith
  have hu3 : (39.304 : ℝ) ≤ u ^ 3 := by nlinarith
  have hu4 : (133.6336 : ℝ) ≤ u ^ 4 := by nlinarith
  have hc₁_sq : c₁ ^ 2 ≤ (0.0121 : ℝ) := by nlinarith
  have hc₁_u2 : c₁ * u ^ 2 ≤ 0.11 * u ^ 2 := by nlinarith
  have hc₂_u : -0.281 * u ≤ c₂ * u := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private lemma rational_log_bounds_ge30 {n : ℕ} (hn30 : 30 ≤ n) :
    0 < Real.log n * logSqSumLower n - logSumUpper n ^ 2 ∧
      Real.log n ^ 2 * logSumUpper n ≤
        8 * (Real.log n * logSqSumLower n - logSumUpper n ^ 2) ∧
      logSumUpper n ^ 2 ≤
        4 * (Real.log n * logSqSumLower n - logSumUpper n ^ 2) := by
  obtain ⟨⟨hc₁_lo, hc₁_hi⟩, ⟨hc₂_lo, hc₂_hi⟩⟩ := log_fit_constants_bounds
  have hu34 : (3.4 : ℝ) ≤ Real.log n := by
    have h30 : Real.log 30 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn30)
    have h30_lo := (log_approx_bounds (k := 30) (by norm_num) (by norm_num)).1
    norm_num [logLowerApprox] at h30_lo
    linarith
  have hlog_np1 : Real.log n ≤ Real.log (n + 1 : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by linarith)
  set c₂ : ℝ := (∑ i ∈ Icc (1 : ℕ) 7, Real.log i ^ 2 / (i : ℝ)) - Real.log 8 ^ 3 / 3
  have hL2 : Real.log n ^ 3 / 3 + c₂ ≤ logSqSumLower n := by
    dsimp only [logSqSumLower, c₂]
    have hu_nonneg : 0 ≤ Real.log n := by linarith
    have hnp1_nonneg : 0 ≤ Real.log (n + 1 : ℝ) := by linarith
    have hsq : Real.log n ^ 2 ≤ Real.log (n + 1 : ℝ) ^ 2 := by nlinarith
    have hcube : Real.log n ^ 3 ≤ Real.log (n + 1 : ℝ) ^ 3 := by nlinarith
    linarith
  clear_value c₂
  obtain ⟨hp1, hp2, hp3⟩ := quartic_poly_bounds hu34 hc₁_lo hc₁_hi hc₂_lo hc₂_hi
  have hmul :
      Real.log n * (Real.log n ^ 3 / 3 + c₂) ≤ Real.log n * logSqSumLower n :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have hU1 :
      logSumUpper n =
        Real.log n ^ 2 / 2 + (Real.log 2 / 2 + Real.log 3 / 3 - Real.log 3 ^ 2 / 2) := by
    dsimp only [logSumUpper]; ring
  have hpoly_lhs :
      Real.log n * (Real.log n ^ 3 / 3 + c₂) - logSumUpper n ^ 2 =
        Real.log n ^ 4 / 12 -
          (Real.log 2 / 2 + Real.log 3 / 3 - Real.log 3 ^ 2 / 2) * Real.log n ^ 2 +
          c₂ * Real.log n -
          (Real.log 2 / 2 + Real.log 3 / 3 - Real.log 3 ^ 2 / 2) ^ 2 := by
    rw [hU1]; ring
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · rw [hU1]; linarith
  · rw [hU1]; linarith

private lemma harmonic_ratio_bounds {n : ℕ} (hn : 3 ≤ n) :
    let s1 : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i
    let s2 : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i ^ 2
    let denom : ℝ := s2 - s1 ^ 2
    (1 / 2 : ℝ) * (s1 / denom) ≤ 4 / Real.log n ∧ s1 ^ 2 / denom ≤ 4 := by
  have hrat :
      0 < Real.log n * logSqSumLower n - logSumUpper n ^ 2 ∧
        Real.log n ^ 2 * logSumUpper n ≤
          8 * (Real.log n * logSqSumLower n - logSumUpper n ^ 2) ∧
        logSumUpper n ^ 2 ≤
          4 * (Real.log n * logSqSumLower n - logSumUpper n ^ 2) := by
    by_cases hn29 : n ≤ 29
    · exact rational_log_bounds_le29 hn hn29
    · exact rational_log_bounds_ge30 (by omega)
  obtain ⟨hden_lo_pos, hrat1, hrat2⟩ := hrat
  set H : ℝ := (harmonic n : ℝ)
  set S₁ : ℝ := ∑ i ∈ Icc 1 n, Real.log i / (i : ℝ)
  set S₂ : ℝ := ∑ i ∈ Icc 1 n, Real.log i ^ 2 / (i : ℝ)
  have hH_ge_log : Real.log n ≤ H := by
    have hlog_le : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
        (by exact_mod_cast (show n ≤ n + 1 by omega))
    exact le_trans hlog_le (log_add_one_le_harmonic n)
  have hL_pos : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hH_pos : 0 < H := lt_of_lt_of_le hL_pos hH_ge_log
  have hH_ne : H ≠ 0 := ne_of_gt hH_pos
  have hS₁_nonneg : 0 ≤ S₁ :=
    sum_nonneg fun i hi => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hi).1))
      (by exact_mod_cast (show 0 ≤ i by omega))
  have hS₁_le : S₁ ≤ logSumUpper n := sum_log_div_le_integral_bound hn
  have hS₂_ge : logSqSumLower n ≤ S₂ := integral_bound_le_sum_log_sq_div hn
  have hL2_pos : 0 < logSqSumLower n := by
    have h1 : logSumUpper n ^ 2 < Real.log n * logSqSumLower n := by linarith
    have h2 : 0 ≤ logSumUpper n ^ 2 := sq_nonneg _
    nlinarith
  have hS₂_pos : 0 < S₂ := lt_of_lt_of_le hL2_pos hS₂_ge
  have hs1_eq : (∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i) = S₁ / H := by
    dsimp only [S₁, H]
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [harmonicWeight_def]
    ring
  have hs2_eq : (∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i ^ 2) = S₂ / H := by
    dsimp only [S₂, H]
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [harmonicWeight_def]
    ring
  dsimp only
  rw [hs1_eq, hs2_eq]
  have hdenom_eq : S₂ / H - (S₁ / H) ^ 2 = (H * S₂ - S₁ ^ 2) / H ^ 2 := by
    field_simp [hH_ne]
  rw [hdenom_eq]
  have hHS2_ge : Real.log n * logSqSumLower n ≤ H * S₂ := by
    calc
      Real.log n * logSqSumLower n ≤ Real.log n * S₂ :=
        mul_le_mul_of_nonneg_left hS₂_ge (le_of_lt hL_pos)
      _ ≤ H * S₂ := mul_le_mul_of_nonneg_right hH_ge_log (le_of_lt hS₂_pos)
  have hS1sq_le : S₁ ^ 2 ≤ logSumUpper n ^ 2 := by nlinarith
  have hden_ge : Real.log n * logSqSumLower n - logSumUpper n ^ 2 ≤ H * S₂ - S₁ ^ 2 := by
    linarith
  have hHS2_sub_pos : 0 < H * S₂ - S₁ ^ 2 := lt_of_lt_of_le hden_lo_pos hden_ge
  have hHS2_sub_ne : H * S₂ - S₁ ^ 2 ≠ 0 := ne_of_gt hHS2_sub_pos
  have hratio1_eq : (S₁ / H) / ((H * S₂ - S₁ ^ 2) / H ^ 2) = H * S₁ / (H * S₂ - S₁ ^ 2) := by
    field_simp [hH_ne, hHS2_sub_ne]
  have hratio2_eq : (S₁ / H) ^ 2 / ((H * S₂ - S₁ ^ 2) / H ^ 2) = S₁ ^ 2 / (H * S₂ - S₁ ^ 2) := by
    field_simp [hH_ne, hHS2_sub_ne]
  rw [hratio1_eq, hratio2_eq]
  refine ⟨?_, ?_⟩
  · have hbound1 : H * S₁ / (H * S₂ - S₁ ^ 2) ≤ 8 / Real.log n := by
      rw [div_le_div_iff₀ hHS2_sub_pos hL_pos]
      have hU_nonneg : 0 ≤ logSumUpper n := le_trans hS₁_nonneg hS₁_le
      have hinner :
          Real.log n * logSumUpper n ≤ 8 * logSqSumLower n := by
        have hpos_U2 : 0 ≤ 8 * logSumUpper n ^ 2 := by nlinarith
        have hsq_eq :
            Real.log n * (Real.log n * logSumUpper n) = Real.log n ^ 2 * logSumUpper n := by
          ring
        nlinarith [sq_nonneg (Real.log n)]
      have hinner_S : Real.log n * S₁ ≤ 8 * S₂ := by
        have : Real.log n * S₁ ≤ Real.log n * logSumUpper n :=
          mul_le_mul_of_nonneg_left hS₁_le (le_of_lt hL_pos)
        linarith
      have hH_step : H * (Real.log n * S₁) ≤ H * (8 * S₂) :=
        mul_le_mul_of_nonneg_left hinner_S (le_of_lt hH_pos)
      nlinarith
    have hhalf : (1 / 2 : ℝ) * (8 / Real.log n) = 4 / Real.log n := by ring
    linarith
  · rw [div_le_iff₀ hHS2_sub_pos]
    linarith

/-- Theorem `\label{learrates}` (`main.tex:1720-1739`): error bounds for the weighted log-log
linear least-squares smoothness estimator `(D, t) = weightedLogLogFit n y` when `n ≥ 3` and
`C₁ i^{-2s} ≤ y_i ≤ C₂ i^{-2s}` for `i = 1, …, n`. -/
theorem weighted_log_log_fit_error_bounds {C₁ C₂ s : ℝ} {n : ℕ} {y : ℕ → ℝ}
    (hC₁ : 0 < C₁) (_hs : 0 < s) (hn : 3 ≤ n)
    (hy : ∀ i ∈ Icc 1 n, C₁ * (i : ℝ) ^ (-2 * s) ≤ y i ∧ y i ≤ C₂ * (i : ℝ) ^ (-2 * s)) :
    let (D, t) := weightedLogLogFit n y
    |t - s| ≤ 4 * Real.log (C₂ / C₁) / Real.log n ∧
      Real.log C₁ - 4 * Real.log (C₂ / C₁) ≤ Real.log D ∧
      Real.log D ≤ Real.log C₂ + 4 * Real.log (C₂ / C₁) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have h1mem : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, hn1⟩
  have hC₁_le_C₂ : C₁ ≤ C₂ := by
    have h1 := hy 1 h1mem
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
    linarith
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hC₁ hC₁_le_C₂
  have hlog_ratio : Real.log (C₂ / C₁) = Real.log C₂ - Real.log C₁ :=
    Real.log_div hC₂.ne' hC₁.ne'
  have hlog_ratio_nonneg : 0 ≤ Real.log (C₂ / C₁) := by
    linarith [Real.log_le_log hC₁ hC₁_le_C₂]
  have hlogy :
      ∀ i ∈ Icc 1 n,
        Real.log C₁ - 2 * s * Real.log i ≤ Real.log (y i) ∧
          Real.log (y i) ≤ Real.log C₂ - 2 * s * Real.log i := by
    intro i hi
    have hipos : 0 < (i : ℝ) := by
      have : 1 ≤ i := (mem_Icc.mp hi).1
      exact_mod_cast (show 0 < i by omega)
    have hrpow_pos : 0 < (i : ℝ) ^ (-2 * s) := Real.rpow_pos_of_pos hipos (-2 * s)
    obtain ⟨hy_lo, hy_hi⟩ := hy i hi
    have hypos : 0 < y i := lt_of_lt_of_le (mul_pos hC₁ hrpow_pos) hy_lo
    have hlo := Real.log_le_log (mul_pos hC₁ hrpow_pos) hy_lo
    have hhi := Real.log_le_log hypos hy_hi
    rw [Real.log_mul hC₁.ne' hrpow_pos.ne', Real.log_rpow hipos] at hlo
    rw [Real.log_mul hC₂.ne' hrpow_pos.ne', Real.log_rpow hipos] at hhi
    exact ⟨by linarith, by linarith⟩
  have hdenom_pos := harmonicLogVar_pos hn2
  obtain ⟨hrat1, hrat2⟩ := harmonic_ratio_bounds hn
  rw [weightedLogLogFit_def]
  dsimp only
  set s1 : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i
  set s2 : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i ^ 2
  set sy : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log (y i)
  set sxy : ℝ := ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i * Real.log (y i)
  set denom : ℝ := s2 - s1 ^ 2
  have hs1_nonneg : 0 ≤ s1 :=
    sum_nonneg fun i hi =>
      mul_nonneg (le_of_lt (harmonicWeight_pos hn1 hi))
        (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hi).1))
  have hs2_nonneg : 0 ≤ s2 :=
    sum_nonneg fun i hi =>
      mul_nonneg (le_of_lt (harmonicWeight_pos hn1 hi)) (sq_nonneg _)
  have hsy_bounds : Real.log C₁ - 2 * s * s1 ≤ sy ∧ sy ≤ Real.log C₂ - 2 * s * s1 := by
    have hlo :
        (∑ i ∈ Icc 1 n, harmonicWeight n i * (Real.log C₁ - 2 * s * Real.log i)) ≤ sy :=
      sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hlogy i hi).1 (le_of_lt (harmonicWeight_pos hn1 hi))
    have hhi :
        sy ≤ ∑ i ∈ Icc 1 n, harmonicWeight n i * (Real.log C₂ - 2 * s * Real.log i) :=
      sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hlogy i hi).2 (le_of_lt (harmonicWeight_pos hn1 hi))
    have hrew :
        ∀ c : ℝ,
          (∑ i ∈ Icc 1 n, harmonicWeight n i * (c - 2 * s * Real.log i)) = c - 2 * s * s1 := by
      intro c
      have hexp :
          ∀ i ∈ Icc 1 n,
            harmonicWeight n i * (c - 2 * s * Real.log i) =
              c * harmonicWeight n i - 2 * s * (harmonicWeight n i * Real.log i) := by
        intro i _; ring
      rw [sum_congr rfl hexp, sum_sub_distrib, ← mul_sum, ← mul_sum,
        sum_harmonicWeight_eq_one hn1]
      change c * 1 - 2 * s * s1 = c - 2 * s * s1
      ring
    rw [hrew] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hsxy_bounds :
      Real.log C₁ * s1 - 2 * s * s2 ≤ sxy ∧ sxy ≤ Real.log C₂ * s1 - 2 * s * s2 := by
    have hwx_nonneg : ∀ i ∈ Icc 1 n, 0 ≤ harmonicWeight n i * Real.log i := fun i hi =>
      mul_nonneg (le_of_lt (harmonicWeight_pos hn1 hi))
        (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hi).1))
    have hlo :
        (∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i * (Real.log C₁ - 2 * s * Real.log i)) ≤
          sxy :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlogy i hi).1 (hwx_nonneg i hi)
    have hhi :
        sxy ≤
          ∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i * (Real.log C₂ - 2 * s * Real.log i) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlogy i hi).2 (hwx_nonneg i hi)
    have hrew :
        ∀ c : ℝ,
          (∑ i ∈ Icc 1 n, harmonicWeight n i * Real.log i * (c - 2 * s * Real.log i)) =
            c * s1 - 2 * s * s2 := by
      intro c
      have hexp :
          ∀ i ∈ Icc 1 n,
            harmonicWeight n i * Real.log i * (c - 2 * s * Real.log i) =
              c * (harmonicWeight n i * Real.log i) -
                2 * s * (harmonicWeight n i * Real.log i ^ 2) := by
        intro i _; ring
      rw [sum_congr rfl hexp, sum_sub_distrib, ← mul_sum, ← mul_sum]
    rw [hrew] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hnum_t_lo : -Real.log (C₂ / C₁) * s1 - 2 * s * denom ≤ sxy - s1 * sy := by
    have hmul : s1 * sy ≤ s1 * (Real.log C₂ - 2 * s * s1) :=
      mul_le_mul_of_nonneg_left hsy_bounds.2 hs1_nonneg
    dsimp only [denom]
    nlinarith [hsxy_bounds.1]
  have hnum_t_hi : sxy - s1 * sy ≤ Real.log (C₂ / C₁) * s1 - 2 * s * denom := by
    have hmul : s1 * (Real.log C₁ - 2 * s * s1) ≤ s1 * sy :=
      mul_le_mul_of_nonneg_left hsy_bounds.1 hs1_nonneg
    dsimp only [denom]
    nlinarith [hsxy_bounds.2]
  have ht_abs :
      |(-((sxy - s1 * sy) / denom) / 2) - s| ≤ 4 * Real.log (C₂ / C₁) / Real.log n := by
    rw [abs_le]
    have hdiv_lo :
        (-Real.log (C₂ / C₁) * s1 - 2 * s * denom) / denom ≤ (sxy - s1 * sy) / denom :=
      div_le_div_of_nonneg_right hnum_t_lo (le_of_lt hdenom_pos)
    have hdiv_hi :
        (sxy - s1 * sy) / denom ≤ (Real.log (C₂ / C₁) * s1 - 2 * s * denom) / denom :=
      div_le_div_of_nonneg_right hnum_t_hi (le_of_lt hdenom_pos)
    have hident1 :
        (-Real.log (C₂ / C₁) * s1 - 2 * s * denom) / denom =
          -Real.log (C₂ / C₁) * (s1 / denom) - 2 * s := by
      have hd : denom ≠ 0 := ne_of_gt hdenom_pos
      field_simp [hd]
    have hident2 :
        (Real.log (C₂ / C₁) * s1 - 2 * s * denom) / denom =
          Real.log (C₂ / C₁) * (s1 / denom) - 2 * s := by
      have hd : denom ≠ 0 := ne_of_gt hdenom_pos
      field_simp [hd]
    rw [hident1] at hdiv_lo
    rw [hident2] at hdiv_hi
    have hscaled : Real.log (C₂ / C₁) * ((1 / 2 : ℝ) * (s1 / denom)) ≤
        Real.log (C₂ / C₁) * (4 / Real.log n) :=
      mul_le_mul_of_nonneg_left hrat1 hlog_ratio_nonneg
    have hscaled' :
        Real.log (C₂ / C₁) * (4 / Real.log n) = 4 * Real.log (C₂ / C₁) / Real.log n := by
      ring
    constructor <;> linarith
  have hnum_D_lo : Real.log C₁ * denom - Real.log (C₂ / C₁) * s1 ^ 2 ≤ s2 * sy - sxy * s1 := by
    have h1 : s2 * (Real.log C₁ - 2 * s * s1) ≤ s2 * sy :=
      mul_le_mul_of_nonneg_left hsy_bounds.1 hs2_nonneg
    have h2 : sxy * s1 ≤ (Real.log C₂ * s1 - 2 * s * s2) * s1 :=
      mul_le_mul_of_nonneg_right hsxy_bounds.2 hs1_nonneg
    dsimp only [denom]
    nlinarith
  have hnum_D_hi : s2 * sy - sxy * s1 ≤ Real.log C₂ * denom + Real.log (C₂ / C₁) * s1 ^ 2 := by
    have h1 : s2 * sy ≤ s2 * (Real.log C₂ - 2 * s * s1) :=
      mul_le_mul_of_nonneg_left hsy_bounds.2 hs2_nonneg
    have h2 : (Real.log C₁ * s1 - 2 * s * s2) * s1 ≤ sxy * s1 :=
      mul_le_mul_of_nonneg_right hsxy_bounds.1 hs1_nonneg
    dsimp only [denom]
    nlinarith
  rw [Real.log_exp]
  have hD_div_lo :
      (Real.log C₁ * denom - Real.log (C₂ / C₁) * s1 ^ 2) / denom ≤ (s2 * sy - sxy * s1) / denom :=
    div_le_div_of_nonneg_right hnum_D_lo (le_of_lt hdenom_pos)
  have hD_div_hi :
      (s2 * sy - sxy * s1) / denom ≤
        (Real.log C₂ * denom + Real.log (C₂ / C₁) * s1 ^ 2) / denom :=
    div_le_div_of_nonneg_right hnum_D_hi (le_of_lt hdenom_pos)
  have hd : denom ≠ 0 := ne_of_gt hdenom_pos
  have hD_id1 :
      (Real.log C₁ * denom - Real.log (C₂ / C₁) * s1 ^ 2) / denom =
        Real.log C₁ - Real.log (C₂ / C₁) * (s1 ^ 2 / denom) := by
    field_simp [hd]
  have hD_id2 :
      (Real.log C₂ * denom + Real.log (C₂ / C₁) * s1 ^ 2) / denom =
        Real.log C₂ + Real.log (C₂ / C₁) * (s1 ^ 2 / denom) := by
    field_simp [hd]
  rw [hD_id1] at hD_div_lo
  rw [hD_id2] at hD_div_hi
  have hD_scaled : Real.log (C₂ / C₁) * (s1 ^ 2 / denom) ≤ Real.log (C₂ / C₁) * 4 :=
    mul_le_mul_of_nonneg_left hrat2 hlog_ratio_nonneg
  exact ⟨ht_abs, by linarith, by linarith⟩

end Papers.arxiv_2511_00251
