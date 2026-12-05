module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat,
"Powers of the arcsine and infinite classes of series involving central binomial coefficients",
arXiv:2511.18032 (v1), https://arxiv.org/abs/2511.18032. Original paper copyright (c) 2025
Karl Dilcher, Christophe Vignat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.NumberTheory.ZetaValues

/-!
# Integral Transform of Power Series and Generating Series for Powers of the Arcsine

This module formalizes the foundational power-series integral transform and the central-binomial
generating series for the first four powers of `Real.arcsin` from Dilcher and Vignat
(`arXiv:2511.18032v1`). Specifically, we establish:

1. Binomial absorption and central-binomial shift identities over `ℝ`.
2. Generalized harmonic partial sums of reciprocal odd squares (`oddHarmonicSq`) and
   reciprocal positive even squares (`evenHarmonicSq`), together with their monotonic bounds
   and asymptotic limits `π ^ 2 / 8` and `π ^ 2 / 24`.
3. The general power-series shift-to-moment identity expressing `∑' k, a_k * x ^ (k + n) / (k + n)`
   as `f x * x ^ n - n * ∫ t in 0..x, t ^ (n - 1) * f t` within the radius of convergence, along
   with its even, odd, and unified parity specializations.
4. Generating power series involving central binomial coefficients for `1 / √(1 - x ^ 2)`,
   `2 * Real.arcsin x / √(1 - x ^ 2)`, `Real.arcsin x / √(1 - x ^ 2)` on `(-1, 1)`, and for
   `Real.arcsin x`, `Real.arcsin x ^ 2`, `Real.arcsin x ^ 3`, and `Real.arcsin x ^ 4` on the full
   closed interval `[-1, 1]`.

## Main declarations (in `namespace Papers.arxiv_2511_18032`)

* `choose_mul_succ_div_succ`, `centralBinom_pred_eq`: real-valued binomial absorption and
  central-binomial shift identities.
* `oddHarmonicSq`, `evenHarmonicSq`, `hasSum_inv_nat_sq_succ`,
  `hasSum_inv_odd_sq`, `tendsto_oddHarmonicSq_atTop`,
  `tendsto_evenHarmonicSq_atTop`, `oddHarmonicSq_le_pi_sq_div_eight`,
  `evenHarmonicSq_le_pi_sq_div_twenty_four`.
* `intervalIntegrable_pow_pred_mul_of_hasSum`,
  `hasSum_mul_pow_div_add_eq_sub_integral`, `tsum_mul_pow_div_add_eq_sub_integral`,
  `hasSum_even_mul_pow_div_add_eq_sub_integral`,
  `tsum_even_mul_pow_div_add_eq_sub_integral`,
  `hasSum_odd_mul_pow_div_add_eq_sub_integral`,
  `tsum_odd_mul_pow_div_add_eq_sub_integral`,
  `hasSum_parity_mul_pow_div_add_eq_sub_integral`,
  `tsum_parity_mul_pow_div_add_eq_sub_integral`.
* `hasSum_centralBinom_mul_half_pow`, `hasSum_arcsin`, `arcsin_eq_tsum`,
  `hasSum_two_mul_arcsin_div_sqrt`, `hasSum_arcsin_div_sqrt`, `hasSum_arcsin_sq`,
  `arcsin_sq_eq_half_tsum`, `hasSum_arcsin_cube`, `arcsin_cube_eq_six_mul_tsum`,
  `hasSum_arcsin_fourth`, `arcsin_fourth_eq_six_mul_tsum`.

## Source correspondence

* `\label{1.1}`: `hasSum_arcsin`, `arcsin_eq_tsum`, `hasSum_arcsin_sq`,
  `arcsin_sq_eq_half_tsum`.
* `\label{thm:2.1}`:
  `intervalIntegrable_pow_pred_mul_of_hasSum`,
  `hasSum_mul_pow_div_add_eq_sub_integral`, `tsum_mul_pow_div_add_eq_sub_integral`.
* `\label{cor:2.2}`:
  `hasSum_parity_mul_pow_div_add_eq_sub_integral`,
  `tsum_parity_mul_pow_div_add_eq_sub_integral`,
  `hasSum_even_mul_pow_div_add_eq_sub_integral`,
  `tsum_even_mul_pow_div_add_eq_sub_integral`,
  `hasSum_odd_mul_pow_div_add_eq_sub_integral`,
  `tsum_odd_mul_pow_div_add_eq_sub_integral`.
* `\label{2.6}`: `choose_mul_succ_div_succ`, `centralBinom_pred_eq`.
* `\label{3.14}`, `\label{3.16}`: `hasSum_arcsin_div_sqrt`,
  `hasSum_two_mul_arcsin_div_sqrt`, `hasSum_centralBinom_mul_half_pow`.
* `\label{5.1}`: `oddHarmonicSq`, `oddHarmonicSq_def`, `oddHarmonicSq_zero`,
  `oddHarmonicSq_one`, `oddHarmonicSq_succ`, `oddHarmonicSq_nonneg`,
  `hasSum_arcsin_cube`, `arcsin_cube_eq_six_mul_tsum`.
* `\label{6.1}`: `evenHarmonicSq`, `evenHarmonicSq_def`, `evenHarmonicSq_zero`,
  `evenHarmonicSq_one`, `evenHarmonicSq_succ`, `evenHarmonicSq_eq_quarter_sum`,
  `evenHarmonicSq_nonneg`, `hasSum_arcsin_fourth`, `arcsin_fourth_eq_six_mul_tsum`.
* `\label{5.20a}`, `\label{6.16}` (Basel and odd-square series evaluations):
  `hasSum_inv_nat_sq_succ`, `hasSum_inv_odd_sq`, `tendsto_oddHarmonicSq_atTop`,
  `tendsto_evenHarmonicSq_atTop`, `oddHarmonicSq_le_pi_sq_div_eight`,
  `evenHarmonicSq_le_pi_sq_div_twenty_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_18032

noncomputable section

open Filter Finset MeasureTheory Real
open scoped Topology

/-- Real-valued binomial absorption identity
`(n.choose k : ℝ) * ((n + 1) / (k + 1)) = ((n + 1).choose (k + 1) : ℝ)`. -/
theorem choose_mul_succ_div_succ (n k : ℕ) :
    (n.choose k : ℝ) * (((n : ℝ) + 1) / ((k : ℝ) + 1)) = ((n + 1).choose (k + 1) : ℝ) := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h := congr_arg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq n k)
  push_cast at h
  rw [mul_div_assoc', div_eq_iff hk]
  linarith

/-- Central binomial shift identity
`((2 * n - 2).choose (n - 1) : ℝ) = n / (2 * (2 * n - 1)) * ((2 * n).choose n : ℝ)` for `1 ≤ n`. -/
theorem centralBinom_pred_eq {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n - 2).choose (n - 1) : ℝ) =
      (n : ℝ) / (2 * (2 * (n : ℝ) - 1)) * ((2 * n).choose n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub1 : 2 * (m + 1) - 2 = 2 * m := by omega
  have hsub2 : m + 1 - 1 = m := by omega
  rw [hsub1, hsub2]
  have h := congr_arg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ m)
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  push_cast at h ⊢
  have hd : (2 * (2 * ((m : ℝ) + 1) - 1)) ≠ 0 := by linarith
  rw [div_mul_eq_mul_div, eq_div_iff hd]
  linarith

/-! ### Generalized harmonic partial sums and Basel evaluations -/

/-- Partial sum `G(k) = ∑_{j = 0}^{k - 1} 1 / (2j + 1)^2` of reciprocal odd squares. -/
def oddHarmonicSq (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, 1 / (2 * (j : ℝ) + 1) ^ 2

/-- Defining formula for `oddHarmonicSq`. -/
theorem oddHarmonicSq_def (k : ℕ) :
    oddHarmonicSq k = ∑ j ∈ Finset.range k, 1 / (2 * (j : ℝ) + 1) ^ 2 :=
  (rfl)

@[simp, grind =]
theorem oddHarmonicSq_zero : oddHarmonicSq 0 = 0 := by
  simp [oddHarmonicSq]

@[simp, grind =]
theorem oddHarmonicSq_one : oddHarmonicSq 1 = 1 := by
  norm_num [oddHarmonicSq]

/-- One-step recurrence for `oddHarmonicSq`. -/
theorem oddHarmonicSq_succ (k : ℕ) :
    oddHarmonicSq (k + 1) = oddHarmonicSq k + 1 / (2 * (k : ℝ) + 1) ^ 2 :=
  Finset.sum_range_succ _ k

/-- Nonnegativity of `oddHarmonicSq`. -/
theorem oddHarmonicSq_nonneg (k : ℕ) : 0 ≤ oddHarmonicSq k :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Partial sum `H(k) = ∑_{j = 1}^{k - 1} 1 / (2j)^2` of reciprocal positive even squares. -/
def evenHarmonicSq (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 k, 1 / (2 * (j : ℝ)) ^ 2

/-- Defining formula for `evenHarmonicSq`. -/
theorem evenHarmonicSq_def (k : ℕ) :
    evenHarmonicSq k = ∑ j ∈ Finset.Ico 1 k, 1 / (2 * (j : ℝ)) ^ 2 :=
  (rfl)

@[simp, grind =]
theorem evenHarmonicSq_zero : evenHarmonicSq 0 = 0 := by
  simp [evenHarmonicSq]

@[simp, grind =]
theorem evenHarmonicSq_one : evenHarmonicSq 1 = 0 := by
  simp [evenHarmonicSq]

/-- One-step recurrence for `evenHarmonicSq` when `1 ≤ k`. -/
theorem evenHarmonicSq_succ {k : ℕ} (hk : 1 ≤ k) :
    evenHarmonicSq (k + 1) = evenHarmonicSq k + 1 / (2 * (k : ℝ)) ^ 2 :=
  Finset.sum_Ico_succ_top hk _

/-- Factoring `1 / 4` out of `evenHarmonicSq`. -/
theorem evenHarmonicSq_eq_quarter_sum (k : ℕ) :
    evenHarmonicSq k = (1 / 4 : ℝ) * ∑ j ∈ Finset.Ico 1 k, 1 / (j : ℝ) ^ 2 := by
  rw [evenHarmonicSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of `evenHarmonicSq`. -/
theorem evenHarmonicSq_nonneg (k : ℕ) : 0 ≤ evenHarmonicSq k :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Euler's Basel series `∑_{j = 0}^∞ 1 / (j + 1)^2 = π^2 / 6` in `HasSum` form. -/
theorem hasSum_inv_nat_sq_succ :
    HasSum (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
  simpa using h

/-- Evaluation of the reciprocal odd-square series `∑_{j = 0}^∞ 1 / (2j + 1)^2 = π^2 / 8`. -/
theorem hasSum_inv_odd_sq :
    HasSum (fun j : ℕ ↦ 1 / (2 * (j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ by positivity)]
  have h_all : Tendsto (fun N : ℕ ↦ ∑ n ∈ range (2 * N), (1 : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    hasSum_zeta_two.tendsto_sum_nat.comp
      (tendsto_id.const_mul_atTop' (by positivity : 0 < (2 : ℕ)))
  have h_even : Tendsto (fun N : ℕ ↦ ∑ j ∈ range N, (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 2)
      atTop (𝓝 ((1 / 4 : ℝ) * (Real.pi ^ 2 / 6))) := by
    have heq : (fun N : ℕ ↦ ∑ j ∈ range N, (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 2) =
        fun N : ℕ ↦ (1 / 4 : ℝ) * ∑ j ∈ range N, (1 : ℝ) / (j : ℝ) ^ 2 := by
      ext N; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    rw [heq]
    exact hasSum_zeta_two.tendsto_sum_nat.const_mul (1 / 4 : ℝ)
  have h_split : ∀ N : ℕ, ∑ n ∈ range (2 * N), (1 : ℝ) / (n : ℝ) ^ 2 =
      (∑ j ∈ range N, (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 2) +
        ∑ j ∈ range N, 1 / (2 * (j : ℝ) + 1) ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast; ring
  have h_sub := h_all.sub h_even
  have h_lim : Real.pi ^ 2 / 6 - (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 8 := by ring
  rw [h_lim] at h_sub
  refine h_sub.congr fun N ↦ ?_
  rw [h_split N, add_sub_cancel_left]

/-- The reciprocal odd-square partial sums `oddHarmonicSq k` tend to `π^2 / 8`. -/
theorem tendsto_oddHarmonicSq_atTop :
    Filter.Tendsto oddHarmonicSq Filter.atTop (nhds (Real.pi ^ 2 / 8)) :=
  hasSum_inv_odd_sq.tendsto_sum_nat

private lemma evenHarmonicSq_succ_eq_quarter_sum_range (m : ℕ) :
    evenHarmonicSq (m + 1) = (1 / 4 : ℝ) * ∑ j ∈ Finset.range m, 1 / ((j + 1 : ℕ) : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [evenHarmonicSq_succ (by omega : 1 ≤ m + 1), ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hm1 ⊢
    field_simp [hm1]
    ring

/-- The reciprocal even-square partial sums `evenHarmonicSq k` tend to `π^2 / 24`. -/
theorem tendsto_evenHarmonicSq_atTop :
    Filter.Tendsto evenHarmonicSq Filter.atTop (nhds (Real.pi ^ 2 / 24)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have h := hasSum_inv_nat_sq_succ.tendsto_sum_nat.const_mul (1 / 4 : ℝ)
  have h_lim : (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 := by ring
  rw [h_lim] at h
  exact h.congr fun m ↦ (evenHarmonicSq_succ_eq_quarter_sum_range m).symm

/-- Uniform upper bound `oddHarmonicSq k ≤ π^2 / 8` for all `k : ℕ`. -/
theorem oddHarmonicSq_le_pi_sq_div_eight (k : ℕ) :
    oddHarmonicSq k ≤ Real.pi ^ 2 / 8 :=
  sum_le_hasSum (Finset.range k) (fun _ _ ↦ by positivity) hasSum_inv_odd_sq

/-- Uniform upper bound `evenHarmonicSq k ≤ π^2 / 24` for all `k : ℕ`. -/
theorem evenHarmonicSq_le_pi_sq_div_twenty_four (k : ℕ) :
    evenHarmonicSq k ≤ Real.pi ^ 2 / 24 := by
  cases k with
  | zero =>
    rw [evenHarmonicSq_zero]
    positivity
  | succ m =>
    rw [evenHarmonicSq_succ_eq_quarter_sum_range]
    have h := sum_le_hasSum (Finset.range m) (fun _ _ ↦ by positivity) hasSum_inv_nat_sq_succ
    linarith

/-! ### Integral transform of power series -/

private lemma abs_le_of_mem_uIcc_zero {x t : ℝ} (ht : t ∈ Set.uIcc 0 x) : |t| ≤ |x| := by
  have hsub : Set.uIcc 0 x ⊆ Set.Icc (-|x|) |x| :=
    Set.uIcc_subset_Icc ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩ ⟨neg_abs_le x, le_abs_self x⟩
  exact abs_le.mpr (hsub ht)

private lemma exists_pos_lt_of_abs_lt {x R : ℝ} (hx : |x| < R) :
    ∃ r : ℝ, 0 < r ∧ |x| < r ∧ r < R := by
  have hR_pos : 0 < R := (abs_nonneg x).trans_lt hx
  refine ⟨(|x| + R) / 2, by positivity, by linarith, by linarith⟩

private lemma intervalIntegral_zero_pow (d : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, t ^ d = x ^ (d + 1) / ((d + 1 : ℕ) : ℝ) := by
  have hd : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt (fun z : ℝ ↦ z ^ (d + 1) / ((d + 1 : ℕ) : ℝ)) (t ^ d) t := by
    intro t _
    convert (hasDerivAt_pow (d + 1) t).div_const ((d + 1 : ℕ) : ℝ) using 1
    rw [Nat.add_sub_cancel]
    field_simp [hd]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_pow d).intervalIntegrable, zero_pow (Nat.succ_ne_zero d), zero_div, sub_zero]

private lemma exists_summable_bound_on_uIcc_of_hasSum {f : ℝ → ℝ} {a : ℕ → ℝ} {R x : ℝ}
    (hf : ∀ y : ℝ, |y| < R →
      HasSum (fun k : ℕ ↦ a (k + 1) * (y ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) (f y))
    (hx : |x| < R) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k : ℕ, ∀ t ∈ Set.uIcc 0 x,
      ‖a (k + 1) * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ))‖ ≤ u k := by
  obtain ⟨r, hr_pos, hx_lt_r, hr_lt_R⟩ := exists_pos_lt_of_abs_lt hx
  have hr_abs : |r| < R := by rwa [abs_of_pos hr_pos]
  let g : ℕ → ℝ := fun k ↦ a (k + 1) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
  have hg_zero : Tendsto g atTop (𝓝 0) := (hf r hr_abs).summable.tendsto_atTop_zero
  refine ⟨fun k ↦ |g k| * (|x| / r) ^ (k + 1), ?_, fun k t ht ↦ ?_⟩
  · have hq_nonneg : 0 ≤ |x| / r := by positivity
    have hq_lt : |x| / r < 1 := (div_lt_one hr_pos).mpr hx_lt_r
    have hgeom : Summable (fun k : ℕ ↦ (|x| / r) ^ (k + 1)) := by
      simpa only [pow_succ] using (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_right (|x| / r)
    refine Summable.of_norm_bounded_eventually_nat hgeom ?_
    filter_upwards [hg_zero.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
    rw [dist_zero_right, Real.norm_eq_abs] at hk
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) hk.le
  · have ht_le : |t| ≤ |x| := abs_le_of_mem_uIcc_zero ht
    have hr_pow : r ^ (k + 1) ≠ 0 := pow_ne_zero _ hr_pos.ne'
    have h_id : a (k + 1) * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) = g k * (t / r) ^ (k + 1) := by
      dsimp only [g]; rw [div_pow]; field_simp [hr_pow]
    rw [h_id, Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_of_pos hr_pos]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht_le hr_pos.le) _)
      (abs_nonneg _)

/-- If `f` is represented on `(-R, R)` by the power series `∑_{k = 1}^∞ a_k * y^k / k`, then
`t ↦ t ^ (n - 1) * f t` is interval-integrable on `0..x` for every `n : ℕ` and `|x| < R`. -/
theorem intervalIntegrable_pow_pred_mul_of_hasSum {f : ℝ → ℝ} {a : ℕ → ℝ} {R x : ℝ} (n : ℕ)
    (hf : ∀ y : ℝ, |y| < R →
      HasSum (fun k : ℕ ↦ a (k + 1) * (y ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) (f y))
    (hx : |x| < R) :
    IntervalIntegrable (fun t ↦ t ^ (n - 1) * f t) MeasureTheory.volume 0 x := by
  obtain ⟨u, hu, hbound⟩ := exists_summable_bound_on_uIcc_of_hasSum hf hx
  have hf_cont_tsum : ContinuousOn
      (fun t ↦ ∑' k : ℕ, a (k + 1) * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) (Set.uIcc 0 x) :=
    continuousOn_tsum (fun k ↦ by fun_prop) hu hbound
  have hf_cont : ContinuousOn f (Set.uIcc 0 x) :=
    hf_cont_tsum.congr fun t ht ↦
      (hf t ((abs_le_of_mem_uIcc_zero ht).trans_lt hx)).tsum_eq.symm
  exact ((continuousOn_pow (n - 1)).mul hf_cont).intervalIntegrable

/-- General power-series shift-to-moment identity (`HasSum` form): if
`f(y) = ∑_{k = 1}^∞ a_k y^k / k` for `|y| < R`, then for every `n : ℕ` and `|x| < R`,
`∑_{k = 1}^∞ a_k x^{k + n} / (k + n) = f(x) x^n - n ∫_0^x t^{n - 1} f(t) dt`. -/
theorem hasSum_mul_pow_div_add_eq_sub_integral {f : ℝ → ℝ} {a : ℕ → ℝ} {R x : ℝ} (n : ℕ)
    (hf : ∀ y : ℝ, |y| < R →
      HasSum (fun k : ℕ ↦ a (k + 1) * (y ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) (f y))
    (hx : |x| < R) :
    HasSum (fun k : ℕ ↦ a (k + 1) * (x ^ (k + 1 + n) / ((k + 1 + n : ℕ) : ℝ)))
      (f x * x ^ n - (n : ℝ) * ∫ t in (0 : ℝ)..x, t ^ (n - 1) * f t) := by
  cases n with
  | zero =>
    simpa using hf x hx
  | succ m =>
    obtain ⟨u, hu, hbound⟩ := exists_summable_bound_on_uIcc_of_hasSum hf hx
    let F : ℕ → ℝ → ℝ := fun k t ↦ t ^ m * (a (k + 1) * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))
    have h_int_sum : HasSum (fun k : ℕ ↦ ∫ t in (0 : ℝ)..x, F k t)
        (∫ t in (0 : ℝ)..x, t ^ m * f t) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ ↦ |x| ^ m * u k)
        (fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable)
        (fun k ↦ ae_of_all _ fun t ht ↦ ?_)
        (ae_of_all _ fun _ _ ↦ hu.mul_left (|x| ^ m))
        intervalIntegrable_const
        (ae_of_all _ fun t ht ↦ ?_)
      · have ht' : t ∈ Set.uIcc 0 x := Set.uIoc_subset_uIcc ht
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) (abs_le_of_mem_uIcc_zero ht') m)
          (by simpa only [Real.norm_eq_abs] using hbound k t ht') (abs_nonneg _) (by positivity)
      · have ht_lt : |t| < R := (abs_le_of_mem_uIcc_zero (Set.uIoc_subset_uIcc ht)).trans_lt hx
        exact (hf t ht_lt).mul_left (t ^ m)
    have h_sub := ((hf x hx).mul_right (x ^ (m + 1))).sub (h_int_sum.mul_left ((m + 1 : ℕ) : ℝ))
    simp only [Nat.add_sub_cancel]
    refine h_sub.congr_fun fun k ↦ ?_
    have hF_eq : ∀ t : ℝ, F k t = (a (k + 1) / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1 + m) := fun t ↦ by
      dsimp only [F]; rw [pow_add t (k + 1) m]; ring
    have h_eval : ∫ t in (0 : ℝ)..x, F k t =
        (a (k + 1) / ((k + 1 : ℕ) : ℝ)) *
          (x ^ (k + 1 + (m + 1)) / ((k + 1 + (m + 1) : ℕ) : ℝ)) := by
      simp_rw [hF_eq, intervalIntegral.integral_const_mul, intervalIntegral_zero_pow]
      rw [show k + 1 + m + 1 = k + 1 + (m + 1) by omega]
    rw [h_eval]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkn : ((k + 1 + (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_add x (k + 1) (m + 1)]
    push_cast at hk1 hkn ⊢
    field_simp [hk1, hkn]
    ring

/-- General power-series shift-to-moment identity (`tsum` form). -/
theorem tsum_mul_pow_div_add_eq_sub_integral {f : ℝ → ℝ} {a : ℕ → ℝ} {R x : ℝ} (n : ℕ)
    (hf : ∀ y : ℝ, |y| < R →
      HasSum (fun k : ℕ ↦ a (k + 1) * (y ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) (f y))
    (hx : |x| < R) :
    (∑' k : ℕ, a (k + 1) * (x ^ (k + 1 + n) / ((k + 1 + n : ℕ) : ℝ))) =
      f x * x ^ n - (n : ℝ) * ∫ t in (0 : ℝ)..x, t ^ (n - 1) * f t :=
  (hasSum_mul_pow_div_add_eq_sub_integral n hf hx).tsum_eq

/-- Even-series specialization (`HasSum` form) of the power-series shift-to-moment identity. -/
theorem hasSum_even_mul_pow_div_add_eq_sub_integral {f : ℝ → ℝ} {c : ℕ → ℝ} {R x : ℝ} (n : ℕ)
    (hf : ∀ y : ℝ, |y| < R →
      HasSum (fun k : ℕ ↦ c (k + 1) * (y ^ (2 * (k + 1)) / ((2 * (k + 1) : ℕ) : ℝ))) (f y))
    (hx : |x| < R) :
    HasSum (fun k : ℕ ↦ c (k + 1) * (x ^ (2 * (k + 1) + n) / ((2 * (k + 1) + n : ℕ) : ℝ)))
      (f x * x ^ n - (n : ℝ) * ∫ t in (0 : ℝ)..x, t ^ (n - 1) * f t) := by
  let a : ℕ → ℝ := fun j ↦ if j % 2 = 0 then c (j / 2) else 0
  let g : ℕ → ℕ := fun k ↦ 2 * k + 1
  have hg : Function.Injective g := fun k₁ k₂ h ↦ by dsimp [g] at h; omega
  have h_zero : ∀ p : ℕ, ∀ z : ℝ, ∀ m : ℕ, m ∉ Set.range g →
      a (m + 1) * (z ^ (m + 1 + p) / ((m + 1 + p : ℕ) : ℝ)) = 0 := by
    intro p z m hm
    have hm_mod : (m + 1) % 2 ≠ 0 := fun hmod ↦ hm ⟨m / 2, by dsimp [g]; omega⟩
    simp [a, hm_mod]
  have hf_a : ∀ y : ℝ, |y| < R →
      HasSum (fun m : ℕ ↦ a (m + 1) * (y ^ (m + 1) / ((m + 1 : ℕ) : ℝ))) (f y) := by
    intro y hy
    rw [← hg.hasSum_iff (fun m hm ↦ by simpa using h_zero 0 y m hm)]
    refine (hf y hy).congr_fun fun k ↦ ?_
    have h1 : g k + 1 = 2 * (k + 1) := by dsimp [g]; omega
    have h2 : a (2 * (k + 1)) = c (k + 1) := by
      simp [a, Nat.mul_mod_right, Nat.mul_div_right _ (by positivity : 0 < 2)]
    rw [Function.comp_apply, h1, h2]
  have hmain := hasSum_mul_pow_div_add_eq_sub_integral n hf_a hx
  rw [← hg.hasSum_iff (h_zero n x)] at hmain
  refine hmain.congr_fun fun k ↦ ?_
  have h1 : g k + 1 = 2 * (k + 1) := by dsimp [g]; omega
  have h2 : a (2 * (k + 1)) = c (k + 1) := by
    simp [a, Nat.mul_mod_right, Nat.mul_div_right _ (by positivity : 0 < 2)]
  rw [Function.comp_apply, h1, h2]

/-- Even-series specialization (`tsum` form) of the power-series shift-to-moment identity. -/
theorem tsum_even_mul_pow_div_add_eq_sub_integral {f : ℝ → ℝ} {c : ℕ → ℝ} {R x : ℝ} (n : ℕ)
    (hf : ∀ y : ℝ, |y| < R →
      HasSum (fun k : ℕ ↦ c (k + 1) * (y ^ (2 * (k + 1)) / ((2 * (k + 1) : ℕ) : ℝ))) (f y))
    (hx : |x| < R) :
    (∑' k : ℕ, c (k + 1) * (x ^ (2 * (k + 1) + n) / ((2 * (k + 1) + n : ℕ) : ℝ))) =
      f x * x ^ n - (n : ℝ) * ∫ t in (0 : ℝ)..x, t ^ (n - 1) * f t :=
  (hasSum_even_mul_pow_div_add_eq_sub_integral n hf hx).tsum_eq

/-- Odd-series specialization (`HasSum` form) of the power-series shift-to-moment identity. -/
theorem hasSum_odd_mul_pow_div_add_eq_sub_integral {f : ℝ → ℝ} {c : ℕ → ℝ} {R x : ℝ} (n : ℕ)
    (hf : ∀ y : ℝ, |y| < R →
      HasSum (fun k : ℕ ↦ c k * (y ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) (f y))
    (hx : |x| < R) :
    HasSum (fun k : ℕ ↦ c k * (x ^ (2 * k + 1 + n) / ((2 * k + 1 + n : ℕ) : ℝ)))
      (f x * x ^ n - (n : ℝ) * ∫ t in (0 : ℝ)..x, t ^ (n - 1) * f t) := by
  let a : ℕ → ℝ := fun j ↦ if j % 2 = 1 then c (j / 2) else 0
  let g : ℕ → ℕ := fun k ↦ 2 * k
  have hg : Function.Injective g := fun k₁ k₂ h ↦ by dsimp [g] at h; omega
  have h_zero : ∀ p : ℕ, ∀ z : ℝ, ∀ m : ℕ, m ∉ Set.range g →
      a (m + 1) * (z ^ (m + 1 + p) / ((m + 1 + p : ℕ) : ℝ)) = 0 := by
    intro p z m hm
    have hm_mod : (m + 1) % 2 ≠ 1 := fun hmod ↦ hm ⟨m / 2, by dsimp [g]; omega⟩
    simp [a, hm_mod]
  have hf_a : ∀ y : ℝ, |y| < R →
      HasSum (fun m : ℕ ↦ a (m + 1) * (y ^ (m + 1) / ((m + 1 : ℕ) : ℝ))) (f y) := by
    intro y hy
    rw [← hg.hasSum_iff (fun m hm ↦ by simpa using h_zero 0 y m hm)]
    refine (hf y hy).congr_fun fun k ↦ ?_
    have h2 : a (2 * k + 1) = c k := by
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [a, hmod, hdiv]
    rw [Function.comp_apply, show g k + 1 = 2 * k + 1 from rfl, h2]
  have hmain := hasSum_mul_pow_div_add_eq_sub_integral n hf_a hx
  rw [← hg.hasSum_iff (h_zero n x)] at hmain
  refine hmain.congr_fun fun k ↦ ?_
  have h2 : a (2 * k + 1) = c k := by
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [a, hmod, hdiv]
  rw [Function.comp_apply, show g k + 1 = 2 * k + 1 from rfl, h2]

/-- Odd-series specialization (`tsum` form) of the power-series shift-to-moment identity. -/
theorem tsum_odd_mul_pow_div_add_eq_sub_integral {f : ℝ → ℝ} {c : ℕ → ℝ} {R x : ℝ} (n : ℕ)
    (hf : ∀ y : ℝ, |y| < R →
      HasSum (fun k : ℕ ↦ c k * (y ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) (f y))
    (hx : |x| < R) :
    (∑' k : ℕ, c k * (x ^ (2 * k + 1 + n) / ((2 * k + 1 + n : ℕ) : ℝ))) =
      f x * x ^ n - (n : ℝ) * ∫ t in (0 : ℝ)..x, t ^ (n - 1) * f t :=
  (hasSum_odd_mul_pow_div_add_eq_sub_integral n hf hx).tsum_eq

/-- Unified parity (`δ = 0` even, `δ = 1` odd) specialization (`HasSum` form) of the power-series
shift-to-moment identity. -/
theorem hasSum_parity_mul_pow_div_add_eq_sub_integral {f : ℝ → ℝ} {c : ℕ → ℝ} {R x : ℝ} {δ : ℕ}
    (hδ : δ = 0 ∨ δ = 1) (n : ℕ)
    (hf : ∀ y : ℝ, |y| < R →
      HasSum (fun m : ℕ ↦
        c (1 - δ + m) * (y ^ (2 * (1 - δ + m) + δ) / ((2 * (1 - δ + m) + δ : ℕ) : ℝ))) (f y))
    (hx : |x| < R) :
    HasSum (fun m : ℕ ↦
      c (1 - δ + m) *
        (x ^ (2 * (1 - δ + m) + δ + n) / ((2 * (1 - δ + m) + δ + n : ℕ) : ℝ)))
      (f x * x ^ n - (n : ℝ) * ∫ t in (0 : ℝ)..x, t ^ (n - 1) * f t) := by
  rcases hδ with rfl | rfl
  · have hf' : ∀ y : ℝ, |y| < R →
        HasSum (fun m : ℕ ↦ c (m + 1) * (y ^ (2 * (m + 1)) / ((2 * (m + 1) : ℕ) : ℝ))) (f y) :=
      fun y hy ↦ (hf y hy).congr_fun fun m ↦ by simp [Nat.add_comm]
    exact (hasSum_even_mul_pow_div_add_eq_sub_integral n hf' hx).congr_fun fun m ↦ by
      simp [Nat.add_comm 1 m]
  · simpa using hasSum_odd_mul_pow_div_add_eq_sub_integral n (fun y hy ↦ by simpa using hf y hy) hx

/-- Unified parity (`δ = 0` even, `δ = 1` odd) specialization (`tsum` form) of the power-series
shift-to-moment identity. -/
theorem tsum_parity_mul_pow_div_add_eq_sub_integral {f : ℝ → ℝ} {c : ℕ → ℝ} {R x : ℝ} {δ : ℕ}
    (hδ : δ = 0 ∨ δ = 1) (n : ℕ)
    (hf : ∀ y : ℝ, |y| < R →
      HasSum (fun m : ℕ ↦
        c (1 - δ + m) * (y ^ (2 * (1 - δ + m) + δ) / ((2 * (1 - δ + m) + δ : ℕ) : ℝ))) (f y))
    (hx : |x| < R) :
    (∑' m : ℕ, c (1 - δ + m) *
        (x ^ (2 * (1 - δ + m) + δ + n) / ((2 * (1 - δ + m) + δ + n : ℕ) : ℝ))) =
      f x * x ^ n - (n : ℝ) * ∫ t in (0 : ℝ)..x, t ^ (n - 1) * f t :=
  (hasSum_parity_mul_pow_div_add_eq_sub_integral hδ n hf hx).tsum_eq

/-! ### Generating power series for `1 / √(1 - x ^ 2)` and powers of `Real.arcsin` -/

private lemma one_sub_sq_pos_of_abs_lt_one {y : ℝ} (hy : |y| < 1) : 0 < 1 - y ^ 2 := by
  nlinarith [abs_lt.mp hy]

private lemma half_pow_two_mul_eq (x : ℝ) (j : ℕ) :
    (x / 2) ^ (2 * j) = x ^ (2 * j) / 4 ^ j := by
  rw [div_pow, pow_mul 2 2 j]
  norm_num

private lemma two_mul_pow_odd_eq (x : ℝ) (k : ℕ) :
    (2 * x) ^ (2 * k + 1) = 2 * 4 ^ k * x ^ (2 * k + 1) := by
  have h24 : (2 : ℝ) ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_add, pow_one, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm]
  rw [mul_pow, h24]

private lemma two_mul_pow_even_succ_eq (x : ℝ) (k : ℕ) :
    (2 * x) ^ (2 * (k + 1)) = 4 ^ (k + 1) * x ^ (2 * (k + 1)) := by
  have h24 : (2 : ℝ) ^ (2 * (k + 1)) = 4 ^ (k + 1) := by
    rw [pow_mul]
    norm_num
  rw [mul_pow, h24]

/-- Generating series `∑_{j = 0}^∞ (2j).choose j * (x / 2)^{2j} = 1 / √(1 - x^2)` for `|x| < 1`. -/
theorem hasSum_centralBinom_mul_half_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ ↦ ((2 * j).choose j : ℝ) * (x / 2) ^ (2 * j)) (1 / √(1 - x ^ 2)) := by
  have h1x : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_abs_lt_one hx
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg x)]
    linarith
  have h := Real.hasSum_centralBinomHalf_mul_pow hx2
  have hrhs : (1 - x ^ 2) ^ (-1 / 2 : ℝ) = 1 / √(1 - x ^ 2) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow,
      one_div]
  rw [hrhs] at h
  refine h.congr_fun fun j ↦ ?_
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, half_pow_two_mul_eq,
    ← pow_mul x 2 j]
  ring

private lemma summable_inv_succ_rpow_three_halves :
    Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  exact ((summable_nat_add_iff 1).mpr hp).congr fun k ↦ by rw [one_div]

private lemma inv_sqrt_mul_self_le_inv_rpow_three_halves {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    1 / (√b * b) ≤ 1 / a ^ (3 / 2 : ℝ) := by
  have ha_eq : √a * a = a ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one ha.ne']
    norm_num
  rw [← ha_eq]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul (Real.sqrt_le_sqrt hab) hab ha.le (Real.sqrt_nonneg b))

private lemma inv_centralBinomHalf_succ_div_sq_le (k : ℕ) :
    (1 / centralBinomHalf (k + 1)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      2 * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  have hlow := inv_two_mul_sqrt_le_centralBinomHalf (m := k + 1) (by omega)
  have hinv : 1 / centralBinomHalf (k + 1) ≤ 2 * √((k + 1 : ℕ) : ℝ) := by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / (2 * √((k + 1 : ℕ) : ℝ))) hlow
    simpa using this
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsqrt_div : 2 * √((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) =
      2 * (1 / (√((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
    field_simp [hpos.ne', Real.sqrt_ne_zero'.mpr hpos]
    rw [Real.sq_sqrt hpos.le]
  calc (1 / centralBinomHalf (k + 1)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)
      ≤ (2 * √((k + 1 : ℕ) : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = 2 * (1 / (√((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) := hsqrt_div
    _ ≤ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_sqrt_mul_self_le_inv_rpow_three_halves hpos le_rfl)
          zero_le_two

private lemma hasSum_of_abs_le_one_of_abs_lt_one {g : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {F : ℝ → ℝ}
    (hu : Summable u)
    (hg_cont : ∀ k : ℕ, ContinuousOn (g k) (Set.Icc (-1) 1))
    (hg_bound : ∀ k : ℕ, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖g k y‖ ≤ u k)
    (hF_cont : ContinuousOn F (Set.Icc (-1) 1))
    (h_open : ∀ y : ℝ, |y| < 1 → HasSum (fun k ↦ g k y) (F y))
    {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k ↦ g k x) (F x) := by
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
  let S : ℝ → ℝ := fun y ↦ ∑' k : ℕ, g k y
  have hS_cont : ContinuousOn S (Set.Icc (-1) 1) := continuousOn_tsum hg_cont hu hg_bound
  let seq : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 2)) * x
  have hseq_Ioo : ∀ m : ℕ, seq m ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro m
    have hc_pos : 0 < 1 - 1 / ((m : ℝ) + 2) := by
      have : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hc_lt : 1 - 1 / ((m : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    have habs : |seq m| < 1 := by
      calc |seq m| = (1 - 1 / ((m : ℝ) + 2)) * |x| := by
            dsimp only [seq]; rw [abs_mul, abs_of_pos hc_pos]
        _ ≤ 1 - 1 / ((m : ℝ) + 2) := mul_le_of_le_one_right hc_pos.le hx
        _ < 1 := hc_lt
    exact abs_lt.mp habs
  have hseq_tendsto : Tendsto seq atTop (𝓝[Set.Icc (-1) 1] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      Eventually.of_forall fun m ↦ Set.Ioo_subset_Icc_self (hseq_Ioo m)⟩
    have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const x
    simpa [seq] using h1
  have hS_seq : Tendsto (S ∘ seq) atTop (𝓝 (S x)) :=
    (hS_cont x hx_mem).tendsto.comp hseq_tendsto
  have hF_seq : Tendsto (F ∘ seq) atTop (𝓝 (F x)) :=
    (hF_cont x hx_mem).tendsto.comp hseq_tendsto
  have hSF_eq : S ∘ seq = F ∘ seq := by
    ext m
    exact (h_open (seq m) (abs_lt.mpr (hseq_Ioo m))).tsum_eq
  have hSx : S x = F x := tendsto_nhds_unique hS_seq (hSF_eq ▸ hF_seq)
  rw [← hSx]
  exact (Summable.of_norm_bounded hu fun k ↦ hg_bound k x hx_mem).hasSum

private lemma hasDerivAt_const_mul_arcsin_pow (C : ℝ) (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (fun z ↦ C * Real.arcsin z ^ (m + 1))
      (C * ((m + 1 : ℕ) : ℝ) * Real.arcsin t ^ m / √(1 - t ^ 2)) t := by
  have hd : HasDerivAt Real.arcsin (1 / √(1 - t ^ 2)) t :=
    Real.hasDerivAt_arcsin (by linarith [(abs_lt.mp ht).1]) (by linarith [(abs_lt.mp ht).2])
  convert (hd.pow (m + 1)).const_mul C using 1
  rw [Nat.add_sub_cancel]
  ring

private lemma continuousOn_const_mul_arcsin_pow_div_sqrt (C : ℝ) (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    ContinuousOn (fun t : ℝ ↦ C * Real.arcsin t ^ m / √(1 - t ^ 2)) (Set.uIcc 0 x) := by
  refine (continuousOn_const.mul (Real.continuous_arcsin.pow m).continuousOn).div
    ((continuousOn_const.sub (continuousOn_pow 2)).sqrt) fun t ht ↦
      Real.sqrt_ne_zero'.mpr (one_sub_sq_pos_of_abs_lt_one
        ((abs_le_of_mem_uIcc_zero ht).trans_lt hx))

private lemma hasSum_mul_pow_succ_div_of_hasSum {c : ℕ → ℝ} {d : ℕ → ℕ} {G G' : ℝ → ℝ} {x : ℝ}
    (hx : |x| < 1)
    (h_ser : ∀ t : ℝ, |t| < 1 → HasSum (fun k : ℕ ↦ c k * t ^ d k) (G' t))
    (h_sum : Summable (fun k : ℕ ↦ |c k| * |x| ^ d k))
    (h_deriv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt G (G' t) t)
    (hG'_cont : ContinuousOn G' (Set.uIcc 0 x))
    (hG0 : G 0 = 0) :
    HasSum (fun k : ℕ ↦ c k * (x ^ (d k + 1) / ((d k + 1 : ℕ) : ℝ))) (G x) := by
  have h_int : HasSum (fun k : ℕ ↦ ∫ t in (0 : ℝ)..x, c k * t ^ d k)
      (∫ t in (0 : ℝ)..x, G' t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ |c k| * |x| ^ d k)
      (fun k ↦ (by fun_prop : Continuous fun t : ℝ ↦ c k * t ^ d k).aestronglyMeasurable)
      (fun k ↦ ae_of_all _ fun t ht ↦ ?_)
      (ae_of_all _ fun _ _ ↦ h_sum)
      intervalIntegrable_const
      (ae_of_all _ fun t ht ↦
        h_ser t ((abs_le_of_mem_uIcc_zero (Set.uIoc_subset_uIcc ht)).trans_lt hx))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg t) (abs_le_of_mem_uIcc_zero (Set.uIoc_subset_uIcc ht)) _)
      (abs_nonneg _)
  have h_ftc : ∫ t in (0 : ℝ)..x, G' t = G x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv hG'_cont.intervalIntegrable,
      hG0, sub_zero]
  rw [h_ftc] at h_int
  refine h_int.congr_fun fun k ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_zero_pow]

private lemma hasDerivAt_sqrt_one_sub_sq {y : ℝ} (hy : |y| < 1) :
    HasDerivAt (fun z : ℝ ↦ √(1 - z ^ 2)) (-y / √(1 - y ^ 2)) y := by
  have hpos : 0 < 1 - y ^ 2 := one_sub_sq_pos_of_abs_lt_one hy
  have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (0 - ((2 : ℕ) : ℝ) * y ^ (2 - 1)) y :=
    (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y)
  convert h1.sqrt hpos.ne' using 1
  push_cast
  field_simp [Real.sqrt_ne_zero'.mpr hpos]
  ring

private lemma eq_div_sqrt_of_one_sub_sq_mul_deriv_sub {W W' G rhs : ℝ → ℝ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hW : ∀ y ∈ Set.Ioo (-r) r, HasDerivAt W (W' y) y)
    (hG : ∀ y ∈ Set.Ioo (-r) r, HasDerivAt G (rhs y / √(1 - y ^ 2)) y)
    (hode : ∀ y ∈ Set.Ioo (-r) r, (1 - y ^ 2) * W' y - y * W y = rhs y)
    (hW0 : W 0 = 0) (hG0 : G 0 = 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (-r) r) :
    W x = G x / √(1 - x ^ 2) := by
  let H : ℝ → ℝ := fun y ↦ √(1 - y ^ 2) * W y - G y
  have hH_deriv : ∀ y ∈ Set.Ioo (-r) r, HasDerivAt H 0 y := by
    intro y hy
    have hy_abs : |y| < 1 := (abs_lt.mpr hy).trans hr1
    have hpos : 0 < 1 - y ^ 2 := one_sub_sq_pos_of_abs_lt_one hy_abs
    have hsqrt_ne : √(1 - y ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    have hprod := (hasDerivAt_sqrt_one_sub_sq hy_abs).mul (hW y hy)
    have hsub := hprod.sub (hG y hy)
    convert hsub using 1
    rw [← hode y hy]
    field_simp [hsqrt_ne]
    rw [Real.sq_sqrt hpos.le]
    ring
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr0⟩
  have hH_eq : H x = H 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hH_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hH_deriv y hy).deriv) hx h0_mem
  have hH0 : H 0 = 0 := by simp [H, hW0, hG0]
  have hx_pos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_abs_lt_one ((abs_lt.mpr hx).trans hr1)
  have hx_sqrt_ne : √(1 - x ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hx_pos
  rw [eq_div_iff hx_sqrt_ne, mul_comm]
  dsimp only [H] at hH_eq
  linarith [hH_eq, hH0]

private lemma summable_linear_mul_even_pow {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ ↦ C * (2 * (j : ℝ) + 1) * r ^ (2 * j)) := by
  have hr2 : ‖r ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg r)]
    exact pow_lt_one₀ hr0 hr1 (by norm_num)
  have h1 : Summable (fun j : ℕ ↦ (j : ℝ) * (r ^ 2) ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr2
  have h0 : Summable (fun j : ℕ ↦ (r ^ 2) ^ j) :=
    summable_geometric_of_lt_one (sq_nonneg r)
      (by simpa [Real.norm_of_nonneg (sq_nonneg r)] using hr2)
  refine ((h1.mul_left (2 * C)).add (h0.mul_left C)).congr fun j ↦ ?_
  rw [pow_mul]
  ring

private lemma hasDerivAt_tsum_mul_pow_succ_on_Ioo {d : ℕ → ℝ} {e : ℕ → ℕ} {C r : ℝ}
    (hC : 0 ≤ C) (hr0 : 0 < r) (hr1 : r < 1)
    (hd : ∀ k : ℕ, |d k| ≤ C)
    (he_lo : ∀ k : ℕ, 2 * k ≤ e k) (he_hi : ∀ k : ℕ, e k ≤ 2 * k + 1) :
    (∀ y ∈ Set.Ioo (-r) r, Summable (fun k : ℕ ↦ d k * y ^ (e k + 1))) ∧
    (∀ y ∈ Set.Ioo (-r) r, Summable (fun k : ℕ ↦ d k * ((e k + 1 : ℕ) : ℝ) * y ^ e k)) ∧
    (∀ y ∈ Set.Ioo (-r) r, HasDerivAt (fun z ↦ ∑' k : ℕ, d k * z ^ (e k + 1))
      (∑' k : ℕ, d k * ((e k + 1 : ℕ) : ℝ) * y ^ e k) y) ∧
    (∑' k : ℕ, d k * (0 : ℝ) ^ (e k + 1)) = 0 := by
  let u : ℕ → ℝ := fun k ↦ (2 * C) * (2 * (k : ℝ) + 1) * r ^ (2 * k)
  have hu : Summable u := summable_linear_mul_even_pow hr0.le hr1
  have hpow_le : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-r) r, |y| ^ e k ≤ r ^ (2 * k) := by
    intro k y hy
    have hy_le : |y| ≤ r := (abs_lt.mpr hy).le
    exact (pow_le_pow_of_le_one (abs_nonneg y) (hy_le.trans hr1.le) (he_lo k)).trans
      (pow_le_pow_left₀ (abs_nonneg y) hy_le _)
  have hg'_bound : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-r) r,
      ‖d k * ((e k + 1 : ℕ) : ℝ) * y ^ e k‖ ≤ u k := by
    intro k y hy
    have he_cast : ((e k + 1 : ℕ) : ℝ) ≤ 2 * (2 * (k : ℝ) + 1) := by
      have : (e k : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast he_hi k
      push_cast; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((e k + 1 : ℕ) : ℝ))]
    calc |d k| * ((e k + 1 : ℕ) : ℝ) * |y| ^ e k
        ≤ C * (2 * (2 * (k : ℝ) + 1)) * r ^ (2 * k) :=
          mul_le_mul (mul_le_mul (hd k) he_cast (by positivity) hC) (hpow_le k y hy)
            (by positivity) (by positivity)
      _ = u k := by dsimp only [u]; ring
  have hg_bound : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-r) r, ‖d k * y ^ (e k + 1)‖ ≤ u k := by
    intro k y hy
    have hy1 : |y| ≤ 1 := (abs_lt.mpr hy).le.trans hr1.le
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ]
    calc |d k| * (|y| ^ e k * |y|)
        ≤ C * r ^ (2 * k) :=
          mul_le_mul (hd k) ((mul_le_of_le_one_right (by positivity) hy1).trans (hpow_le k y hy))
            (by positivity) hC
      _ ≤ u k := by
          dsimp only [u]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hg_deriv : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-r) r,
      HasDerivAt (fun z ↦ d k * z ^ (e k + 1)) (d k * ((e k + 1 : ℕ) : ℝ) * y ^ e k) y := by
    intro k y _
    convert (hasDerivAt_pow (e k + 1) y).const_mul (d k) using 1
    rw [Nat.add_sub_cancel]; ring
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr0⟩
  have hg0 : Summable (fun k : ℕ ↦ d k * (0 : ℝ) ^ (e k + 1)) :=
    summable_zero.congr fun k ↦ by simp [zero_pow (Nat.succ_ne_zero _)]
  refine ⟨fun y hy ↦ Summable.of_norm_bounded hu fun k ↦ hg_bound k y hy,
    fun y hy ↦ Summable.of_norm_bounded hu fun k ↦ hg'_bound k y hy,
    fun y hy ↦ hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bound h0_mem hg0 hy, ?_⟩
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  simp [zero_pow (Nat.succ_ne_zero _)]

private lemma hasSum_arcsin_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / 4 ^ k * (x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)))
      (Real.arcsin x) := by
  have h_ser : ∀ t : ℝ, |t| < 1 →
      HasSum (fun k : ℕ ↦ centralBinomHalf k * t ^ (2 * k)) (1 / √(1 - t ^ 2)) := by
    intro t ht
    refine (hasSum_centralBinom_mul_half_pow ht).congr_fun fun k ↦ ?_
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, half_pow_two_mul_eq]
    ring
  have hx2 : |x| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have h_sum : Summable (fun k : ℕ ↦ |centralBinomHalf k| * |x| ^ (2 * k)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (by positivity) hx2)
    rw [abs_centralBinomHalf, pow_mul]
    exact mul_le_of_le_one_left (by positivity) (centralBinomHalf_le_one k)
  have h_deriv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt Real.arcsin (1 / √(1 - t ^ 2)) t := by
    intro t ht
    simpa using hasDerivAt_const_mul_arcsin_pow 1 0 ((abs_le_of_mem_uIcc_zero ht).trans_lt hx)
  have h_cont : ContinuousOn (fun t : ℝ ↦ 1 / √(1 - t ^ 2)) (Set.uIcc 0 x) := by
    simpa using continuousOn_const_mul_arcsin_pow_div_sqrt 1 0 hx
  have h := hasSum_mul_pow_succ_div_of_hasSum hx h_ser h_sum h_deriv h_cont Real.arcsin_zero
  refine h.congr_fun fun k ↦ ?_
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
  push_cast; rfl

/-- Power series expansion `∑_{k = 0}^∞ ((2k).choose k / 4^k) * (x^{2k + 1} / (2k + 1)) = arcsin x`
valid on the entire closed interval `|x| ≤ 1`. -/
theorem hasSum_arcsin {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) / 4 ^ k * (x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)))
      (Real.arcsin x) := by
  refine hasSum_of_abs_le_one_of_abs_lt_one summable_inv_succ_rpow_three_halves
    (fun k ↦ by fun_prop) (fun k y hy ↦ ?_) Real.continuous_arcsin.continuousOn
    (fun _ hy ↦ hasSum_arcsin_of_abs_lt_one hy) hx
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have hc_eq : ((2 * k).choose k : ℝ) / 4 ^ k = centralBinomHalf k := by
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
  rw [hc_eq, Real.norm_eq_abs, abs_mul, abs_div, abs_centralBinomHalf, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)]
  calc centralBinomHalf k * (|y| ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
      ≤ centralBinomHalf k * (1 / (2 * (k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg y) hy_abs) (by positivity))
          (centralBinomHalf_pos k).le
    _ ≤ (1 / √(2 * (k : ℝ) + 1)) * (1 / (2 * (k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (centralBinomHalf_le_inv_sqrt k) (by positivity)
    _ = 1 / (√(2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by rw [one_div_mul_one_div]
    _ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
        inv_sqrt_mul_self_le_inv_rpow_three_halves (by positivity) (by push_cast; linarith)

/-- Series representation `Real.arcsin x = ∑' k, ((2k).choose k / 4^k) * (x^{2k + 1} / (2k + 1))`
for `|x| ≤ 1`. -/
theorem arcsin_eq_tsum {x : ℝ} (hx : |x| ≤ 1) :
    Real.arcsin x =
      ∑' k : ℕ, ((2 * k).choose k : ℝ) / 4 ^ k * (x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) :=
  (hasSum_arcsin hx).tsum_eq.symm

private def invCentralBinomOdd (j : ℕ) : ℝ :=
  2 / (centralBinomHalf j * (2 * (j : ℝ) + 1))

private lemma invCentralBinomOdd_zero : invCentralBinomOdd 0 = 2 := by
  simp [invCentralBinomOdd]

private lemma two_mul_add_three_mul_invCentralBinomOdd_succ (j : ℕ) :
    (2 * (j : ℝ) + 3) * invCentralBinomOdd (j + 1) =
      (2 * (j : ℝ) + 2) * invCentralBinomOdd j := by
  have hc1 : centralBinomHalf (j + 1) ≠ 0 := (centralBinomHalf_pos (j + 1)).ne'
  have hc0 : centralBinomHalf j ≠ 0 := (centralBinomHalf_pos j).ne'
  have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have h2j3 : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
  have hrec := two_mul_succ_mul_centralBinomHalf_succ j
  dsimp [invCentralBinomOdd]
  push_cast
  have h3 : 2 * ((j : ℝ) + 1) + 1 = 2 * (j : ℝ) + 3 := by ring
  rw [h3]
  field_simp [hc1, hc0, h2j1, h2j3]
  linarith [hrec]

private lemma invCentralBinomOdd_pos (j : ℕ) : 0 < invCentralBinomOdd j := by
  dsimp [invCentralBinomOdd]
  have := centralBinomHalf_pos j
  positivity

private lemma invCentralBinomOdd_le_two (j : ℕ) : invCentralBinomOdd j ≤ 2 := by
  induction j with
  | zero => exact invCentralBinomOdd_zero.le
  | succ j ih =>
    have h2j3 : (0 : ℝ) < 2 * (j : ℝ) + 3 := by positivity
    rw [← mul_le_mul_iff_right₀ h2j3, two_mul_add_three_mul_invCentralBinomOdd_succ]
    nlinarith [invCentralBinomOdd_pos j]

private lemma invCentralBinomOdd_mul_pow_eq (j : ℕ) (x : ℝ) :
    invCentralBinomOdd j * x ^ (2 * j + 1) =
      (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1)) := by
  dsimp [invCentralBinomOdd]
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, two_mul_pow_odd_eq]
  have hchoose : ((2 * j).choose j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose j ▸ (Nat.centralBinom_pos j).ne')
  have h2j1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [hchoose, h2j1, h4]

private lemma invCentralBinomOdd_eq_four_pow_div (k : ℕ) :
    invCentralBinomOdd k =
      4 ^ (k + 1) / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
  dsimp [invCentralBinomOdd]
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
  have hpred := centralBinom_pred_eq (n := k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hpred
  have hsub : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [hsub] at hpred
  have hc1 : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.centralBinom_eq_two_mul_choose (k + 1) ▸ (Nat.centralBinom_pos (k + 1)).ne')
  have hc0 : ((2 * k).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose k ▸ (Nat.centralBinom_pos k).ne')
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  push_cast at hpred ⊢
  have h2k : 2 * (2 * ((k : ℝ) + 1) - 1) = 2 * (2 * (k : ℝ) + 1) := by ring
  rw [h2k] at hpred
  rw [pow_succ (4 : ℝ) k]
  field_simp [hc1, hc0, hk1, h2k1, h4]
  rw [hpred]
  field_simp [h2k1]
  ring

/-- Generating series `∑_{j = 0}^∞ (2x)^{2j + 1} / ((2j).choose j * (2j + 1)) =
2 * arcsin x / √(1 - x^2)` for `|x| < 1`. -/
theorem hasSum_two_mul_arcsin_div_sqrt {x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ ↦ (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1)))
      (2 * Real.arcsin x / √(1 - x ^ 2)) := by
  obtain ⟨r, hr0, hx_lt_r, hr1⟩ := exists_pos_lt_of_abs_lt hx
  have hx_mem : x ∈ Set.Ioo (-r) r := abs_lt.mp hx_lt_r
  obtain ⟨hS_sum, hS'_sum, hS_deriv, hS0⟩ := hasDerivAt_tsum_mul_pow_succ_on_Ioo
    (d := invCentralBinomOdd) (e := fun j ↦ 2 * j) zero_le_two hr0 hr1
    (fun j ↦ by rw [abs_of_pos (invCentralBinomOdd_pos j)]; exact invCentralBinomOdd_le_two j)
    (fun _ ↦ le_rfl) (fun j ↦ by omega)
  let g : ℕ → ℝ → ℝ := fun j y ↦ invCentralBinomOdd j * y ^ (2 * j + 1)
  let g' : ℕ → ℝ → ℝ := fun j y ↦ invCentralBinomOdd j * ((2 * j + 1 : ℕ) : ℝ) * y ^ (2 * j)
  let S : ℝ → ℝ := fun y ↦ ∑' j : ℕ, g j y
  let S' : ℝ → ℝ := fun y ↦ ∑' j : ℕ, g' j y
  have hode : ∀ y ∈ Set.Ioo (-r) r, (1 - y ^ 2) * S' y - y * S y = 2 := by
    intro y hy
    have hg'0 : g' 0 y = 2 := by simp [g', invCentralBinomOdd_zero]
    have hshift : (∑' j : ℕ, g' (j + 1) y) = ∑' j : ℕ, (y ^ 2 * g' j y + y * g j y) := by
      refine tsum_congr fun j ↦ ?_
      dsimp only [g', g]
      have hrec := two_mul_add_three_mul_invCentralBinomOdd_succ j
      push_cast
      have hexp : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [hexp, pow_add y (2 * j) 2, pow_succ y (2 * j)]
      linear_combination y ^ (2 * j + 2) * hrec
    have hadd := ((hS'_sum y hy).mul_left (y ^ 2)).tsum_add ((hS_sum y hy).mul_left y)
    have hS'_eq : S' y = 2 + (y ^ 2 * S' y + y * S y) :=
      calc S' y = g' 0 y + ∑' j : ℕ, g' (j + 1) y := (hS'_sum y hy).tsum_eq_zero_add
        _ = 2 + ∑' j : ℕ, (y ^ 2 * g' j y + y * g j y) := by rw [hg'0, hshift]
        _ = 2 + (y ^ 2 * S' y + y * S y) := by rw [hadd, tsum_mul_left, tsum_mul_left]
    linarith [hS'_eq]
  have hG_deriv : ∀ y ∈ Set.Ioo (-r) r,
      HasDerivAt (fun z ↦ 2 * Real.arcsin z) (2 / √(1 - y ^ 2)) y := fun y hy ↦ by
    simpa using hasDerivAt_const_mul_arcsin_pow 2 0 ((abs_lt.mpr hy).trans hr1)
  have hSx := eq_div_sqrt_of_one_sub_sq_mul_deriv_sub hr0 hr1 hS_deriv hG_deriv hode hS0
    (by simp) hx_mem
  rw [← hSx]
  exact (hS_sum x hx_mem).hasSum.congr_fun fun j ↦ (invCentralBinomOdd_mul_pow_eq j x).symm

/-- Generating series `∑_{k = 1}^∞ (2x)^{2k - 1} / ((2k).choose k * k) =
arcsin x / √(1 - x^2)` for `|x| < 1`, indexed over `k + 1`. -/
theorem hasSum_arcsin_div_sqrt {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦
      (2 * x) ^ (2 * (k + 1) - 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)))
      (Real.arcsin x / √(1 - x ^ 2)) := by
  have h := (hasSum_two_mul_arcsin_div_sqrt hx).mul_left (1 / 2 : ℝ)
  have hrhs : (1 / 2 : ℝ) * (2 * Real.arcsin x / √(1 - x ^ 2)) =
      Real.arcsin x / √(1 - x ^ 2) := by ring
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  rw [← invCentralBinomOdd_mul_pow_eq, invCentralBinomOdd_eq_four_pow_div]
  have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hexp, two_mul_pow_odd_eq, pow_succ (4 : ℝ) k]
  ring

private lemma hasSum_arcsin_sq_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦
      (1 / 2 : ℝ) * ((2 * x) ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2)))
      (Real.arcsin x ^ 2) := by
  have h_ser : ∀ t : ℝ, |t| < 1 →
      HasSum (fun k : ℕ ↦ invCentralBinomOdd k * t ^ (2 * k + 1))
        (2 * Real.arcsin t / √(1 - t ^ 2)) := fun t ht ↦
    (hasSum_two_mul_arcsin_div_sqrt ht).congr_fun fun k ↦ invCentralBinomOdd_mul_pow_eq k t
  have h_sum : Summable (fun k : ℕ ↦ |invCentralBinomOdd k| * |x| ^ (2 * k + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_linear_mul_even_pow (abs_nonneg x) hx (C := 2))
    rw [abs_of_pos (invCentralBinomOdd_pos k), pow_succ]
    calc invCentralBinomOdd k * (|x| ^ (2 * k) * |x|)
        ≤ invCentralBinomOdd k * |x| ^ (2 * k) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hx.le)
            (invCentralBinomOdd_pos k).le
      _ ≤ 2 * (2 * (k : ℝ) + 1) * |x| ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (by nlinarith [invCentralBinomOdd_le_two k]) (by positivity)
  have h_deriv : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt (fun z ↦ Real.arcsin z ^ 2) (2 * Real.arcsin t / √(1 - t ^ 2)) t := by
    intro t ht
    simpa using hasDerivAt_const_mul_arcsin_pow 1 1 ((abs_le_of_mem_uIcc_zero ht).trans_lt hx)
  have h_cont : ContinuousOn (fun t : ℝ ↦ 2 * Real.arcsin t / √(1 - t ^ 2)) (Set.uIcc 0 x) := by
    simpa using continuousOn_const_mul_arcsin_pow_div_sqrt 2 1 hx
  have h := hasSum_mul_pow_succ_div_of_hasSum hx h_ser h_sum h_deriv h_cont (by simp)
  refine h.congr_fun fun k ↦ ?_
  rw [invCentralBinomOdd_eq_four_pow_div]
  have hexp : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  rw [hexp, two_mul_pow_even_succ_eq]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hk1 ⊢
  field_simp [hk1]

/-- Power series expansion `(arcsin x)^2 = (1 / 2) ∑_{k = 1}^∞ (2x)^{2k} / ((2k).choose k * k^2)`
valid on the entire closed interval `|x| ≤ 1`, indexed over `k + 1`. -/
theorem hasSum_arcsin_sq {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦
      (1 / 2 : ℝ) * ((2 * x) ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2)))
      (Real.arcsin x ^ 2) := by
  refine hasSum_of_abs_le_one_of_abs_lt_one summable_inv_succ_rpow_three_halves
    (fun k ↦ by fun_prop) (fun k y hy ↦ ?_) (Real.continuous_arcsin.pow 2).continuousOn
    (fun _ hy ↦ hasSum_arcsin_sq_of_abs_lt_one hy) hx
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have hterm : (1 / 2 : ℝ) * ((2 * y) ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2)) =
      (1 / 2 : ℝ) * ((1 / centralBinomHalf (k + 1)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) *
        y ^ (2 * (k + 1)) := by
    rw [two_mul_pow_even_succ_eq, Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
    have hc : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (Nat.centralBinom_eq_two_mul_choose (k + 1) ▸ (Nat.centralBinom_pos (k + 1)).ne')
    have h4 : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    field_simp [hc, h4]
  have hpos_coef : 0 ≤ (1 / 2 : ℝ) *
      ((1 / centralBinomHalf (k + 1)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    have := centralBinomHalf_pos (k + 1); positivity
  rw [hterm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos_coef, abs_pow]
  calc (1 / 2 : ℝ) * ((1 / centralBinomHalf (k + 1)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) *
        |y| ^ (2 * (k + 1))
      ≤ (1 / 2 : ℝ) * ((1 / centralBinomHalf (k + 1)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg y) hy_abs) hpos_coef
    _ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
        linarith [inv_centralBinomHalf_succ_div_sq_le k]

/-- Series representation `Real.arcsin x ^ 2 = (1 / 2) * ∑' k, (2x)^{2(k + 1)} /
((2(k + 1)).choose (k + 1) * (k + 1)^2)` for `|x| ≤ 1`. -/
theorem arcsin_sq_eq_half_tsum {x : ℝ} (hx : |x| ≤ 1) :
    Real.arcsin x ^ 2 = (1 / 2 : ℝ) * ∑' k : ℕ,
      (2 * x) ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have h : HasSum (fun k : ℕ ↦ (2 * x) ^ (2 * (k + 1)) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2))
      (2 * Real.arcsin x ^ 2) :=
    ((hasSum_arcsin_sq hx).mul_left 2).congr_fun fun k ↦ by ring
  linarith [h.tsum_eq]

private lemma hasSum_centralBinomHalf_oddHarmonicSq_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ centralBinomHalf k * oddHarmonicSq k * x ^ (2 * k))
      ((1 / 2 : ℝ) * Real.arcsin x ^ 2 / √(1 - x ^ 2)) := by
  obtain ⟨r, hr0, hx_lt_r, hr1⟩ := exists_pos_lt_of_abs_lt hx
  have hx_mem : x ∈ Set.Ioo (-r) r := abs_lt.mp hx_lt_r
  obtain ⟨hU_sum, hU'_sum, hU_deriv, hU0⟩ := hasDerivAt_tsum_mul_pow_succ_on_Ioo
    (d := fun k ↦ centralBinomHalf (k + 1) * oddHarmonicSq (k + 1))
    (e := fun k ↦ 2 * k + 1) (C := Real.pi ^ 2 / 8) (by positivity) hr0 hr1
    (fun k ↦ by
      rw [abs_mul, abs_centralBinomHalf, abs_of_nonneg (oddHarmonicSq_nonneg (k + 1))]
      exact (mul_le_of_le_one_left (oddHarmonicSq_nonneg _) (centralBinomHalf_le_one _)).trans
        (oddHarmonicSq_le_pi_sq_div_eight _))
    (fun k ↦ by omega) (fun _ ↦ le_rfl)
  let g : ℕ → ℝ → ℝ := fun k y ↦
    (centralBinomHalf (k + 1) * oddHarmonicSq (k + 1)) * y ^ (2 * k + 1 + 1)
  let g' : ℕ → ℝ → ℝ := fun k y ↦
    (centralBinomHalf (k + 1) * oddHarmonicSq (k + 1)) * ((2 * k + 1 + 1 : ℕ) : ℝ) *
      y ^ (2 * k + 1)
  let U : ℝ → ℝ := fun y ↦ ∑' k : ℕ, g k y
  let U' : ℝ → ℝ := fun y ↦ ∑' k : ℕ, g' k y
  have hode : ∀ y ∈ Set.Ioo (-r) r, (1 - y ^ 2) * U' y - y * U y = Real.arcsin y := by
    intro y hy
    have hy1 : |y| ≤ 1 := (abs_lt.mpr hy).le.trans hr1.le
    have harcsin : HasSum
        (fun k : ℕ ↦ centralBinomHalf k * (y ^ (2 * k + 1) / (2 * (k : ℝ) + 1)))
        (Real.arcsin y) :=
      (hasSum_arcsin hy1).congr_fun fun k ↦ by
        rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
    let p : ℕ → ℝ := fun k ↦
      (2 * (k : ℝ) + 1) * centralBinomHalf k * oddHarmonicSq k * y ^ (2 * k + 1)
    have hp_eq_sub : ∀ k : ℕ,
        p k = g' k y - centralBinomHalf k * (y ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
      intro k
      have hrec := two_mul_succ_mul_centralBinomHalf_succ k
      have hG := oddHarmonicSq_succ k
      have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      dsimp only [p, g']
      have hcast : ((2 * k + 1 + 1 : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
      have hprod : (centralBinomHalf (k + 1) * oddHarmonicSq (k + 1)) *
          (2 * ((k : ℝ) + 1)) =
          (2 * (k : ℝ) + 1) * centralBinomHalf k * oddHarmonicSq (k + 1) := by
        linear_combination oddHarmonicSq (k + 1) * hrec
      rw [hcast, hprod, hG]
      field_simp [h2k1]
      ring
    have hp_sum : Summable p :=
      ((hU'_sum y hy).sub harcsin.summable).congr fun k ↦ (hp_eq_sub k).symm
    have hp_tsum : (∑' k : ℕ, p k) = U' y - Real.arcsin y := by
      rw [show p = fun k ↦ g' k y - centralBinomHalf k * (y ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
        from funext hp_eq_sub, (hU'_sum y hy).tsum_sub harcsin.summable, harcsin.tsum_eq]
    have hp_shift : (∑' k : ℕ, p k) = y ^ 2 * U' y + y * U y := by
      rw [hp_sum.tsum_eq_zero_add]
      have hp0 : p 0 = 0 := by simp [p]
      rw [hp0, zero_add]
      have hadd := ((hU'_sum y hy).mul_left (y ^ 2)).tsum_add ((hU_sum y hy).mul_left y)
      have hcongr : (∑' k : ℕ, p (k + 1)) = ∑' k : ℕ, (y ^ 2 * g' k y + y * g k y) := by
        refine tsum_congr fun k ↦ ?_
        dsimp only [p, g', g]
        push_cast
        have hexp : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
        rw [hexp, pow_add y (2 * k + 1) 2, pow_add y (2 * k + 1) 1]
        ring
      rw [hcongr, hadd, tsum_mul_left, tsum_mul_left]
    linarith [hp_tsum, hp_shift]
  have hG_deriv : ∀ y ∈ Set.Ioo (-r) r,
      HasDerivAt (fun z ↦ (1 / 2 : ℝ) * Real.arcsin z ^ 2)
        (Real.arcsin y / √(1 - y ^ 2)) y := fun y hy ↦ by
    convert hasDerivAt_const_mul_arcsin_pow (1 / 2) 1 ((abs_lt.mpr hy).trans hr1) using 1
    push_cast; ring
  have hUx := eq_div_sqrt_of_one_sub_sq_mul_deriv_sub hr0 hr1 hU_deriv hG_deriv hode hU0
    (by simp) hx_mem
  have h_succ : HasSum (fun k : ℕ ↦
      centralBinomHalf (k + 1) * oddHarmonicSq (k + 1) * x ^ (2 * (k + 1)))
      ((1 / 2 : ℝ) * Real.arcsin x ^ 2 / √(1 - x ^ 2)) :=
    (hUx ▸ (hU_sum x hx_mem).hasSum).congr_fun fun k ↦ by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  have h_full := (hasSum_nat_add_iff
    (f := fun k : ℕ ↦ centralBinomHalf k * oddHarmonicSq k * x ^ (2 * k)) 1).mp h_succ
  simpa using h_full

private lemma hasSum_arcsin_cube_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦
      6 * (((2 * k).choose k : ℝ) * oddHarmonicSq k / (4 ^ k * (2 * (k : ℝ) + 1)) *
        x ^ (2 * k + 1)))
      (Real.arcsin x ^ 3) := by
  have h_ser : ∀ t : ℝ, |t| < 1 →
      HasSum (fun k : ℕ ↦ (6 * centralBinomHalf k * oddHarmonicSq k) * t ^ (2 * k))
        (3 * Real.arcsin t ^ 2 / √(1 - t ^ 2)) := by
    intro t ht
    have h := (hasSum_centralBinomHalf_oddHarmonicSq_of_abs_lt_one ht).mul_left 6
    have hrhs : 6 * ((1 / 2 : ℝ) * Real.arcsin t ^ 2 / √(1 - t ^ 2)) =
        3 * Real.arcsin t ^ 2 / √(1 - t ^ 2) := by ring
    rw [hrhs] at h
    exact h.congr_fun fun k ↦ by ring
  have hx2 : |x| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have h_sum : Summable (fun k : ℕ ↦
      |6 * centralBinomHalf k * oddHarmonicSq k| * |x| ^ (2 * k)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hx2).mul_left (6 * (Real.pi ^ 2 / 8)))
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6), abs_centralBinomHalf,
      abs_of_nonneg (oddHarmonicSq_nonneg k), pow_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_of_le_one_right (by positivity) (centralBinomHalf_le_one k))
        (oddHarmonicSq_le_pi_sq_div_eight k) (oddHarmonicSq_nonneg k) (by positivity))
      (by positivity)
  have h_deriv : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt (fun z ↦ Real.arcsin z ^ 3) (3 * Real.arcsin t ^ 2 / √(1 - t ^ 2)) t := by
    intro t ht
    simpa using hasDerivAt_const_mul_arcsin_pow 1 2 ((abs_le_of_mem_uIcc_zero ht).trans_lt hx)
  have h_cont : ContinuousOn
      (fun t : ℝ ↦ 3 * Real.arcsin t ^ 2 / √(1 - t ^ 2)) (Set.uIcc 0 x) := by
    simpa using continuousOn_const_mul_arcsin_pow_div_sqrt 3 2 hx
  have h := hasSum_mul_pow_succ_div_of_hasSum hx h_ser h_sum h_deriv h_cont (by simp)
  refine h.congr_fun fun k ↦ ?_
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [h4, h2k1]

/-- Power series expansion `(arcsin x)^3 = 6 ∑_{k = 0}^∞ ((2k).choose k * G(k)) /
(4^k * (2k + 1)) * x^{2k + 1}` valid on the entire closed interval `|x| ≤ 1`. -/
theorem hasSum_arcsin_cube {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦
      6 * (((2 * k).choose k : ℝ) * oddHarmonicSq k / (4 ^ k * (2 * (k : ℝ) + 1)) *
        x ^ (2 * k + 1)))
      (Real.arcsin x ^ 3) := by
  refine hasSum_of_abs_le_one_of_abs_lt_one
    (summable_inv_succ_rpow_three_halves.mul_left (6 * (Real.pi ^ 2 / 8)))
    (fun k ↦ by fun_prop) (fun k y hy ↦ ?_) (Real.continuous_arcsin.pow 3).continuousOn
    (fun _ hy ↦ hasSum_arcsin_cube_of_abs_lt_one hy) hx
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have hterm : 6 * (((2 * k).choose k : ℝ) * oddHarmonicSq k / (4 ^ k * (2 * (k : ℝ) + 1)) *
      y ^ (2 * k + 1)) =
      (6 * oddHarmonicSq k) * (centralBinomHalf k / (2 * (k : ℝ) + 1)) * y ^ (2 * k + 1) := by
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h4, h2k1]
  have hG0 : 0 ≤ 6 * oddHarmonicSq k := mul_nonneg (by positivity) (oddHarmonicSq_nonneg k)
  have hc0 : 0 ≤ centralBinomHalf k / (2 * (k : ℝ) + 1) :=
    div_nonneg (centralBinomHalf_pos k).le (by positivity)
  rw [hterm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hG0, abs_of_nonneg hc0, abs_pow]
  have hc_bound : centralBinomHalf k / (2 * (k : ℝ) + 1) ≤
      1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    calc centralBinomHalf k / (2 * (k : ℝ) + 1)
        ≤ (1 / √(2 * (k : ℝ) + 1)) / (2 * (k : ℝ) + 1) :=
          div_le_div_of_nonneg_right (centralBinomHalf_le_inv_sqrt k) (by positivity)
      _ = 1 / (√(2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by rw [div_div]
      _ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
          inv_sqrt_mul_self_le_inv_rpow_three_halves (by positivity) (by push_cast; linarith)
  calc 6 * oddHarmonicSq k * (centralBinomHalf k / (2 * (k : ℝ) + 1)) * |y| ^ (2 * k + 1)
      ≤ 6 * oddHarmonicSq k * (centralBinomHalf k / (2 * (k : ℝ) + 1)) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg y) hy_abs) (mul_nonneg hG0 hc0)
    _ ≤ (6 * (Real.pi ^ 2 / 8)) * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [mul_one]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (oddHarmonicSq_le_pi_sq_div_eight k)
          (by positivity)) hc_bound hc0 (by positivity)

/-- Series representation `Real.arcsin x ^ 3 = 6 * ∑' k, ((2k).choose k * G(k)) /
(4^k * (2k + 1)) * x^{2k + 1}` for `|x| ≤ 1`. -/
theorem arcsin_cube_eq_six_mul_tsum {x : ℝ} (hx : |x| ≤ 1) :
    Real.arcsin x ^ 3 = 6 * ∑' k : ℕ,
      ((2 * k).choose k : ℝ) * oddHarmonicSq k / (4 ^ k * (2 * (k : ℝ) + 1)) *
        x ^ (2 * k + 1) := by
  have h : HasSum (fun k : ℕ ↦ ((2 * k).choose k : ℝ) * oddHarmonicSq k /
      (4 ^ k * (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1)) ((1 / 6 : ℝ) * Real.arcsin x ^ 3) :=
    ((hasSum_arcsin_cube hx).mul_left (1 / 6 : ℝ)).congr_fun fun k ↦ by ring
  linarith [h.tsum_eq]

private lemma hasSum_invCentralBinomOdd_evenHarmonicSq_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ invCentralBinomOdd k * evenHarmonicSq (k + 1) * x ^ (2 * k + 1))
      ((1 / 3 : ℝ) * Real.arcsin x ^ 3 / √(1 - x ^ 2)) := by
  obtain ⟨r, hr0, hx_lt_r, hr1⟩ := exists_pos_lt_of_abs_lt hx
  have hx_mem : x ∈ Set.Ioo (-r) r := abs_lt.mp hx_lt_r
  obtain ⟨hV_sum, hV'_sum, hV_deriv, hV0⟩ := hasDerivAt_tsum_mul_pow_succ_on_Ioo
    (d := fun k ↦ invCentralBinomOdd k * evenHarmonicSq (k + 1))
    (e := fun k ↦ 2 * k) (C := 2 * (Real.pi ^ 2 / 24)) (by positivity) hr0 hr1
    (fun k ↦ by
      rw [abs_mul, abs_of_pos (invCentralBinomOdd_pos k),
        abs_of_nonneg (evenHarmonicSq_nonneg (k + 1))]
      exact mul_le_mul (invCentralBinomOdd_le_two k)
        (evenHarmonicSq_le_pi_sq_div_twenty_four (k + 1))
        (evenHarmonicSq_nonneg (k + 1)) zero_le_two)
    (fun _ ↦ le_rfl) (fun k ↦ by omega)
  let g : ℕ → ℝ → ℝ := fun k y ↦
    (invCentralBinomOdd k * evenHarmonicSq (k + 1)) * y ^ (2 * k + 1)
  let g' : ℕ → ℝ → ℝ := fun k y ↦
    (invCentralBinomOdd k * evenHarmonicSq (k + 1)) * ((2 * k + 1 : ℕ) : ℝ) * y ^ (2 * k)
  let V : ℝ → ℝ := fun y ↦ ∑' k : ℕ, g k y
  let V' : ℝ → ℝ := fun y ↦ ∑' k : ℕ, g' k y
  have hode : ∀ y ∈ Set.Ioo (-r) r, (1 - y ^ 2) * V' y - y * V y = Real.arcsin y ^ 2 := by
    intro y hy
    have hy1 : |y| ≤ 1 := (abs_lt.mpr hy).le.trans hr1.le
    have harcsin2 := hasSum_arcsin_sq hy1
    have hg'0 : g' 0 y = 0 := by simp [g']
    have hterm_eq : ∀ k : ℕ, g' (k + 1) y =
        (y ^ 2 * g' k y + y * g k y) +
          (1 / 2 : ℝ) * ((2 * y) ^ (2 * (k + 1)) /
            (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
      intro k
      have hrec := two_mul_add_three_mul_invCentralBinomOdd_succ k
      have hH := evenHarmonicSq_succ (k := k + 1) (by omega)
      have hb := invCentralBinomOdd_eq_four_pow_div k
      have hc : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr
          (Nat.centralBinom_eq_two_mul_choose (k + 1) ▸ (Nat.centralBinom_pos (k + 1)).ne')
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [g', g]
      have h3 : ((2 * (k + 1) + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 3 := by push_cast; ring
      have hprod : (invCentralBinomOdd (k + 1) * evenHarmonicSq (k + 2)) *
          ((2 * (k + 1) + 1 : ℕ) : ℝ) =
          (2 * (k : ℝ) + 2) * invCentralBinomOdd k * evenHarmonicSq (k + 2) := by
        rw [h3]; linear_combination evenHarmonicSq (k + 2) * hrec
      rw [hprod, show k + 2 = (k + 1) + 1 by omega, hH, two_mul_pow_even_succ_eq]
      have hrem : (2 * (k : ℝ) + 2) * invCentralBinomOdd k *
          (1 / (2 * ((k + 1 : ℕ) : ℝ)) ^ 2) =
          (1 / 2 : ℝ) * (4 ^ (k + 1) /
            (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
        rw [hb]; push_cast at hk1 ⊢; field_simp [hc, hk1]
      rw [mul_add, add_mul, hrem]
      have hexp1 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hexp1, pow_add y (2 * k) 2, pow_succ y (2 * k)]
      push_cast
      ring
    have hadd1 := ((hV'_sum y hy).mul_left (y ^ 2)).add ((hV_sum y hy).mul_left y)
    have hadd2 := hadd1.tsum_add harcsin2.summable
    have hadd1_tsum := ((hV'_sum y hy).mul_left (y ^ 2)).tsum_add ((hV_sum y hy).mul_left y)
    have hV'_eq : V' y = (y ^ 2 * V' y + y * V y) + Real.arcsin y ^ 2 :=
      calc V' y = g' 0 y + ∑' k : ℕ, g' (k + 1) y := (hV'_sum y hy).tsum_eq_zero_add
        _ = ∑' k : ℕ, ((y ^ 2 * g' k y + y * g k y) +
              (1 / 2 : ℝ) * ((2 * y) ^ (2 * (k + 1)) /
                (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2))) := by
            rw [hg'0, zero_add, show (fun k ↦ g' (k + 1) y) = _ from funext hterm_eq]
        _ = (y ^ 2 * V' y + y * V y) + Real.arcsin y ^ 2 := by
            rw [hadd2, harcsin2.tsum_eq, hadd1_tsum, tsum_mul_left, tsum_mul_left]
    linarith [hV'_eq]
  have hG_deriv : ∀ y ∈ Set.Ioo (-r) r,
      HasDerivAt (fun z ↦ (1 / 3 : ℝ) * Real.arcsin z ^ 3)
        (Real.arcsin y ^ 2 / √(1 - y ^ 2)) y := fun y hy ↦ by
    convert hasDerivAt_const_mul_arcsin_pow (1 / 3) 2 ((abs_lt.mpr hy).trans hr1) using 1
    push_cast; ring
  have hVx := eq_div_sqrt_of_one_sub_sq_mul_deriv_sub hr0 hr1 hV_deriv hG_deriv hode hV0
    (by simp) hx_mem
  exact hVx ▸ (hV_sum x hx_mem).hasSum

private lemma hasSum_arcsin_fourth_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦
      6 * (4 ^ (k + 1) * evenHarmonicSq (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) *
          x ^ (2 * (k + 1))))
      (Real.arcsin x ^ 4) := by
  have h_ser : ∀ t : ℝ, |t| < 1 →
      HasSum (fun k : ℕ ↦ (12 * invCentralBinomOdd k * evenHarmonicSq (k + 1)) * t ^ (2 * k + 1))
        (4 * Real.arcsin t ^ 3 / √(1 - t ^ 2)) := by
    intro t ht
    have h := (hasSum_invCentralBinomOdd_evenHarmonicSq_of_abs_lt_one ht).mul_left 12
    have hrhs : 12 * ((1 / 3 : ℝ) * Real.arcsin t ^ 3 / √(1 - t ^ 2)) =
        4 * Real.arcsin t ^ 3 / √(1 - t ^ 2) := by ring
    rw [hrhs] at h
    exact h.congr_fun fun k ↦ by ring
  have h_sum : Summable (fun k : ℕ ↦
      |12 * invCentralBinomOdd k * evenHarmonicSq (k + 1)| * |x| ^ (2 * k + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_linear_mul_even_pow (abs_nonneg x) hx (C := 24 * (Real.pi ^ 2 / 24)))
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 12),
      abs_of_pos (invCentralBinomOdd_pos k), abs_of_nonneg (evenHarmonicSq_nonneg (k + 1)),
      pow_succ]
    calc 12 * invCentralBinomOdd k * evenHarmonicSq (k + 1) * (|x| ^ (2 * k) * |x|)
        ≤ 24 * (Real.pi ^ 2 / 24) * |x| ^ (2 * k) := by
          refine mul_le_mul
            (by nlinarith [invCentralBinomOdd_le_two k,
              evenHarmonicSq_le_pi_sq_div_twenty_four (k + 1),
              evenHarmonicSq_nonneg (k + 1), invCentralBinomOdd_pos k])
            (mul_le_of_le_one_right (by positivity) hx.le)
            (by positivity) (by positivity)
      _ ≤ 24 * (Real.pi ^ 2 / 24) * (2 * (k : ℝ) + 1) * |x| ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
  have h_deriv : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt (fun z ↦ Real.arcsin z ^ 4) (4 * Real.arcsin t ^ 3 / √(1 - t ^ 2)) t := by
    intro t ht
    simpa using hasDerivAt_const_mul_arcsin_pow 1 3 ((abs_le_of_mem_uIcc_zero ht).trans_lt hx)
  have h_cont : ContinuousOn
      (fun t : ℝ ↦ 4 * Real.arcsin t ^ 3 / √(1 - t ^ 2)) (Set.uIcc 0 x) := by
    simpa using continuousOn_const_mul_arcsin_pow_div_sqrt 4 3 hx
  have h := hasSum_mul_pow_succ_div_of_hasSum hx h_ser h_sum h_deriv h_cont (by simp)
  refine h.congr_fun fun k ↦ ?_
  rw [invCentralBinomOdd_eq_four_pow_div]
  have hexp : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  rw [hexp]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hk1 ⊢
  field_simp [hk1]
  ring

/-- Power series expansion `(arcsin x)^4 = 6 ∑_{k = 1}^∞ (4^k * H(k)) /
((2k).choose k * k^2) * x^{2k}` valid on the entire closed interval `|x| ≤ 1`, indexed over
`k + 1`. -/
theorem hasSum_arcsin_fourth {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦
      6 * (4 ^ (k + 1) * evenHarmonicSq (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) *
          x ^ (2 * (k + 1))))
      (Real.arcsin x ^ 4) := by
  refine hasSum_of_abs_le_one_of_abs_lt_one
    (summable_inv_succ_rpow_three_halves.mul_left (12 * (Real.pi ^ 2 / 24)))
    (fun k ↦ by fun_prop) (fun k y hy ↦ ?_) (Real.continuous_arcsin.pow 4).continuousOn
    (fun _ hy ↦ hasSum_arcsin_fourth_of_abs_lt_one hy) hx
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have hterm : 6 * (4 ^ (k + 1) * evenHarmonicSq (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) * y ^ (2 * (k + 1))) =
      (6 * evenHarmonicSq (k + 1)) *
        ((1 / centralBinomHalf (k + 1)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) *
          y ^ (2 * (k + 1)) := by
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
    have hc : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (Nat.centralBinom_eq_two_mul_choose (k + 1) ▸ (Nat.centralBinom_pos (k + 1)).ne')
    have h4 : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    field_simp [hc, h4]
  have hH0 : 0 ≤ 6 * evenHarmonicSq (k + 1) :=
    mul_nonneg (by positivity) (evenHarmonicSq_nonneg (k + 1))
  have hc0 : 0 ≤ (1 / centralBinomHalf (k + 1)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have := centralBinomHalf_pos (k + 1); positivity
  rw [hterm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hH0, abs_of_nonneg hc0, abs_pow]
  calc 6 * evenHarmonicSq (k + 1) *
        ((1 / centralBinomHalf (k + 1)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) * |y| ^ (2 * (k + 1))
      ≤ 6 * evenHarmonicSq (k + 1) *
          ((1 / centralBinomHalf (k + 1)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg y) hy_abs) (mul_nonneg hH0 hc0)
    _ ≤ (6 * (Real.pi ^ 2 / 24)) *
          (2 * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
        rw [mul_one]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (evenHarmonicSq_le_pi_sq_div_twenty_four (k + 1))
            (by positivity))
          (inv_centralBinomHalf_succ_div_sq_le k) hc0 (by positivity)
    _ = (12 * (Real.pi ^ 2 / 24)) * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by ring

/-- Series representation `Real.arcsin x ^ 4 = 6 * ∑' k, 4^{k + 1} * H(k + 1) /
((2(k + 1)).choose (k + 1) * (k + 1)^2) * x^{2(k + 1)}` for `|x| ≤ 1`. -/
theorem arcsin_fourth_eq_six_mul_tsum {x : ℝ} (hx : |x| ≤ 1) :
    Real.arcsin x ^ 4 = 6 * ∑' k : ℕ,
      4 ^ (k + 1) * evenHarmonicSq (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) *
          x ^ (2 * (k + 1)) := by
  have h : HasSum (fun k : ℕ ↦ 4 ^ (k + 1) * evenHarmonicSq (k + 1) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) * x ^ (2 * (k + 1)))
      ((1 / 6 : ℝ) * Real.arcsin x ^ 4) :=
    ((hasSum_arcsin_fourth hx).mul_left (1 / 6 : ℝ)).congr_fun fun k ↦ by ring
  linarith [h.tsum_eq]

end

end Papers.arxiv_2511_18032
