module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Liu, Jinjin Ma, Binjie Chang, Xinhua
   Xiong, "Effective Upper Bound Estimates for $|\zeta'(1/2+it)|$ via Exponential Sums",
   arXiv:2510.02041v1, https://arxiv.org/abs/2510.02041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_02041/README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2510_02041.TailSum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Proof of Theorem 1.1: Effective Upper Bound on `|ζ'(1/2 + i t)|`

This module formalizes Section 3 (`riemann-zeta.tex` lines 361–378) of Liu, Ma, Chang, and Xiong
(`arXiv:2510.02041v1`):

- `Papers.arxiv_2510_02041.norm_sum_Icc_one_floor_le`: sharp lower-tail bound
  `‖∑_{n=1}^{⌊u⌋₊} (log n)/n^{1/2 + i t}‖ ≤ 2 u^{1/2} log u - 4 u^{1/2} + 4.499` for `u ≥ exp 2`.
- `Papers.arxiv_2510_02041.theorem1_1`: for all `t ≥ exp 2`,
  `‖deriv riemannZeta (1/2 + t * I)‖ ≤`
  `2 * t ^ (1/2) * Real.log t - 4 * t ^ (1/2) + 8.047 * Real.log t + 6.399`.

## Source correspondence

- `riemann-zeta.tex` Section 1 & Section 3, Theorem `\label{theorem1.1}` (Eqs. `\label{74}`,
  lines 76–81 & 361–378): `norm_sum_Icc_one_floor_le`, `theorem1_1`.

## Formalization Notes

1. In `riemann-zeta.tex` line 368 (Eq. `\label{8}`), the intermediate inequality
   `|\sum_{n=1}^{[t]} (\log n)/n^s| \le \int_0^t (\log u)/u^{1/2} du = 2 t^{1/2}(\log t - 2)`
   fails near `t = e^2` because `u \mapsto (\log u)/u^{1/2}` increases on `[1, e^2]`. Splitting the
   lower tail at `n = 8` and pairing `I₁` with `D(⌊t²⌋₊, s)` yields the exact bound of
   Theorem `\label{theorem1.1}` for all `t ≥ e^2`; see `README.md#formalization-notes`.
-/

@[expose] public section

open Complex Real Filter Topology Set MeasureTheory Finset
open scoped Interval

namespace Papers.arxiv_2510_02041

private noncomputable def sqrtLogAntideriv (u : ℝ) : ℝ :=
  2 * u ^ (1 / 2 : ℝ) * (Real.log u - 2)

private lemma hasDerivAt_sqrt_of_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * u ^ ((1 / 2 : ℝ) - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hfn : (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) = Real.sqrt := by
    ext x; exact (Real.sqrt_eq_rpow x).symm
  rw [hfn] at hd
  refine hd.congr_deriv ?_
  have hpow : u ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt u)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu.le,
      ← Real.sqrt_eq_rpow]
  rw [hpow]; ring

private lemma hasDerivAt_sqrtLogAntideriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt sqrtLogAntideriv (Real.log u / Real.sqrt u) u := by
  have hd_pow : HasDerivAt (fun x : ℝ ↦ 2 * x ^ (1 / 2 : ℝ))
      (2 * ((1 / 2 : ℝ) * u ^ ((1 / 2 : ℝ) - 1))) u :=
    (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul 2
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log x - 2) (1 / u) u := by
    simpa [one_div] using (Real.hasDerivAt_log hu.ne').sub_const (2 : ℝ)
  refine (hd_pow.mul hd_log).congr_deriv ?_
  have hpow1 : u ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt u)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu.le,
      ← Real.sqrt_eq_rpow]
  have hpow2 : u ^ (1 / 2 : ℝ) * (1 / u) = (Real.sqrt u)⁻¹ := by
    rw [← Real.sqrt_eq_rpow]
    set r := Real.sqrt u
    have hr : 0 < r := Real.sqrt_pos.mpr hu
    have hu_eq : u = r ^ 2 := (Real.sq_sqrt hu.le).symm
    rw [hu_eq]
    field_simp [hr.ne']
  rw [hpow1]
  calc 2 * ((1 / 2 : ℝ) * (Real.sqrt u)⁻¹) * (Real.log u - 2) +
          2 * u ^ (1 / 2 : ℝ) * (1 / u)
      = (Real.sqrt u)⁻¹ * (Real.log u - 2) + 2 * (u ^ (1 / 2 : ℝ) * (1 / u)) := by ring
    _ = (Real.sqrt u)⁻¹ * (Real.log u - 2) + 2 * (Real.sqrt u)⁻¹ := by rw [hpow2]
    _ = Real.log u / Real.sqrt u := by ring

private lemma antitoneOn_log_div_sqrt_Ici_exp_two :
    AntitoneOn (fun u : ℝ ↦ Real.log u / Real.sqrt u) (Ici (Real.exp 2)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 2) hu
    exact ((Real.continuousAt_log hu_pos.ne').div
      (Real.continuous_sqrt.continuousAt) (Real.sqrt_pos.mpr hu_pos).ne').continuousWithinAt
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 2) (interior_subset hu)
    exact ((Real.differentiableAt_log hu_pos.ne').div
      (hasDerivAt_sqrt_of_pos hu_pos).differentiableAt
      (Real.sqrt_pos.mpr hu_pos).ne').differentiableWithinAt
  · intro u hu
    have hu_ge : Real.exp 2 ≤ u := interior_subset hu
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 2) hu_ge
    have hlog_ge2 : 2 ≤ Real.log u := by
      have h1 := Real.log_le_log (Real.exp_pos 2) hu_ge
      rwa [Real.log_exp] at h1
    have hd_sqrt := hasDerivAt_sqrt_of_pos hu_pos
    have hd_log : HasDerivAt Real.log (1 / u) u := by
      simpa [one_div] using Real.hasDerivAt_log hu_pos.ne'
    have hdiv : HasDerivAt (fun z : ℝ ↦ Real.log z / Real.sqrt z)
        (((1 / u) * Real.sqrt u - Real.log u * (1 / (2 * Real.sqrt u))) / Real.sqrt u ^ 2) u :=
      hd_log.div hd_sqrt (Real.sqrt_pos.mpr hu_pos).ne'
    rw [hdiv.deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hnum_eq : (1 / u) * Real.sqrt u - Real.log u * (1 / (2 * Real.sqrt u)) =
        (2 - Real.log u) / (2 * Real.sqrt u) := by
      set r := Real.sqrt u
      have hr : 0 < r := Real.sqrt_pos.mpr hu_pos
      have hu_eq : u = r ^ 2 := (Real.sq_sqrt hu_pos.le).symm
      rw [hu_eq]
      field_simp [hr.ne']
    rw [hnum_eq]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- Sharp lower-tail Dirichlet polynomial estimate on the critical line (`riemann-zeta.tex`
Eqs. `\label{8}`): for any cutoff `u ≥ exp 2` and any `t : ℝ`,
`‖∑ n ∈ Icc 1 ⌊u⌋₊, (log n) / n^{1/2 + i t}‖ ≤ 2 u^{1/2} log u - 4 u^{1/2} + 4.499`. -/
theorem norm_sum_Icc_one_floor_le {u : ℝ} (hu : Real.exp 2 ≤ u) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      2 * u ^ (1 / 2 : ℝ) * Real.log u - 4 * u ^ (1 / 2 : ℝ) + 4.499 := by
  intro s
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2_gt : (7.389056 : ℝ) < Real.exp 2 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]; nlinarith
  have hu_gt : (7.389056 : ℝ) < u := lt_of_lt_of_le he2_gt hu
  have hu_pos : 0 < u := by linarith
  have hfl_ge7 : 7 ≤ ⌊u⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlog2_lt : Real.log 2 < 0.69315 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_gt : 0.6931 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog3_lt : Real.log 3 < 1.1932 := by
    have h1 : Real.log (3 / 2 : ℝ) ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h1
    linarith
  have hlog4_lt : Real.log 4 < 1.3864 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog5_lt : Real.log 5 < 1.6364 := by
    have h1 : Real.log (5 / 4 : ℝ) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h1
    linarith
  have hlog6_lt : Real.log 6 < 1.8864 := by
    have : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hlog7_lt : Real.log 7 < 2.0531 := by
    have h1 : Real.log (7 / 6 : ℝ) ≤ 7 / 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h1
    linarith
  have hlog7_gt : 1.9455 < Real.log 7 := by
    have h5 : 1.6092 < Real.log 5 := by
      have h1 : Real.log (128 / 125 : ℝ) ≤ 128 / 125 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h128 : Real.log 128 = 7 * Real.log 2 := by
        rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
      have h125 : Real.log 125 = 3 * Real.log 5 := by
        rw [show (125 : ℝ) = 5 ^ 3 by norm_num, Real.log_pow]; norm_num
      rw [Real.log_div (by norm_num) (by norm_num), h128, h125] at h1
      linarith
    have h1 : Real.log (50 / 49 : ℝ) ≤ 50 / 49 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h50 : Real.log 50 = Real.log 2 + 2 * Real.log 5 := by
      have hmul : Real.log 50 = Real.log 2 + Real.log (5 ^ 2) := by
        rw [show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      rw [hmul, Real.log_pow]; norm_num
    have h49 : Real.log 49 = 2 * Real.log 7 := by
      rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h50, h49] at h1
    linarith
  have hsq2 : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq3 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.732)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5 : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq6 : (2.449 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.449)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq7_gt : (2.645 : ℝ) < Real.sqrt 7 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.645)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq7_lt : Real.sqrt 7 < 2.646 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.646)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhead : ∑ n ∈ Finset.Icc (1 : ℕ) 7, Real.log n / Real.sqrt n ≤ 4.152 := by
    have hset : Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hset]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.cast_one,
      Real.log_one, zero_div, zero_add, Nat.cast_ofNat]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    have b2 : Real.log 2 / Real.sqrt 2 ≤ 0.69315 / 1.414 :=
      div_le_div₀ (by positivity) hlog2_lt.le (by norm_num) hsq2.le
    have b3 : Real.log 3 / Real.sqrt 3 ≤ 1.1932 / 1.732 :=
      div_le_div₀ (by positivity) hlog3_lt.le (by norm_num) hsq3.le
    have b4 : Real.log 4 / 2 ≤ 1.3864 / 2 := by linarith
    have b5 : Real.log 5 / Real.sqrt 5 ≤ 1.6364 / 2.236 :=
      div_le_div₀ (by positivity) hlog5_lt.le (by norm_num) hsq5.le
    have b6 : Real.log 6 / Real.sqrt 6 ≤ 1.8864 / 2.449 :=
      div_le_div₀ (by positivity) hlog6_lt.le (by norm_num) hsq6.le
    have b7 : Real.log 7 / Real.sqrt 7 ≤ 2.0531 / 2.645 :=
      div_le_div₀ (by positivity) hlog7_lt.le (by norm_num) hsq7_gt.le
    linarith
  have hstep : ∀ n : ℕ, 8 ≤ n →
      Real.log n / Real.sqrt n ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), Real.log x / Real.sqrt x := by
    intro n hn
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.log x / Real.sqrt x)
        (Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
      intro x hx
      have hx_pos : 0 < x := hn1_pos.trans_le hx.1
      exact ((Real.continuousAt_log hx_pos.ne').div Real.continuous_sqrt.continuousAt
        (Real.sqrt_pos.mpr hx_pos).ne').continuousWithinAt
    have hmin : ∀ x ∈ Icc ((n - 1 : ℕ) : ℝ) (n : ℝ),
        Real.log n / Real.sqrt n ≤ Real.log x / Real.sqrt x := by
      intro x hx
      rcases eq_or_lt_of_le (show 8 ≤ n by omega) with rfl | hn9
      · by_cases hx_e2 : Real.exp 2 ≤ x
        · exact antitoneOn_log_div_sqrt_Ici_exp_two hx_e2
            (by norm_num at *; linarith : Real.exp 2 ≤ (8 : ℝ)) hx.2
        · rw [not_le] at hx_e2
          have hx_ge7 : (7 : ℝ) ≤ x := by simpa using hx.1
          have h7_le_x : Real.log 7 / Real.sqrt 7 ≤ Real.log x / Real.sqrt x := by
            have hx_pos : 0 < x := by linarith
            have hmono := monotoneOn_of_deriv_nonneg (convex_Ioc (0 : ℝ) (Real.exp 2))
              (fun y hy ↦ ((Real.continuousAt_log hy.1.ne').div Real.continuous_sqrt.continuousAt
                (Real.sqrt_pos.mpr hy.1).ne').continuousWithinAt)
              (fun y hy ↦ ((Real.differentiableAt_log (interior_subset hy).1.ne').div
                (hasDerivAt_sqrt_of_pos (interior_subset hy).1).differentiableAt
                (Real.sqrt_pos.mpr (interior_subset hy).1).ne').differentiableWithinAt)
              (fun y hy ↦ by
                have hy_ic := interior_subset hy
                have hlog_le2 : Real.log y ≤ 2 := by
                  have h1 := Real.log_le_log hy_ic.1 hy_ic.2
                  rwa [Real.log_exp] at h1
                have hd_sqrt := hasDerivAt_sqrt_of_pos hy_ic.1
                have hd_log : HasDerivAt Real.log (1 / y) y := by
                  simpa [one_div] using Real.hasDerivAt_log hy_ic.1.ne'
                have hdiv : HasDerivAt (Real.log / fun z : ℝ ↦ Real.sqrt z)
                    (((1 / y) * Real.sqrt y - Real.log y * (1 / (2 * Real.sqrt y))) /
                      Real.sqrt y ^ 2) y :=
                  hd_log.div hd_sqrt (Real.sqrt_pos.mpr hy_ic.1).ne'
                rw [hdiv.deriv]
                refine div_nonneg ?_ (sq_nonneg _)
                have hnum_eq : (1 / y) * Real.sqrt y - Real.log y * (1 / (2 * Real.sqrt y)) =
                    (2 - Real.log y) / (2 * Real.sqrt y) := by
                  set r := Real.sqrt y
                  have hr : 0 < r := Real.sqrt_pos.mpr hy_ic.1
                  have hy_eq : y = r ^ 2 := (Real.sq_sqrt hy_ic.1.le).symm
                  rw [hy_eq]
                  field_simp [hr.ne']
                rw [hnum_eq]
                exact div_nonneg (by linarith) (by positivity))
            exact hmono ⟨by norm_num, by linarith⟩ ⟨by linarith, hx_e2.le⟩ hx_ge7
          have h8_le_7 : Real.log (8 : ℕ) / Real.sqrt (8 : ℕ) ≤ Real.log 7 / Real.sqrt 7 := by
            push_cast
            have hlog8 : Real.log 8 = 3 * Real.log 2 := by
              rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
            have hsq8 : (2.8284 : ℝ) < Real.sqrt 8 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.8284)]
              exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
            have b8 : Real.log 8 / Real.sqrt 8 ≤ (3 * 0.69315) / 2.8284 :=
              div_le_div₀ (by positivity) (by linarith) (by norm_num) hsq8.le
            have b7_lo : 1.9455 / 2.646 ≤ Real.log 7 / Real.sqrt 7 :=
              div_le_div₀ (Real.log_nonneg (by norm_num)) hlog7_gt.le (by positivity) hsq7_lt.le
            norm_num at b8 b7_lo
            linarith
          exact h8_le_7.trans h7_le_x
      · have hn1_e2 : Real.exp 2 ≤ ((n - 1 : ℕ) : ℝ) := by
          have he1_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
          have he2_lt : Real.exp 2 < 8 := by
            have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h1]; nlinarith
          have h8 : ((8 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          rw [Nat.cast_ofNat] at h8
          linarith
        exact antitoneOn_log_div_sqrt_Ici_exp_two
          (hn1_e2.trans hx.1) (hn1_e2.trans (hx.1.trans hx.2)) hx.2
    have hconst : (∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), Real.log n / Real.sqrt n) =
        Real.log n / Real.sqrt n := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hdiff : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this]
        push_cast; ring
      rw [hdiff, one_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hle_n
      intervalIntegrable_const (uIcc_of_le hle_n ▸ hcont).intervalIntegrable hmin
  have htail_sum : ∀ M : ℕ, 7 ≤ M →
      (∑ n ∈ Finset.Ioc 7 M, Real.log n / Real.sqrt n) ≤
        ∫ x in (7 : ℝ)..(M : ℝ), Real.log x / Real.sqrt x := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      have hIoc_succ : Finset.Ioc 7 (M + 1) = insert (M + 1) (Finset.Ioc 7 M) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : M + 1 ∉ Finset.Ioc 7 M := by simp [Finset.mem_Ioc]
      have h7_le_M : (7 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM_le_M1 : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
      have hcont_all : ContinuousOn (fun x : ℝ ↦ Real.log x / Real.sqrt x)
          (uIcc (7 : ℝ) ((M + 1 : ℕ) : ℝ)) := by
        intro x hx; rw [uIcc_of_le (h7_le_M.trans hM_le_M1)] at hx
        have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
        exact ((Real.continuousAt_log hx_pos.ne').div Real.continuous_sqrt.continuousAt
          (Real.sqrt_pos.mpr hx_pos).ne').continuousWithinAt
      have hsub1 : uIcc (7 : ℝ) (M : ℝ) ⊆ uIcc (7 : ℝ) ((M + 1 : ℕ) : ℝ) := by
        rw [uIcc_of_le h7_le_M, uIcc_of_le (h7_le_M.trans hM_le_M1)]
        exact Icc_subset_Icc_right hM_le_M1
      have hsub2 : uIcc (M : ℝ) ((M + 1 : ℕ) : ℝ) ⊆ uIcc (7 : ℝ) ((M + 1 : ℕ) : ℝ) := by
        rw [uIcc_of_le hM_le_M1, uIcc_of_le (h7_le_M.trans hM_le_M1)]
        exact Icc_subset_Icc_left h7_le_M
      rw [hIoc_succ, Finset.sum_insert hnotmem,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_all.mono hsub1).intervalIntegrable (hcont_all.mono hsub2).intervalIntegrable]
      have hs := hstep (M + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hs
      linarith
  have hfl_le_u : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have h7_le_fl : (7 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hfl_ge7
  have hint_le_u : (∫ x in (7 : ℝ)..(⌊u⌋₊ : ℝ), Real.log x / Real.sqrt x) ≤
      ∫ x in (7 : ℝ)..u, Real.log x / Real.sqrt x := by
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.log x / Real.sqrt x) (uIcc (7 : ℝ) u) := by
      intro x hx; rw [uIcc_of_le (h7_le_fl.trans hfl_le_u)] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
      exact ((Real.continuousAt_log hx_pos.ne').div Real.continuous_sqrt.continuousAt
        (Real.sqrt_pos.mpr hx_pos).ne').continuousWithinAt
    refine intervalIntegral.integral_mono_interval le_rfl h7_le_fl hfl_le_u
      ?_ hcont.intervalIntegrable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx_gt1 : 1 < x := lt_of_lt_of_le (by norm_num) hx.1.le
    exact div_nonneg (Real.log_nonneg hx_gt1.le) (Real.sqrt_nonneg _)
  have hint_eval : (∫ x in (7 : ℝ)..u, Real.log x / Real.sqrt x) =
      sqrtLogAntideriv u - sqrtLogAntideriv 7 := by
    have hd : ∀ x ∈ uIcc (7 : ℝ) u, HasDerivAt sqrtLogAntideriv (Real.log x / Real.sqrt x) x := by
      intro x hx; rw [uIcc_of_le (h7_le_fl.trans hfl_le_u)] at hx
      exact hasDerivAt_sqrtLogAntideriv (lt_of_lt_of_le (by norm_num) hx.1)
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.log x / Real.sqrt x) (uIcc (7 : ℝ) u) := by
      intro x hx; rw [uIcc_of_le (h7_le_fl.trans hfl_le_u)] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
      exact ((Real.continuousAt_log hx_pos.ne').div Real.continuous_sqrt.continuousAt
        (Real.sqrt_pos.mpr hx_pos).ne').continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hanti7_ge : -0.339 ≤ sqrtLogAntideriv 7 := by
    dsimp [sqrtLogAntideriv]
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sqrt_nonneg 7]
  have hsplit_sum : Finset.Icc 1 ⌊u⌋₊ = Finset.Icc 1 7 ∪ Finset.Ioc 7 ⌊u⌋₊ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 7) (Finset.Ioc 7 ⌊u⌋₊) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega
  have hnorm_sum : ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Real.log n / Real.sqrt n := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1),
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    have hre : (-s).re = -(1 / 2 : ℝ) := by simp [s]
    rw [hre, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have htail7 := htail_sum ⌊u⌋₊ hfl_ge7
  have hanti_u : sqrtLogAntideriv u = 2 * u ^ (1 / 2 : ℝ) * Real.log u - 4 * u ^ (1 / 2 : ℝ) := by
    dsimp [sqrtLogAntideriv]; ring
  calc ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Real.log n / Real.sqrt n := hnorm_sum
    _ = ∑ n ∈ Finset.Icc (1 : ℕ) 7, Real.log n / Real.sqrt n +
          ∑ n ∈ Finset.Ioc 7 ⌊u⌋₊, Real.log n / Real.sqrt n := by
        rw [hsplit_sum, Finset.sum_union hdisj]
    _ ≤ 2 * u ^ (1 / 2 : ℝ) * Real.log u - 4 * u ^ (1 / 2 : ℝ) + 4.499 := by linarith

/-- **Theorem 1.1** (`\label{theorem1.1}`, Eq. `\label{74}`, lines 76–81 & 361–378):
for `t ≥ exp 2`,
`‖deriv riemannZeta (1/2 + i t)‖ ≤ 2 t^{1/2} log t - 4 t^{1/2} + 8.047 log t + 6.399`. -/
theorem theorem1_1 {t : ℝ} (ht : Real.exp 2 ≤ t) :
    ‖deriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * t ^ (1 / 2 : ℝ) * Real.log t - 4 * t ^ (1 / 2 : ℝ) + 8.047 * Real.log t + 6.399 := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let N : ℕ := ⌊t ^ 2⌋₊
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2_gt : (7.389056 : ℝ) < Real.exp 2 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]; nlinarith
  have ht_gt : (7.389056 : ℝ) < t := lt_of_lt_of_le he2_gt ht
  have ht2_gt : (54.598 : ℝ) < t ^ 2 := by nlinarith
  have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
  have hN1 : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one]; nlinarith)
  have hs_re : 0 < s.re := by simp [s]
  have hs_ne1 : s ≠ 1 := by
    intro h; have him := congrArg Complex.im h; simp [s] at him; linarith
  have hfl_le : ⌊t⌋₊ ≤ N := Nat.floor_le_floor ht_le_t2
  have hrep := deriv_riemannZeta_eq_neg_sum_add_err hN1 hs_re hs_ne1
  have hsplit : (∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) =
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) +
      (∑ n ∈ Finset.Ioc ⌊t⌋₊ N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) := by
    have hset : Finset.Icc 1 N = Finset.Icc 1 ⌊t⌋₊ ∪ Finset.Ioc ⌊t⌋₊ N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊t⌋₊) (Finset.Ioc ⌊t⌋₊ N) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega
    rw [hset, Finset.sum_union hdisj]
  have hident : deriv riemannZeta s =
      -(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) +
      (-tailI1 t + zetaTermD N s) - (tailI2 t + tailI3 t) - tailI4 t - tailI5 t +
      (zetaTermA N s + zetaTermB N s + zetaTermC N s) := by
    rw [hrep, hsplit, sum_Ioc_log_cpow_eq_I1_add_I5 ht, zetaErrE_def]
    ring
  have hlow := norm_sum_Icc_one_floor_le ht t
  have hd_cancel := norm_neg_tailI1_add_zetaTermD_le ht
  have h23 := norm_tailI2_add_tailI3_le ht
  have h4 := norm_tailI4_le ht
  have h5 := norm_tailI5_le ht
  have habc := norm_zetaTermA_add_B_add_C_le ht
  have hlogt_ge2 : 2 ≤ Real.log t := by
    have h1 := Real.log_le_log (Real.exp_pos 2) ht
    rwa [Real.log_exp] at h1
  rw [show ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = s from rfl, hident]
  have htri : ‖-(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) +
      (-tailI1 t + zetaTermD N s) - (tailI2 t + tailI3 t) - tailI4 t - tailI5 t +
      (zetaTermA N s + zetaTermB N s + zetaTermC N s)‖ ≤
      ‖∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
      ‖-tailI1 t + zetaTermD N s‖ + ‖tailI2 t + tailI3 t‖ + ‖tailI4 t‖ + ‖tailI5 t‖ +
      ‖zetaTermA N s + zetaTermB N s + zetaTermC N s‖ := by
    calc ‖-(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) +
          (-tailI1 t + zetaTermD N s) - (tailI2 t + tailI3 t) - tailI4 t - tailI5 t +
          (zetaTermA N s + zetaTermB N s + zetaTermC N s)‖
        ≤ ‖-(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) +
            (-tailI1 t + zetaTermD N s) - (tailI2 t + tailI3 t) - tailI4 t - tailI5 t‖ +
          ‖zetaTermA N s + zetaTermB N s + zetaTermC N s‖ := norm_add_le _ _
      _ ≤ ‖-(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) +
            (-tailI1 t + zetaTermD N s) - (tailI2 t + tailI3 t) - tailI4 t‖ +
          ‖tailI5 t‖ + ‖zetaTermA N s + zetaTermB N s + zetaTermC N s‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖-(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) +
            (-tailI1 t + zetaTermD N s) - (tailI2 t + tailI3 t)‖ +
          ‖tailI4 t‖ + ‖tailI5 t‖ + ‖zetaTermA N s + zetaTermB N s + zetaTermC N s‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ ‖-(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) +
            (-tailI1 t + zetaTermD N s)‖ +
          ‖tailI2 t + tailI3 t‖ + ‖tailI4 t‖ + ‖tailI5 t‖ +
          ‖zetaTermA N s + zetaTermB N s + zetaTermC N s‖ :=
          add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ ‖-(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s))‖ +
          ‖-tailI1 t + zetaTermD N s‖ +
          ‖tailI2 t + tailI3 t‖ + ‖tailI4 t‖ + ‖tailI5 t‖ +
          ‖zetaTermA N s + zetaTermB N s + zetaTermC N s‖ :=
          add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl)
            le_rfl
      _ = ‖∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ +
          ‖-tailI1 t + zetaTermD N s‖ + ‖tailI2 t + tailI3 t‖ + ‖tailI4 t‖ + ‖tailI5 t‖ +
          ‖zetaTermA N s + zetaTermB N s + zetaTermC N s‖ := by rw [norm_neg]
  linarith

end Papers.arxiv_2510_02041
