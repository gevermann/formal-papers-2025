module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point
   sets depends polynomially on the dimension", arXiv:2509.15877 (v2),
   https://arxiv.org/abs/2509.15877, DOI: https://doi.org/10.1016/j.jco.2026.102032. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15877.ConcentrationBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Coarse-Grid Bennett Concentration Bounds at Depth `m - 1`

This module develops the coarse-grid Bennett concentration estimates used to transfer star
discrepancy bounds from depth `m` to the coarser dyadic grid of depth `m - 1` under quartered
variance `B / 4`:

- Comparison `s < bernsteinThreshold ((2 ^ m + 1) ^ s) B δ` for `2 ≤ m` and `1 ≤ s`.
- The coarse-grid Bennett exponential bound `coarse_bennett_le_one_sub_delta` over
  `(2 ^ (m - 1) + 1) ^ s` coarse dyadic boxes with variance cap `B / 4` at reduced deviation
  `bernsteinThreshold ((2 ^ m + 1) ^ s) B δ - s`.
- Its uniform high-probability family consequence
  `measureReal_forall_abs_sum_le_bernsteinThreshold_sub_of_coarse`.

All results use standard Lean axioms only.

## Main declarations

- `Papers.«arxiv-2509.15877».s_lt_bernsteinThreshold_of_two_le`
- `Papers.«arxiv-2509.15877».coarse_bennett_le_one_sub_delta`
- `Papers.«arxiv-2509.15877».measureReal_forall_abs_sum_le_bernsteinThreshold_sub_of_coarse`

## Source correspondence

- `Lat_Star_Dis_acc.tex` (`arXiv:2509.15877v2`), Section 2.4
  (`\label{sec:main2}`, Lemma 2.6 `\label{lem_Pgen}`):
  - `Papers.«arxiv-2509.15877».s_lt_bernsteinThreshold_of_two_le`
  - `Papers.«arxiv-2509.15877».coarse_bennett_le_one_sub_delta`
  - `Papers.«arxiv-2509.15877».measureReal_forall_abs_sum_le_bernsteinThreshold_sub_of_coarse`
-/

public section

namespace Papers.arxiv_2509_15877

open MeasureTheory ProbabilityTheory Real Set

/-! ### Coarse-Grid Bennett Inequality for Depth `m - 1` -/

section CoarseGridBennett

private lemma log_five_gt : (16 : ℝ) / 10 < Real.log 5 := by
  have h5_eq : ((1 : ℝ) + 2 / 3) / (1 - 2 / 3) = 5 := by norm_num
  have hlo := Real.sum_range_le_log_div (x := (2 / 3 : ℝ)) (by norm_num) (by norm_num) 4
  rw [h5_eq] at hlo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo
  linarith

private lemma log_five_div_three_gt : (51 : ℝ) / 100 < Real.log (5 / 3) := by
  have h_eq : ((1 : ℝ) + 1 / 4) / (1 - 1 / 4) = 5 / 3 := by norm_num
  have hlo := Real.sum_range_le_log_div (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 2
  rw [h_eq] at hlo
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo
  linarith

private lemma two_mul_L_div_three_le_bernsteinThreshold {M : ℕ} {B δ : ℝ} (hM : 1 ≤ M)
    (hB : 0 ≤ B) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    2 * (Real.log (2 * (M : ℝ)) - Real.log (1 - δ)) / 3 ≤ bernsteinThreshold M B δ := by
  set L : ℝ := Real.log (2 * (M : ℝ)) - Real.log (1 - δ)
  have hL : 0 < L := log_two_mul_sub_log_one_sub_pos hM hδ0 hδ1
  have hsqrt : 1 ≤ Real.sqrt (1 + 18 * B / L) := by
    have hdiv_nn : 0 ≤ 18 * B / L := by positivity
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [bernsteinThreshold_def]
  nlinarith

/-- For `2 ≤ m`, `1 ≤ s`, `0 ≤ B`, and `δ ∈ (0, 1)`, the dimension `s` is strictly smaller than
`bernsteinThreshold ((2 ^ m + 1) ^ s) B δ`. -/
theorem s_lt_bernsteinThreshold_of_two_le {m s : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (s : ℝ) < bernsteinThreshold ((2 ^ m + 1) ^ s) B δ := by
  have hM_pos : 1 ≤ (2 ^ m + 1) ^ s := Nat.one_le_pow s (2 ^ m + 1) (by positivity)
  have h5_le : 5 ≤ 2 ^ m + 1 := by
    have h4 : 4 ≤ 2 ^ m := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hpow_gt : (5 : ℝ) ^ s < 2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ) := by
    have hpow_le : (5 : ℝ) ^ s ≤ (((2 ^ m + 1) ^ s : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h5_le) s
    have hpos : (0 : ℝ) < (5 : ℝ) ^ s := by positivity
    linarith
  have hlog1δ : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
  have hL_gt : (s : ℝ) * ((16 : ℝ) / 10) <
      Real.log (2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ)) - Real.log (1 - δ) := by
    have hlog_lt : Real.log ((5 : ℝ) ^ s) < Real.log (2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ)) :=
      Real.log_lt_log (by positivity) hpow_gt
    rw [Real.log_pow] at hlog_lt
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : (s : ℝ) * ((16 : ℝ) / 10) < (s : ℝ) * Real.log 5 :=
      mul_lt_mul_of_pos_left log_five_gt hs_pos
    linarith
  have hbase := two_mul_L_div_three_le_bernsteinThreshold hM_pos hB hδ0 hδ1
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  linarith

private lemma coarse_tilt_subinterval {x a : ℝ} (hx_pos : 0 < x)
    (ha_hi : a ≤ 456 / 1000) (c : ℕ) (hc : 3 ≤ c) {r_lo r_hi : ℝ}
    (hr_lo_pos : 0 < r_lo) (hr_lt : r_lo < r_hi)
    (hr_lo_sq : r_lo ^ 2 ≤ 1 + 18 * x) (hr_hi_sq : 1 + 18 * x ≤ r_hi ^ 2)
    (hq_lo : 0 ≤ (c : ℝ) * (693147 / 1000000) *
      ((1 + r_lo) / 3 - 456 / 1000 + (r_lo ^ 2 - 1) / 72) -
      ((r_lo ^ 2 - 1) / 72) * ((2 : ℝ) ^ c - 1) -
      (1 - (51 / 100) * (456 / 1000)))
    (hq_hi : 0 ≤ (c : ℝ) * (693147 / 1000000) *
      ((1 + r_hi) / 3 - 456 / 1000 + (r_hi ^ 2 - 1) / 72) -
      ((r_hi ^ 2 - 1) / 72) * ((2 : ℝ) ^ c - 1) -
      (1 - (51 / 100) * (456 / 1000)))
    (hK_nonneg : 0 ≤ ((2 : ℝ) ^ c - 1 - (c : ℝ) * (693147 / 1000000)) / 72) :
    1 - (51 / 100 : ℝ) * a ≤
      (x / 4) * ProbabilityTheory.bennettRate
        (4 * ((1 + Real.sqrt (1 + 18 * x)) / 3 - a) / x) := by
  set r : ℝ := Real.sqrt (1 + 18 * x)
  have hr_sq : r ^ 2 = 1 + 18 * x := Real.sq_sqrt (by positivity)
  have hx_eq : x = (r ^ 2 - 1) / 18 := by linarith
  have hr_ge_one : 1 ≤ r := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr_lo : r_lo ≤ r := by
    rw [← Real.sqrt_sq hr_lo_pos.le]
    exact Real.sqrt_le_sqrt hr_lo_sq
  have hr_hi : r ≤ r_hi := by
    have hr_hi_pos : 0 ≤ r_hi := le_trans hr_lo_pos.le hr_lt.le
    rw [← Real.sqrt_sq hr_hi_pos]
    exact Real.sqrt_le_sqrt hr_hi_sq
  set tau : ℝ := (1 + r) / 3
  have htau_gt_a : a < tau := by
    dsimp only [tau]
    linarith
  have hu_nonneg : 0 ≤ 4 * (tau - a) / x := by positivity
  set s0 : ℝ := (c : ℝ) * Real.log 2
  have hlog2_gt : (693147 / 1000000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hs0_ge : (c : ℝ) * (693147 / 1000000) ≤ s0 := by
    dsimp only [s0]
    exact mul_le_mul_of_nonneg_left hlog2_gt.le (Nat.cast_nonneg c)
  have hc_real : (3 : ℝ) ≤ (c : ℝ) := Nat.ofNat_le_cast.mpr hc
  have hs0_gt_half : (51 / 100 : ℝ) ≤ (c : ℝ) * (693147 / 1000000) := by linarith
  have hexp_s0 : Real.exp s0 = (2 : ℝ) ^ c := by
    dsimp only [s0]
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  have hdual := ProbabilityTheory.mul_sub_bennettPhi_le_bennettRate hu_nonneg s0
  have hmul_dual : s0 * (tau - a + x / 4) - (x / 4) * ((2 : ℝ) ^ c - 1) ≤
      (x / 4) * ProbabilityTheory.bennettRate (4 * (tau - a) / x) := by
    have hstep := mul_le_mul_of_nonneg_left hdual (by positivity : 0 ≤ x / 4)
    rw [ProbabilityTheory.bennettPhi_def, hexp_s0] at hstep
    have halg : (x / 4) * (s0 * (4 * (tau - a) / x) - ((2 : ℝ) ^ c - 1 - s0)) =
        s0 * (tau - a + x / 4) - (x / 4) * ((2 : ℝ) ^ c - 1) := by
      field_simp [hx_pos.ne']
      ring
    linarith
  have hcoeff_pos : 0 ≤ tau - a + x / 4 := by linarith
  have hs0_step : (c : ℝ) * (693147 / 1000000) * (tau - a + x / 4) ≤
      s0 * (tau - a + x / 4) :=
    mul_le_mul_of_nonneg_right hs0_ge hcoeff_pos
  -- Reduce from general `a ≤ 456 / 1000` to `a = 456 / 1000`.
  set s_lo : ℝ := (c : ℝ) * (693147 / 1000000)
  have ha_step : s_lo * (tau - 456 / 1000 + x / 4) - (x / 4) * ((2 : ℝ) ^ c - 1) -
      (1 - (51 / 100) * (456 / 1000)) ≤
      s_lo * (tau - a + x / 4) - (x / 4) * ((2 : ℝ) ^ c - 1) - (1 - (51 / 100) * a) := by
    nlinarith
  -- Concave quadratic interpolation on `[r_lo, r_hi]`.
  let Q : ℝ → ℝ := fun y ↦
    s_lo * ((1 + y) / 3 - 456 / 1000 + (y ^ 2 - 1) / 72) -
      ((y ^ 2 - 1) / 72) * ((2 : ℝ) ^ c - 1) - (1 - (51 / 100) * (456 / 1000))
  set K : ℝ := ((2 : ℝ) ^ c - 1 - s_lo) / 72
  have hid : (r_hi - r_lo) * Q r =
      (r_hi - r) * Q r_lo + (r - r_lo) * Q r_hi +
        (r_hi - r_lo) * K * (r - r_lo) * (r_hi - r) := by
    dsimp only [Q, K]
    ring
  have hQr_nonneg : 0 ≤ Q r := by
    have hr_diff_pos : 0 < r_hi - r_lo := sub_pos.mpr hr_lt
    have hprod_nonneg : 0 ≤ (r_hi - r_lo) * K * (r - r_lo) * (r_hi - r) :=
      mul_nonneg (mul_nonneg (mul_nonneg hr_diff_pos.le hK_nonneg) (sub_nonneg.mpr hr_lo))
        (sub_nonneg.mpr hr_hi)
    have hrhs_nonneg : 0 ≤ (r_hi - r_lo) * Q r := by
      rw [hid]
      exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hr_hi) hq_lo)
        (mul_nonneg (sub_nonneg.mpr hr_lo) hq_hi)) hprod_nonneg
    exact nonneg_of_mul_nonneg_right hrhs_nonneg hr_diff_pos
  have hQr_eq : Q r = s_lo * (tau - 456 / 1000 + x / 4) - (x / 4) * ((2 : ℝ) ^ c - 1) -
      (1 - (51 / 100) * (456 / 1000)) := by
    dsimp only [Q, tau]
    rw [hx_eq]
    ring
  linarith

private lemma coarse_rate_lower_bound {x a : ℝ} (hx_pos : 0 < x) (ha0 : 0 ≤ a)
    (ha_hi : a ≤ 456 / 1000) :
    1 - (51 / 100 : ℝ) * a ≤
      (x / 4) * ProbabilityTheory.bennettRate
        (4 * ((1 + Real.sqrt (1 + 18 * x)) / 3 - a) / x) := by
  rcases lt_or_ge x (35 / 100) with hx_small | hx_large
  · rcases le_or_gt x (18 / 1000) with hx1 | hx1
    · exact coarse_tilt_subinterval hx_pos ha_hi 6 (by norm_num) (r_lo := 1)
        (r_hi := 1151 / 1000) (by norm_num) (by norm_num) (by linarith) (by linarith)
        (by norm_num) (by norm_num) (by norm_num)
    · rcases le_or_gt x (48 / 1000) with hx2 | hx2
      · exact coarse_tilt_subinterval hx_pos ha_hi 5 (by norm_num) (r_lo := 115 / 100)
          (r_hi := 1366 / 1000) (by norm_num) (by norm_num) (by linarith) (by linarith)
          (by norm_num) (by norm_num) (by norm_num)
      · rcases le_or_gt x (12 / 100) with hx3 | hx3
        · exact coarse_tilt_subinterval hx_pos ha_hi 4 (by norm_num) (r_lo := 1365 / 1000)
            (r_hi := 1778 / 1000) (by norm_num) (by norm_num) (by linarith) (by linarith)
            (by norm_num) (by norm_num) (by norm_num)
        · exact coarse_tilt_subinterval hx_pos ha_hi 3 (by norm_num) (r_lo := 1777 / 1000)
            (r_hi := 2702 / 1000) (by norm_num) (by norm_num) (by linarith) (by linarith)
            (by norm_num) (by norm_num) (by norm_num)
  · set r : ℝ := Real.sqrt (1 + 18 * x)
    have hr_sq : r ^ 2 = 1 + 18 * x := Real.sq_sqrt (by positivity)
    have hx_eq : x = (r ^ 2 - 1) / 18 := by linarith
    have hr_ge : (27 : ℝ) / 10 ≤ r := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 27 / 10)]
      exact Real.sqrt_le_sqrt (by linarith)
    set tau : ℝ := (1 + r) / 3
    have htau_gt_a : a < tau := by
      dsimp only [tau]
      linarith
    set u : ℝ := 4 * (tau - a) / x
    have hu_pos : 0 < u := by positivity
    have hbern := ProbabilityTheory.bernstein_rate_le_bennettRate hu_pos.le
    have hmul_bern : 2 * (tau - a) ^ 2 / (x + 4 * (tau - a) / 3) ≤
        (x / 4) * ProbabilityTheory.bennettRate u := by
      have hstep := mul_le_mul_of_nonneg_left hbern (by positivity : 0 ≤ x / 4)
      have hden1 : 2 * (1 + u / 3) ≠ 0 := by positivity
      have hden2 : x + 4 * (tau - a) / 3 ≠ 0 := by positivity
      have halg : (x / 4) * (u ^ 2 / (2 * (1 + u / 3))) =
          2 * (tau - a) ^ 2 / (x + 4 * (tau - a) / 3) := by
        dsimp only [u]
        field_simp [hx_pos.ne', hden1, hden2]
        ring
      linarith
    have hden_pos : 0 < x + 4 * (tau - a) / 3 := by positivity
    suffices hpoly : (1 - (51 / 100 : ℝ) * a) * (x + 4 * (tau - a) / 3) ≤ 2 * (tau - a) ^ 2 by
      exact ((le_div_iff₀ hden_pos).mpr hpoly).trans hmul_bern
    have hax_nonneg : 0 ≤ (51 / 100 : ℝ) * a * x := by positivity
    set u_r : ℝ := r - 27 / 10
    set v_a : ℝ := 456 / 1000 - a
    have hur_nn : 0 ≤ u_r := sub_nonneg.mpr hr_ge
    have hva_nn : 0 ≤ v_a := sub_nonneg.mpr ha_hi
    have huv_nn : 0 ≤ u_r * v_a := mul_nonneg hur_nn hva_nn
    have hid_poly : 2 * (tau - a) ^ 2 - (x + (1 - (51 / 100 : ℝ) * a) * (4 * (tau - a) / 3)) =
        596633 / 9375000 + (2471 / 6250) * u_r + (1 / 6) * u_r ^ 2 +
          (29203 / 18750) * v_a + (33 / 25) * v_a ^ 2 + (83 / 75) * (u_r * v_a) := by
      dsimp only [tau, u_r, v_a]
      rw [hx_eq]
      ring
    nlinarith [sq_nonneg u_r, sq_nonneg v_a]

/-- **Coarse-grid Bennett tail bound at depth `m - 1`**: for `2 ≤ m`, `1 ≤ s`, `0 < B`, and
`δ ∈ (0, 1)`, whenever `bernsteinThreshold ((2 ^ m + 1) ^ s) B δ + s < 2 ^ m`, the two-sided
Bennett union bound over `(2 ^ (m - 1) + 1) ^ s` coarse dyadic boxes with variance cap `B / 4` at
reduced deviation `bernsteinThreshold ((2 ^ m + 1) ^ s) B δ - s` is at most `1 - δ`. -/
theorem coarse_bennett_le_one_sub_delta {m s : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s)
    {B δ : ℝ} (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlt : bernsteinThreshold ((2 ^ m + 1) ^ s) B δ + (s : ℝ) < (2 : ℝ) ^ m) :
    2 * (((2 ^ (m - 1) + 1) ^ s : ℕ) : ℝ) *
      Real.exp (-(B / 4) * ProbabilityTheory.bennettRate
        ((bernsteinThreshold ((2 ^ m + 1) ^ s) B δ - (s : ℝ)) / (B / 4))) ≤
      1 - δ := by
  have hM_pos : 1 ≤ (2 ^ m + 1) ^ s := Nat.one_le_pow s (2 ^ m + 1) (by positivity)
  have hM1_pos : 1 ≤ (2 ^ (m - 1) + 1) ^ s := Nat.one_le_pow s (2 ^ (m - 1) + 1) (by positivity)
  -- Rule out `(m = 2 ∧ 2 ≤ s)` using `hlt` before binding `Lm`.
  have hm_or_s : (m = 2 ∧ s = 1) ∨ 3 ≤ m := by
    rcases lt_or_ge m 3 with hm2 | hm3
    · have hm_eq : m = 2 := by omega
      rcases lt_or_ge s 2 with hs1 | hs2
      · exact Or.inl ⟨hm_eq, by omega⟩
      · exfalso
        subst hm_eq
        have hbase_eq : ((2 ^ 2 + 1) ^ s : ℕ) = 5 ^ s := by norm_num
        rw [hbase_eq] at hlt hM_pos
        have hpow_gt : (5 : ℝ) ^ s < 2 * ((5 ^ s : ℕ) : ℝ) := by
          push_cast
          have hpos : (0 : ℝ) < (5 : ℝ) ^ s := by positivity
          linarith
        have hlog1δ : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
        have hlog_lt : (s : ℝ) * Real.log 5 < Real.log (2 * ((5 ^ s : ℕ) : ℝ)) := by
          have h := Real.log_lt_log (by positivity) hpow_gt
          rwa [Real.log_pow] at h
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmul : (s : ℝ) * ((16 : ℝ) / 10) < (s : ℝ) * Real.log 5 :=
          mul_lt_mul_of_pos_left log_five_gt hs_pos
        have hbase := two_mul_L_div_three_le_bernsteinThreshold hM_pos hB.le hδ0 hδ1
        have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs2
        have h2pow : ((2 : ℝ) ^ 2) = 4 := by norm_num
        linarith
    · exact Or.inr hm3
  set Lm : ℝ := Real.log (2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ)) - Real.log (1 - δ)
  set Lm1 : ℝ := Real.log (2 * (((2 ^ (m - 1) + 1) ^ s : ℕ) : ℝ)) - Real.log (1 - δ)
  have hLm_pos : 0 < Lm := log_two_mul_sub_log_one_sub_pos hM_pos hδ0 hδ1
  have hLm1_pos : 0 < Lm1 := log_two_mul_sub_log_one_sub_pos hM1_pos hδ0 hδ1
  set t0 : ℝ := bernsteinThreshold ((2 ^ m + 1) ^ s) B δ
  -- Deduce `a := s / Lm ≤ 456 / 1000`.
  set a : ℝ := (s : ℝ) / Lm
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg s) hLm_pos.le
  have ha_hi : a ≤ 456 / 1000 := by
    have hlog3_lo := log_three_bounds.1
    have hlog9_gt : (2196 : ℝ) / 1000 < Real.log 9 := by
      have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
      rw [h9, Real.log_pow]
      push_cast
      linarith
    have hLm_ge_s : (s : ℝ) * (2196 / 1000) ≤ Lm := by
      have hlog1δ : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
      rcases hm_or_s with ⟨rfl, rfl⟩ | hm3
      · dsimp only [Lm]
        calc
          ((1 : ℕ) : ℝ) * (2196 / 1000) = 2196 / 1000 := by norm_num
          _ ≤ Real.log 9 := hlog9_gt.le
          _ ≤ Real.log (2 * (((2 ^ 2 + 1) ^ 1 : ℕ) : ℝ)) :=
              Real.log_le_log (by norm_num) (by norm_num)
          _ ≤ Real.log (2 * (((2 ^ 2 + 1) ^ 1 : ℕ) : ℝ)) - Real.log (1 - δ) := by linarith
      · have h9_le_base : 9 ≤ 2 ^ m + 1 := by
          have h8 : 8 ≤ 2 ^ m := by
            calc
              8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm3
          omega
        have hpow_le : (9 : ℝ) ^ s ≤ 2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ) := by
          have hp : (9 : ℝ) ^ s ≤ (((2 ^ m + 1) ^ s : ℕ) : ℝ) := by
            push_cast
            exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h9_le_base) s
          have hpos : (0 : ℝ) < (9 : ℝ) ^ s := by positivity
          linarith
        have hlog_le : (s : ℝ) * Real.log 9 ≤ Real.log (2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ)) := by
          have h := Real.log_le_log (by positivity) hpow_le
          rwa [Real.log_pow] at h
        have hmul_le : (s : ℝ) * (2196 / 1000) ≤ (s : ℝ) * Real.log 9 :=
          mul_le_mul_of_nonneg_left hlog9_gt.le (Nat.cast_nonneg s)
        dsimp only [Lm]
        linarith
    rw [div_le_iff₀ hLm_pos]
    have hs_pos : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    linarith
  -- Bound `Lm1 / Lm ≤ 1 - 0.51 * a`.
  have hLm1_le : Lm1 ≤ Lm * (1 - (51 / 100 : ℝ) * a) := by
    have hm1_ge : 2 ≤ 2 ^ (m - 1) := by
      have hm1 : 1 ≤ m - 1 := by omega
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) hm1
    have h2m_split : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      nth_rw 1 [hm_eq]
      rw [pow_succ, mul_comm]
    have h53_nat : 5 * (2 ^ (m - 1) + 1) ≤ (2 ^ m + 1) * 3 := by omega
    have hden_pos : (0 : ℝ) < ((2 ^ (m - 1) + 1 : ℕ) : ℝ) := by positivity
    have hnum_pos : (0 : ℝ) < ((2 ^ m + 1 : ℕ) : ℝ) := by positivity
    have h53_real : (5 : ℝ) / 3 ≤ ((2 ^ m + 1 : ℕ) : ℝ) / ((2 ^ (m - 1) + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      exact_mod_cast h53_nat
    have hlog_diff_ge : (51 / 100 : ℝ) ≤
        Real.log ((2 ^ m + 1 : ℕ) : ℝ) - Real.log ((2 ^ (m - 1) + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hnum_pos.ne' hden_pos.ne']
      exact le_trans log_five_div_three_gt.le (Real.log_le_log (by norm_num) h53_real)
    have hLm_sub : Lm - Lm1 =
        (s : ℝ) * (Real.log ((2 ^ m + 1 : ℕ) : ℝ) - Real.log ((2 ^ (m - 1) + 1 : ℕ) : ℝ)) := by
      dsimp only [Lm, Lm1]
      push_cast
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      ring
    have hdiff_ge : (51 / 100 : ℝ) * (s : ℝ) ≤ Lm - Lm1 := by
      rw [hLm_sub]
      nlinarith [Nat.cast_nonneg (α := ℝ) s]
    have hLm_a : Lm * a = (s : ℝ) := mul_div_cancel₀ _ hLm_pos.ne'
    linarith
  -- Apply `coarse_rate_lower_bound` at `x = B / Lm`.
  set x : ℝ := B / Lm
  have hx_pos : 0 < x := div_pos hB hLm_pos
  have hrate := coarse_rate_lower_bound hx_pos ha0 ha_hi
  have harg_eq : (t0 - (s : ℝ)) / (B / 4) =
      4 * ((1 + Real.sqrt (1 + 18 * x)) / 3 - a) / x := by
    have ht0_eq : t0 = Lm * ((1 + Real.sqrt (1 + 18 * x)) / 3) := by
      dsimp only [t0, x, Lm]
      rw [bernsteinThreshold_def, mul_div_assoc]
      ring
    have hs_eq : (s : ℝ) = Lm * a := (mul_div_cancel₀ _ hLm_pos.ne').symm
    have hB_eq : B = Lm * x := (mul_div_cancel₀ _ hLm_pos.ne').symm
    rw [ht0_eq, hs_eq]
    nth_rw 1 [hB_eq]
    field_simp [hLm_pos.ne', hx_pos.ne']
  have hB4_rate_ge : Lm1 ≤
      (B / 4) * ProbabilityTheory.bennettRate ((t0 - (s : ℝ)) / (B / 4)) := by
    rw [harg_eq]
    have hmul_Lm := mul_le_mul_of_nonneg_left hrate hLm_pos.le
    have hB4_eq : Lm * (x / 4) = B / 4 := by
      dsimp only [x]
      field_simp [hLm_pos.ne']
    calc
      Lm1 ≤ Lm * (1 - (51 / 100 : ℝ) * a) := hLm1_le
      _ ≤ Lm * ((x / 4) * ProbabilityTheory.bennettRate
            (4 * ((1 + Real.sqrt (1 + 18 * x)) / 3 - a) / x)) := hmul_Lm
      _ = (B / 4) * ProbabilityTheory.bennettRate
            (4 * ((1 + Real.sqrt (1 + 18 * x)) / 3 - a) / x) := by
            rw [← mul_assoc, hB4_eq]
  have h2M1_pos : (0 : ℝ) < 2 * (((2 ^ (m - 1) + 1) ^ s : ℕ) : ℝ) := by positivity
  have h1δ_pos : 0 < 1 - δ := by linarith
  calc
    2 * (((2 ^ (m - 1) + 1) ^ s : ℕ) : ℝ) *
        Real.exp (-(B / 4) * ProbabilityTheory.bennettRate ((t0 - (s : ℝ)) / (B / 4)))
      ≤ 2 * (((2 ^ (m - 1) + 1) ^ s : ℕ) : ℝ) * Real.exp (-Lm1) := by
          gcongr
          linarith
    _ = 1 - δ := by
          have hexp : -Lm1 =
              Real.log (1 - δ) - Real.log (2 * (((2 ^ (m - 1) + 1) ^ s : ℕ) : ℝ)) := by
            dsimp only [Lm1]
            ring
          rw [hexp, Real.exp_sub, Real.exp_log h1δ_pos, Real.exp_log h2M1_pos]
          field_simp [h2M1_pos.ne']

/-- **Uniform high-probability coarse-grid Bennett concentration**: if `ℐ` has at most
`(2 ^ (m - 1) + 1) ^ s` indices (`2 ≤ m`, `1 ≤ s`), `0 ≤ B`, `δ ∈ (0, 1)`,
`bernsteinThreshold ((2 ^ m + 1) ^ s) B δ + s < 2 ^ m`, and for each `a ∈ ℐ` the family
`(X a i)_{i ∈ s_idx}` is mutually independent, measurable, centered, almost everywhere bounded in
absolute value by `1`, and has second-moment sum at most `B / 4`, then with probability at least
`δ` every sum `|∑ i ∈ s_idx, X a i ω|` is bounded by
`bernsteinThreshold ((2 ^ m + 1) ^ s) B δ - s`. -/
theorem measureReal_forall_abs_sum_le_bernsteinThreshold_sub_of_coarse
    {Ω α ι : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (ℐ : Finset α) {m s : ℕ}
    (hm : 2 ≤ m) (hs : 1 ≤ s) (hcard : ℐ.card ≤ (2 ^ (m - 1) + 1) ^ s)
    (s_idx : Finset ι) {X : α → ι → Ω → ℝ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlt : bernsteinThreshold ((2 ^ m + 1) ^ s) B δ + (s : ℝ) < (2 : ℝ) ^ m)
    (h_indep : ∀ a ∈ ℐ, ProbabilityTheory.iIndepFun (X a) μ)
    (h_meas : ∀ a ∈ ℐ, ∀ i ∈ s_idx, Measurable (X a i))
    (h_mean : ∀ a ∈ ℐ, ∀ i ∈ s_idx, μ[X a i] = 0)
    (h_bdd : ∀ a ∈ ℐ, ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, |X a i ω| ≤ 1)
    (h_var : ∀ a ∈ ℐ, ∑ i ∈ s_idx, ∫ ω, (X a i ω) ^ 2 ∂μ ≤ B / 4) :
    δ ≤ μ.real {ω | ∀ a ∈ ℐ,
      |∑ i ∈ s_idx, X a i ω| ≤ bernsteinThreshold ((2 ^ m + 1) ^ s) B δ - (s : ℝ)} := by
  set t : ℝ := bernsteinThreshold ((2 ^ m + 1) ^ s) B δ - (s : ℝ)
  have ht_pos : 0 < t := sub_pos.mpr (s_lt_bernsteinThreshold_of_two_le hm hs hB hδ0 hδ1)
  have hsum_meas : ∀ a ∈ ℐ, Measurable (fun ω ↦ ∑ i ∈ s_idx, X a i ω) :=
    fun a ha ↦ Finset.measurable_sum s_idx (h_meas a ha)
  rcases hB.eq_or_lt with rfl | hB_pos
  · have htail_zero : ∀ a ∈ ℐ, μ.real {ω | t < |∑ i ∈ s_idx, X a i ω|} ≤ 0 := by
      intro a ha
      have hv_nonneg : 0 ≤ ∑ i ∈ s_idx, ∫ ω, (X a i ω) ^ 2 ∂μ :=
        Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
      have hv_le : ∑ i ∈ s_idx, ∫ ω, (X a i ω) ^ 2 ∂μ ≤ 0 := by
        simpa using h_var a ha
      have hv_eq : ∑ i ∈ s_idx, ∫ ω, (X a i ω) ^ 2 ∂μ = 0 := le_antisymm hv_le hv_nonneg
      have hge_zero := measureReal_abs_sum_ge_eq_zero_of_var_zero (h_indep a ha)
        (fun i hi ↦ (h_meas a ha i hi).aemeasurable) (h_bdd a ha) hv_eq ht_pos
      refine (measureReal_mono fun ω hω ↦ ?_).trans_eq hge_zero
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact le_of_lt hω
    have hunion := measureReal_forall_le_of_tail_le ℐ hsum_meas htail_zero
    linarith
  · set q : ℝ := 2 * Real.exp (-(B / 4) * ProbabilityTheory.bennettRate (t / (B / 4)))
    have hq_nonneg : 0 ≤ q := by positivity
    have htail : ∀ a ∈ ℐ, μ.real {ω | t < |∑ i ∈ s_idx, X a i ω|} ≤ q := by
      intro a ha
      have hstep := measureReal_abs_sum_gt_le_two_mul_exp_bennettRate_of_var_le
        (h_indep a ha) (fun i hi ↦ (h_meas a ha i hi).aemeasurable) (h_mean a ha)
        (h_bdd a ha) zero_lt_one (by linarith : 0 < B / 4) (h_var a ha) ht_pos
      simpa [q] using hstep
    have hunion := measureReal_forall_le_of_tail_le ℐ hsum_meas htail
    have hcard_real : (ℐ.card : ℝ) ≤ (((2 ^ (m - 1) + 1) ^ s : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard
    have hcoarse := coarse_bennett_le_one_sub_delta hm hs hB_pos hδ0 hδ1 hlt
    have hprod : (ℐ.card : ℝ) * q ≤ 1 - δ := by
      calc
        (ℐ.card : ℝ) * q ≤ (((2 ^ (m - 1) + 1) ^ s : ℕ) : ℝ) * q :=
          mul_le_mul_of_nonneg_right hcard_real hq_nonneg
        _ = 2 * (((2 ^ (m - 1) + 1) ^ s : ℕ) : ℝ) *
              Real.exp (-(B / 4) * ProbabilityTheory.bennettRate (t / (B / 4))) := by
            dsimp only [q]
            ring
        _ ≤ 1 - δ := hcoarse
    linarith

end CoarseGridBennett

end Papers.arxiv_2509_15877
