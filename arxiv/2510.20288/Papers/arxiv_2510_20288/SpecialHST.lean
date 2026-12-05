module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2510_20288.BBGN
public import Papers.arxiv_2510_20288.Defs
public import Papers.arxiv_2510_20288.RandomSubtree

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Specialized `2^d`-ary `2`-HST Cost Bounds (`arXiv:2510.20288`, Appendices A & B)

Formalizes the two specialized HST corollaries from Section 5.1 and Appendices A–B of
`arXiv:2510.20288` (*Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond
Metric Distortion*):

* **Corollary `cor:RS-special-hst`** (`cost_rs_special_hst`, `main.tex` lines 860–878, Appendix A):
  upper bounds on `expAlgCostBoth (rsAlg n) (Measure.pi D)` for the `2^d`-ary `2`-HST with height
  `rsSpecialHeight d n` (`⌊log_2 n / (2 log_2(25/12))⌋` for `d = 2`, `⌊log_2 n / d⌋` otherwise).
* **Corollary `cor:bbgn-specific-hst`** (`cost_bbgn_special_hst`, `main.tex` lines 881–892,
  Appendix B): upper bounds on `expAlgCostBoth (bbgnAlg n) (Measure.pi D)` for the `2^d`-ary
  `2`-HST with height `bbgnSpecialHeight d n = ⌊log_2 n / d⌋`.

Also exports the discretization-error bounds `n_mul_two_zpow_neg_rsSpecialHeight_le` and
`n_mul_two_zpow_neg_bbgnSpecialHeight_le` used in `EuclideanMain.lean`.

## Main definitions

* `Papers.arxiv_2510_20288.rsSpecialHeight`: chosen height for `RS` on the `2^d`-ary `2`-HST.
* `Papers.arxiv_2510_20288.bbgnSpecialHeight`: chosen height `⌊log_2 n / d⌋` for `BBGN`.

## Main results

* `Papers.arxiv_2510_20288.cost_rs_special_hst`: **Corollary `cor:RS-special-hst`**.
* `Papers.arxiv_2510_20288.cost_bbgn_special_hst`: **Corollary `cor:bbgn-specific-hst`**.
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators
open MeasureTheory

section SpecialHST

/-- Height of the `2^d`-ary `2`-HST metric in **Corollary `cor:RS-special-hst`**:
`⌊log_2(n) / (2 log_2(25/12))⌋` when `d = 2`, and `⌊log_2(n) / d⌋` otherwise. -/
noncomputable def rsSpecialHeight (d n : ℕ) : ℕ :=
  if d = 2 then
    Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 ((25 : ℝ) / 12)))
  else
    Nat.floor (Real.logb 2 (n : ℝ) / (d : ℝ))

/-- Height of the `2^d`-ary `2`-HST metric in **Corollary `cor:bbgn-specific-hst`**:
`⌊log_2(n) / d⌋`. -/
noncomputable def bbgnSpecialHeight (d n : ℕ) : ℕ :=
  Nat.floor (Real.logb 2 (n : ℝ) / (d : ℝ))

lemma rsSpecialHeight_eq_two (n : ℕ) :
    rsSpecialHeight 2 n =
      Nat.floor (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
  simp [rsSpecialHeight]

lemma rsSpecialHeight_of_ne_two {d : ℕ} (hd : d ≠ 2) (n : ℕ) :
    rsSpecialHeight d n = Nat.floor (Real.logb 2 (n : ℝ) / (d : ℝ)) := by
  simp [rsSpecialHeight, hd]

lemma bbgnSpecialHeight_eq (d n : ℕ) :
    bbgnSpecialHeight d n = Nat.floor (Real.logb 2 (n : ℝ) / (d : ℝ)) := by
  rfl

/-! ### Elementary Geometric-Series, Harmonic, and Real-Power Helpers -/

private lemma geom_sum_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne]
  have h1r : 0 < 1 - r := by linarith
  have hrew : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
    have hne : r - 1 ≠ 0 := by linarith
    have hne' : 1 - r ≠ 0 := by linarith
    field_simp [hne, hne']
    ring
  rw [hrew, div_eq_mul_inv]
  have hle1 : 1 - r ^ m ≤ 1 := by
    have : 0 ≤ r ^ m := pow_nonneg hr0 m
    linarith
  simpa using mul_le_mul_of_nonneg_right hle1 (inv_nonneg.2 h1r.le)

private lemma geom_sum_le_of_gt_one {r : ℝ} (hr1 : 1 < r) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ r ^ m / (r - 1) := by
  rw [geom_sum_eq hr1.ne']
  have hr : 0 < r - 1 := by linarith
  exact div_le_div_of_nonneg_right (by linarith) hr.le

private lemma weighted_geom_sum_identity (r L d : ℝ) :
    ∀ h : ℕ, 1 ≤ h →
      (r - 1) ^ 2 *
          (L * (∑ k ∈ Finset.range h, r ^ k) - d * (∑ k ∈ Finset.range h, (k : ℝ) * r ^ k)) =
        (r - 1) * (L * (r ^ h - 1) - d * ((h - 1 : ℕ) : ℝ) * r ^ h) + d * (r ^ h - r) := by
  intro h hh
  induction h, hh using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, zero_mul, mul_one, mul_zero,
      sub_zero, pow_one, Nat.sub_self, sub_self]
    ring
  | succ m hm ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsub_m : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    have hsub_s : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
    have hstep :
        (r - 1) ^ 2 *
            (L * ((∑ k ∈ Finset.range m, r ^ k) + r ^ m) -
              d * ((∑ k ∈ Finset.range m, (k : ℝ) * r ^ k) + (m : ℝ) * r ^ m)) =
          (r - 1) ^ 2 *
            (L * (∑ k ∈ Finset.range m, r ^ k) - d * (∑ k ∈ Finset.range m, (k : ℝ) * r ^ k)) +
          (r - 1) ^ 2 * (L * r ^ m - d * (m : ℝ) * r ^ m) := by ring
    rw [hstep, ih, hsub_m, hsub_s, pow_succ]
    ring

private lemma sqrt_two_pow_div_two_eq_rpow (d : ℕ) :
    Real.sqrt ((2 ^ d : ℕ) : ℝ) / 2 = (2 : ℝ) ^ ((d : ℝ) / 2 - 1) := by
  have h1 : Real.sqrt ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) d,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [h1, Real.rpow_sub (by norm_num), Real.rpow_one]

private lemma sqrt_two_pow_mul_eq (d : ℕ) :
    ∀ k : ℕ, Real.sqrt (((2 ^ d) ^ k : ℕ) : ℝ) = (Real.sqrt ((2 ^ d : ℕ) : ℝ)) ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), sqrt_two_pow_mul_eq d k, pow_succ]

private lemma harmonic_two_eq : (harmonic 2 : ℝ) = 3 / 2 := by
  have h : harmonic 2 = 3 / 2 := by
    simp only [harmonic_succ, harmonic_zero]
    norm_num
  rw [h]; norm_num

private lemma harmonic_four_eq : (harmonic 4 : ℝ) = 25 / 12 := by
  have h : harmonic 4 = 25 / 12 := by
    simp only [harmonic_succ, harmonic_zero]
    norm_num
  rw [h]; norm_num

private lemma harmonic_eight_eq : (harmonic 8 : ℝ) = 761 / 280 := by
  have h : harmonic 8 = 761 / 280 := by
    simp only [harmonic_succ, harmonic_zero]
    norm_num
  rw [h]; norm_num

private lemma one_add_mul_log_two_le_sqrt_two_pow :
    ∀ d : ℕ, 4 ≤ d → 1 + (d : ℝ) * Real.log 2 ≤ (97 / 100 : ℝ) * Real.sqrt ((2 ^ d : ℕ) : ℝ) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    have hsqrt : Real.sqrt ((2 ^ 4 : ℕ) : ℝ) = 4 := by
      have h16 : ((2 ^ 4 : ℕ) : ℝ) = (4 : ℝ) ^ 2 := by norm_num
      rw [h16, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have hlog := Real.log_two_lt_d9
    norm_num at hlog ⊢
    linarith
  | succ m hm ih =>
    have hsqrt_step : Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) =
        Real.sqrt 2 * Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), mul_comm]
    have hsqrt2 : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
      have hsq : (141 / 100 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    have hsqrtm : (4 : ℝ) ≤ Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
      have hle : (4 : ℝ) ^ 2 ≤ ((2 ^ m : ℕ) : ℝ) := by
        have hnat : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        have h16 : (16 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt hle
    have hlog := Real.log_two_lt_d9
    rw [hsqrt_step, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma harmonic_two_pow_div_sqrt_le {d : ℕ} (hd : 3 ≤ d) :
    (harmonic (2 ^ d) : ℝ) / Real.sqrt ((2 ^ d : ℕ) : ℝ) ≤ 97 / 100 := by
  have hsqrt_pos : 0 < Real.sqrt ((2 ^ d : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hsqrt_pos]
  by_cases hd3 : d = 3
  · subst hd3
    rw [show (2 ^ 3 : ℕ) = 8 by norm_num, harmonic_eight_eq]
    have hsq : ((761 / 280 : ℝ)) ^ 2 ≤ ((97 / 100 : ℝ) * Real.sqrt ((8 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    exact le_of_sq_le_sq hsq (by positivity)
  · have hd4 : 4 ≤ d := by omega
    have hharm : (harmonic (2 ^ d) : ℝ) ≤ 1 + Real.log ((2 ^ d : ℕ) : ℝ) :=
      harmonic_le_one_add_log (2 ^ d)
    have hlog_pow : Real.log ((2 ^ d : ℕ) : ℝ) = (d : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [hlog_pow] at hharm
    exact hharm.trans (one_add_mul_log_two_le_sqrt_two_pow d hd4)

private lemma harmonic_two_pow_le_two_mul {d : ℕ} (hd : 1 ≤ d) :
    (harmonic (2 ^ d) : ℝ) ≤ 2 * (d : ℝ) := by
  have hharm : (harmonic (2 ^ d) : ℝ) ≤ 1 + Real.log ((2 ^ d : ℕ) : ℝ) :=
    harmonic_le_one_add_log (2 ^ d)
  have hlog_pow : Real.log ((2 ^ d : ℕ) : ℝ) = (d : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [hlog_pow] at hharm
  nlinarith

private lemma sqrt_n_mul_two_pow_rpow_le {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) :
    Real.sqrt n * (Real.sqrt ((2 ^ d : ℕ) : ℝ) / 2) ^ (bbgnSpecialHeight d n) ≤
      (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hh_le : (bbgnSpecialHeight d n : ℝ) ≤ Real.logb 2 (n : ℝ) / (d : ℝ) :=
    Nat.floor_le (div_nonneg hlog_nn hd_pos.le)
  have hexp_pos : 0 ≤ (d : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpow_le : (Real.sqrt ((2 ^ d : ℕ) : ℝ) / 2) ^ (bbgnSpecialHeight d n) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (d : ℝ)) := by
    rw [sqrt_two_pow_div_two_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h1 : ((d : ℝ) / 2 - 1) * (bbgnSpecialHeight d n : ℝ) ≤
        Real.logb 2 (n : ℝ) * ((1 : ℝ) / 2 - 1 / (d : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hh_le hexp_pos
      refine hmul.trans (le_of_eq ?_)
      field_simp [hd_pos.ne']
    calc
      (2 : ℝ) ^ (((d : ℝ) / 2 - 1) * (bbgnSpecialHeight d n : ℝ))
        ≤ (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * ((1 : ℝ) / 2 - 1 / (d : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 2 - 1 / (d : ℝ)) :=
          Real.rpow_mul (by norm_num) _ _
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (d : ℝ)) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  calc
    Real.sqrt n * (Real.sqrt ((2 ^ d : ℕ) : ℝ) / 2) ^ (bbgnSpecialHeight d n)
      ≤ Real.sqrt n * (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)
    _ = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (d : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
    _ = (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring

private lemma sqrt_n_mul_25_div_24_pow_le {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n * ((25 : ℝ) / 24) ^ (rsSpecialHeight 2 n) ≤
      (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog25_pos : 0 < Real.logb 2 ((25 : ℝ) / 12) :=
    Real.logb_pos (by norm_num) (by norm_num)
  have hlog25_gt1 : 1 < Real.logb 2 ((25 : ℝ) / 12) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hlog24 : Real.logb 2 ((25 : ℝ) / 24) = Real.logb 2 ((25 : ℝ) / 12) - 1 := by
    have hdiv : ((25 : ℝ) / 24) = ((25 : ℝ) / 12) / 2 := by norm_num
    rw [hdiv, Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have hlog24_pos : 0 < Real.logb 2 ((25 : ℝ) / 24) := by linarith
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hh_le : (rsSpecialHeight 2 n : ℝ) ≤
      Real.logb 2 (n : ℝ) / (2 * Real.logb 2 ((25 : ℝ) / 12)) := by
    rw [rsSpecialHeight_eq_two]
    exact Nat.floor_le (div_nonneg hlogn_nn (by positivity))
  have hpow_le : ((25 : ℝ) / 24) ^ (rsSpecialHeight 2 n) ≤
      (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
    have hbase : ((25 : ℝ) / 24) = (2 : ℝ) ^ Real.logb 2 ((25 : ℝ) / 24) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
    conv_lhs => rw [hbase]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : Real.logb 2 ((25 : ℝ) / 24) * (rsSpecialHeight 2 n : ℝ) ≤
        Real.logb 2 (n : ℝ) * ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
      have hmul := mul_le_mul_of_nonneg_left hh_le hlog24_pos.le
      refine hmul.trans (le_of_eq ?_)
      rw [hlog24]
      field_simp [hlog25_pos.ne']
    calc
      (2 : ℝ) ^ (Real.logb 2 ((25 : ℝ) / 24) * (rsSpecialHeight 2 n : ℝ))
        ≤ (2 : ℝ) ^ (Real.logb 2 (n : ℝ) *
            ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12)))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^
            ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) :=
          Real.rpow_mul (by norm_num) _ _
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  calc
    Real.sqrt n * ((25 : ℝ) / 24) ^ (rsSpecialHeight 2 n)
      ≤ Real.sqrt n * (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)
    _ = (n : ℝ) ^ ((1 : ℝ) / 2) *
          (n : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
        rw [Real.sqrt_eq_rpow]
    _ = (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring

/-! ### Discretization-Error Bounds (`n * 2^(-h)`) -/

/-- Discretization-error bound `n * 2^(-h) ≤ 2 * n^(1 - 1 / d)` for `h = bbgnSpecialHeight d n`
with `d ≥ 1`, `n ≥ 1`. -/
theorem n_mul_two_zpow_neg_bbgnSpecialHeight_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (n : ℝ) * (2 : ℝ) ^ (-(bbgnSpecialHeight d n : ℤ)) ≤
      2 * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hgt : Real.logb 2 (n : ℝ) / (d : ℝ) - 1 < (bbgnSpecialHeight d n : ℝ) :=
    Nat.sub_one_lt_floor _
  have hneg : -(bbgnSpecialHeight d n : ℝ) ≤ 1 - Real.logb 2 (n : ℝ) / (d : ℝ) := by linarith
  have hpow : (2 : ℝ) ^ (-(bbgnSpecialHeight d n : ℤ)) ≤ 2 * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    calc
      (2 : ℝ) ^ (-(bbgnSpecialHeight d n : ℝ))
        ≤ (2 : ℝ) ^ (1 - Real.logb 2 (n : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(Real.logb 2 (n : ℝ) / (d : ℝ))) := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
      _ = 2 * ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (-(1 / (d : ℝ))) := by
          rw [Real.rpow_one, ← Real.rpow_mul (by norm_num)]
          congr 2
          ring
      _ = 2 * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  calc
    (n : ℝ) * (2 : ℝ) ^ (-(bbgnSpecialHeight d n : ℤ))
      ≤ (n : ℝ) * (2 * (n : ℝ) ^ (-(1 / (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left hpow hn_pos.le
    _ = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / (d : ℝ)))) := by
        rw [Real.rpow_one]; ring
    _ = 2 * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        rw [← Real.rpow_add hn_pos, sub_eq_add_neg]

/-- Discretization-error bound `n * 2^(-h) ≤ 2 * n^(1 - 1 / (2 log_2(25/12)))` for `d = 2` and
`h = rsSpecialHeight 2 n`. -/
theorem n_mul_two_zpow_neg_rsSpecialHeight_d2_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (2 : ℝ) ^ (-(rsSpecialHeight 2 n : ℤ)) ≤
      2 * (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hgt : Real.logb 2 (n : ℝ) / (2 * Real.logb 2 ((25 : ℝ) / 12)) - 1 <
      (rsSpecialHeight 2 n : ℝ) := by
    rw [rsSpecialHeight_eq_two]
    exact Nat.sub_one_lt_floor _
  have hneg : -(rsSpecialHeight 2 n : ℝ) ≤
      1 - Real.logb 2 (n : ℝ) / (2 * Real.logb 2 ((25 : ℝ) / 12)) := by linarith
  have hpow : (2 : ℝ) ^ (-(rsSpecialHeight 2 n : ℤ)) ≤
      2 * (n : ℝ) ^ (-(1 / (2 * Real.logb 2 ((25 : ℝ) / 12)))) := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    calc
      (2 : ℝ) ^ (-(rsSpecialHeight 2 n : ℝ))
        ≤ (2 : ℝ) ^ (1 - Real.logb 2 (n : ℝ) / (2 * Real.logb 2 ((25 : ℝ) / 12))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg
      _ = (2 : ℝ) ^ (1 : ℝ) *
            (2 : ℝ) ^ (-(Real.logb 2 (n : ℝ) / (2 * Real.logb 2 ((25 : ℝ) / 12)))) := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
      _ = 2 * ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^
            (-(1 / (2 * Real.logb 2 ((25 : ℝ) / 12)))) := by
          rw [Real.rpow_one, ← Real.rpow_mul (by norm_num)]
          congr 2
          ring
      _ = 2 * (n : ℝ) ^ (-(1 / (2 * Real.logb 2 ((25 : ℝ) / 12)))) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  calc
    (n : ℝ) * (2 : ℝ) ^ (-(rsSpecialHeight 2 n : ℤ))
      ≤ (n : ℝ) * (2 * (n : ℝ) ^ (-(1 / (2 * Real.logb 2 ((25 : ℝ) / 12))))) :=
        mul_le_mul_of_nonneg_left hpow hn_pos.le
    _ = 2 * ((n : ℝ) ^ (1 : ℝ) *
          (n : ℝ) ^ (-(1 / (2 * Real.logb 2 ((25 : ℝ) / 12))))) := by
        rw [Real.rpow_one]; ring
    _ = 2 * (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
        rw [← Real.rpow_add hn_pos, sub_eq_add_neg]

/-! ### Corollary `cor:RS-special-hst` (Appendix A) -/

/-- **Corollary `cor:RS-special-hst` (`d = 1`)**: `expAlgCostBoth (rsAlg n) ≤ 216 * √n`. -/
theorem cost_rs_special_hst_d1 {n : ℕ}
    (D : Fin n → Measure (HSTLeaf (2 ^ 1) (rsSpecialHeight 1 n) 2 (by norm_num)))
    [∀ i, IsProbabilityMeasure (D i)] :
    expAlgCostBoth (rsAlg (Δ := 2 ^ 1) (h := rsSpecialHeight 1 n) (hα := by norm_num) n)
      (Measure.pi D) ≤ 216 * Real.sqrt n := by
  have hbase := cost_random_subtree (Δ := 2 ^ 1) (h := rsSpecialHeight 1 n) (α := 2) (by norm_num) D
  dsimp only at hbase
  refine hbase.trans ?_
  set h := rsSpecialHeight 1 n
  have hH : (harmonic (2 ^ 1) : ℝ) = 3 / 2 := by
    rw [pow_one]; exact harmonic_two_eq
  rw [hH]
  have hξ : (3 / 2 : ℝ) / 2 = 3 / 4 := by norm_num
  rw [hξ]
  have hinner : ∀ j : ℕ, ∑ ℓ ∈ Finset.range (j + 1), (3 / 4 : ℝ) ^ ℓ ≤ 4 := fun j ↦ by
    have hb := geom_sum_le_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num) (j + 1)
    norm_num at hb
    exact hb
  have hterm : ∀ j ∈ Finset.range h,
      (Real.sqrt (((2 ^ 1) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1)) *
          (∑ ℓ ∈ Finset.range (j + 1), (3 / 4 : ℝ) ^ ℓ) ≤
        8 * (Real.sqrt 2 / 2) ^ (h - j) := by
    intro j hj
    have hj_lt : j < h := Finset.mem_range.1 hj
    have hpow_eq : Real.sqrt (((2 ^ 1) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1) =
        2 * (Real.sqrt 2 / 2) ^ (h - j) := by
      rw [sqrt_two_pow_mul_eq, pow_one, Nat.cast_ofNat, div_pow]
      have h2 : (2 : ℝ) ^ (h - j) = 2 * (2 : ℝ) ^ (h - j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h - j)]
      rw [h2]
      field_simp
    rw [hpow_eq]
    have hnn : 0 ≤ 2 * (Real.sqrt 2 / 2) ^ (h - j) := by positivity
    calc
      2 * (Real.sqrt 2 / 2) ^ (h - j) * ∑ ℓ ∈ Finset.range (j + 1), (3 / 4 : ℝ) ^ ℓ
        ≤ 2 * (Real.sqrt 2 / 2) ^ (h - j) * 4 := mul_le_mul_of_nonneg_left (hinner j) hnn
      _ = 8 * (Real.sqrt 2 / 2) ^ (h - j) := by ring
  have hsum_geom : ∑ j ∈ Finset.range h, (Real.sqrt 2 / 2) ^ (h - j) ≤ 3 := by
    have hrev : ∑ j ∈ Finset.range h, (Real.sqrt 2 / 2) ^ (h - j) =
        ∑ k ∈ Finset.range h, (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) ^ k := by
      refine Finset.sum_bij (fun j hj ↦ h - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        have := Finset.mem_range.1 hj₁
        have := Finset.mem_range.1 hj₂
        omega
      · intro k hk
        refine ⟨h - 1 - k, Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega), ?_⟩
        have := Finset.mem_range.1 hk
        omega
      · intro j hj
        have hj_lt : j < h := Finset.mem_range.1 hj
        rw [← pow_succ', show h - 1 - j + 1 = h - j by omega]
    rw [hrev, ← Finset.mul_sum]
    have hr1 : Real.sqrt 2 / 2 < 1 := by
      have hsq : Real.sqrt 2 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hgeom := geom_sum_le_of_lt_one (by positivity) hr1 h
    have hbound : (Real.sqrt 2 / 2) * (1 - Real.sqrt 2 / 2)⁻¹ ≤ 3 := by
      have hpos : 0 < 1 - Real.sqrt 2 / 2 := by linarith
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      have hsq : Real.sqrt 2 < 3 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans hbound
  have hsum : ∑ j ∈ Finset.range h,
        (Real.sqrt (((2 ^ 1) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1)) *
          (∑ ℓ ∈ Finset.range (j + 1), (3 / 4 : ℝ) ^ ℓ) ≤ 24 := by
    calc
      ∑ j ∈ Finset.range h,
          (Real.sqrt (((2 ^ 1) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1)) *
            (∑ ℓ ∈ Finset.range (j + 1), (3 / 4 : ℝ) ^ ℓ)
        ≤ ∑ j ∈ Finset.range h, 8 * (Real.sqrt 2 / 2) ^ (h - j) := Finset.sum_le_sum hterm
      _ = 8 * ∑ j ∈ Finset.range h, (Real.sqrt 2 / 2) ^ (h - j) := by rw [← Finset.mul_sum]
      _ ≤ 8 * 3 := by linarith
      _ = 24 := by norm_num
  have hcoef_nn : 0 ≤ 6 * (3 / 2 : ℝ) * Real.sqrt n := by positivity
  calc
    6 * (3 / 2 : ℝ) * Real.sqrt n *
        ∑ j ∈ Finset.range h,
          (Real.sqrt (((2 ^ 1) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1)) *
            (∑ ℓ ∈ Finset.range (j + 1), (3 / 4 : ℝ) ^ ℓ)
      ≤ 6 * (3 / 2 : ℝ) * Real.sqrt n * 24 := mul_le_mul_of_nonneg_left hsum hcoef_nn
    _ = 216 * Real.sqrt n := by ring

/-- **Corollary `cor:RS-special-hst` (`d = 2`)**:
`expAlgCostBoth (rsAlg n) ≤ 15000 * n ^ (1 - 1 / (2 log_2(25/12)))`. -/
theorem cost_rs_special_hst_d2 {n : ℕ} (hn : 1 ≤ n)
    (D : Fin n → Measure (HSTLeaf (2 ^ 2) (rsSpecialHeight 2 n) 2 (by norm_num)))
    [∀ i, IsProbabilityMeasure (D i)] :
    expAlgCostBoth (rsAlg (Δ := 2 ^ 2) (h := rsSpecialHeight 2 n) (hα := by norm_num) n)
      (Measure.pi D) ≤
      15000 * (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) := by
  have hbase := cost_random_subtree (Δ := 2 ^ 2) (h := rsSpecialHeight 2 n) (α := 2) (by norm_num) D
  dsimp only at hbase
  refine hbase.trans ?_
  set h := rsSpecialHeight 2 n
  have hH : (harmonic (2 ^ 2) : ℝ) = 25 / 12 := by
    rw [show (2 ^ 2 : ℕ) = 4 by norm_num]; exact harmonic_four_eq
  rw [hH]
  have hξ : (25 / 12 : ℝ) / 2 = 25 / 24 := by norm_num
  rw [hξ]
  have hinner : ∀ j : ℕ, ∑ ℓ ∈ Finset.range (j + 1), (25 / 24 : ℝ) ^ ℓ ≤
      24 * (25 / 24 : ℝ) ^ (j + 1) := fun j ↦ by
    have hb := geom_sum_le_of_gt_one (r := (25 / 24 : ℝ)) (by norm_num) (j + 1)
    have hrew : ((25 / 24 : ℝ) ^ (j + 1)) / (25 / 24 - 1) = 24 * (25 / 24 : ℝ) ^ (j + 1) := by
      ring
    rwa [hrew] at hb
  have hterm : ∀ j ∈ Finset.range h,
      (Real.sqrt (((2 ^ 2) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1)) *
          (∑ ℓ ∈ Finset.range (j + 1), (25 / 24 : ℝ) ^ ℓ) ≤
        48 * (25 / 24 : ℝ) ^ (j + 1) := by
    intro j hj
    have hj_lt : j < h := Finset.mem_range.1 hj
    have hratio : Real.sqrt (((2 ^ 2) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1) = 2 := by
      rw [sqrt_two_pow_mul_eq]
      have hsq : Real.sqrt ((2 ^ 2 : ℕ) : ℝ) = 2 := by
        rw [show ((2 ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
      have h2 : (2 : ℝ) ^ (h - j) = 2 * (2 : ℝ) ^ (h - j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h - j)]
      rw [h2]
      field_simp
    rw [hratio]
    linarith [hinner j]
  have hsum : ∑ j ∈ Finset.range h,
        (Real.sqrt (((2 ^ 2) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1)) *
          (∑ ℓ ∈ Finset.range (j + 1), (25 / 24 : ℝ) ^ ℓ) ≤
      1200 * (25 / 24 : ℝ) ^ h := by
    have hgeom := geom_sum_le_of_gt_one (r := (25 / 24 : ℝ)) (by norm_num) h
    have hshift : ∑ j ∈ Finset.range h, (25 / 24 : ℝ) ^ (j + 1) =
        (25 / 24 : ℝ) * ∑ j ∈ Finset.range h, (25 / 24 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ pow_succ' _ _
    have hsum2 : ∑ j ∈ Finset.range h, (25 / 24 : ℝ) ^ (j + 1) ≤ 25 * (25 / 24 : ℝ) ^ h := by
      rw [hshift]
      calc
        (25 / 24 : ℝ) * ∑ j ∈ Finset.range h, (25 / 24 : ℝ) ^ j
          ≤ (25 / 24 : ℝ) * ((25 / 24 : ℝ) ^ h / (25 / 24 - 1)) :=
            mul_le_mul_of_nonneg_left hgeom (by norm_num)
        _ = 25 * (25 / 24 : ℝ) ^ h := by ring
    calc
      ∑ j ∈ Finset.range h,
          (Real.sqrt (((2 ^ 2) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1)) *
            (∑ ℓ ∈ Finset.range (j + 1), (25 / 24 : ℝ) ^ ℓ)
        ≤ ∑ j ∈ Finset.range h, 48 * (25 / 24 : ℝ) ^ (j + 1) := Finset.sum_le_sum hterm
      _ = 48 * ∑ j ∈ Finset.range h, (25 / 24 : ℝ) ^ (j + 1) := by rw [← Finset.mul_sum]
      _ ≤ 48 * (25 * (25 / 24 : ℝ) ^ h) := by linarith
      _ = 1200 * (25 / 24 : ℝ) ^ h := by ring
  have hcoef_nn : 0 ≤ 6 * (25 / 12 : ℝ) * Real.sqrt n := by positivity
  calc
    6 * (25 / 12 : ℝ) * Real.sqrt n *
        ∑ j ∈ Finset.range h,
          (Real.sqrt (((2 ^ 2) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1)) *
            (∑ ℓ ∈ Finset.range (j + 1), (25 / 24 : ℝ) ^ ℓ)
      ≤ 6 * (25 / 12 : ℝ) * Real.sqrt n * (1200 * (25 / 24 : ℝ) ^ h) :=
        mul_le_mul_of_nonneg_left hsum hcoef_nn
    _ = 15000 * (Real.sqrt n * (25 / 24 : ℝ) ^ h) := by ring
    _ ≤ 15000 * (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12))) :=
        mul_le_mul_of_nonneg_left (sqrt_n_mul_25_div_24_pow_le hn) (by norm_num)

/-- **Corollary `cor:RS-special-hst` (`d ≥ 3`)**:
`expAlgCostBoth (rsAlg n) ≤ 3264 * d * n ^ (1 - 1 / d)`. -/
theorem cost_rs_special_hst_ge3 {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n)
    (D : Fin n → Measure (HSTLeaf (2 ^ d) (rsSpecialHeight d n) 2 (by norm_num)))
    [∀ i, IsProbabilityMeasure (D i)] :
    expAlgCostBoth (rsAlg (Δ := 2 ^ d) (h := rsSpecialHeight d n) (hα := by norm_num) n)
      (Measure.pi D) ≤
      3264 * (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have hbase := cost_random_subtree (Δ := 2 ^ d) (h := rsSpecialHeight d n) (α := 2) (by norm_num) D
  dsimp only at hbase
  refine hbase.trans ?_
  set h := rsSpecialHeight d n
  have hh_eq : h = bbgnSpecialHeight d n := rsSpecialHeight_of_ne_two (by omega) n
  set H : ℝ := (harmonic (2 ^ d) : ℝ)
  set ξ : ℝ := H / 2
  set r : ℝ := Real.sqrt ((2 ^ d : ℕ) : ℝ) / 2
  have hH_ge : (761 / 280 : ℝ) ≤ H := by
    have hcast : (harmonic (2 ^ 3) : ℝ) ≤ H :=
      harmonic_mono (Nat.pow_le_pow_right (by norm_num) hd)
    rw [show (2 ^ 3 : ℕ) = 8 by norm_num, harmonic_eight_eq] at hcast
    exact hcast
  have hξ_gt1 : 1 < ξ := by
    change 1 < H / 2
    linarith
  have hξ_ratio : ξ / (ξ - 1) ≤ 4 := by
    have hpos : 0 < ξ - 1 := by linarith
    rw [div_le_iff₀ hpos]
    change H / 2 ≤ 4 * (H / 2 - 1)
    linarith
  have hinner : ∀ j : ℕ, ∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ ≤ 4 * ξ ^ j := fun j ↦ by
    have hb := geom_sum_le_of_gt_one hξ_gt1 (j + 1)
    calc
      ∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ
        ≤ ξ ^ (j + 1) / (ξ - 1) := hb
      _ = (ξ / (ξ - 1)) * ξ ^ j := by rw [pow_succ']; ring
      _ ≤ 4 * ξ ^ j := mul_le_mul_of_nonneg_right hξ_ratio (pow_nonneg (by linarith) _)
  have hr_pos : 0 < r := by positivity
  have hq_le : ξ / r ≤ 97 / 100 := by
    have hrew : ξ / r = H / Real.sqrt ((2 ^ d : ℕ) : ℝ) := by
      dsimp only [ξ, r]
      field_simp
    rw [hrew]
    exact harmonic_two_pow_div_sqrt_le hd
  have hterm : ∀ j ∈ Finset.range h,
      (Real.sqrt (((2 ^ d) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1)) *
          (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) ≤
        8 * r ^ h * (97 / 100 : ℝ) ^ j := by
    intro j hj
    have hj_lt : j < h := Finset.mem_range.1 hj
    have hpow_eq : Real.sqrt (((2 ^ d) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1) =
        2 * r ^ (h - j) := by
      rw [sqrt_two_pow_mul_eq]
      dsimp only [r]
      rw [div_pow]
      have h2 : (2 : ℝ) ^ (h - j) = 2 * (2 : ℝ) ^ (h - j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h - j)]
      rw [h2]
      field_simp
    rw [hpow_eq]
    have hsplit : r ^ (h - j) * ξ ^ j = r ^ h * (ξ / r) ^ j := by
      have hmul : r ^ (h - j) * r ^ j = r ^ h := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj_lt)]
      rw [← hmul, mul_assoc, ← mul_pow, mul_div_cancel₀ ξ hr_pos.ne']
    calc
      2 * r ^ (h - j) * ∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ
        ≤ 2 * r ^ (h - j) * (4 * ξ ^ j) :=
          mul_le_mul_of_nonneg_left (hinner j) (by positivity)
      _ = 8 * (r ^ (h - j) * ξ ^ j) := by ring
      _ = 8 * r ^ h * (ξ / r) ^ j := by rw [hsplit]; ring
      _ ≤ 8 * r ^ h * (97 / 100 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq_le j) (by positivity)
  have hsum : ∑ j ∈ Finset.range h,
        (Real.sqrt (((2 ^ d) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1)) *
          (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ) ≤
      272 * r ^ h := by
    have hgeom := geom_sum_le_of_lt_one (r := (97 / 100 : ℝ)) (by norm_num) (by norm_num) h
    have hgeom' : ∑ j ∈ Finset.range h, (97 / 100 : ℝ) ^ j ≤ 34 := by
      norm_num at hgeom
      linarith
    calc
      ∑ j ∈ Finset.range h,
          (Real.sqrt (((2 ^ d) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1)) *
            (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ)
        ≤ ∑ j ∈ Finset.range h, 8 * r ^ h * (97 / 100 : ℝ) ^ j := Finset.sum_le_sum hterm
      _ = 8 * r ^ h * ∑ j ∈ Finset.range h, (97 / 100 : ℝ) ^ j := by rw [← Finset.mul_sum]
      _ ≤ 8 * r ^ h * 34 := mul_le_mul_of_nonneg_left hgeom' (by positivity)
      _ = 272 * r ^ h := by ring
  have hH_le : H ≤ 2 * (d : ℝ) := harmonic_two_pow_le_two_mul (by omega)
  have hrh_le : Real.sqrt n * r ^ h ≤ (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    rw [hh_eq]
    exact sqrt_n_mul_two_pow_rpow_le hd hn
  calc
    6 * H * Real.sqrt n *
        ∑ j ∈ Finset.range h,
          (Real.sqrt (((2 ^ d) ^ (h - j) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j - 1)) *
            (∑ ℓ ∈ Finset.range (j + 1), ξ ^ ℓ)
      ≤ 6 * (2 * (d : ℝ)) * Real.sqrt n * (272 * r ^ h) := by
        have h1 : 6 * H * Real.sqrt n ≤ 6 * (2 * (d : ℝ)) * Real.sqrt n := by
          have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
          nlinarith
        exact mul_le_mul h1 hsum
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _))
          (by positivity)
    _ = 3264 * (d : ℝ) * (Real.sqrt n * r ^ h) := by ring
    _ ≤ 3264 * (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hrh_le (by positivity)

/-- **Corollary `cor:RS-special-hst`** (`main.tex` lines 860–878, unified statement across all
dimensions `d ≥ 1` and `n ≥ 1`): explicit universal constant `15000`. -/
theorem cost_rs_special_hst {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (D : Fin n → Measure (HSTLeaf (2 ^ d) (rsSpecialHeight d n) 2 (by norm_num)))
    [∀ i, IsProbabilityMeasure (D i)] :
    expAlgCostBoth (rsAlg (Δ := 2 ^ d) (h := rsSpecialHeight d n) (hα := by norm_num) n)
      (Measure.pi D) ≤
      15000 *
        (if d = 1 then Real.sqrt n
         else if d = 2 then (n : ℝ) ^ (1 - 1 / (2 * Real.logb 2 ((25 : ℝ) / 12)))
         else (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ))) := by
  by_cases hd1 : d = 1
  · subst hd1
    simp only [↓reduceIte]
    have h := cost_rs_special_hst_d1 D
    have hnn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    linarith
  · by_cases hd2 : d = 2
    · subst hd2
      simp only [show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      exact cost_rs_special_hst_d2 hn D
    · have hd3 : 3 ≤ d := by omega
      simp only [hd1, hd2, ↓reduceIte]
      have h := cost_rs_special_hst_ge3 hd3 hn D
      have hnn : 0 ≤ (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by positivity
      linarith

/-! ### Corollary `cor:bbgn-specific-hst` (Appendix B) -/

private lemma bbgnSpecialHeight_cap {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hh : 1 ≤ bbgnSpecialHeight d n) :
    (((2 ^ d) ^ (bbgnSpecialHeight d n - 1) : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hh_le : (bbgnSpecialHeight d n : ℝ) ≤ Real.logb 2 (n : ℝ) / (d : ℝ) :=
    Nat.floor_le (div_nonneg hlog_nn hd_pos.le)
  have hdh_le : (d : ℝ) * (bbgnSpecialHeight d n : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    (le_div_iff₀' hd_pos).1 hh_le
  have h2dh_le : (2 : ℝ) ^ (d * bbgnSpecialHeight d n) ≤ (n : ℝ) := by
    calc
      (2 : ℝ) ^ (d * bbgnSpecialHeight d n)
        = (2 : ℝ) ^ ((d * bbgnSpecialHeight d n : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ = (2 : ℝ) ^ ((d : ℝ) * (bbgnSpecialHeight d n : ℝ)) := by rw [Nat.cast_mul]
      _ ≤ (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hdh_le
      _ = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  have hpow_mul : ((2 ^ d) ^ (bbgnSpecialHeight d n - 1) : ℕ) * 2 ^ d =
      2 ^ (d * bbgnSpecialHeight d n) := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hh]
  have h2d_ge2 : (2 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    exact_mod_cast this
  have hcast : (((2 ^ d) ^ (bbgnSpecialHeight d n - 1) : ℕ) : ℝ) * ((2 ^ d : ℕ) : ℝ) =
      (2 : ℝ) ^ (d * bbgnSpecialHeight d n) := by
    exact_mod_cast hpow_mul
  have h1 : (((2 ^ d) ^ (bbgnSpecialHeight d n - 1) : ℕ) : ℝ) * 2 ≤
      (((2 ^ d) ^ (bbgnSpecialHeight d n - 1) : ℕ) : ℝ) * ((2 ^ d : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left h2d_ge2 (Nat.cast_nonneg _)
  linarith

private lemma expAlgCostBoth_bbgn_height_zero {Δ h n : ℕ} (hh0 : h = 0)
    (D : Fin n → Measure (HSTLeaf Δ h 2 (by norm_num)))
    [∀ i, IsProbabilityMeasure (D i)] :
    expAlgCostBoth (bbgnAlg (Δ := Δ) (h := h) (hα := by norm_num) n) (Measure.pi D) ≤ 0 := by
  subst hh0
  have hzero : ∀ S R : Fin n → HSTLeaf Δ 0 2 (by norm_num),
      algCost (bbgnAlg (Δ := Δ) (h := 0) (hα := by norm_num) n) S R ≤ 0 := by
    intro S R
    simpa using bbgn_worst_bound (Δ := Δ) (h := 0) (hα := by norm_num) (by norm_num) S R
  rw [expAlgCostBoth_eq]
  calc
    ∫ S, expAlgCost (bbgnAlg n) S (Measure.pi D) ∂(Measure.pi D)
      ≤ ∫ _S, (0 : ℝ) ∂(Measure.pi D) :=
        integral_mono Integrable.of_finite Integrable.of_finite fun S ↦ by
          rw [expAlgCost_eq]
          exact (integral_mono Integrable.of_finite Integrable.of_finite (hzero S)).trans (by simp)
    _ = 0 := by simp

private lemma bbgn_sum_reindex {d n : ℕ} (hn : 1 ≤ n) :
    let h := bbgnSpecialHeight d n
    let r : ℝ := Real.sqrt ((2 ^ d : ℕ) : ℝ) / 2
    ∑ j ∈ Finset.Icc 1 h,
        (Real.sqrt (((2 ^ d) ^ (h - j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (h - j)) *
          Real.logb 2 ((n : ℝ) / (((2 ^ d) ^ (h - j) : ℕ) : ℝ)) =
      Real.sqrt ((2 ^ d : ℕ) : ℝ) *
        ∑ k ∈ Finset.range h,
          r ^ k * (Real.logb 2 (n : ℝ) - (d : ℝ) * (k : ℝ)) := by
  dsimp only
  set h := bbgnSpecialHeight d n
  set r : ℝ := Real.sqrt ((2 ^ d : ℕ) : ℝ) / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ h - j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj1 := (Finset.mem_Icc.1 hj).1
    have hjh := (Finset.mem_Icc.1 hj).2
    exact Finset.mem_range.2 (by omega)
  · intro j₁ hj₁ j₂ hj₂ heq
    have := (Finset.mem_Icc.1 hj₁).2
    have := (Finset.mem_Icc.1 hj₂).2
    omega
  · intro k hk
    have hkh := Finset.mem_range.1 hk
    refine ⟨h - k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro j _
    set k := h - j
    have hsqrt : Real.sqrt (((2 ^ d) ^ (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ k =
        Real.sqrt ((2 ^ d : ℕ) : ℝ) * r ^ k := by
      rw [sqrt_two_pow_mul_eq, pow_succ']
      dsimp only [r]
      rw [div_pow]
      ring
    have hlog : Real.logb 2 ((n : ℝ) / (((2 ^ d) ^ k : ℕ) : ℝ)) =
        Real.logb 2 (n : ℝ) - (d : ℝ) * (k : ℝ) := by
      rw [Real.logb_div hn_pos.ne' (by positivity), ← pow_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul]
    rw [hsqrt, hlog]
    ring

/-- **Corollary `cor:bbgn-specific-hst` (`d = 1`)**:
`expAlgCostBoth (bbgnAlg n) ≤ 96 * √n * log_2 n` for all `n ≥ 2`. -/
theorem cost_bbgn_special_hst_d1 {n : ℕ} (hn : 2 ≤ n)
    (D : Fin n → Measure (HSTLeaf (2 ^ 1) (bbgnSpecialHeight 1 n) 2 (by norm_num)))
    [∀ i, IsProbabilityMeasure (D i)] :
    expAlgCostBoth (bbgnAlg (Δ := 2 ^ 1) (h := bbgnSpecialHeight 1 n) (hα := by norm_num) n)
      (Measure.pi D) ≤
      96 * Real.sqrt n * Real.logb 2 n := by
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by exact_mod_cast hn)
  by_cases hh0 : bbgnSpecialHeight 1 n = 0
  · exact (expAlgCostBoth_bbgn_height_zero hh0 D).trans (by positivity)
  · have hh1 : 1 ≤ bbgnSpecialHeight 1 n := Nat.pos_of_ne_zero hh0
    have hcap := bbgnSpecialHeight_cap (d := 1) (n := n) (by norm_num) (by omega) hh1
    have hbase :=
      cost_bbgn (Δ := 2 ^ 1) (h := bbgnSpecialHeight 1 n) (α := 2) (by norm_num) hcap D
    refine hbase.trans ?_
    set h := bbgnSpecialHeight 1 n
    rw [bbgn_sum_reindex (d := 1) (n := n) (by omega)]
    have hsqrt2_eq : Real.sqrt ((2 ^ 1 : ℕ) : ℝ) = Real.sqrt 2 := by simp
    rw [hsqrt2_eq]
    have hr1 : Real.sqrt 2 / 2 < 1 := by
      have hsq : Real.sqrt 2 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hgeom : ∑ k ∈ Finset.range h, (Real.sqrt 2 / 2) ^ k ≤ 4 := by
      refine (geom_sum_le_of_lt_one (by positivity) hr1 h).trans ?_
      have hpos : 0 < 1 - Real.sqrt 2 / 2 := by linarith
      rw [inv_le_iff_one_le_mul₀ hpos]
      have hsq : Real.sqrt 2 < 3 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hsum_le : ∑ k ∈ Finset.range h,
          (Real.sqrt 2 / 2) ^ k * (Real.logb 2 (n : ℝ) - (1 : ℕ) * (k : ℝ)) ≤
        4 * Real.logb 2 (n : ℝ) := by
      calc
        ∑ k ∈ Finset.range h, (Real.sqrt 2 / 2) ^ k * (Real.logb 2 (n : ℝ) - (1 : ℕ) * (k : ℝ))
          ≤ ∑ k ∈ Finset.range h, (Real.sqrt 2 / 2) ^ k * Real.logb 2 (n : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            simp only [Nat.cast_one, one_mul]
            linarith
        _ = (∑ k ∈ Finset.range h, (Real.sqrt 2 / 2) ^ k) * Real.logb 2 (n : ℝ) := by
            rw [← Finset.sum_mul]
        _ ≤ 4 * Real.logb 2 (n : ℝ) :=
            mul_le_mul_of_nonneg_right hgeom (by linarith)
    calc
      12 * Real.sqrt 2 * Real.sqrt n *
          (Real.sqrt 2 * ∑ k ∈ Finset.range h,
            (Real.sqrt 2 / 2) ^ k * (Real.logb 2 (n : ℝ) - (1 : ℕ) * (k : ℝ)))
        ≤ 12 * Real.sqrt 2 * Real.sqrt n * (Real.sqrt 2 * (4 * Real.logb 2 (n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)) (by positivity)
      _ = 48 * (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt n * Real.logb 2 (n : ℝ) := by ring
      _ = 96 * Real.sqrt n * Real.logb 2 (n : ℝ) := by
          rw [Real.mul_self_sqrt (by norm_num)]; ring

/-- **Corollary `cor:bbgn-specific-hst` (`d = 2`)**:
`expAlgCostBoth (bbgnAlg n) ≤ 17 * √n * (log_2 n)^2` for all `n ≥ 2`. -/
theorem cost_bbgn_special_hst_d2 {n : ℕ} (hn : 2 ≤ n)
    (D : Fin n → Measure (HSTLeaf (2 ^ 2) (bbgnSpecialHeight 2 n) 2 (by norm_num)))
    [∀ i, IsProbabilityMeasure (D i)] :
    expAlgCostBoth (bbgnAlg (Δ := 2 ^ 2) (h := bbgnSpecialHeight 2 n) (hα := by norm_num) n)
      (Measure.pi D) ≤
      17 * Real.sqrt n * (Real.logb 2 n) ^ 2 := by
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by exact_mod_cast hn)
  by_cases hh0 : bbgnSpecialHeight 2 n = 0
  · exact (expAlgCostBoth_bbgn_height_zero hh0 D).trans (by positivity)
  · have hh1 : 1 ≤ bbgnSpecialHeight 2 n := Nat.pos_of_ne_zero hh0
    have hcap := bbgnSpecialHeight_cap (d := 2) (n := n) (by norm_num) (by omega) hh1
    have hbase :=
      cost_bbgn (Δ := 2 ^ 2) (h := bbgnSpecialHeight 2 n) (α := 2) (by norm_num) hcap D
    refine hbase.trans ?_
    set h := bbgnSpecialHeight 2 n
    rw [bbgn_sum_reindex (d := 2) (n := n) (by omega)]
    have hsqrt4 : Real.sqrt ((2 ^ 2 : ℕ) : ℝ) = 2 := by
      rw [show ((2 ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4, div_self (by norm_num)]
    have hh_le : (h : ℝ) ≤ Real.logb 2 (n : ℝ) / 2 :=
      Nat.floor_le (by positivity)
    have hsum_le : ∑ k ∈ Finset.range h,
          (1 : ℝ) ^ k * (Real.logb 2 (n : ℝ) - (2 : ℕ) * (k : ℝ)) ≤
        (Real.logb 2 (n : ℝ)) ^ 2 / 2 := by
      calc
        ∑ k ∈ Finset.range h, (1 : ℝ) ^ k * (Real.logb 2 (n : ℝ) - (2 : ℕ) * (k : ℝ))
          ≤ ∑ _k ∈ Finset.range h, Real.logb 2 (n : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            simp only [one_pow, one_mul, Nat.cast_ofNat]
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            linarith
        _ = (h : ℝ) * Real.logb 2 (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.logb 2 (n : ℝ) / 2) * Real.logb 2 (n : ℝ) :=
            mul_le_mul_of_nonneg_right hh_le (by linarith)
        _ = (Real.logb 2 (n : ℝ)) ^ 2 / 2 := by ring
    have h12 : 12 * Real.sqrt 2 ≤ 17 := by
      have hsq : (12 * Real.sqrt 2) ^ 2 ≤ (17 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact le_of_sq_le_sq hsq (by norm_num)
    calc
      12 * Real.sqrt 2 * Real.sqrt n *
          (2 * ∑ k ∈ Finset.range h,
            (1 : ℝ) ^ k * (Real.logb 2 (n : ℝ) - (2 : ℕ) * (k : ℝ)))
        ≤ 12 * Real.sqrt 2 * Real.sqrt n * (2 * ((Real.logb 2 (n : ℝ)) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) (by positivity)
      _ = (12 * Real.sqrt 2) * Real.sqrt n * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
      _ ≤ 17 * Real.sqrt n * (Real.logb 2 (n : ℝ)) ^ 2 := by
          have hnn : 0 ≤ Real.sqrt n * (Real.logb 2 (n : ℝ)) ^ 2 := by positivity
          nlinarith

/-- **Corollary `cor:bbgn-specific-hst` (`d ≥ 3`)**:
`expAlgCostBoth (bbgnAlg n) ≤ 580 * d * n ^ (1 - 1 / d)` for all `n ≥ 1`. -/
theorem cost_bbgn_special_hst_ge3 {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n)
    (D : Fin n → Measure (HSTLeaf (2 ^ d) (bbgnSpecialHeight d n) 2 (by norm_num)))
    [∀ i, IsProbabilityMeasure (D i)] :
    expAlgCostBoth (bbgnAlg (Δ := 2 ^ d) (h := bbgnSpecialHeight d n) (hα := by norm_num) n)
      (Measure.pi D) ≤
      580 * (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  by_cases hh0 : bbgnSpecialHeight d n = 0
  · exact (expAlgCostBoth_bbgn_height_zero hh0 D).trans (by positivity)
  · have hh1 : 1 ≤ bbgnSpecialHeight d n := Nat.pos_of_ne_zero hh0
    have hcap := bbgnSpecialHeight_cap (d := d) (n := n) (by omega) hn hh1
    have hbase :=
      cost_bbgn (Δ := 2 ^ d) (h := bbgnSpecialHeight d n) (α := 2) (by norm_num) hcap D
    refine hbase.trans ?_
    set h := bbgnSpecialHeight d n
    rw [bbgn_sum_reindex (d := d) (n := n) hn]
    set r : ℝ := Real.sqrt ((2 ^ d : ℕ) : ℝ) / 2
    set L : ℝ := Real.logb 2 (n : ℝ)
    have hL_nn : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    have hr_ge : Real.sqrt 2 ≤ r := by
      have h8 : (8 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
        have : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
        exact_mod_cast this
      have hsq : Real.sqrt 8 ≤ Real.sqrt ((2 ^ d : ℕ) : ℝ) := Real.sqrt_le_sqrt h8
      have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      dsimp only [r]
      linarith
    have hsqrt2_gt : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
      have hsq : (141 / 100 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    have hr_gt1 : 1 < r := by linarith
    have hr1_pos : 0 < r - 1 := by linarith
    have hr1_ge : (41 / 100 : ℝ) ≤ r - 1 := by linarith
    have hL_sub : L - (d : ℝ) * (h : ℝ) ≤ (d : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hgt : L / (d : ℝ) - 1 < (h : ℝ) := Nat.sub_one_lt_floor _
      have hmul := mul_lt_mul_of_pos_left hgt hd_pos
      have hrew : (d : ℝ) * (L / (d : ℝ) - 1) = L - (d : ℝ) := by field_simp [hd_pos.ne']
      linarith
    have hsplit : ∑ k ∈ Finset.range h, r ^ k * (L - (d : ℝ) * (k : ℝ)) =
        L * (∑ k ∈ Finset.range h, r ^ k) - (d : ℝ) * (∑ k ∈ Finset.range h, (k : ℝ) * r ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hid := weighted_geom_sum_identity r L (d : ℝ) h hh1
    have hsub_h : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub hh1, Nat.cast_one]
    have hnum_le :
        (r - 1) * (L * (r ^ h - 1) - (d : ℝ) * ((h - 1 : ℕ) : ℝ) * r ^ h) +
          (d : ℝ) * (r ^ h - r) ≤
        (2 * (r - 1) + 1) * (d : ℝ) * r ^ h := by
      rw [hsub_h]
      have h1 : (r - 1) * (L * (r ^ h - 1) - (d : ℝ) * ((h : ℝ) - 1) * r ^ h) +
            (d : ℝ) * (r ^ h - r) =
          (r - 1) * ((L - (d : ℝ) * (h : ℝ)) * r ^ h) +
            (r - 1) * ((d : ℝ) * r ^ h) + (d : ℝ) * r ^ h -
            ((r - 1) * L + (d : ℝ) * r) := by ring
      rw [h1]
      have hneg : 0 ≤ (r - 1) * L + (d : ℝ) * r := by positivity
      have hrh_nn : 0 ≤ r ^ h := pow_nonneg (by linarith) h
      have h2 : (r - 1) * ((L - (d : ℝ) * (h : ℝ)) * r ^ h) ≤
          (r - 1) * ((d : ℝ) * r ^ h) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_sub hrh_nn) hr1_pos.le
      linarith
    have hsum_le : ∑ k ∈ Finset.range h, r ^ k * (L - (d : ℝ) * (k : ℝ)) ≤
        ((2 * (r - 1) + 1) / (r - 1) ^ 2) * (d : ℝ) * r ^ h := by
      rw [hsplit]
      have hsq_pos : 0 < (r - 1) ^ 2 := sq_pos_of_pos hr1_pos
      rw [← mul_le_mul_iff_right₀ hsq_pos, hid]
      refine hnum_le.trans (le_of_eq ?_)
      field_simp [hr1_pos.ne']
    have hsqrt_eq : Real.sqrt ((2 ^ d : ℕ) : ℝ) = 2 * r := by
      dsimp only [r]; ring
    have hconst_r : 2 * r * ((2 * (r - 1) + 1) / (r - 1) ^ 2) ≤ 34 := by
      have hsq_pos : 0 < (r - 1) ^ 2 := sq_pos_of_pos hr1_pos
      have hrew : 2 * r * ((2 * (r - 1) + 1) / (r - 1) ^ 2) =
          (4 * (r - 1) ^ 2 + 6 * (r - 1) + 2) / (r - 1) ^ 2 := by
        field_simp [hr1_pos.ne']
        ring
      rw [hrew, div_le_iff₀ hsq_pos]
      nlinarith
    have h12 : 12 * Real.sqrt 2 * 34 ≤ 580 := by
      have hsq : (408 * Real.sqrt 2) ^ 2 ≤ (580 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have h408 : 408 * Real.sqrt 2 ≤ 580 := le_of_sq_le_sq hsq (by norm_num)
      linarith
    have hrh_le : Real.sqrt n * r ^ h ≤ (n : ℝ) ^ (1 - 1 / (d : ℝ)) :=
      sqrt_n_mul_two_pow_rpow_le hd hn
    calc
      12 * Real.sqrt 2 * Real.sqrt n *
          (Real.sqrt ((2 ^ d : ℕ) : ℝ) *
            ∑ k ∈ Finset.range h, r ^ k * (L - (d : ℝ) * (k : ℝ)))
        ≤ 12 * Real.sqrt 2 * Real.sqrt n *
            (2 * r * (((2 * (r - 1) + 1) / (r - 1) ^ 2) * (d : ℝ) * r ^ h)) := by
          rw [hsqrt_eq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
      _ = 12 * Real.sqrt 2 * (2 * r * ((2 * (r - 1) + 1) / (r - 1) ^ 2)) *
            (d : ℝ) * (Real.sqrt n * r ^ h) := by ring
      _ ≤ (12 * Real.sqrt 2 * 34) * (d : ℝ) * (Real.sqrt n * r ^ h) := by
          have h1 : 12 * Real.sqrt 2 * (2 * r * ((2 * (r - 1) + 1) / (r - 1) ^ 2)) ≤
              12 * Real.sqrt 2 * 34 :=
            mul_le_mul_of_nonneg_left hconst_r (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg d)) (by positivity)
      _ ≤ 580 * (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          have hstep1 : (12 * Real.sqrt 2 * 34) * (d : ℝ) * (Real.sqrt n * r ^ h) ≤
              580 * (d : ℝ) * (Real.sqrt n * r ^ h) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg d)) (by positivity)
          exact hstep1.trans (mul_le_mul_of_nonneg_left hrh_le (by positivity))

/-- **Corollary `cor:bbgn-specific-hst`** (`main.tex` lines 881–892, unified statement across all
dimensions `d ≥ 1` and `n ≥ 2`): explicit universal constant `580`. -/
theorem cost_bbgn_special_hst {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (D : Fin n → Measure (HSTLeaf (2 ^ d) (bbgnSpecialHeight d n) 2 (by norm_num)))
    [∀ i, IsProbabilityMeasure (D i)] :
    expAlgCostBoth (bbgnAlg (Δ := 2 ^ d) (h := bbgnSpecialHeight d n) (hα := by norm_num) n)
      (Measure.pi D) ≤
      580 *
        (if d = 1 then Real.sqrt n * Real.logb 2 n
         else if d = 2 then Real.sqrt n * (Real.logb 2 n) ^ 2
         else (d : ℝ) * (n : ℝ) ^ (1 - 1 / (d : ℝ))) := by
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by exact_mod_cast hn)
  by_cases hd1 : d = 1
  · subst hd1
    simp only [↓reduceIte]
    have h := cost_bbgn_special_hst_d1 hn D
    have hnn : 0 ≤ Real.sqrt n * Real.logb 2 n := by positivity
    linarith
  · by_cases hd2 : d = 2
    · subst hd2
      simp only [show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      have h := cost_bbgn_special_hst_d2 hn D
      have hnn : 0 ≤ Real.sqrt n * (Real.logb 2 n) ^ 2 := by positivity
      linarith
    · have hd3 : 3 ≤ d := by omega
      simp only [hd1, hd2, ↓reduceIte]
      simpa only [mul_assoc] using cost_bbgn_special_hst_ge3 hd3 (by omega) D

end SpecialHST

end Papers.arxiv_2510_20288
