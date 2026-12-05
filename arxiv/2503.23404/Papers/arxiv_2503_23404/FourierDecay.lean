module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
public import Papers.arxiv_2503_23404.Defs
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Decay Properties and `K`-Norm Bounds

This module formalizes Subsections 3.2.3–3.2.4 from *Multi-Pass Streaming Lower Bounds for
Approximating Max-Cut* (`arXiv:2503.23404`, `global_rectangle.tex:266-336`):

* Elementary properties of `F(n, d, w)` (`decayBoundF`, Proposition 3.5 / `prop:property-of-F`).
* Two-factor and multi-factor Hölder inequalities on finite types
  (`expect_abs_mul_le_lpNorm_mul`, `expect_abs_prod_le_prod_lpNorm`).
* O'Donnell Theorem 9.21 hypercontractive corollary (`lpNorm_le_sqrt_sum_pow_mul_fourierCoeff_sq`),
  degree-split `L^K` bound (`lpNorm_le_of_degree_split`), a compiling counterexample to
  the literal unguarded statement of Lemma 3.11 (`decay_to_K_norm_counterexample`), and its sharp
  repair (`decay_to_K_norm`, `lem:decay-to-K-norm`).
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

/-! ### Proposition 3.5: Properties of `F(n, d, w)` -/

section DecayBoundProperties

private theorem two_rpow_two_mul (x : ℝ) : (2 : ℝ) ^ (2 * x) = (4 : ℝ) ^ x := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]

private theorem exp_le_four_rpow {x : ℝ} (hx : 0 ≤ x) : Real.exp x ≤ (4 : ℝ) ^ x := by
  calc Real.exp x = (Real.exp 1) ^ x := by
        rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    _ ≤ (4 : ℝ) ^ x :=
        Real.rpow_le_rpow (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) hx

private theorem le_four_rpow_sub_one {t : ℝ} (ht : 1 ≤ t) : t ≤ (4 : ℝ) ^ (t - 1) := by
  calc t = (t - 1) + 1 := by ring
    _ ≤ Real.exp (t - 1) := Real.add_one_le_exp (t - 1)
    _ ≤ (4 : ℝ) ^ (t - 1) := exp_le_four_rpow (by linarith)

/-- `F(n, d, w) ≥ 0` whenever `w ≥ 0`. -/
theorem decayBoundF_nonneg {n d : ℕ} {w : ℝ} (hw : 0 ≤ w) : 0 ≤ decayBoundF n d w := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · by_cases hdw : (d : ℝ) ≤ w
    · rw [decayBoundF_of_le hdw]; positivity
    · rw [decayBoundF_of_gt (not_le.mp hdw) hd0]; positivity

/-- `F(n, d, w) > 0` whenever `n > 0` and `w > 0`. -/
theorem decayBoundF_pos {n d : ℕ} {w : ℝ} (hn : 0 < n) (hw : 0 < w) : 0 < decayBoundF n d w := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · by_cases hdw : (d : ℝ) ≤ w
    · rw [decayBoundF_of_le hdw]; positivity
    · have hd1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
      rw [decayBoundF_of_gt (not_le.mp hdw) hd0]; positivity

/-- `F(n, d, w)` is antitone in `n` for `0 < n₁ ≤ n₂` and `0 ≤ w`. -/
theorem decayBoundF_anti_n {n₁ n₂ d : ℕ} {w : ℝ} (hn₁ : 0 < n₁) (hn : n₁ ≤ n₂) (hw : 0 ≤ w) :
    decayBoundF n₂ d w ≤ decayBoundF n₁ d w := by
  have hn1R : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hnR : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn
  by_cases hd0 : d = 0
  · subst hd0; simp
  · by_cases hdw : (d : ℝ) ≤ w
    · rw [decayBoundF_of_le hdw, decayBoundF_of_le hdw]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hw hn1R hnR) d
    · rw [decayBoundF_of_gt (not_le.mp hdw) hd0, decayBoundF_of_gt (not_le.mp hdw) hd0]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) (by linarith)) d

/-- **Proposition 3.5 (1a)** (`global_rectangle.tex:271`, `prop:property-of-F`):
for fixed `n` and `d`, `F(n, d, w)` is increasing in `w > 0`. -/
theorem decayBoundF_mono_w {n d : ℕ} {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂) :
    decayBoundF n d w₁ ≤ decayBoundF n d w₂ := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · by_cases h1 : (d : ℝ) ≤ w₁
    · rw [decayBoundF_of_le h1, decayBoundF_of_le (h1.trans hw)]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hw (Nat.cast_nonneg n)) d
    · push Not at h1
      by_cases h2 : (d : ℝ) ≤ w₂
      · rw [decayBoundF_of_gt h1 hd0, decayBoundF_of_le h2, two_rpow_two_mul]
        have hbridge : ((d : ℝ) / (4 * (n : ℝ))) ^ d * (4 : ℝ) ^ w₁ ≤ ((d : ℝ) / (n : ℝ)) ^ d := by
          have h4 : (4 : ℝ) ^ w₁ ≤ (4 : ℝ) ^ (d : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
          calc ((d : ℝ) / (4 * (n : ℝ))) ^ d * (4 : ℝ) ^ w₁
              ≤ ((d : ℝ) / (4 * (n : ℝ))) ^ d * (4 : ℝ) ^ (d : ℝ) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = ((d : ℝ) / (n : ℝ)) ^ d := by
                rw [Real.rpow_natCast, ← mul_pow]
                congr 1
                by_cases hn0 : n = 0
                · subst hn0; simp
                · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
                  field_simp
        exact hbridge.trans (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg n)) d)
      · push Not at h2
        rw [decayBoundF_of_gt h1 hd0, decayBoundF_of_gt h2 hd0]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Proposition 3.5 (1b)** (`global_rectangle.tex:271-272`, `prop:property-of-F`):
for `w > 0` and `t ≥ 1`, `t^{min(d, w)} F(n, d, w) ≤ F(n, d, t w)`. -/
theorem decayBoundF_mul_w_ge {n d : ℕ} {w t : ℝ} (hw : 0 < w) (ht : 1 ≤ t) :
    t ^ min (d : ℝ) w * decayBoundF n d w ≤ decayBoundF n d (t * w) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  by_cases hd0 : d = 0
  · subst hd0
    simp [min_eq_left hw.le]
  · by_cases hn0 : n = 0
    · subst hn0
      have hd1 : d ≠ 0 := hd0
      by_cases h1 : (d : ℝ) ≤ w
      · rw [decayBoundF_of_le h1, decayBoundF_of_le (by nlinarith)]
        simp [hd1]
      · push Not at h1
        rw [decayBoundF_of_gt h1 hd1, Nat.cast_zero, mul_zero, div_zero, zero_pow hd1, zero_mul,
          mul_zero]
        exact decayBoundF_nonneg (by positivity)
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    by_cases h1 : (d : ℝ) ≤ w
    · have h2 : (d : ℝ) ≤ t * w := by nlinarith
      rw [min_eq_left h1, decayBoundF_of_le h1, decayBoundF_of_le h2, Real.rpow_natCast,
        ← mul_pow]
      refine le_of_eq (congrArg (· ^ d) ?_)
      ring
    · push Not at h1
      rw [min_eq_right h1.le]
      by_cases h2 : (d : ℝ) ≤ t * w
      · rw [decayBoundF_of_gt h1 hd0, decayBoundF_of_le h2, two_rpow_two_mul]
        set t₁ : ℝ := (d : ℝ) / w
        set t₂ : ℝ := (t * w) / (d : ℝ)
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
        have ht1 : 1 ≤ t₁ := (one_le_div hw).mpr h1.le
        have ht2 : 1 ≤ t₂ := (one_le_div hdR).mpr h2
        have hprod : t₁ * t₂ = t := by simp only [t₁, t₂]; field_simp
        have h1bd : t₁ ^ w ≤ (4 : ℝ) ^ ((d : ℝ) - w) := by
          calc t₁ ^ w ≤ ((4 : ℝ) ^ (t₁ - 1)) ^ w :=
                Real.rpow_le_rpow (by positivity) (le_four_rpow_sub_one ht1) hw.le
            _ = (4 : ℝ) ^ ((t₁ - 1) * w) := (Real.rpow_mul (by norm_num) _ _).symm
            _ = (4 : ℝ) ^ ((d : ℝ) - w) := by congr 1; simp only [t₁]; field_simp
        have h2bd : t₂ ^ w ≤ t₂ ^ d := by
          rw [← Real.rpow_natCast t₂ d]
          exact Real.rpow_le_rpow_of_exponent_le ht2 h1.le
        have htw_eq : (t * w / (n : ℝ)) ^ d = t₂ ^ d * ((d : ℝ) / (n : ℝ)) ^ d := by
          rw [← mul_pow]; congr 1; simp only [t₂]; field_simp
        have h4d_eq : ((d : ℝ) / (4 * (n : ℝ))) ^ d * (4 : ℝ) ^ (d : ℝ) =
            ((d : ℝ) / (n : ℝ)) ^ d := by
          rw [Real.rpow_natCast, ← mul_pow]; congr 1; field_simp
        have h4split : (4 : ℝ) ^ ((d : ℝ) - w) * (4 : ℝ) ^ w = (4 : ℝ) ^ (d : ℝ) := by
          rw [← Real.rpow_add (by norm_num), sub_add_cancel]
        calc t ^ w * (((d : ℝ) / (4 * (n : ℝ))) ^ d * (4 : ℝ) ^ w)
            = (t₁ ^ w * t₂ ^ w) * (((d : ℝ) / (4 * (n : ℝ))) ^ d * (4 : ℝ) ^ w) := by
              rw [← hprod, Real.mul_rpow (by positivity) (by positivity)]
          _ ≤ ((4 : ℝ) ^ ((d : ℝ) - w) * t₂ ^ d) *
                (((d : ℝ) / (4 * (n : ℝ))) ^ d * (4 : ℝ) ^ w) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul h1bd h2bd (by positivity) (by positivity)
          _ = t₂ ^ d * (((d : ℝ) / (4 * (n : ℝ))) ^ d *
                ((4 : ℝ) ^ ((d : ℝ) - w) * (4 : ℝ) ^ w)) := by ring
          _ = t₂ ^ d * ((d : ℝ) / (n : ℝ)) ^ d := by rw [h4split, h4d_eq]
          _ = (t * w / (n : ℝ)) ^ d := htw_eq.symm
      · push Not at h2
        rw [decayBoundF_of_gt h1 hd0, decayBoundF_of_gt h2 hd0, two_rpow_two_mul, two_rpow_two_mul]
        have hbd : t ^ w ≤ (4 : ℝ) ^ ((t - 1) * w) := by
          calc t ^ w ≤ ((4 : ℝ) ^ (t - 1)) ^ w :=
                Real.rpow_le_rpow ht0.le (le_four_rpow_sub_one ht) hw.le
            _ = (4 : ℝ) ^ ((t - 1) * w) := (Real.rpow_mul (by norm_num) _ _).symm
        calc t ^ w * (((d : ℝ) / (4 * (n : ℝ))) ^ d * (4 : ℝ) ^ w)
            ≤ (4 : ℝ) ^ ((t - 1) * w) * (((d : ℝ) / (4 * (n : ℝ))) ^ d * (4 : ℝ) ^ w) :=
              mul_le_mul_of_nonneg_right hbd (by positivity)
          _ = ((d : ℝ) / (4 * (n : ℝ))) ^ d * ((4 : ℝ) ^ ((t - 1) * w) * (4 : ℝ) ^ w) := by ring
          _ = ((d : ℝ) / (4 * (n : ℝ))) ^ d * (4 : ℝ) ^ (t * w) := by
              rw [← Real.rpow_add (by norm_num)]; congr 2; ring

/-- **Proposition 3.5 (2a)** (`global_rectangle.tex:273-274`, `prop:property-of-F`):
`F(n, d + 1, w) ≤ (max (d + 1) w / n) * F(n, d, w)` for `n > 0` and `w > 0`. -/
theorem decayBoundF_succ_le {n d : ℕ} {w : ℝ} (hn : 0 < n) (hw : 0 < w) :
    decayBoundF n (d + 1) w ≤ (max ((d + 1 : ℕ) : ℝ) w / (n : ℝ)) * decayBoundF n d w := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  cases d with
  | zero =>
    rw [decayBoundF_zero, mul_one]
    by_cases h1 : ((1 : ℕ) : ℝ) ≤ w
    · rw [decayBoundF_of_le h1, pow_one]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hnR.le
    · push Not at h1
      rw [decayBoundF_of_gt h1 (by omega), pow_one, two_rpow_two_mul]
      have h4 : (4 : ℝ) ^ w ≤ (4 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using h1.le)
      rw [Real.rpow_one] at h4
      calc ((1 : ℕ) : ℝ) / (4 * (n : ℝ)) * (4 : ℝ) ^ w
          ≤ ((1 : ℕ) : ℝ) / (4 * (n : ℝ)) * 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = ((1 : ℕ) : ℝ) / (n : ℝ) := by field_simp
        _ ≤ max ((1 : ℕ) : ℝ) w / (n : ℝ) :=
            div_le_div_of_nonneg_right (le_max_left _ _) hnR.le
  | succ d' =>
    set d := d' + 1
    have hd0 : d ≠ 0 := Nat.succ_ne_zero d'
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d')
    by_cases h1 : ((d + 1 : ℕ) : ℝ) ≤ w
    · have h0 : (d : ℝ) ≤ w := le_trans (by exact_mod_cast Nat.le_succ d) h1
      rw [decayBoundF_of_le h1, decayBoundF_of_le h0, pow_succ']
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_right _ _) hnR.le) (by positivity)
    · push Not at h1
      by_cases h0 : (d : ℝ) ≤ w
      · -- Crossing case `d ≤ w < d + 1`
        rw [decayBoundF_of_gt h1 (Nat.succ_ne_zero d), decayBoundF_of_le h0, two_rpow_two_mul]
        set θ : ℝ := ((d + 1 : ℕ) : ℝ) - w
        have hθ0 : 0 < θ := sub_pos.mpr h1
        have hpow_le : (((d + 1 : ℕ) : ℝ) / w) ^ d ≤ (4 : ℝ) ^ θ := by
          have hrew : ((d + 1 : ℕ) : ℝ) / w = 1 + θ / w := by simp only [θ]; field_simp; ring
          rw [hrew]
          calc (1 + θ / w) ^ d
              ≤ (Real.exp (θ / w)) ^ d :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (θ / w)]) d
            _ = Real.exp ((d : ℝ) * (θ / w)) := (Real.exp_nat_mul _ d).symm
            _ ≤ Real.exp θ := by
                refine Real.exp_le_exp.mpr ?_
                have hdw : (d : ℝ) / w ≤ 1 := (div_le_one hw).mpr h0
                calc (d : ℝ) * (θ / w) = ((d : ℝ) / w) * θ := by ring
                  _ ≤ 1 * θ := mul_le_mul_of_nonneg_right hdw hθ0.le
                  _ = θ := one_mul θ
            _ ≤ (4 : ℝ) ^ θ := exp_le_four_rpow hθ0.le
        have h4eq : (4 : ℝ) ^ w = (4 : ℝ) ^ (((d + 1 : ℕ) : ℝ) - θ) := by
          congr 1; simp only [θ]; ring
        have h4inv : (4 : ℝ) ^ (((d + 1 : ℕ) : ℝ) - θ) = (4 : ℝ) ^ (d + 1) * ((4 : ℝ) ^ θ)⁻¹ := by
          rw [Real.rpow_sub (by norm_num), div_eq_mul_inv, Real.rpow_natCast]
        calc (((d + 1 : ℕ) : ℝ) / (4 * (n : ℝ))) ^ (d + 1) * (4 : ℝ) ^ w
            = (((d + 1 : ℕ) : ℝ) / (n : ℝ)) * (w / (n : ℝ)) ^ d *
                ((((d + 1 : ℕ) : ℝ) / w) ^ d * ((4 : ℝ) ^ θ)⁻¹) := by
              rw [h4eq, h4inv, pow_succ', pow_succ', div_pow, mul_pow, div_pow, div_pow]
              field_simp
              simp only [d, pow_succ]
              ring
          _ ≤ (((d + 1 : ℕ) : ℝ) / (n : ℝ)) * (w / (n : ℝ)) ^ d * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← div_eq_mul_inv, div_le_one (by positivity)]
              exact hpow_le
          _ = (((d + 1 : ℕ) : ℝ) / (n : ℝ)) * (w / (n : ℝ)) ^ d := mul_one _
          _ ≤ (max ((d + 1 : ℕ) : ℝ) w / (n : ℝ)) * (w / (n : ℝ)) ^ d :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (le_max_left _ _) hnR.le) (by positivity)
      · -- Both above `w`: `w < d < d + 1`
        push Not at h0
        rw [decayBoundF_of_gt h1 (Nat.succ_ne_zero d), decayBoundF_of_gt h0 hd0]
        have hratio : (((d + 1 : ℕ) : ℝ) / (d : ℝ)) ^ d ≤ 4 := by
          have hrew : ((d + 1 : ℕ) : ℝ) / (d : ℝ) = 1 + (d : ℝ)⁻¹ := by
            push_cast; field_simp
          rw [hrew]
          calc (1 + (d : ℝ)⁻¹) ^ d
              ≤ (Real.exp (d : ℝ)⁻¹) ^ d :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)⁻¹]) d
            _ = Real.exp ((d : ℝ) * (d : ℝ)⁻¹) := (Real.exp_nat_mul _ d).symm
            _ = Real.exp 1 := by rw [mul_inv_cancel₀ hdR.ne']
            _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
        have halg : (((d + 1 : ℕ) : ℝ) / (4 * (n : ℝ))) ^ (d + 1) =
            ((((d + 1 : ℕ) : ℝ) / (n : ℝ)) * (((d + 1 : ℕ) : ℝ) / (d : ℝ)) ^ d / 4) *
              ((d : ℝ) / (4 * (n : ℝ))) ^ d := by
          have hpow : (((d + 1 : ℕ) : ℝ) / (4 * (n : ℝ))) ^ d =
              (((d + 1 : ℕ) : ℝ) / (d : ℝ)) ^ d * ((d : ℝ) / (4 * (n : ℝ))) ^ d := by
            rw [← mul_pow]; congr 1; field_simp
          rw [pow_succ', hpow]; ring
        rw [halg]
        calc ((((d + 1 : ℕ) : ℝ) / (n : ℝ)) * (((d + 1 : ℕ) : ℝ) / (d : ℝ)) ^ d / 4) *
              ((d : ℝ) / (4 * (n : ℝ))) ^ d * (2 : ℝ) ^ (2 * w)
            ≤ ((((d + 1 : ℕ) : ℝ) / (n : ℝ)) * 4 / 4) *
                ((d : ℝ) / (4 * (n : ℝ))) ^ d * (2 : ℝ) ^ (2 * w) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hratio (by positivity)) (by norm_num)
          _ = (((d + 1 : ℕ) : ℝ) / (n : ℝ)) *
                (((d : ℝ) / (4 * (n : ℝ))) ^ d * (2 : ℝ) ^ (2 * w)) := by ring
          _ ≤ (max ((d + 1 : ℕ) : ℝ) w / (n : ℝ)) *
                (((d : ℝ) / (4 * (n : ℝ))) ^ d * (2 : ℝ) ^ (2 * w)) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (le_max_left _ _) hnR.le) (by positivity)

/-- Iterated step bound for `F(n, d + j, w)`. -/
theorem decayBoundF_add_le {n d j : ℕ} {w r : ℝ} (hn : 0 < n) (hw : 0 < w) (hr : 0 ≤ r)
    (hstep : ∀ i < j, max ((d + i + 1 : ℕ) : ℝ) w / (n : ℝ) ≤ r) :
    decayBoundF n (d + j) w ≤ r ^ j * decayBoundF n d w := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := decayBoundF_succ_le (n := n) (d := d + j) hn hw
    have h2 : max ((d + j + 1 : ℕ) : ℝ) w / (n : ℝ) ≤ r := hstep j (Nat.lt_succ_self j)
    have h3 := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    calc decayBoundF n (d + (j + 1)) w
        = decayBoundF n (d + j + 1) w := by rw [Nat.add_assoc]
      _ ≤ (max ((d + j + 1 : ℕ) : ℝ) w / (n : ℝ)) * decayBoundF n (d + j) w := h1
      _ ≤ r * (r ^ j * decayBoundF n d w) :=
          mul_le_mul h2 h3 (decayBoundF_nonneg hw.le) hr
      _ = r ^ (j + 1) * decayBoundF n d w := by rw [pow_succ', mul_assoc]

/-- **Proposition 3.5 (2b)** (`global_rectangle.tex:273`, `prop:property-of-F`):
for `0 < w ≤ n`, `F(n, d, w)` is decreasing in `d` for `d ≤ n`. -/
theorem decayBoundF_anti_d {n d₁ d₂ : ℕ} {w : ℝ} (hn : 0 < n) (hw : 0 < w)
    (hwn : w ≤ (n : ℝ)) (hd : d₁ ≤ d₂) (hd2n : d₂ ≤ n) :
    decayBoundF n d₂ w ≤ decayBoundF n d₁ w := by
  have hdiff : d₂ = d₁ + (d₂ - d₁) := (Nat.add_sub_of_le hd).symm
  rw [hdiff]
  have h := decayBoundF_add_le (n := n) (d := d₁) (j := d₂ - d₁) (w := w) (r := 1)
    hn hw zero_le_one fun i hi => by
      rw [div_le_one (by exact_mod_cast hn)]
      exact max_le (by exact_mod_cast (show d₁ + i + 1 ≤ n by omega)) hwn
  simpa only [one_pow, one_mul] using h

end DecayBoundProperties

/-! ### Multi-Factor Hölder, O'Donnell Theorem 9.21, and Lemma 3.6 -/

section DecayToKNorm

private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha,
      Real.mul_rpow (hf a (mem_insert_self a s))
        (prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- Two-factor Hölder inequality for uniform expectations on a finite nonempty type. -/
theorem expect_abs_mul_le_lpNorm_mul {α : Type*} [Fintype α] [Nonempty α]
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) (f g : α → ℝ) :
    𝔼 x : α, |f x * g x| ≤ Cslib.lpNorm p f * Cslib.lpNorm q g := by
  have hconj : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr ⟨hp, hpq⟩
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := Real.inner_le_Lp_mul_Lq univ (fun x => |f x|) (fun x => |g x|) hconj
  simp only [abs_abs, one_div] at hsum
  have hlhs : 𝔼 x : α, |f x * g x| = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, |f x| * |g x| := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    congr 1; exact sum_congr rfl fun x _ => abs_mul (f x) (g x)
  have hnorm (r : ℝ) (hr : 0 < r) (h : α → ℝ) :
      Cslib.lpNorm r h = (Fintype.card α : ℝ) ^ (-r⁻¹) * (∑ x : α, |h x| ^ r) ^ r⁻¹ := by
    rw [Cslib.lpNorm, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      Real.mul_rpow (by positivity) (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_neg_one, ← Real.rpow_mul hcard_pos.le, neg_one_mul]
  rw [hlhs, hnorm p (by linarith), hnorm q (by linarith)]
  have hcard_comb : (Fintype.card α : ℝ) ^ (-p⁻¹) * (Fintype.card α : ℝ) ^ (-q⁻¹) =
      (Fintype.card α : ℝ)⁻¹ := by
    rw [← Real.rpow_add hcard_pos, show -p⁻¹ + -q⁻¹ = -(p⁻¹ + q⁻¹) by ring, hpq, Real.rpow_neg_one]
  calc (Fintype.card α : ℝ)⁻¹ * ∑ x : α, |f x| * |g x|
      ≤ (Fintype.card α : ℝ)⁻¹ * ((∑ x : α, |f x| ^ p) ^ p⁻¹ * (∑ x : α, |g x| ^ q) ^ q⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((Fintype.card α : ℝ) ^ (-p⁻¹) * (Fintype.card α : ℝ) ^ (-q⁻¹)) *
          ((∑ x : α, |f x| ^ p) ^ p⁻¹ * (∑ x : α, |g x| ^ q) ^ q⁻¹) := by rw [hcard_comb]
    _ = ((Fintype.card α : ℝ) ^ (-p⁻¹) * (∑ x : α, |f x| ^ p) ^ p⁻¹) *
          ((Fintype.card α : ℝ) ^ (-q⁻¹) * (∑ x : α, |g x| ^ q) ^ q⁻¹) := by ring

/-- Generalized Hölder inequality for a finite nonempty product of functions on a finite type:
`𝔼_x |∏_{i ∈ T} f_i(x)| ≤ ∏_{i ∈ T} ‖f_i‖_{|T|}`. -/
theorem expect_abs_prod_le_prod_lpNorm {α ι : Type*} [Fintype α] [Nonempty α]
    (T : Finset ι) (hT : T.Nonempty) (f : ι → α → ℝ) :
    𝔼 x : α, |∏ i ∈ T, f i x| ≤ ∏ i ∈ T, Cslib.lpNorm (T.card : ℝ) (f i) := by
  classical
  induction T using Finset.induction_on generalizing f with
  | empty => exact absurd hT not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s = ∅
    · subst hs
      simp [Cslib.lpNorm_one]
    · have hsne : s.Nonempty := nonempty_iff_ne_empty.mpr hs
      have hm_pos : 0 < s.card := hsne.card_pos
      have hmR : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hm_pos
      have hp1 : (1 : ℝ) < ((s.card + 1 : ℕ) : ℝ) := by push_cast; linarith
      set p : ℝ := ((s.card + 1 : ℕ) : ℝ)
      set q : ℝ := p / (s.card : ℝ)
      have hq1 : 1 < q := by
        simp only [q, p]; rw [one_lt_div (by positivity)]; push_cast; linarith
      have hpq : p⁻¹ + q⁻¹ = 1 := by
        simp only [q, p]; push_cast; field_simp; ring
      rw [card_insert_of_notMem ha, prod_insert ha]
      have hrew : (fun x => |∏ i ∈ insert a s, f i x|) =
          fun x => |f a x * ∏ i ∈ s, f i x| := by
        funext x; rw [prod_insert ha]
      rw [hrew]
      have h1 := expect_abs_mul_le_lpNorm_mul hp1 hq1 hpq (f a) (fun x => ∏ i ∈ s, f i x)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Cslib.lpNorm_nonneg _ _))
      have hq_pos : 0 < q := by linarith
      have hprod_pow (x : α) : |∏ i ∈ s, f i x| ^ q = |∏ i ∈ s, |f i x| ^ q| := by
        rw [abs_of_nonneg (prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
          Finset.abs_prod, finset_prod_rpow s _ (fun _ _ => abs_nonneg _)]
      have hih := ih hsne (fun i x => |f i x| ^ q)
      have hnorm_g (i : ι) : Cslib.lpNorm (s.card : ℝ) (fun x => |f i x| ^ q) =
          (Cslib.lpNorm p (f i)) ^ q := by
        rw [Cslib.lpNorm, Cslib.lpNorm]
        have hinner (x : α) : |(|f i x| ^ q)| ^ (s.card : ℝ) = |f i x| ^ p := by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _)]
          congr 1; simp only [q]; field_simp
        simp_rw [hinner]
        rw [← Real.rpow_mul (Cslib.expect_abs_rpow_nonneg p (f i))]
        congr 1; simp only [q]; field_simp
      simp_rw [hnorm_g] at hih
      rw [Cslib.lpNorm]
      simp_rw [hprod_pow]
      calc (𝔼 x : α, |∏ i ∈ s, |f i x| ^ q|) ^ q⁻¹
          ≤ (∏ i ∈ s, Cslib.lpNorm p (f i) ^ q) ^ q⁻¹ :=
            Real.rpow_le_rpow (expect_nonneg fun _ _ => abs_nonneg _) hih (by positivity)
        _ = ∏ i ∈ s, (Cslib.lpNorm p (f i) ^ q) ^ q⁻¹ :=
            finset_prod_rpow s _ (fun i _ => Real.rpow_nonneg (Cslib.lpNorm_nonneg _ _) _) _
        _ = ∏ i ∈ s, Cslib.lpNorm p (f i) :=
            prod_congr rfl fun i _ => Real.rpow_rpow_inv (Cslib.lpNorm_nonneg _ _) hq_pos.ne'

/-- O'Donnell Theorem 9.21 hypercontractive corollary (proved unconditionally from
`Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two`): for any `q ≥ 2` and `f : (ι → Bool) → ℝ`,
`‖f‖_q ≤ √(∑_S (q - 1)^{|S|} f̂(S)²)` (`global_rectangle.tex:315-317`). -/
theorem lpNorm_le_sqrt_sum_pow_mul_fourierCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} (hq : 2 ≤ q) (f : (ι → Bool) → ℝ) :
    Cslib.lpNorm q f ≤
      Real.sqrt (∑ S : Finset ι, (q - 1) ^ S.card * Cslib.BitString.fourierCoeff f S ^ 2) := by
  have hq1 : 0 < q - 1 := by linarith
  have hsq : 0 < Real.sqrt (q - 1) := Real.sqrt_pos.mpr hq1
  set ρ : ℝ := (Real.sqrt (q - 1))⁻¹
  let g : (ι → Bool) → ℝ := fun x =>
    ∑ S : Finset ι, (Real.sqrt (q - 1)) ^ S.card *
      Cslib.BitString.fourierCoeff f S * Cslib.BitString.chi ℝ S x
  have hg_coeff (S : Finset ι) :
      Cslib.BitString.fourierCoeff g S =
        (Real.sqrt (q - 1)) ^ S.card * Cslib.BitString.fourierCoeff f S :=
    Cslib.BitString.fourierCoeff_sum_mul_chi _ S
  have hnoise : Cslib.BitString.noiseOp ρ g = f := by
    funext x
    rw [Cslib.BitString.noiseOp_eq_sum]
    have hterm (S : Finset ι) :
        ρ ^ S.card * Cslib.BitString.fourierCoeff g S * Cslib.BitString.chi ℝ S x =
          Cslib.BitString.fourierCoeff f S * Cslib.BitString.chi ℝ S x := by
      rw [hg_coeff S, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hsq.ne', one_pow, one_mul]
    rw [sum_congr rfl fun S _ => hterm S, Cslib.BitString.sum_fourierCoeff_mul_chi]
  have hhyp := Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two hq (inv_nonneg.mpr hsq.le) le_rfl g
  rw [hnoise, Cslib.lpNorm_two, Cslib.BitString.expect_sq_eq_sum_fourierCoeff_sq] at hhyp
  refine hhyp.trans (le_of_eq (congrArg Real.sqrt ?_))
  refine sum_congr rfl fun S _ => ?_
  rw [hg_coeff S, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, Real.sq_sqrt hq1.le]

/-- Degree-split `L^K` norm bound (generalizing `global_rectangle.tex:325-336`):
for any integer `K ≥ 2`, cutoff `D`, and `h : (ι → Bool) → ℝ` bounded pointwise by `M ≥ 0`,
`‖h‖_K ≤ ‖h^{≤ D}‖_K + (‖h^{> D}‖_2 * M^{K-1})^{1/K}`. -/
theorem lpNorm_le_of_degree_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (hK : 2 ≤ K) (D : ℕ) (h : (ι → Bool) → ℝ) {A B M : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hM0 : 0 ≤ M)
    (hM : ∀ x, |h x| ≤ M)
    (hlow : Cslib.lpNorm (K : ℝ) (fun x => ∑ d ∈ range (D + 1), Cslib.BitString.levelPart d h x) ≤
      A)
    (hhi : Cslib.lpNorm 2
      (fun x => h x - ∑ d ∈ range (D + 1), Cslib.BitString.levelPart d h x) ≤ B) :
    Cslib.lpNorm (K : ℝ) h ≤ A + (B * M ^ (K - 1)) ^ ((K : ℝ)⁻¹) := by
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKeq : K = (K - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  set hL : (ι → Bool) → ℝ := fun x => ∑ d ∈ range (D + 1), Cslib.BitString.levelPart d h x
  set hH : (ι → Bool) → ℝ := fun x => h x - hL x
  set u : (ι → Bool) → ℝ := fun x => (if 0 ≤ h x then (1 : ℝ) else -1) * |h x| ^ (K - 1)
  have hu_abs (x : ι → Bool) : |u x| = |h x| ^ (K - 1) := by
    simp only [u, abs_mul, abs_pow, abs_abs]
    split_ifs <;> norm_num
  have hu_mul (x : ι → Bool) : u x * h x = |h x| ^ K := by
    simp only [u]
    by_cases hx : 0 ≤ h x
    · simp only [hx, ↓reduceIte, one_mul, abs_of_nonneg hx]
      conv_rhs => arg 2; rw [hKeq]
      rw [pow_succ]
    · simp only [hx, ↓reduceIte, abs_of_neg (not_le.mp hx)]
      conv_rhs => arg 2; rw [hKeq]
      rw [pow_succ]
      ring
  have hXpow : Cslib.lpNorm (K : ℝ) h ^ K = 𝔼 x, u x * h x := by
    rw [← Real.rpow_natCast (Cslib.lpNorm (K : ℝ) h) K, Cslib.lpNorm_rpow hKpos.ne']
    refine expect_congr rfl fun x _ => ?_
    rw [Real.rpow_natCast, hu_mul x]
  have hsplit_exp : 𝔼 x, u x * h x = (𝔼 x, u x * hL x) + (𝔼 x, u x * hH x) := by
    rw [← expect_add_distrib]
    refine expect_congr rfl fun x _ => by simp only [hH]; ring
  -- Term 1 via Hölder `(K/(K-1), K)`
  have hp1 : (1 : ℝ) < (K : ℝ) / ((K : ℝ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hq1 : (1 : ℝ) < (K : ℝ) := by linarith
  have hpq : ((K : ℝ) / ((K : ℝ) - 1))⁻¹ + (K : ℝ)⁻¹ = 1 := by field_simp; ring
  have hu_norm : Cslib.lpNorm ((K : ℝ) / ((K : ℝ) - 1)) u = Cslib.lpNorm (K : ℝ) h ^ (K - 1) := by
    rw [Cslib.lpNorm, Cslib.lpNorm, ← Real.rpow_natCast _ (K - 1),
      ← Real.rpow_mul (Cslib.expect_abs_rpow_nonneg (K : ℝ) h)]
    have hKm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      have : (K - 1 : ℕ) + 1 = K := Nat.sub_add_cancel (by omega)
      have hR : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast this
      linarith
    have hexp : ((K : ℝ) / ((K : ℝ) - 1))⁻¹ = (K : ℝ)⁻¹ * ((K - 1 : ℕ) : ℝ) := by
      rw [hKm1]; field_simp
    rw [hexp]
    congr 1
    refine expect_congr rfl fun x _ => ?_
    rw [hu_abs x, ← Real.rpow_natCast |h x| (K - 1), ← Real.rpow_mul (abs_nonneg _), hKm1]
    congr 1; field_simp
  have hterm1 : 𝔼 x, u x * hL x ≤ A * Cslib.lpNorm (K : ℝ) h ^ (K - 1) := by
    calc 𝔼 x, u x * hL x
        ≤ 𝔼 x, |u x * hL x| := expect_le_expect fun x _ => le_abs_self _
      _ ≤ Cslib.lpNorm ((K : ℝ) / ((K : ℝ) - 1)) u * Cslib.lpNorm (K : ℝ) hL :=
          expect_abs_mul_le_lpNorm_mul hp1 hq1 hpq u hL
      _ = Cslib.lpNorm (K : ℝ) h ^ (K - 1) * Cslib.lpNorm (K : ℝ) hL := by rw [hu_norm]
      _ ≤ Cslib.lpNorm (K : ℝ) h ^ (K - 1) * A :=
          mul_le_mul_of_nonneg_left hlow (pow_nonneg (Cslib.lpNorm_nonneg _ _) _)
      _ = A * Cslib.lpNorm (K : ℝ) h ^ (K - 1) := mul_comm _ _
  -- Term 2 via Cauchy-Schwarz `(2, 2)`
  have hu2 : Cslib.lpNorm 2 u ≤ M ^ (K - 1) := by
    rw [Cslib.lpNorm_two]
    have hsq : 𝔼 x, u x ^ 2 ≤ (M ^ (K - 1)) ^ 2 := by
      calc 𝔼 x, u x ^ 2
          ≤ 𝔼 _x : ι → Bool, (M ^ (K - 1)) ^ 2 := by
            refine expect_le_expect fun x _ => ?_
            rw [← sq_abs (u x), hu_abs x]
            exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _)
              (pow_le_pow_left₀ (abs_nonneg _) (hM x) _) 2
        _ = (M ^ (K - 1)) ^ 2 := Fintype.expect_const _
    calc Real.sqrt (𝔼 x, u x ^ 2)
        ≤ Real.sqrt ((M ^ (K - 1)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = M ^ (K - 1) := Real.sqrt_sq (pow_nonneg hM0 _)
  have hterm2 : 𝔼 x, u x * hH x ≤ B * M ^ (K - 1) := by
    calc 𝔼 x, u x * hH x
        ≤ 𝔼 x, |u x * hH x| := expect_le_expect fun x _ => le_abs_self _
      _ ≤ Cslib.lpNorm 2 u * Cslib.lpNorm 2 hH :=
          expect_abs_mul_le_lpNorm_mul (by norm_num) (by norm_num) (by norm_num) u hH
      _ ≤ M ^ (K - 1) * B := mul_le_mul hu2 hhi (Cslib.lpNorm_nonneg _ _) (pow_nonneg hM0 _)
      _ = B * M ^ (K - 1) := mul_comm _ _
  set X := Cslib.lpNorm (K : ℝ) h
  set C := B * M ^ (K - 1)
  have hC0 : 0 ≤ C := mul_nonneg hB0 (pow_nonneg hM0 _)
  have hineq : X ^ K ≤ A * X ^ (K - 1) + C := by
    rw [hXpow, hsplit_exp]; linarith
  by_contra hgt
  push Not at hgt
  have hXA : C ^ ((K : ℝ)⁻¹) < X - A := by linarith
  have hX_ge : C ^ ((K : ℝ)⁻¹) < X := lt_of_lt_of_le hXA (by linarith)
  have hCpow_nn : 0 ≤ C ^ ((K : ℝ)⁻¹) := Real.rpow_nonneg hC0 _
  have hpow1 : (C ^ ((K : ℝ)⁻¹)) ^ (K - 1) ≤ X ^ (K - 1) :=
    pow_le_pow_left₀ hCpow_nn hX_ge.le (K - 1)
  have hXpos : 0 < X := lt_of_le_of_lt hCpow_nn hX_ge
  have hmul : C < X ^ (K - 1) * (X - A) := by
    calc C = (C ^ ((K : ℝ)⁻¹)) ^ (K : ℝ) := (Real.rpow_inv_rpow hC0 hKpos.ne').symm
      _ = (C ^ ((K : ℝ)⁻¹)) ^ K := Real.rpow_natCast _ K
      _ = (C ^ ((K : ℝ)⁻¹)) ^ (K - 1) * C ^ ((K : ℝ)⁻¹) := by
          conv_lhs => arg 2; rw [hKeq]
          rw [pow_succ]
      _ ≤ X ^ (K - 1) * C ^ ((K : ℝ)⁻¹) := mul_le_mul_of_nonneg_right hpow1 hCpow_nn
      _ < X ^ (K - 1) * (X - A) := mul_lt_mul_of_pos_left hXA (pow_pos hXpos _)
  have hident : X ^ K - A * X ^ (K - 1) = X ^ (K - 1) * (X - A) := by
    conv_lhs => arg 1; arg 2; rw [hKeq]
    rw [pow_succ]; ring
  linarith

/-- Level-sum hypercontractive bound: `‖∑_{d ≤ D} h^{=d}‖_q ≤ √(∑_{d ≤ D} (q - 1)^d W^d[h])`. -/
theorem lpNorm_lowDegree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} (hq : 2 ≤ q) (D : ℕ) (h : (ι → Bool) → ℝ) :
    Cslib.lpNorm q (fun x => ∑ d ∈ range (D + 1), Cslib.BitString.levelPart d h x) ≤
      Real.sqrt (∑ d ∈ range (D + 1), (q - 1) ^ d * Cslib.BitString.levelWeight d h) := by
  set hL : (ι → Bool) → ℝ := fun x => ∑ d ∈ range (D + 1), Cslib.BitString.levelPart d h x
  have hcoeff (S : Finset ι) :
      Cslib.BitString.fourierCoeff hL S =
        if S.card ≤ D then Cslib.BitString.fourierCoeff h S else 0 := by
    have hlin : Cslib.BitString.fourierCoeff hL S =
        ∑ d ∈ range (D + 1), Cslib.BitString.fourierCoeff (Cslib.BitString.levelPart d h) S := by
      simp only [Cslib.BitString.fourierCoeff, hL, Finset.sum_mul]
      exact Finset.expect_sum_comm _ _ _
    rw [hlin]
    simp_rw [Cslib.BitString.fourierCoeff_levelPart]
    by_cases hSD : S.card ≤ D
    · simp only [hSD, ↓reduceIte]
      rw [Finset.sum_eq_single S.card]
      · simp
      · intro d _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
    · simp only [hSD, ↓reduceIte]
      refine sum_eq_zero fun d hd => ?_
      have : S.card ≠ d := by have := mem_range.mp hd; omega
      simp [this]
  refine (lpNorm_le_sqrt_sum_pow_mul_fourierCoeff_sq hq hL).trans (le_of_eq (congrArg Real.sqrt ?_))
  simp_rw [hcoeff]
  have hflt : ∑ S : Finset ι,
      (q - 1) ^ S.card * (if S.card ≤ D then Cslib.BitString.fourierCoeff h S else 0) ^ 2 =
      ∑ S ∈ univ.filter (fun S : Finset ι => S.card ≤ D),
        (q - 1) ^ S.card * Cslib.BitString.fourierCoeff h S ^ 2 := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun S _ => by split_ifs <;> ring
  rw [hflt]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (D + 1))
    (fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2))]
  refine sum_congr rfl fun d hd => ?_
  rw [Cslib.BitString.levelWeight, Finset.mul_sum]
  have hfeq : (univ.filter fun S : Finset ι => S.card ≤ D).filter (fun S => S.card = d) =
      univ.filter (fun S : Finset ι => S.card = d) := by
    ext S; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ Nat.lt_succ_iff.mp (mem_range.mp hd), h⟩⟩
  rw [hfeq]
  exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]

/-- Parseval `L²` norm of the high-degree tail `h - ∑_{d ≤ D} h^{=d}`. -/
theorem lpNorm_two_highDegree_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℕ) (h : (ι → Bool) → ℝ) :
    Cslib.lpNorm 2 (fun x => h x - ∑ d ∈ range (D + 1), Cslib.BitString.levelPart d h x) =
      Real.sqrt (∑ d ∈ Ioc D (Fintype.card ι), Cslib.BitString.levelWeight d h) := by
  set hH : (ι → Bool) → ℝ := fun x => h x - ∑ d ∈ range (D + 1), Cslib.BitString.levelPart d h x
  have hcoeff (S : Finset ι) :
      Cslib.BitString.fourierCoeff hH S =
        if D < S.card then Cslib.BitString.fourierCoeff h S else 0 := by
    have hsub : Cslib.BitString.fourierCoeff hH S =
        Cslib.BitString.fourierCoeff h S -
          ∑ d ∈ range (D + 1), Cslib.BitString.fourierCoeff (Cslib.BitString.levelPart d h) S := by
      simp only [Cslib.BitString.fourierCoeff, hH, sub_mul, expect_sub_distrib, Finset.sum_mul]
      congr 1; exact Finset.expect_sum_comm _ _ _
    rw [hsub]
    simp_rw [Cslib.BitString.fourierCoeff_levelPart]
    by_cases hSD : D < S.card
    · simp only [hSD, ↓reduceIte]
      have h0 : ∑ d ∈ range (D + 1), (if S.card = d then Cslib.BitString.fourierCoeff h S else 0) =
          0 := by
        refine sum_eq_zero fun d hd => ?_
        have : S.card ≠ d := by have := mem_range.mp hd; omega
        simp [this]
      rw [h0, sub_zero]
    · simp only [hSD, ↓reduceIte]
      have hle : S.card ≤ D := not_lt.mp hSD
      rw [Finset.sum_eq_single S.card]
      · simp
      · intro d _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  rw [Cslib.lpNorm_two, Cslib.BitString.expect_sq_eq_sum_fourierCoeff_sq,
    Cslib.BitString.sum_levelWeight_Ioc]
  congr 1
  simp_rw [hcoeff]
  rw [Finset.sum_filter]
  refine sum_congr rfl fun S _ => by split_ifs <;> ring

/-- **Counterexample to the literal unguarded Lemma 3.11**
(`global_rectangle.tex:311-313`, `lem:decay-to-K-norm`):
for `K = 20`, `γ = 1/5 ∈ (0, 1/4)`, and `δ = 0`, there is a single family `h_k : (Fin k → Bool) → ℝ`
that is `(k/5, 0, 1)`-decaying for all `k ≥ 100`, satisfies `‖h_k‖_∞ ≤ 2^{⌊√k⌋} = 2^{o(k)}`,
yet has `‖h_k‖_{20} → +∞` (violating `‖h_k‖_K ≤ √(δ + 2 γ K²) + o_k(1)` because the geometric series
`∑ (K - 1)^{2d} γ^d` diverges when `γ (K - 1)² ≥ 1`). -/
theorem decay_to_K_norm_counterexample :
    ∃ h : ∀ k : ℕ, (Fin k → Bool) → ℝ,
      (∀ k : ℕ, 100 ≤ k → IsDecaying ((1 / 5 : ℝ) * (k : ℝ)) 0 1 (h k)) ∧
      (∀ (k : ℕ) (x : Fin k → Bool), |h k x| ≤ (2 : ℝ) ^ (Nat.sqrt k)) ∧
      (∀ B : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → B < Cslib.lpNorm (20 : ℝ) (h k)) := by
  let active (k : ℕ) : Finset (Fin k) := univ.filter fun i : Fin k => i.1 < 2 * Nat.sqrt k
  let h : ∀ k : ℕ, (Fin k → Bool) → ℝ := fun k x =>
    ((2 : ℝ) / 7) ^ (Nat.sqrt k) *
      ∑ S ∈ (active k).powerset.filter (fun S => Even S.card ∧ S ≠ ∅),
        Cslib.BitString.chi ℝ S x
  have hactive_card (k : ℕ) (hk : 100 ≤ k) : (active k).card = 2 * Nat.sqrt k := by
    have hle : 2 * Nat.sqrt k ≤ k := by
      have hsq : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
      have hge10 : 10 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
      nlinarith
    have hbij : (active k).card = (range (2 * Nat.sqrt k)).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
      · intro _ _ _ _ heq; exact Fin.ext heq
      · intro j hj
        have hjk : j < k := lt_of_lt_of_le (mem_range.mp hj) hle
        exact ⟨⟨j, hjk⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hj⟩, rfl⟩
    rw [hbij, card_range]
  have heven_sum (k : ℕ) (x : Fin k → Bool) :
      ∑ S ∈ (active k).powerset.filter (fun S => Even S.card), Cslib.BitString.chi ℝ S x =
        if (∀ i ∈ active k, x i = false) ∨ (∀ i ∈ active k, x i = true) then
          (2 : ℝ) ^ ((active k).card - 1)
        else 0 := by
    by_cases hae : active k = ∅
    · have hf0 : ({∅} : Finset (Finset (Fin k))).filter (fun S => Even S.card) = {∅} := by
        ext S
        simp only [mem_filter, mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ Even.zero⟩⟩
      rw [hae, powerset_empty, hf0, sum_singleton, Cslib.BitString.chi_empty]
      simp
    have hapos : 1 ≤ (active k).card := Finset.one_le_card.mpr (nonempty_iff_ne_empty.mpr hae)
    have hprod1 : ∏ i ∈ active k, (1 + Cslib.BitString.signVal (x i)) =
        ∑ S ∈ (active k).powerset, Cslib.BitString.chi ℝ S x := by
      rw [Finset.prod_one_add]
      refine sum_congr rfl fun S _ => (Cslib.BitString.chi_eq_prod_signVal S x).symm
    have hprod2 : ∏ i ∈ active k, (1 - Cslib.BitString.signVal (x i)) =
        ∑ S ∈ (active k).powerset, (-1 : ℝ) ^ S.card * Cslib.BitString.chi ℝ S x := by
      have hsub : ∏ i ∈ active k, (1 - Cslib.BitString.signVal (x i)) =
          ∏ i ∈ active k, (1 + (-Cslib.BitString.signVal (x i))) :=
        prod_congr rfl fun _ _ => by ring
      rw [hsub, Finset.prod_one_add]
      refine sum_congr rfl fun S _ => ?_
      rw [Finset.prod_neg, Cslib.BitString.chi_eq_prod_signVal]
    have havg : ((∏ i ∈ active k, (1 + Cslib.BitString.signVal (x i))) +
        (∏ i ∈ active k, (1 - Cslib.BitString.signVal (x i)))) / 2 =
        ∑ S ∈ (active k).powerset.filter (fun S => Even S.card), Cslib.BitString.chi ℝ S x := by
      rw [hprod1, hprod2, ← sum_add_distrib, Finset.sum_div, Finset.sum_filter]
      refine sum_congr rfl fun S _ => ?_
      by_cases he : Even S.card
      · simp only [he, ↓reduceIte, he.neg_one_pow]; ring
      · simp only [he, ↓reduceIte, (Nat.not_even_iff_odd.mp he).neg_one_pow]; ring
    rw [← havg]
    have hv1 : ∏ i ∈ active k, (1 + Cslib.BitString.signVal (x i)) =
        if ∀ i ∈ active k, x i = false then (2 : ℝ) ^ (active k).card else 0 := by
      split_ifs with hf
      · rw [← prod_const]
        exact prod_congr rfl fun i hi => by rw [hf i hi]; norm_num [Cslib.BitString.signVal]
      · push Not at hf
        obtain ⟨i, hi, hne⟩ := hf
        have ht : x i = true := by cases hxi : x i <;> simp_all
        exact prod_eq_zero hi (by rw [ht]; norm_num [Cslib.BitString.signVal])
    have hv2 : ∏ i ∈ active k, (1 - Cslib.BitString.signVal (x i)) =
        if ∀ i ∈ active k, x i = true then (2 : ℝ) ^ (active k).card else 0 := by
      split_ifs with ht
      · rw [← prod_const]
        exact prod_congr rfl fun i hi => by rw [ht i hi]; norm_num [Cslib.BitString.signVal]
      · push Not at ht
        obtain ⟨i, hi, hne⟩ := ht
        have hf : x i = false := by cases hxi : x i <;> simp_all
        exact prod_eq_zero hi (by rw [hf]; norm_num [Cslib.BitString.signVal])
    rw [hv1, hv2]
    have hdisj : ¬((∀ i ∈ active k, x i = false) ∧ (∀ i ∈ active k, x i = true)) := by
      rintro ⟨hf, ht⟩
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hae
      have := (hf i hi).symm.trans (ht i hi)
      cases this
    have hpow2 : (2 : ℝ) ^ (active k).card / 2 = (2 : ℝ) ^ ((active k).card - 1) := by
      conv_lhs => arg 1; arg 2; rw [← Nat.sub_add_cancel hapos]
      rw [pow_succ]; ring
    by_cases hf : ∀ i ∈ active k, x i = false
    · have hnt : ¬(∀ i ∈ active k, x i = true) := fun ht => hdisj ⟨hf, ht⟩
      rw [ite_eq_left_iff.mpr fun h => absurd hf h,
        ite_eq_right_iff.mpr fun h => absurd h hnt,
        ite_eq_left_iff.mpr fun h => absurd (Or.inl hf) h, add_zero, hpow2]
    · by_cases ht : ∀ i ∈ active k, x i = true
      · rw [ite_eq_right_iff.mpr fun h => absurd h hf,
          ite_eq_left_iff.mpr fun h => absurd ht h,
          ite_eq_left_iff.mpr fun h => absurd (Or.inr ht) h, zero_add, hpow2]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hf,
          ite_eq_right_iff.mpr fun h => absurd h ht,
          ite_eq_right_iff.mpr fun h => absurd h (not_or.mpr ⟨hf, ht⟩), add_zero, zero_div]
  have hval (k : ℕ) (x : Fin k → Bool) :
      h k x = ((2 : ℝ) / 7) ^ (Nat.sqrt k) *
        ((if (∀ i ∈ active k, x i = false) ∨ (∀ i ∈ active k, x i = true) then
            (2 : ℝ) ^ ((active k).card - 1)
          else 0) - 1) := by
    simp only [h]
    congr 1
    rw [← heven_sum k x]
    have hsplit : (active k).powerset.filter (fun S => Even S.card) =
        insert ∅ ((active k).powerset.filter (fun S => Even S.card ∧ S ≠ ∅)) := by
      ext S
      simp only [mem_insert, mem_filter, mem_powerset]
      constructor
      · intro ⟨hsub, he⟩
        by_cases hS : S = ∅
        · exact Or.inl hS
        · exact Or.inr ⟨hsub, he, hS⟩
      · rintro (rfl | ⟨hsub, he, _⟩)
        · exact ⟨empty_subset _, Even.zero⟩
        · exact ⟨hsub, he⟩
    have hnot : (∅ : Finset (Fin k)) ∉
        (active k).powerset.filter (fun S => Even S.card ∧ S ≠ ∅) := by
      simp
    rw [hsplit, sum_insert hnot, Cslib.BitString.chi_empty]
    ring
  have hcoeff (k : ℕ) (S : Finset (Fin k)) :
      Cslib.BitString.fourierCoeff (h k) S =
        if S ⊆ active k ∧ Even S.card ∧ S ≠ ∅ then ((2 : ℝ) / 7) ^ (Nat.sqrt k) else 0 := by
    have hsum_eq : h k = fun x =>
        ∑ T : Finset (Fin k),
          (if T ⊆ active k ∧ Even T.card ∧ T ≠ ∅ then ((2 : ℝ) / 7) ^ (Nat.sqrt k) else 0) *
            Cslib.BitString.chi ℝ T x := by
      funext x
      simp only [h, Finset.mul_sum]
      conv_rhs => simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hfeq : univ.filter (fun T : Finset (Fin k) => T ⊆ active k ∧ Even T.card ∧ T ≠ ∅) =
          (active k).powerset.filter (fun T => Even T.card ∧ T ≠ ∅) := by
        ext T; simp [mem_powerset]
      rw [hfeq]
    rw [hsum_eq, Cslib.BitString.fourierCoeff_sum_mul_chi]
  refine ⟨h, ?_, ?_, ?_⟩
  · -- (1) `(k/5, 0, 1)`-decaying for all `k ≥ 100`
    intro k hk
    rw [isDecaying_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcoeff k ∅]; simp
    · intro d hd
      funext x
      rw [Cslib.BitString.levelPart]
      refine sum_eq_zero fun S hS => ?_
      have hcard : S.card = 2 * d - 1 := (mem_filter.mp hS).2
      have hnot_even : ¬Even S.card := by
        rw [hcard]; exact Nat.not_even_iff_odd.mpr ⟨d - 1, by omega⟩
      rw [hcoeff k S]; simp [hnot_even]
    · intro d hd1 h2dk
      rw [Fintype.card_fin, inv_one, one_pow, one_mul]
      set d₀ := Nat.sqrt k
      have hd0_le : (d₀ : ℝ) ≤ (1 / 5 : ℝ) * (k : ℝ) := by
        have hsq : d₀ * d₀ ≤ k := Nat.sqrt_le k
        have h10 : 10 ≤ d₀ := Nat.le_sqrt.mpr (by omega)
        have h5 : 5 * d₀ ≤ k := by nlinarith
        have h5R : (5 : ℝ) * (d₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h5
        linarith
      by_cases hdd0 : d₀ < d
      · have hzero : Cslib.BitString.levelWeight (2 * d) (h k) = 0 := by
          rw [Cslib.BitString.levelWeight]
          refine sum_eq_zero fun S hS => ?_
          rw [hcoeff k S]
          have hnot_sub : ¬(S ⊆ active k) := by
            intro hsub
            have hc := card_le_card hsub
            rw [(mem_filter.mp hS).2, hactive_card k hk] at hc
            omega
          simp [hnot_sub]
        rw [hzero]
        exact decayBoundF_nonneg (by positivity)
      · have hdd0' : d ≤ d₀ := not_lt.mp hdd0
        have hdw : (d : ℝ) ≤ (1 / 5 : ℝ) * (k : ℝ) :=
          (Nat.cast_le.mpr hdd0').trans hd0_le
        rw [decayBoundF_of_le hdw]
        have hratio : ((1 / 5 : ℝ) * (k : ℝ)) / (k : ℝ) = 1 / 5 := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hratio]
        have hW : Cslib.BitString.levelWeight (2 * d) (h k) =
            (((2 : ℝ) / 7) ^ d₀) ^ 2 * ((2 * d₀).choose (2 * d) : ℝ) := by
          rw [Cslib.BitString.levelWeight]
          simp_rw [hcoeff k]
          have hflt : ∑ S ∈ univ.filter (fun S : Finset (Fin k) => S.card = 2 * d),
              (if S ⊆ active k ∧ Even S.card ∧ S ≠ ∅ then ((2 : ℝ) / 7) ^ d₀ else 0) ^ 2 =
              ∑ _S ∈ (active k).powersetCard (2 * d), (((2 : ℝ) / 7) ^ d₀) ^ 2 := by
            rw [← Finset.sum_filter_of_ne (p := fun S => S ⊆ active k) fun S _ hne => by
              by_contra hnot; apply hne; simp [hnot]]
            have hfeq : (univ.filter fun S : Finset (Fin k) => S.card = 2 * d).filter
                (fun S => S ⊆ active k) = (active k).powersetCard (2 * d) := by
              ext S; simp [mem_powersetCard, and_comm]
            rw [hfeq]
            refine sum_congr rfl fun S hS => ?_
            have hc := (mem_powersetCard.mp hS).2
            have hsub := (mem_powersetCard.mp hS).1
            have hev : Even S.card := hc ▸ even_two_mul d
            have hne : S ≠ ∅ := by intro h; subst h; simp at hc; omega
            simp [hsub, hev, hne]
          rw [hflt, sum_const, card_powersetCard, hactive_card k hk, nsmul_eq_mul, mul_comm]
        rw [hW]
        have hbin : ((2 * d₀).choose (2 * d) : ℝ) * (5 : ℝ) ^ d ≤ ((7 : ℝ) / 2) ^ (2 * d₀) := by
          have hterm : ((2 * d₀).choose (2 * d) : ℝ) * (Real.sqrt 5) ^ (2 * d) ≤
              (Real.sqrt 5 + 1) ^ (2 * d₀) := by
            rw [add_pow]
            have hmem : 2 * d ∈ range (2 * d₀ + 1) := mem_range.mpr (by omega)
            have hle := Finset.single_le_sum (s := range (2 * d₀ + 1))
              (f := fun j => (Real.sqrt 5) ^ j * (1 : ℝ) ^ (2 * d₀ - j) * ((2 * d₀).choose j : ℝ))
              (fun _ _ => by positivity) hmem
            simp only [one_pow, mul_one] at hle ⊢
            linarith
          have h5eq : (Real.sqrt 5) ^ (2 * d) = (5 : ℝ) ^ d := by
            rw [pow_mul, Real.sq_sqrt (by norm_num)]
          have hsq_le : (Real.sqrt 5 + 1) ^ 2 ≤ ((7 : ℝ) / 2) ^ 2 := by
            have hrt : Real.sqrt 5 ≤ 5 / 2 := by
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
          have hpow_le : (Real.sqrt 5 + 1) ^ (2 * d₀) ≤ ((7 : ℝ) / 2) ^ (2 * d₀) := by
            rw [pow_mul, pow_mul]
            exact pow_le_pow_left₀ (by positivity) hsq_le d₀
          rw [← h5eq]
          exact hterm.trans hpow_le
        have h72 : (((2 : ℝ) / 7) ^ d₀) ^ 2 * ((7 : ℝ) / 2) ^ (2 * d₀) = 1 := by
          rw [← pow_mul, mul_comm d₀ 2, ← mul_pow]; norm_num
        calc (((2 : ℝ) / 7) ^ d₀) ^ 2 * ((2 * d₀).choose (2 * d) : ℝ)
            = (((2 : ℝ) / 7) ^ d₀) ^ 2 * (((2 * d₀).choose (2 * d) : ℝ) * (5 : ℝ) ^ d) *
                (1 / 5 : ℝ) ^ d := by
              rw [one_div, inv_pow]; field_simp
          _ ≤ (((2 : ℝ) / 7) ^ d₀) ^ 2 * ((7 : ℝ) / 2) ^ (2 * d₀) * (1 / 5 : ℝ) ^ d :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbin (by positivity)) (by positivity)
          _ = (1 / 5 : ℝ) ^ d := by rw [h72, one_mul]
  · -- (2) `|h k x| ≤ 2^{⌊√k⌋}` for every `k` and `x`
    intro k x
    rw [hval k x, abs_mul, abs_of_nonneg (by positivity)]
    have hac_le : (active k).card ≤ 2 * Nat.sqrt k := by
      have hcard : (active k).card ≤ (range (2 * Nat.sqrt k)).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin k => i.1) ?_ ?_
        · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
        · intro i _ j _ heq; exact Fin.ext heq
      rwa [card_range] at hcard
    have hmid : |(if (∀ i ∈ active k, x i = false) ∨ (∀ i ∈ active k, x i = true) then
        (2 : ℝ) ^ ((active k).card - 1) else 0) - 1| ≤ (2 : ℝ) ^ (2 * Nat.sqrt k) := by
      split_ifs
      · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((active k).card - 1) := one_le_pow₀ (by norm_num)
        rw [abs_of_nonneg (by linarith)]
        have h2 : (2 : ℝ) ^ ((active k).card - 1) ≤ (2 : ℝ) ^ (2 * Nat.sqrt k) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      · norm_num
        exact one_le_pow₀ (by norm_num)
    calc ((2 : ℝ) / 7) ^ (Nat.sqrt k) *
          |(if (∀ i ∈ active k, x i = false) ∨ (∀ i ∈ active k, x i = true) then
              (2 : ℝ) ^ ((active k).card - 1) else 0) - 1|
        ≤ ((2 : ℝ) / 7) ^ (Nat.sqrt k) * (2 : ℝ) ^ (2 * Nat.sqrt k) :=
          mul_le_mul_of_nonneg_left hmid (by positivity)
      _ = ((8 : ℝ) / 7) ^ (Nat.sqrt k) := by
          rw [pow_mul, ← mul_pow]; congr 1; norm_num
      _ ≤ (2 : ℝ) ^ (Nat.sqrt k) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · -- (3) `‖h k‖_{20} → +∞`
    intro B
    obtain ⟨d₁, hd1⟩ : ∃ d₁ : ℕ, 10 ≤ d₁ ∧
        (max B 0) ^ 20 < 2 * ((1 : ℝ) / 4) ^ 20 * (3 : ℝ) ^ d₁ := by
      have hex : ∃ n : ℕ, (max B 0) ^ 20 / (2 * ((1 : ℝ) / 4) ^ 20) < (3 : ℝ) ^ n := by
        obtain ⟨n, hn⟩ := exists_nat_gt ((max B 0) ^ 20 / (2 * ((1 : ℝ) / 4) ^ 20))
        refine ⟨n, hn.trans_le ?_⟩
        exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
      obtain ⟨n, hn⟩ := hex
      refine ⟨max n 10, le_max_right _ _, ?_⟩
      have h3 : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (max n 10) :=
        pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
      have hpos : (0 : ℝ) < 2 * ((1 : ℝ) / 4) ^ 20 := by positivity
      have := (div_lt_iff₀ hpos).mp (hn.trans_le h3)
      linarith
    refine ⟨d₁ * d₁, fun k hk => ?_⟩
    have hd0_ge : d₁ ≤ Nat.sqrt k := Nat.le_sqrt.mpr hk
    have hk100 : 100 ≤ k := by nlinarith [hd1.1]
    set d₀ := Nat.sqrt k
    have hac : (active k).card = 2 * d₀ := hactive_card k hk100
    have hall_false_val (x : Fin k → Bool) (hx : ∀ i ∈ active k, x i = false) :
        ((1 : ℝ) / 4) * ((8 : ℝ) / 7) ^ d₀ ≤ |h k x| := by
      have hor : (∀ i ∈ active k, x i = false) ∨ (∀ i ∈ active k, x i = true) := Or.inl hx
      have hvalx : h k x = ((2 : ℝ) / 7) ^ d₀ * ((2 : ℝ) ^ (2 * d₀ - 1) - 1) := by
        rw [hval k x, hac, ite_eq_left_iff.mpr fun h => absurd hor h]
      rw [hvalx]
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d₀ - 1) := one_le_pow₀ (by norm_num)
      rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      have hge2 : (1 : ℝ) / 4 * (2 : ℝ) ^ (2 * d₀) ≤ (2 : ℝ) ^ (2 * d₀ - 1) - 1 := by
        have hpow : (2 : ℝ) ^ (2 * d₀) = 4 * (2 : ℝ) ^ (2 * d₀ - 2) := by
          conv_lhs => arg 2; rw [show 2 * d₀ = (2 * d₀ - 2) + 2 by omega]
          rw [pow_add]; ring
        have hpow1 : (2 : ℝ) ^ (2 * d₀ - 1) = 2 * (2 : ℝ) ^ (2 * d₀ - 2) := by
          conv_lhs => arg 2; rw [show 2 * d₀ - 1 = (2 * d₀ - 2) + 1 by omega]
          rw [pow_succ]; ring
        have hge4 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d₀ - 2) := one_le_pow₀ (by norm_num)
        linarith
      calc ((1 : ℝ) / 4) * ((8 : ℝ) / 7) ^ d₀
          = ((2 : ℝ) / 7) ^ d₀ * ((1 : ℝ) / 4 * (2 : ℝ) ^ (2 * d₀)) := by
            rw [pow_mul]; ring_nf; rw [← mul_pow]; norm_num
        _ ≤ ((2 : ℝ) / 7) ^ d₀ * ((2 : ℝ) ^ (2 * d₀ - 1) - 1) :=
            mul_le_mul_of_nonneg_left hge2 (by positivity)
    set good : Finset (Fin k → Bool) := univ.filter fun x => ∀ i ∈ active k, x i = false
    have hgood_card : good.card = 2 ^ (k - 2 * d₀) := by
      have hbij : good.card = Fintype.card ({i : Fin k // i ∉ active k} → Bool) := by
        refine Finset.card_bij (fun x _ i => x i.1) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          funext i
          by_cases hi : i ∈ active k
          · rw [(mem_filter.mp hx₁).2 i hi, (mem_filter.mp hx₂).2 i hi]
          · exact congrFun heq ⟨i, hi⟩
        · intro f _
          refine ⟨fun i => if hi : i ∈ active k then false else f ⟨i, hi⟩,
            mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [hi]⟩, ?_⟩
          funext i; simp [i.2]
      rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
        Fintype.card_coe, Fintype.card_fin, hac]
    have hexp_lb : 2 * ((1 : ℝ) / 4) ^ 20 * (3 : ℝ) ^ d₀ ≤ 𝔼 x : Fin k → Bool, |h k x| ^ 20 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := good) (t := univ)
        (f := fun x => |h k x| ^ 20) (subset_univ _) fun _ _ _ => by positivity
      have hgood_sum : (good.card : ℝ) * (((1 : ℝ) / 4) * ((8 : ℝ) / 7) ^ d₀) ^ 20 ≤
          ∑ x ∈ good, |h k x| ^ 20 := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun x hx =>
          pow_le_pow_left₀ (by positivity) (hall_false_val x (mem_filter.mp hx).2) 20
      have hratio : (good.card : ℝ) / ((2 ^ k : ℕ) : ℝ) = ((1 : ℝ) / 4) ^ d₀ := by
        rw [hgood_card]
        have h2d : 2 * d₀ ≤ k := by
          have : d₀ * d₀ ≤ k := Nat.sqrt_le k
          have : 10 ≤ d₀ := le_trans hd1.1 hd0_ge
          nlinarith
        have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2 * d₀) * (4 : ℝ) ^ d₀ := by
          conv_lhs => arg 2; rw [← Nat.sub_add_cancel h2d]
          rw [pow_add, pow_mul]; norm_num
        push_cast
        rw [h2k, one_div, inv_pow]
        field_simp
      have hbase' : (18 : ℝ) / 5 ≤ ((8 : ℝ) / 7) ^ 20 / 4 := by norm_num
      have h2step : 2 * (3 : ℝ) ^ d₀ ≤ ((18 : ℝ) / 5) ^ d₀ := by
        have h10 : 10 ≤ d₀ := le_trans hd1.1 hd0_ge
        have hrat : (2 : ℝ) ≤ ((6 : ℝ) / 5) ^ 10 := by norm_num
        have hrat' : (2 : ℝ) ≤ ((6 : ℝ) / 5) ^ d₀ :=
          hrat.trans (pow_le_pow_right₀ (by norm_num) h10)
        calc 2 * (3 : ℝ) ^ d₀
            ≤ ((6 : ℝ) / 5) ^ d₀ * (3 : ℝ) ^ d₀ :=
              mul_le_mul_of_nonneg_right hrat' (by positivity)
          _ = ((18 : ℝ) / 5) ^ d₀ := by rw [← mul_pow]; congr 1; norm_num
      calc 2 * ((1 : ℝ) / 4) ^ 20 * (3 : ℝ) ^ d₀
          = ((1 : ℝ) / 4) ^ 20 * (2 * (3 : ℝ) ^ d₀) := by ring
        _ ≤ ((1 : ℝ) / 4) ^ 20 * (((8 : ℝ) / 7) ^ 20 / 4) ^ d₀ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact h2step.trans (pow_le_pow_left₀ (by norm_num) hbase' d₀)
        _ = ((1 : ℝ) / 4) ^ d₀ * (((1 : ℝ) / 4) * ((8 : ℝ) / 7) ^ d₀) ^ 20 := by
            simp only [div_pow, mul_pow, ← pow_mul, mul_comm d₀ 20]
            ring
        _ = (good.card : ℝ) * (((1 : ℝ) / 4) * ((8 : ℝ) / 7) ^ d₀) ^ 20 / ((2 ^ k : ℕ) : ℝ) := by
            rw [← hratio, mul_div_right_comm]
        _ ≤ (∑ x ∈ good, |h k x| ^ 20) / ((2 ^ k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hgood_sum (by positivity)
        _ ≤ (∑ x : Fin k → Bool, |h k x| ^ 20) / ((2 ^ k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hsub (by positivity)
    have hpow20 : (max B 0) ^ 20 < Cslib.lpNorm (20 : ℝ) (h k) ^ 20 := by
      have hlp : Cslib.lpNorm (20 : ℝ) (h k) ^ 20 = 𝔼 x : Fin k → Bool, |h k x| ^ 20 := by
        rw [← Real.rpow_natCast (Cslib.lpNorm (20 : ℝ) (h k)) 20,
          show ((20 : ℕ) : ℝ) = (20 : ℝ) by norm_num,
          Cslib.lpNorm_rpow (by norm_num)]
        refine expect_congr rfl fun x _ => by
          rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hlp]
      have h3ge : (3 : ℝ) ^ d₁ ≤ (3 : ℝ) ^ d₀ := pow_le_pow_right₀ (by norm_num) hd0_ge
      calc (max B 0) ^ 20 < 2 * ((1 : ℝ) / 4) ^ 20 * (3 : ℝ) ^ d₁ := hd1.2
        _ ≤ 2 * ((1 : ℝ) / 4) ^ 20 * (3 : ℝ) ^ d₀ :=
            mul_le_mul_of_nonneg_left h3ge (by positivity)
        _ ≤ 𝔼 x : Fin k → Bool, |h k x| ^ 20 := hexp_lb
    have hlt : max B 0 < Cslib.lpNorm (20 : ℝ) (h k) := by
      by_contra hle
      push Not at hle
      have := pow_le_pow_left₀ (Cslib.lpNorm_nonneg _ _) hle 20
      linarith
    exact lt_of_le_of_lt (le_max_left B 0) hlt

/-- **Lemma 3.11 (sharp repair)** (`global_rectangle.tex:311-336`, `lem:decay-to-K-norm`):
under the geometric-series convergence condition `γ (K - 1)² ≤ 1 / 2` (with `K ≥ 2`,
`γ ∈ (0, 1/4)`, `δ ≥ 0`, `k = |ι| ≥ 2`), every `(γ k, δ, 1)`-decaying function `h : (ι → Bool) → ℝ`
bounded pointwise by `M ≥ 0` satisfies
`‖h‖_K ≤ √(δ + 2 γ (K - 1)²) + (√(2 γ^{γ k}) M^{K - 1})^{1 / K}`. -/
theorem decay_to_K_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} {γ δ M : ℝ} (hK : 2 ≤ K) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4)
    (hconv : γ * ((K : ℝ) - 1) ^ 2 ≤ 1 / 2)
    (hk2 : 2 ≤ Fintype.card ι) (hM0 : 0 ≤ M)
    {h : (ι → Bool) → ℝ} (hdec : IsDecaying (γ * (Fintype.card ι : ℝ)) δ 1 h)
    (hM : ∀ x, |h x| ≤ M) :
    Cslib.lpNorm (K : ℝ) h ≤
      Real.sqrt (δ + 2 * γ * ((K : ℝ) - 1) ^ 2) +
        (Real.sqrt (2 * γ ^ (γ * (Fintype.card ι : ℝ))) * M ^ (K - 1)) ^ ((K : ℝ)⁻¹) := by
  set k := Fintype.card ι
  have hk_pos : 0 < k := by omega
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKm1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
  have hw0 : 0 < γ * (k : ℝ) := by positivity
  set D0 : ℕ := Nat.floor (γ * (k : ℝ))
  rcases isDecaying_iff.mp hdec with ⟨h0, hodd, heven⟩
  have hodd_W (d : ℕ) (hd : 1 ≤ d) : Cslib.BitString.levelWeight (2 * d - 1) h = 0 := by
    rw [← Cslib.BitString.expect_levelPart_sq, hodd d hd]
    simp
  have hlow : Cslib.lpNorm (K : ℝ)
      (fun x => ∑ d ∈ range (2 * D0 + 1), Cslib.BitString.levelPart d h x) ≤
        Real.sqrt (δ + 2 * γ * ((K : ℝ) - 1) ^ 2) := by
    refine (lpNorm_lowDegree_le hKR (2 * D0) h).trans (Real.sqrt_le_sqrt ?_)
    have hsplit : ∑ j ∈ range (2 * D0 + 1), ((K : ℝ) - 1) ^ j * Cslib.BitString.levelWeight j h =
        ∑ d ∈ range (D0 + 1), ((K : ℝ) - 1) ^ (2 * d) * Cslib.BitString.levelWeight (2 * d) h := by
      rw [← Finset.sum_filter_of_ne (p := fun j => Even j) fun j _ hne => by
        by_contra hnot
        rcases Nat.not_even_iff_odd.mp hnot with ⟨m, rfl⟩
        have hrew : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
        rw [hrew, hodd_W (m + 1) (by omega), mul_zero] at hne
        exact hne rfl]
      symm
      refine Finset.sum_bij (fun d _ => 2 * d) ?_ ?_ ?_ ?_
      · intro d hd; exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hd; omega),
          even_two_mul d⟩
      · intro _ _ _ _ heq; omega
      · intro j hj
        rcases mem_filter.mp hj with ⟨hjr, ⟨d, hd⟩⟩
        exact ⟨d, mem_range.mpr (by have := mem_range.mp hjr; omega), by omega⟩
      · intro _ _; rfl
    rw [hsplit]
    have h0_eq : range (D0 + 1) = insert 0 (Icc 1 D0) := by
      ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [h0_eq, sum_insert (by simp)]
    simp only [mul_zero, pow_zero, one_mul]
    have hw0_le : Cslib.BitString.levelWeight 0 h ≤ δ := by
      rw [Cslib.BitString.levelWeight_zero, ← Cslib.BitString.fourierCoeff_empty]
      exact h0
    set q : ℝ := γ * ((K : ℝ) - 1) ^ 2
    have hq0 : 0 ≤ q := by positivity
    have hgeom : ∑ d ∈ Icc 1 D0, ((K : ℝ) - 1) ^ (2 * d) * Cslib.BitString.levelWeight (2 * d) h ≤
        2 * q := by
      have hterm (d : ℕ) (hd : d ∈ Icc 1 D0) :
          ((K : ℝ) - 1) ^ (2 * d) * Cslib.BitString.levelWeight (2 * d) h ≤ q ^ d := by
        rcases mem_Icc.mp hd with ⟨hd1, hdD0⟩
        have hdw : (d : ℝ) ≤ γ * (k : ℝ) :=
          (Nat.cast_le.mpr hdD0).trans (Nat.floor_le hw0.le)
        have h2dk : 2 * d ≤ k := by
          have h2 : (2 * d : ℝ) ≤ (k : ℝ) := by nlinarith
          exact_mod_cast h2
        have hW := heven d hd1 h2dk
        rw [inv_one, one_pow, one_mul, decayBoundF_of_le hdw] at hW
        have hrat : γ * (k : ℝ) / (k : ℝ) = γ := mul_div_cancel_right₀ γ (by positivity)
        rw [hrat] at hW
        calc ((K : ℝ) - 1) ^ (2 * d) * Cslib.BitString.levelWeight (2 * d) h
            ≤ ((K : ℝ) - 1) ^ (2 * d) * γ ^ d :=
              mul_le_mul_of_nonneg_left hW (pow_nonneg hKm1 _)
          _ = q ^ d := by rw [pow_mul, ← mul_pow]; congr 1; simp only [q]; ring
      have hsum_q : ∑ d ∈ Icc 1 D0, q ^ d ≤ 2 * q := by
        have htel (N : ℕ) : (1 - q) * ∑ d ∈ Icc 1 N, q ^ d = q - q ^ (N + 1) := by
          induction N with
          | zero => simp
          | succ r ihr =>
            have hsp2 : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [hsp2, sum_insert (by simp), mul_add, ihr, pow_succ]; ring
        have h1 : (1 - q) * ∑ d ∈ Icc 1 D0, q ^ d ≤ q := by
          rw [htel D0]; linarith [pow_nonneg hq0 (D0 + 1)]
        have hhalf : (1 / 2 : ℝ) ≤ 1 - q := by linarith
        have hsum_nn : 0 ≤ ∑ d ∈ Icc 1 D0, q ^ d := sum_nonneg fun _ _ => pow_nonneg hq0 _
        nlinarith
      exact (sum_le_sum hterm).trans hsum_q
    linarith
  have hhi : Cslib.lpNorm 2
      (fun x => h x - ∑ d ∈ range (2 * D0 + 1), Cslib.BitString.levelPart d h x) ≤
        Real.sqrt (2 * γ ^ (γ * (k : ℝ))) := by
    rw [lpNorm_two_highDegree_eq]
    refine Real.sqrt_le_sqrt ?_
    have hsplit : ∑ j ∈ Ioc (2 * D0) k, Cslib.BitString.levelWeight j h =
        ∑ d ∈ Icc (D0 + 1) (k / 2), Cslib.BitString.levelWeight (2 * d) h := by
      rw [← Finset.sum_filter_of_ne (p := fun j => Even j) fun j _ hne => by
        by_contra hnot
        rcases Nat.not_even_iff_odd.mp hnot with ⟨m, rfl⟩
        have hrew : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
        rw [hrew, hodd_W (m + 1) (by omega)] at hne
        exact hne rfl]
      symm
      refine Finset.sum_bij (fun d _ => 2 * d) ?_ ?_ ?_ ?_
      · intro d hd
        rcases mem_Icc.mp hd with ⟨h1, h2⟩
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, even_two_mul d⟩
      · intro _ _ _ _ heq; omega
      · intro j hj
        rcases mem_filter.mp hj with ⟨hjr, ⟨d, hd⟩⟩
        rcases mem_Ioc.mp hjr with ⟨h1, h2⟩
        exact ⟨d, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hsplit]
    by_cases hempty : k / 2 < D0 + 1
    · have : Icc (D0 + 1) (k / 2) = ∅ := Icc_eq_empty (by omega)
      rw [this, sum_empty]; positivity
    · have hD1_le : D0 + 1 ≤ k / 2 := not_lt.mp hempty
      set d₁ := D0 + 1
      have hterm (d : ℕ) (hd : d ∈ Icc d₁ (k / 2)) :
          Cslib.BitString.levelWeight (2 * d) h ≤
            ((1 / 2 : ℝ) ^ (d - d₁)) * decayBoundF k d₁ (γ * (k : ℝ)) := by
        rcases mem_Icc.mp hd with ⟨h1, h2⟩
        have hW := heven d (by omega) (by omega)
        rw [inv_one, one_pow, one_mul] at hW
        refine hW.trans ?_
        have hrew : d = d₁ + (d - d₁) := (Nat.add_sub_of_le h1).symm
        conv_lhs => rw [hrew]
        exact decayBoundF_add_le hk_pos hw0 (by norm_num) fun i hi => by
          rw [div_le_iff₀ (by exact_mod_cast hk_pos)]
          refine max_le ?_ (by nlinarith)
          have hle_k : 2 * (d₁ + i + 1) ≤ k := by omega
          have hleR : (2 : ℝ) * ((d₁ + i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle_k
          linarith
      have hgeom2 : ∑ d ∈ Icc d₁ (k / 2), ((1 / 2 : ℝ) ^ (d - d₁)) ≤ 2 := by
        have hbij : ∑ d ∈ Icc d₁ (k / 2), ((1 / 2 : ℝ) ^ (d - d₁)) =
            ∑ j ∈ range (k / 2 - d₁ + 1), ((1 / 2 : ℝ) ^ j) := by
          refine Finset.sum_bij (fun d _ => d - d₁) ?_ ?_ ?_ ?_
          · intro d hd; rcases mem_Icc.mp hd with ⟨h1, h2⟩; exact mem_range.mpr (by omega)
          · intro a ha b hb heq
            rcases mem_Icc.mp ha with ⟨ha1, _⟩; rcases mem_Icc.mp hb with ⟨hb1, _⟩; omega
          · intro j hj; exact ⟨d₁ + j, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩,
              by omega⟩
          · intro _ _; rfl
        rw [hbij]
        have htel (N : ℕ) : ∑ j ∈ range N, ((1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ N := by
          induction N with
          | zero => simp
          | succ m ihm => rw [sum_range_succ, ihm, pow_succ]; ring
        rw [htel]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k / 2 - d₁ + 1)]
      have hFd1 : decayBoundF k d₁ (γ * (k : ℝ)) ≤ γ ^ (γ * (k : ℝ)) := by
        have hd1_gt : γ * (k : ℝ) < (d₁ : ℝ) := by
          simpa only [d₁, D0, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (γ * (k : ℝ))
        have hd1_le : (d₁ : ℝ) ≤ γ * (k : ℝ) + 1 := by
          have := Nat.floor_le hw0.le
          have : (d₁ : ℝ) = (D0 : ℝ) + 1 := by simp [d₁]
          linarith
        rw [decayBoundF_of_gt hd1_gt (by omega), two_rpow_two_mul]
        set θ : ℝ := (d₁ : ℝ) - γ * (k : ℝ)
        have hθ0 : 0 < θ := sub_pos.mpr hd1_gt
        have hθ1 : θ ≤ 1 := by simp only [θ]; linarith
        have hbase_lt1 : (d₁ : ℝ) / (k : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        have hsplit_pow : ((d₁ : ℝ) / (k : ℝ)) ^ d₁ =
            ((d₁ : ℝ) / (k : ℝ)) ^ (γ * (k : ℝ)) * ((d₁ : ℝ) / (k : ℝ)) ^ θ := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]
          congr 1; simp only [θ]; ring
        have hpart1 : ((d₁ : ℝ) / (k : ℝ)) ^ (γ * (k : ℝ)) ≤
            γ ^ (γ * (k : ℝ)) * Real.exp θ := by
          have hrew : (d₁ : ℝ) / (k : ℝ) = γ * (1 + θ / (γ * (k : ℝ))) := by
            simp only [θ]; field_simp; ring
          rw [hrew, Real.mul_rpow hγ0.le (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (1 + θ / (γ * (k : ℝ))) ^ (γ * (k : ℝ))
              ≤ (Real.exp (θ / (γ * (k : ℝ)))) ^ (γ * (k : ℝ)) :=
                Real.rpow_le_rpow (by positivity)
                  (by linarith [Real.add_one_le_exp (θ / (γ * (k : ℝ)))]) hw0.le
            _ = Real.exp θ := by
                rw [← Real.exp_mul]; congr 1; field_simp
        have hpart2 : ((d₁ : ℝ) / (k : ℝ)) ^ θ ≤ 1 := by
          calc ((d₁ : ℝ) / (k : ℝ)) ^ θ ≤ (1 : ℝ) ^ θ :=
                Real.rpow_le_rpow (by positivity) hbase_lt1 hθ0.le
            _ = 1 := Real.one_rpow θ
        have h4eq : ((d₁ : ℝ) / (4 * (k : ℝ))) ^ d₁ * (4 : ℝ) ^ (γ * (k : ℝ)) =
            ((d₁ : ℝ) / (k : ℝ)) ^ d₁ * ((4 : ℝ) ^ θ)⁻¹ := by
          rw [show (4 : ℝ) ^ (γ * (k : ℝ)) = (4 : ℝ) ^ ((d₁ : ℝ) - θ) by
                congr 1; simp only [θ]; ring,
            Real.rpow_sub (by norm_num), Real.rpow_natCast, div_pow, mul_pow, div_pow]
          field_simp
        rw [h4eq, hsplit_pow]
        calc ((d₁ : ℝ) / (k : ℝ)) ^ (γ * (k : ℝ)) * ((d₁ : ℝ) / (k : ℝ)) ^ θ * ((4 : ℝ) ^ θ)⁻¹
            ≤ (γ ^ (γ * (k : ℝ)) * Real.exp θ) * 1 * ((4 : ℝ) ^ θ)⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
          _ = γ ^ (γ * (k : ℝ)) * (Real.exp θ / (4 : ℝ) ^ θ) := by
              rw [mul_one, div_eq_mul_inv]; ring
          _ ≤ γ ^ (γ * (k : ℝ)) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_one (by positivity)]
              exact exp_le_four_rpow hθ0.le
          _ = γ ^ (γ * (k : ℝ)) := mul_one _
      calc ∑ d ∈ Icc d₁ (k / 2), Cslib.BitString.levelWeight (2 * d) h
          ≤ ∑ d ∈ Icc d₁ (k / 2), ((1 / 2 : ℝ) ^ (d - d₁)) * decayBoundF k d₁ (γ * (k : ℝ)) :=
            sum_le_sum hterm
        _ = (∑ d ∈ Icc d₁ (k / 2), (1 / 2 : ℝ) ^ (d - d₁)) * decayBoundF k d₁ (γ * (k : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * γ ^ (γ * (k : ℝ)) :=
            mul_le_mul hgeom2 hFd1 (decayBoundF_nonneg hw0.le) (by norm_num)
  exact lpNorm_le_of_degree_split hK (2 * D0) h (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hM0
    hM hlow hhi

end DecayToKNorm

end Papers.arxiv_2503_23404
