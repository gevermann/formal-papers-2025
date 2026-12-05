module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi, Van H. Vu,
   "Spectral Perturbation Bounds for Low-Rank Approximation with Applications to Privacy",
   arXiv:2510.25670 (v1), https://arxiv.org/abs/2510.25670. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Segment Integral Estimates for Rectangular Resolvent Contours

This module establishes the scalar real interval-integral bounds and logarithmic/algebraic
numeric consolidations underlying the rectangular Riesz-projection contour estimates in
`arXiv:2510.25670v1` (Sections 4, 5, and 6). All results are proved under standard Lean axioms.

## Main Results

- `integral_inv_sq_add_sq_eq`, `integral_inv_sq_add_sq_le`, `lemma_integral_inv_sq_add_sq_of_le`:
  symmetric arctan evaluation and `π / a` upper bound for `∫_{-T}^T 1 / (t^2 + a^2) dt`.
- `integral_two_mul_div_sq_add_const_eq`, `integral_abs_div_sq_add_sq_eq`,
  `integral_abs_add_abs_div_sq_add_sq_le`, `integral_sqrt_sq_add_sq_div_sq_add_sq_le`:
  logarithmic antiderivative and norm-numerator splitting bounds on `[-T, T]`.
- `vertical_left_segment_bound`, `vertical_left_segment_bound_four_log`,
  `vertical_right_segment_bound`, `vertical_right_segment_sharp_bound`,
  `horizontal_segment_bound_Icc`, `horizontal_segment_bound`: vertical and horizontal contour
  segment estimates.
- `bottom_left_vertical_bound`, `const_one_horizontal_bound`,
  `const_one_horizontal_resolvent_bound`, `matrix_functional_contour_numeric_bound`,
  `psd_bottom_contour_numeric_bound`, `psd_bottom_contour_numeric_bound_seven`,
  `symm_contour_numeric_bound`: bottom-spectrum, matrix-functional, and full-contour numerical
  consolidations.
- `a₀_le_three_mul_gap`, `tail_block_segment_bound`, `integral_inv_sqrt_sq_add_sq_le`,
  `cross_segment_integral_bound`, `cross_segment_integral_bound_eighteen`,
  `lemma_M1_numeric_large_s`, `lemma_M1_numeric_small_s`,
  `symm_interaction_contour_numeric_bound`, `psd_interaction_contour_numeric_large_s`,
  `psd_interaction_contour_numeric_small_s`: interaction-dependent three-block integral bounds
  and numerical consolidations.
-/

public section

namespace Papers.arxiv_2510_25670

open MeasureTheory (volume)
open Set intervalIntegral

/-! ### Fundamental Arctan Resolvent Integral -/

private lemma hasDerivAt_arctan_div_mul_inv {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (fun x ↦ Real.arctan (x / a) / a) (1 / (t ^ 2 + a ^ 2)) t := by
  refine (((hasDerivAt_id' t).div_const a).arctan.div_const a).congr_deriv ?_
  field_simp [ha]; ring

private lemma continuous_inv_sq_add_pos {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ ↦ 1 / (t ^ 2 + c)) := by
  fun_prop (disch := intro t; positivity)

/-- Exact symmetric interval integral of `1 / (t ^ 2 + a ^ 2)` in terms of `Real.arctan`. -/
theorem integral_inv_sq_add_sq_eq {a T : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in (-T)..T, 1 / (t ^ 2 + a ^ 2)) = 2 * Real.arctan (T / a) / a := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (t ^ 2 + a ^ 2)) volume (-T) T :=
    (continuous_inv_sq_add_pos (sq_pos_of_pos ha)).intervalIntegrable (-T) T
  have hderiv : ∀ t ∈ uIcc (-T) T,
      HasDerivAt (fun x ↦ Real.arctan (x / a) / a) (1 / (t ^ 2 + a ^ 2)) t :=
    fun t _ ↦ hasDerivAt_arctan_div_mul_inv ha.ne' t
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, neg_div, Real.arctan_neg]
  ring

/-- Upper bound `π / a` on the symmetric Cauchy-type integral `∫_{-T}^T 1 / (t^2 + a^2) dt`. -/
theorem integral_inv_sq_add_sq_le {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    (∫ t : ℝ in (-T)..T, 1 / (t ^ 2 + a ^ 2)) ≤ Real.pi / a := by
  have hcont : ContinuousOn (fun x ↦ Real.arctan (x / a) / a) (Icc (-T) T) := by fun_prop
  have hderiv : ∀ t ∈ Ioo (-T) T,
      HasDerivAt (fun x ↦ Real.arctan (x / a) / a) (1 / (t ^ 2 + a ^ 2)) t :=
    fun t _ ↦ hasDerivAt_arctan_div_mul_inv ha.ne' t
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (t ^ 2 + a ^ 2)) volume (-T) T :=
    (continuous_inv_sq_add_pos (sq_pos_of_pos ha)).intervalIntegrable (-T) T
  rw [integral_eq_sub_of_hasDerivAt_of_le (by linarith [hT]) hcont hderiv hint,
      neg_div, Real.arctan_neg]
  have harc : Real.arctan (T / a) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two (T / a)).le
  calc
    Real.arctan (T / a) / a - -Real.arctan (T / a) / a
        = 2 * Real.arctan (T / a) / a := by ring
    _ ≤ 2 * (Real.pi / 2) / a := div_le_div_of_nonneg_right (by linarith) ha.le
    _ = Real.pi / a := by ring

/-- Upper bound `π / a` on `∫_{-T}^T 1 / (t^2 + a^2) dt` under the hypothesis `a ≤ T`. -/
theorem lemma_integral_inv_sq_add_sq_of_le {a T : ℝ} (ha : 0 < a) (haT : a ≤ T) :
    (∫ t : ℝ in (-T)..T, 1 / (t ^ 2 + a ^ 2)) ≤ Real.pi / a :=
  integral_inv_sq_add_sq_le ha (ha.le.trans haT)

/-! ### Symmetric Logarithmic and Norm-Numerator Integral Building Blocks -/

private lemma hasDerivAt_log_sq_add_const {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun x ↦ Real.log (x ^ 2 + c)) ((2 * t) / (t ^ 2 + c)) t := by
  have hpos : 0 < t ^ 2 + c := by positivity
  refine (((hasDerivAt_pow 2 t).add_const c).log hpos.ne').congr_deriv ?_
  ring

/-- Exact logarithmic evaluation of `∫_0^T (2 * t) / (t ^ 2 + c) dt`. -/
theorem integral_two_mul_div_sq_add_const_eq {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) :
    (∫ t : ℝ in (0 : ℝ)..T, (2 * t) / (t ^ 2 + c)) = Real.log ((T ^ 2 + c) / c) := by
  have hcont_F : ContinuousOn (fun x ↦ Real.log (x ^ 2 + c)) (Icc 0 T) :=
    (by fun_prop : Continuous (fun x : ℝ ↦ x ^ 2 + c)).continuousOn.log fun x _ ↦ by positivity
  have hderiv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun x ↦ Real.log (x ^ 2 + c)) ((2 * t) / (t ^ 2 + c)) t :=
    fun t _ ↦ hasDerivAt_log_sq_add_const hc t
  have hint : IntervalIntegrable (fun t : ℝ ↦ (2 * t) / (t ^ 2 + c)) volume 0 T :=
    (by fun_prop (disch := intro t; positivity) : Continuous _).intervalIntegrable 0 T
  rw [integral_eq_sub_of_hasDerivAt_of_le hT hcont_F hderiv hint]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rw [← Real.log_div (by positivity) hc.ne']

/-- Exact evaluation of the symmetric integral `∫_{-T}^T |t| / (t ^ 2 + d ^ 2) dt`. -/
theorem integral_abs_div_sq_add_sq_eq {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T) :
    (∫ t : ℝ in (-T)..T, |t| / (t ^ 2 + d ^ 2)) = Real.log ((T ^ 2 + d ^ 2) / d ^ 2) := by
  have hcont : Continuous (fun t : ℝ ↦ |t| / (t ^ 2 + d ^ 2)) := by
    fun_prop (disch := intro t; positivity)
  rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable (-T) 0)
      (hcont.intervalIntegrable 0 T)]
  have hneg : (∫ t : ℝ in (-T)..0, |t| / (t ^ 2 + d ^ 2)) =
      ∫ t : ℝ in (0 : ℝ)..T, |t| / (t ^ 2 + d ^ 2) := by
    have hcomp := integral_comp_neg (a := (0 : ℝ)) (b := T) (fun t : ℝ ↦ |t| / (t ^ 2 + d ^ 2))
    simp only [neg_zero, abs_neg, even_two.neg_pow] at hcomp
    exact hcomp.symm
  rw [hneg, ← two_mul, ← integral_const_mul]
  have hpos_eq : EqOn (fun t : ℝ ↦ 2 * (|t| / (t ^ 2 + d ^ 2)))
      (fun t : ℝ ↦ (2 * t) / (t ^ 2 + d ^ 2)) (uIcc 0 T) := by
    intro t ht; dsimp; rw [uIcc_of_le hT] at ht; rw [abs_of_nonneg ht.1]; ring
  rw [integral_congr hpos_eq]
  exact integral_two_mul_div_sq_add_const_eq (sq_pos_of_pos hd) hT

private lemma sqrt_sq_add_sq_le_abs_add_abs (x y : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    x ^ 2 + y ^ 2 = |x| ^ 2 + |y| ^ 2 := by rw [sq_abs, sq_abs]
    _ ≤ |x| ^ 2 + 2 * (|x| * |y|) + |y| ^ 2 := by
        linarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
    _ = (|x| + |y|) ^ 2 := by ring

/-- Upper bound on the symmetric integral of `(|x₀| + |t|) / (t ^ 2 + d ^ 2)`. -/
theorem integral_abs_add_abs_div_sq_add_sq_le {x₀ d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T) :
    (∫ t : ℝ in (-T)..T, (|x₀| + |t|) / (t ^ 2 + d ^ 2)) ≤
      Real.pi * |x₀| / d + Real.log ((T ^ 2 + d ^ 2) / d ^ 2) := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ |x₀| * (1 / (t ^ 2 + d ^ 2))) volume (-T) T :=
    ((continuous_inv_sq_add_pos (sq_pos_of_pos hd)).const_mul |x₀|).intervalIntegrable (-T) T
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ |t| / (t ^ 2 + d ^ 2)) volume (-T) T :=
    (by fun_prop (disch := intro t; positivity) : Continuous _).intervalIntegrable (-T) T
  have heq : (fun t : ℝ ↦ (|x₀| + |t|) / (t ^ 2 + d ^ 2)) =
      fun t : ℝ ↦ |x₀| * (1 / (t ^ 2 + d ^ 2)) + |t| / (t ^ 2 + d ^ 2) := by ext t; ring
  rw [heq, integral_add hint1 hint2, integral_const_mul, integral_abs_div_sq_add_sq_eq hd hT]
  have h1 := mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le hd hT) (abs_nonneg x₀)
  linarith [show |x₀| * (Real.pi / d) = Real.pi * |x₀| / d by ring]

/-- Upper bound on `∫_{-T}^T √(x₀^2 + t^2) / (d^2 + t^2) dt` via `√(x₀^2 + t^2) ≤ |x₀| + |t|`. -/
theorem integral_sqrt_sq_add_sq_div_sq_add_sq_le {x₀ d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T) :
    (∫ t : ℝ in (-T)..T, Real.sqrt (x₀ ^ 2 + t ^ 2) / (d ^ 2 + t ^ 2)) ≤
      Real.pi * |x₀| / d + Real.log ((T ^ 2 + d ^ 2) / d ^ 2) := by
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ Real.sqrt (x₀ ^ 2 + t ^ 2) / (d ^ 2 + t ^ 2)) volume (-T) T :=
    (by fun_prop (disch := intro t; positivity) : Continuous _).intervalIntegrable (-T) T
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (|x₀| + |t|) / (t ^ 2 + d ^ 2)) volume (-T) T :=
    (by fun_prop (disch := intro t; positivity) : Continuous _).intervalIntegrable (-T) T
  refine le_trans (integral_mono_on (by linarith [hT]) hint_lhs hint_rhs ?_)
    (integral_abs_add_abs_div_sq_add_sq_le hd hT)
  intro t _
  rw [add_comm (d ^ 2) (t ^ 2)]
  exact div_le_div_of_nonneg_right (sqrt_sq_add_sq_le_abs_add_abs x₀ t) (by positivity)

/-! ### Vertical and Horizontal Rectangular Segment Estimates -/

/-- Left vertical segment bound with sharp coefficient `2` on `Real.log (3 * T / δ)`. -/
theorem vertical_left_segment_bound {a₀ δ T : ℝ}
    (ha₀ : 0 ≤ a₀) (hδ : 0 < δ) (hδT : δ ≤ T) :
    (∫ t : ℝ in (-T)..T, Real.sqrt (a₀ ^ 2 + t ^ 2) / ((δ / 2) ^ 2 + t ^ 2)) ≤
      2 * Real.pi * a₀ / δ + 2 * Real.log (3 * T / δ) := by
  have hT : 0 ≤ T := hδ.le.trans hδT
  have hd : 0 < δ / 2 := by positivity
  have hbase := integral_sqrt_sq_add_sq_div_sq_add_sq_le (x₀ := a₀) hd hT
  have hfirst : Real.pi * |a₀| / (δ / 2) = 2 * Real.pi * a₀ / δ := by
    rw [abs_of_nonneg ha₀]; ring
  have hratio_le : (T ^ 2 + (δ / 2) ^ 2) / (δ / 2) ^ 2 ≤ (3 * T / δ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : δ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hδ.le hδT 2
    have hrhs : (3 * T / δ) ^ 2 * (δ / 2) ^ 2 = 9 * T ^ 2 / 4 := by field_simp [hδ.ne']; ring
    linarith [sq_nonneg T]
  have hlog : Real.log ((T ^ 2 + (δ / 2) ^ 2) / (δ / 2) ^ 2) ≤ 2 * Real.log (3 * T / δ) := by
    calc
      Real.log ((T ^ 2 + (δ / 2) ^ 2) / (δ / 2) ^ 2)
          ≤ Real.log ((3 * T / δ) ^ 2) := Real.log_le_log (by positivity) hratio_le
      _ = 2 * Real.log (3 * T / δ) := by rw [Real.log_pow, Nat.cast_ofNat]
  linarith

/-- Left vertical segment bound with coefficient `4` on `Real.log |3 * T / δ|`. -/
theorem vertical_left_segment_bound_four_log {a₀ δ T : ℝ}
    (ha₀ : 0 ≤ a₀) (hδ : 0 < δ) (hδT : δ ≤ T) :
    (∫ t : ℝ in (-T)..T, Real.sqrt (a₀ ^ 2 + t ^ 2) / ((δ / 2) ^ 2 + t ^ 2)) ≤
      2 * Real.pi * a₀ / δ + 4 * Real.log |3 * T / δ| := by
  have h2 := vertical_left_segment_bound ha₀ hδ hδT
  have h3_ge : 1 ≤ 3 * T / δ := (le_div_iff₀ hδ).mpr (by linarith)
  rw [abs_of_pos (by linarith)]
  linarith [Real.log_nonneg h3_ge]

/-- Right vertical segment bound along `x = a₁` with eigenvalue separation `a₁ - lam₁ > 0`. -/
theorem vertical_right_segment_bound {a₁ lam₁ T : ℝ}
    (ha₁ : 0 ≤ a₁) (hgap : 0 < a₁ - lam₁) (hgapT : a₁ - lam₁ ≤ T) :
    (∫ t : ℝ in (-T)..T, Real.sqrt (a₁ ^ 2 + t ^ 2) / ((a₁ - lam₁) ^ 2 + t ^ 2)) ≤
      Real.pi * a₁ / |a₁ - lam₁| + 4 * Real.log |3 * T / (a₁ - lam₁)| := by
  set d := a₁ - lam₁
  have hT : 0 ≤ T := hgap.le.trans hgapT
  have hbase := integral_sqrt_sq_add_sq_div_sq_add_sq_le (x₀ := a₁) hgap hT
  have hfirst : Real.pi * |a₁| / d = Real.pi * a₁ / |d| := by
    rw [abs_of_nonneg ha₁, abs_of_pos hgap]
  have h3_ge : 1 ≤ 3 * T / d := (le_div_iff₀ hgap).mpr (by linarith)
  have hratio_le : (T ^ 2 + d ^ 2) / d ^ 2 ≤ (3 * T / d) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : d ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hgap.le hgapT 2
    have hrhs : (3 * T / d) ^ 2 * d ^ 2 = 9 * T ^ 2 := by field_simp [hgap.ne']; ring
    linarith [sq_nonneg T]
  have hlog : Real.log ((T ^ 2 + d ^ 2) / d ^ 2) ≤ 2 * Real.log (3 * T / d) := by
    calc
      Real.log ((T ^ 2 + d ^ 2) / d ^ 2)
          ≤ Real.log ((3 * T / d) ^ 2) := Real.log_le_log (by positivity) hratio_le
      _ = 2 * Real.log (3 * T / d) := by rw [Real.log_pow, Nat.cast_ofNat]
  rw [abs_of_pos (by linarith : 0 < 3 * T / d), ← hfirst]
  linarith [Real.log_nonneg h3_ge]

/-- Sharp right vertical segment bound `√2 * π * T / d` when the segment abscissa equals `T`. -/
theorem vertical_right_segment_sharp_bound {T d : ℝ} (hd : 0 < d) (hT : 0 ≤ T) :
    (∫ t : ℝ in (-T)..T, Real.sqrt (T ^ 2 + t ^ 2) / (d ^ 2 + t ^ 2)) ≤
      Real.sqrt 2 * Real.pi * T / d := by
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ Real.sqrt (T ^ 2 + t ^ 2) / (d ^ 2 + t ^ 2)) volume (-T) T :=
    (by fun_prop (disch := intro t; positivity) : Continuous _).intervalIntegrable (-T) T
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (Real.sqrt 2 * T) * (1 / (t ^ 2 + d ^ 2))) volume (-T) T :=
    ((continuous_inv_sq_add_pos (sq_pos_of_pos hd)).const_mul
      (Real.sqrt 2 * T)).intervalIntegrable (-T) T
  have hmono : (∫ t : ℝ in (-T)..T, Real.sqrt (T ^ 2 + t ^ 2) / (d ^ 2 + t ^ 2)) ≤
      ∫ t : ℝ in (-T)..T, (Real.sqrt 2 * T) * (1 / (t ^ 2 + d ^ 2)) := by
    refine integral_mono_on (by linarith [hT]) hint_lhs hint_rhs fun t ht ↦ ?_
    have htsq : t ^ 2 ≤ T ^ 2 := by rw [sq_le_sq, abs_of_nonneg hT]; exact abs_le.mpr ht
    have hsqrt : Real.sqrt (T ^ 2 + t ^ 2) ≤ Real.sqrt 2 * T := by
      calc
        Real.sqrt (T ^ 2 + t ^ 2) ≤ Real.sqrt (2 * T ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 2 * T := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hT]
    calc
      Real.sqrt (T ^ 2 + t ^ 2) / (d ^ 2 + t ^ 2)
          ≤ (Real.sqrt 2 * T) / (d ^ 2 + t ^ 2) :=
            div_le_div_of_nonneg_right hsqrt (by positivity)
      _ = (Real.sqrt 2 * T) * (1 / (t ^ 2 + d ^ 2)) := by ring
  rw [integral_const_mul] at hmono
  have hprod := mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le hd hT)
    (by positivity : 0 ≤ Real.sqrt 2 * T)
  linarith [show (Real.sqrt 2 * T) * (Real.pi / d) = Real.sqrt 2 * Real.pi * T / d by ring]

/-- Horizontal segment bound on `[a₀, a₁] ⊆ [-L, L]` at height `±L`. -/
theorem horizontal_segment_bound_Icc {a₀ a₁ L : ℝ}
    (ha₀ : -L ≤ a₀) (ha : a₀ ≤ a₁) (ha₁L : a₁ ≤ L) (hL : 0 < L) :
    (∫ x : ℝ in a₀..a₁, Real.sqrt (x ^ 2 + L ^ 2) / L ^ 2) ≤
      Real.sqrt 2 * (a₁ - a₀) / L := by
  have hint_lhs : IntervalIntegrable
      (fun x : ℝ ↦ Real.sqrt (x ^ 2 + L ^ 2) / L ^ 2) volume a₀ a₁ :=
    (by fun_prop : Continuous _).intervalIntegrable a₀ a₁
  have hint_rhs : IntervalIntegrable (fun _x : ℝ ↦ Real.sqrt 2 / L) volume a₀ a₁ :=
    continuous_const.intervalIntegrable a₀ a₁
  have hmono : (∫ x : ℝ in a₀..a₁, Real.sqrt (x ^ 2 + L ^ 2) / L ^ 2) ≤
      ∫ _x : ℝ in a₀..a₁, Real.sqrt 2 / L := by
    refine integral_mono_on ha hint_lhs hint_rhs fun x hx ↦ ?_
    have hxsq : x ^ 2 ≤ L ^ 2 := by
      rw [sq_le_sq, abs_of_pos hL]
      exact abs_le.mpr ⟨le_trans ha₀ hx.1, le_trans hx.2 ha₁L⟩
    have hsqrt : Real.sqrt (x ^ 2 + L ^ 2) ≤ Real.sqrt 2 * L := by
      calc
        Real.sqrt (x ^ 2 + L ^ 2) ≤ Real.sqrt (2 * L ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 2 * L := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hL.le]
    calc
      Real.sqrt (x ^ 2 + L ^ 2) / L ^ 2 ≤ (Real.sqrt 2 * L) / L ^ 2 :=
        div_le_div_of_nonneg_right hsqrt (by positivity)
      _ = Real.sqrt 2 / L := by field_simp [hL.ne']
  rw [integral_const, smul_eq_mul] at hmono
  linarith [show (a₁ - a₀) * (Real.sqrt 2 / L) = Real.sqrt 2 * (a₁ - a₀) / L by ring]

/-- Horizontal segment bound on `[a₀, a₁] ⊆ [0, T]` at height `±T`. -/
theorem horizontal_segment_bound {a₀ a₁ T : ℝ}
    (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a₁) (ha₁T : a₁ ≤ T) (hT : 0 < T) :
    (∫ x : ℝ in a₀..a₁, Real.sqrt (x ^ 2 + T ^ 2) / T ^ 2) ≤
      Real.sqrt 2 * (a₁ - a₀) / T :=
  horizontal_segment_bound_Icc (by linarith) ha ha₁T hT

/-! ### Bottom-Spectrum, Constant-`1`, and Contour Consolidation Bounds -/

/-- Scale-invariant upper bound `2` on `∫_{-L}^L √(L^2 + t^2) / (L^2 + t^2) dt` for `L > 0`. -/
theorem bottom_left_vertical_bound {L : ℝ} (hL : 0 < L) :
    (∫ t : ℝ in (-L)..L, Real.sqrt (L ^ 2 + t ^ 2) / (L ^ 2 + t ^ 2)) ≤ 2 := by
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ Real.sqrt (L ^ 2 + t ^ 2) / (L ^ 2 + t ^ 2)) volume (-L) L :=
    (by fun_prop (disch := intro t; positivity) : Continuous _).intervalIntegrable (-L) L
  have hint_rhs : IntervalIntegrable (fun _t : ℝ ↦ 1 / L) volume (-L) L :=
    continuous_const.intervalIntegrable (-L) L
  have hmono : (∫ t : ℝ in (-L)..L, Real.sqrt (L ^ 2 + t ^ 2) / (L ^ 2 + t ^ 2)) ≤
      ∫ _t : ℝ in (-L)..L, 1 / L := by
    refine integral_mono_on (by linarith) hint_lhs hint_rhs fun t _ ↦ ?_
    have hu : 0 < L ^ 2 + t ^ 2 := by positivity
    have hsqrt_ge : L ≤ Real.sqrt (L ^ 2 + t ^ 2) := by
      calc
        L = Real.sqrt (L ^ 2) := (Real.sqrt_sq hL.le).symm
        _ ≤ Real.sqrt (L ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
    have hrewrite : Real.sqrt (L ^ 2 + t ^ 2) / (L ^ 2 + t ^ 2) =
        1 / Real.sqrt (L ^ 2 + t ^ 2) := by
      rw [div_eq_div_iff hu.ne' (Real.sqrt_pos.mpr hu).ne', one_mul, Real.mul_self_sqrt hu.le]
    rw [hrewrite]
    exact one_div_le_one_div_of_le hL hsqrt_ge
  rw [integral_const, smul_eq_mul] at hmono
  have heval : (L - -L) * (1 / L) = 2 := by field_simp [hL.ne']; ring
  linarith

/-- Exact constant integral `∫_{a₀}^{a₁} (1 / T^2) dx = (a₁ - a₀) / T^2` for `a₀ ≤ a₁`, `0 < T`. -/
theorem const_one_horizontal_bound {a₀ a₁ T : ℝ} (ha : a₀ ≤ a₁) (hT : 0 < T) :
    (∫ _x : ℝ in a₀..a₁, 1 / T ^ 2) = (a₁ - a₀) / T ^ 2 := by
  have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT.ne'
  rw [eq_div_iff hT2, ← integral_mul_const]
  have hcancel : (fun _x : ℝ ↦ 1 / T ^ 2 * T ^ 2) = fun _x : ℝ ↦ (1 : ℝ) := by
    ext _x; exact one_div_mul_cancel hT2
  rw [hcancel]
  exact integral_eq_sub_of_hasDerivAt_of_le ha continuousOn_id
    (fun x _ ↦ hasDerivAt_id x) (continuous_const.intervalIntegrable a₀ a₁)

/-- Resolvent horizontal segment bound `∫_{a₀}^{a₁} 1 / ((x - lam)^2 + T^2) dx ≤ (a₁ - a₀) / T^2`
for constant-numerator matrix functional contours. -/
theorem const_one_horizontal_resolvent_bound {a₀ a₁ lam T : ℝ}
    (ha : a₀ ≤ a₁) (hT : 0 < T) :
    (∫ x : ℝ in a₀..a₁, 1 / ((x - lam) ^ 2 + T ^ 2)) ≤ (a₁ - a₀) / T ^ 2 := by
  have hint_lhs : IntervalIntegrable
      (fun x : ℝ ↦ 1 / ((x - lam) ^ 2 + T ^ 2)) volume a₀ a₁ :=
    (by fun_prop (disch := intro x; positivity) : Continuous _).intervalIntegrable a₀ a₁
  have hint_rhs : IntervalIntegrable (fun _x : ℝ ↦ 1 / T ^ 2) volume a₀ a₁ :=
    continuous_const.intervalIntegrable a₀ a₁
  rw [← const_one_horizontal_bound ha hT]
  refine integral_mono_on ha hint_lhs hint_rhs fun x _ ↦ ?_
  exact one_div_le_one_div_of_le (sq_pos_of_pos hT) (by linarith [sq_nonneg (x - lam)])

/-- Numeric consolidation `2 * π / δ + (π + 1/4 + 1/4) / lam₁ ≤ 4 * π / δ` for `0 < δ ≤ lam₁`. -/
theorem matrix_functional_contour_numeric_bound {δ lam₁ : ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ lam₁) :
    2 * Real.pi / δ + (Real.pi + 1 / 4 + 1 / 4) / lam₁ ≤ 4 * Real.pi / δ := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h1 : (Real.pi + 1 / 4 + 1 / 4) / lam₁ ≤ (Real.pi + 1 / 4 + 1 / 4) / δ :=
    div_le_div_of_nonneg_left (by linarith) hδ hδ_le
  have h2 : (Real.pi + 1 / 4 + 1 / 4) / δ ≤ 2 * Real.pi / δ :=
    div_le_div_of_nonneg_right (by linarith) hδ.le
  linarith [show 2 * Real.pi / δ + 2 * Real.pi / δ = 4 * Real.pi / δ by ring]

/-- Numeric consolidation for the PSD bottom-spectrum contour bound (`≤ 6 * r`). -/
theorem psd_bottom_contour_numeric_bound {r : ℝ} (hr : 1 ≤ r) :
    1 + (2 * Real.pi * (r - 1 / 2) + Real.log (1 + 4 * r ^ 2) + 2 + 4 * Real.sqrt 2) / Real.pi ≤
      6 * r := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := by linarith
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_two_lt_three_halves
  have hlog1 : Real.log (1 + 4 * r ^ 2) ≤ 2 * Real.log (1 + 2 * r) := by
    calc
      Real.log (1 + 4 * r ^ 2) ≤ Real.log ((1 + 2 * r) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log (1 + 2 * r) := by rw [Real.log_pow, Nat.cast_ofNat]
  have hlog2 : Real.log (1 + 2 * r) ≤ 2 * r := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * r)]
  have hsplit : 1 + (2 * Real.pi * (r - 1 / 2) + Real.log (1 + 4 * r ^ 2) +
        2 + 4 * Real.sqrt 2) / Real.pi =
      2 * r + (Real.log (1 + 4 * r ^ 2) + 2 + 4 * Real.sqrt 2) / Real.pi := by
    field_simp [hpi_pos.ne']; ring
  rw [hsplit]
  have hdiv : (Real.log (1 + 4 * r ^ 2) + 2 + 4 * Real.sqrt 2) / Real.pi ≤ 4 * r :=
    (div_le_iff₀ hpi_pos).mpr (by nlinarith)
  linarith

/-- Corollary bounding the PSD bottom-spectrum contour expression by `7 * r`. -/
theorem psd_bottom_contour_numeric_bound_seven {r : ℝ} (hr : 1 ≤ r) :
    1 + (2 * Real.pi * (r - 1 / 2) + Real.log (1 + 4 * r ^ 2) + 2 + 4 * Real.sqrt 2) / Real.pi ≤
      7 * r := by
  linarith [psd_bottom_contour_numeric_bound hr]

private lemma sqrt_two_lt_14143 : Real.sqrt 2 < 1.4143 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma log_six_eq_add : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

/-- Numeric consolidation for the general symmetric contour bound (`≤ 3 * (log (6 * s) + r)`). -/
theorem symm_contour_numeric_bound {s r : ℝ} (hs : 1 / 2 ≤ s) (hr : 0 ≤ r) :
    (2 * Real.pi + 4 * Real.log 6 + 2 * Real.sqrt 2 + 2 * Real.pi * r + 4 * Real.log (6 * s)) /
        (2 * Real.pi) ≤
      3 * (Real.log (6 * s) + r) := by
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h2pi_pos : 0 < 2 * Real.pi := by linarith
  have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog3_lo : 1.0986122885 < Real.log 3 := Real.log_three_gt_d9
  have hlog3_hi : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
  have hlog6_hi : Real.log 6 < 1.7918 := by rw [log_six_eq_add]; linarith
  have hsqrt2_hi : Real.sqrt 2 < 1.4143 := sqrt_two_lt_14143
  have hlog_mono : Real.log 3 ≤ Real.log (6 * s) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hconst : 2 * Real.pi + 4 * Real.log 6 + 2 * Real.sqrt 2 ≤
      (6 * Real.pi - 4) * Real.log (6 * s) :=
    le_trans (by nlinarith : _ ≤ (6 * Real.pi - 4) * Real.log 3)
      (mul_le_mul_of_nonneg_left hlog_mono (by linarith))
  rw [div_le_iff₀ h2pi_pos]
  nlinarith

/-! ### Three-Block Interaction and Cross-Term Segment Bounds -/

/-- Algebraic halving-distance inequality `lam_k - δ / 2 ≤ 3 * b`. -/
theorem a₀_le_three_mul_gap {lam_k δ b : ℝ}
    (hδ : 0 < δ) (hb1 : δ / 2 ≤ b) (hb2 : lam_k / 2 ≤ b + δ / 2) :
    lam_k - δ / 2 ≤ 3 * b := by
  rw [← div_le_div_iff_of_pos_right hδ]
  have h1 : (δ / 2) / δ ≤ b / δ := div_le_div_of_nonneg_right hb1 hδ.le
  have h2 : (lam_k / 2) / δ ≤ (b + δ / 2) / δ := div_le_div_of_nonneg_right hb2 hδ.le
  linarith [show (lam_k - δ / 2) / δ = 2 * ((lam_k / 2) / δ) - (δ / 2) / δ by ring,
            show (b + δ / 2) / δ = b / δ + (δ / 2) / δ by ring,
            show (3 * b) / δ = 3 * (b / δ) by ring]

/-- Tail-block vertical integral bound `4 * π + 2 * log (3 * T / δ)` when the eigenvalue
separation satisfies both `δ / 2 ≤ d` and `lam_k / 4 ≤ d`. -/
theorem tail_block_segment_bound {a₀ lam_k δ d T : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₀_le : a₀ ≤ lam_k)
    (hδ : 0 < δ) (hδT : δ ≤ T) (hd1 : δ / 2 ≤ d) (hd2 : lam_k / 4 ≤ d) :
    (∫ t : ℝ in (-T)..T, Real.sqrt (a₀ ^ 2 + t ^ 2) / (d ^ 2 + t ^ 2)) ≤
      4 * Real.pi + 2 * Real.log (3 * T / δ) := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hd1
  have hT : 0 ≤ T := hδ.le.trans hδT
  have hbase := integral_sqrt_sq_add_sq_div_sq_add_sq_le (x₀ := a₀) hd hT
  have hfirst : Real.pi * |a₀| / d ≤ 4 * Real.pi := by
    rw [abs_of_nonneg ha₀, div_le_iff₀ hd]
    nlinarith [Real.pi_pos]
  have hratio_le : (T ^ 2 + d ^ 2) / d ^ 2 ≤ (3 * T / δ) ^ 2 := by
    have hdiv_d : T ^ 2 / d ^ 2 ≤ T ^ 2 / (δ / 2) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg T) (by positivity)
        (pow_le_pow_left₀ (by positivity) hd1 2)
    have h1 : (T ^ 2 + d ^ 2) / d ^ 2 = T ^ 2 / d ^ 2 + 1 := by field_simp [hd.ne']
    have h2 : T ^ 2 / (δ / 2) ^ 2 + 1 ≤ (3 * T / δ) ^ 2 := by
      rw [show T ^ 2 / (δ / 2) ^ 2 + 1 = (4 * T ^ 2 + δ ^ 2) / δ ^ 2 by
            field_simp [hδ.ne']; ring,
          show (3 * T / δ) ^ 2 = 9 * T ^ 2 / δ ^ 2 by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith [pow_le_pow_left₀ hδ.le hδT 2, sq_nonneg T]
    linarith
  have hlog : Real.log ((T ^ 2 + d ^ 2) / d ^ 2) ≤ 2 * Real.log (3 * T / δ) := by
    calc
      Real.log ((T ^ 2 + d ^ 2) / d ^ 2)
          ≤ Real.log ((3 * T / δ) ^ 2) := Real.log_le_log (by positivity) hratio_le
      _ = 2 * Real.log (3 * T / δ) := by rw [Real.log_pow, Nat.cast_ofNat]
  linarith

private lemma hasDerivAt_log_add_sqrt_sq_add_sq {d : ℝ} (hd : 0 < d) (t : ℝ) :
    HasDerivAt (fun x ↦ Real.log (x + Real.sqrt (x ^ 2 + d ^ 2)))
      (1 / Real.sqrt (t ^ 2 + d ^ 2)) t := by
  have hsq_pos : 0 < t ^ 2 + d ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (t ^ 2 + d ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hsum_pos : 0 < t + Real.sqrt (t ^ 2 + d ^ 2) := by
    have habs : |t| < Real.sqrt (t ^ 2 + d ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith [sq_pos_of_pos hd])
    linarith [neg_abs_le t]
  have hinner : HasDerivAt (fun x ↦ x + Real.sqrt (x ^ 2 + d ^ 2))
      (1 + (2 * t ^ (2 - 1)) / (2 * Real.sqrt (t ^ 2 + d ^ 2))) t :=
    (hasDerivAt_id' t).add (((hasDerivAt_pow 2 t).add_const (d ^ 2)).sqrt hsq_pos.ne')
  refine (hinner.log hsum_pos.ne').congr_deriv ?_
  have hne : Real.sqrt (t ^ 2 + d ^ 2) ≠ 0 := hsqrt_pos.ne'
  have hsum_ne : t + Real.sqrt (t ^ 2 + d ^ 2) ≠ 0 := hsum_pos.ne'
  field_simp [hne, hsum_ne]; ring

/-- Inverse hyperbolic sine integral bound `∫_0^T 1 / √(t^2 + d^2) dt ≤ log (5 * T / (2 * d))`. -/
theorem integral_inv_sqrt_sq_add_sq_le {d T : ℝ} (hd : 0 < d) (hdT : d ≤ T) :
    (∫ t : ℝ in (0 : ℝ)..T, 1 / Real.sqrt (t ^ 2 + d ^ 2)) ≤ Real.log (5 * T / (2 * d)) := by
  have hT_pos : 0 < T := lt_of_lt_of_le hd hdT
  have hcont_F : ContinuousOn (fun x ↦ Real.log (x + Real.sqrt (x ^ 2 + d ^ 2))) (Icc 0 T) := by
    refine (by fun_prop : Continuous (fun x : ℝ ↦ x + Real.sqrt (x ^ 2 + d ^ 2))).continuousOn.log
      fun x hx ↦ ?_
    have : 0 < Real.sqrt (x ^ 2 + d ^ 2) := Real.sqrt_pos.mpr (by positivity)
    linarith [hx.1]
  have hderiv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun x ↦ Real.log (x + Real.sqrt (x ^ 2 + d ^ 2)))
        (1 / Real.sqrt (t ^ 2 + d ^ 2)) t :=
    fun t _ ↦ hasDerivAt_log_add_sqrt_sq_add_sq hd t
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / Real.sqrt (t ^ 2 + d ^ 2)) volume 0 T :=
    (by fun_prop (disch := intro t; exact (Real.sqrt_pos.mpr (by positivity)).ne') :
      Continuous _).intervalIntegrable 0 T
  rw [integral_eq_sub_of_hasDerivAt_of_le hT_pos.le hcont_F hderiv hint]
  have h0 : (0 : ℝ) + Real.sqrt (0 ^ 2 + d ^ 2) = d := by simp [Real.sqrt_sq hd.le]
  have hsqrtT_pos : 0 < Real.sqrt (T ^ 2 + d ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [h0, ← Real.log_div (by positivity) hd.ne']
  refine Real.log_le_log (by positivity) ?_
  have hsqrt_le : Real.sqrt (T ^ 2 + d ^ 2) ≤ Real.sqrt 2 * T := by
    calc
      Real.sqrt (T ^ 2 + d ^ 2) ≤ Real.sqrt (2 * T ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ hd.le hdT 2])
      _ = Real.sqrt 2 * T := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hT_pos.le]
  have hnum : T + Real.sqrt (T ^ 2 + d ^ 2) ≤ 5 * T / 2 := by
    nlinarith [Real.sqrt_two_lt_three_halves]
  calc
    (T + Real.sqrt (T ^ 2 + d ^ 2)) / d ≤ (5 * T / 2) / d :=
      div_le_div_of_nonneg_right hnum hd.le
    _ = 5 * T / (2 * d) := by ring

/-- Cross-term vertical integral bound `16 * log (5 * T / δ)` for the off-diagonal
spectral block. -/
theorem cross_segment_integral_bound {a₀ δ b T : ℝ}
    (ha₀ : 0 ≤ a₀) (hδ : 0 < δ) (hδT : δ ≤ 2 * T) (hb_ge : δ / 2 ≤ b) (ha₀_le : a₀ ≤ 3 * b) :
    4 * (∫ t : ℝ in (0 : ℝ)..T,
        (a₀ + t) / Real.sqrt ((t ^ 2 + (δ / 2) ^ 2) * (t ^ 2 + b ^ 2))) ≤
      16 * Real.log (5 * T / δ) := by
  set d := δ / 2
  have hd : 0 < d := by positivity
  have hdT : d ≤ T := by simp only [d]; linarith
  have hT : 0 ≤ T := hd.le.trans hdT
  have hb_pos : 0 < b := lt_of_lt_of_le hd hb_ge
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ (a₀ + t) / Real.sqrt ((t ^ 2 + d ^ 2) * (t ^ 2 + b ^ 2))) volume 0 T :=
    (by fun_prop (disch := intro t; exact (Real.sqrt_pos.mpr (by positivity)).ne') :
      Continuous _).intervalIntegrable 0 T
  have hint_part1 : IntervalIntegrable
      (fun t : ℝ ↦ 3 * (1 / Real.sqrt (t ^ 2 + d ^ 2))) volume 0 T :=
    (by fun_prop (disch := intro t; exact (Real.sqrt_pos.mpr (by positivity)).ne') :
      Continuous _).intervalIntegrable 0 T
  have hint_part2 : IntervalIntegrable
      (fun t : ℝ ↦ (1 / 2 : ℝ) * ((2 * t) / (t ^ 2 + d ^ 2))) volume 0 T :=
    (by fun_prop (disch := intro t; positivity) : Continuous _).intervalIntegrable 0 T
  have hmono : (∫ t : ℝ in (0 : ℝ)..T,
        (a₀ + t) / Real.sqrt ((t ^ 2 + d ^ 2) * (t ^ 2 + b ^ 2))) ≤
      ∫ t : ℝ in (0 : ℝ)..T,
        (3 * (1 / Real.sqrt (t ^ 2 + d ^ 2)) + (1 / 2 : ℝ) * ((2 * t) / (t ^ 2 + d ^ 2))) := by
    refine integral_mono_on hT hint_lhs (hint_part1.add hint_part2) fun t ht ↦ ?_
    have hsqrt_b : b ≤ Real.sqrt (t ^ 2 + b ^ 2) := by
      calc
        b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb_pos.le).symm
        _ ≤ Real.sqrt (t ^ 2 + b ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
    have hsqrt_d : t ^ 2 + d ^ 2 ≤ Real.sqrt ((t ^ 2 + d ^ 2) * (t ^ 2 + b ^ 2)) := by
      calc
        t ^ 2 + d ^ 2 = Real.sqrt ((t ^ 2 + d ^ 2) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((t ^ 2 + d ^ 2) * (t ^ 2 + b ^ 2)) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t, pow_le_pow_left₀ hd.le hb_ge 2])
    have hp1 : a₀ / Real.sqrt ((t ^ 2 + d ^ 2) * (t ^ 2 + b ^ 2)) ≤
        3 * (1 / Real.sqrt (t ^ 2 + d ^ 2)) := by
      rw [Real.sqrt_mul (by positivity)]
      calc
        a₀ / (Real.sqrt (t ^ 2 + d ^ 2) * Real.sqrt (t ^ 2 + b ^ 2))
            ≤ a₀ / (Real.sqrt (t ^ 2 + d ^ 2) * b) :=
              div_le_div_of_nonneg_left ha₀
                (mul_pos (Real.sqrt_pos.mpr (by positivity)) hb_pos)
                (mul_le_mul_of_nonneg_left hsqrt_b (Real.sqrt_nonneg _))
        _ ≤ (3 * b) / (Real.sqrt (t ^ 2 + d ^ 2) * b) :=
              div_le_div_of_nonneg_right ha₀_le (by positivity)
        _ = 3 * (1 / Real.sqrt (t ^ 2 + d ^ 2)) := by field_simp [hb_pos.ne']
    have hp2 : t / Real.sqrt ((t ^ 2 + d ^ 2) * (t ^ 2 + b ^ 2)) ≤
        (1 / 2 : ℝ) * ((2 * t) / (t ^ 2 + d ^ 2)) := by
      calc
        t / Real.sqrt ((t ^ 2 + d ^ 2) * (t ^ 2 + b ^ 2))
            ≤ t / (t ^ 2 + d ^ 2) := div_le_div_of_nonneg_left ht.1 (by positivity) hsqrt_d
        _ = (1 / 2 : ℝ) * ((2 * t) / (t ^ 2 + d ^ 2)) := by ring
    rw [add_div]
    exact add_le_add hp1 hp2
  rw [integral_add hint_part1 hint_part2, integral_const_mul, integral_const_mul,
      integral_two_mul_div_sq_add_const_eq (sq_pos_of_pos hd) hT] at hmono
  have hi1 := integral_inv_sqrt_sq_add_sq_le hd hdT
  rw [show 5 * T / (2 * d) = 5 * T / δ by simp only [d]; ring] at hi1
  have hratio_le : (T ^ 2 + d ^ 2) / d ^ 2 ≤ (5 * T / δ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hrhs : (5 * T / δ) ^ 2 * d ^ 2 = 25 * T ^ 2 / 4 := by
      simp only [d]; field_simp [hδ.ne']; ring
    rw [hrhs]; simp only [d]; nlinarith
  have hlog2 : (1 / 2 : ℝ) * Real.log ((T ^ 2 + d ^ 2) / d ^ 2) ≤ Real.log (5 * T / δ) := by
    have h := Real.log_le_log (by positivity) hratio_le
    rw [Real.log_pow, Nat.cast_ofNat] at h
    linarith
  linarith

/-- Cross-term vertical integral bound with factor `18 * log (5 * T / δ)`. -/
theorem cross_segment_integral_bound_eighteen {a₀ δ b T : ℝ}
    (ha₀ : 0 ≤ a₀) (hδ : 0 < δ) (hδT : δ ≤ 2 * T) (hb_ge : δ / 2 ≤ b) (ha₀_le : a₀ ≤ 3 * b) :
    4 * (∫ t : ℝ in (0 : ℝ)..T,
        (a₀ + t) / Real.sqrt ((t ^ 2 + (δ / 2) ^ 2) * (t ^ 2 + b ^ 2))) ≤
      18 * Real.log (5 * T / δ) := by
  have h16 := cross_segment_integral_bound ha₀ hδ hδT hb_ge ha₀_le
  have h5_ge : 1 ≤ 5 * T / δ := (le_div_iff₀ hδ).mpr (by linarith)
  linarith [Real.log_nonneg h5_ge]

/-! ### Numeric Consolidations for Interaction-Dependent Bounds -/

/-- Numeric consolidation for the three-block left vertical integral when `s ≥ 1`. -/
theorem lemma_M1_numeric_large_s {s : ℝ} (hs : 1 ≤ s) :
    4 * Real.pi + 2 * Real.log (6 * s) + 16 * Real.log (10 * s) ≤
      (20 + 4 * Real.pi / Real.log 10) * Real.log (10 * s) := by
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog_6_le_10 : Real.log (6 * s) ≤ Real.log (10 * s) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog10_le : Real.log 10 ≤ Real.log (10 * s) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog10s_pos : 0 < Real.log (10 * s) := lt_of_lt_of_le hlog10_pos hlog10_le
  have hpi_term : 4 * Real.pi ≤ (4 * Real.pi / Real.log 10) * Real.log (10 * s) := by
    calc
      4 * Real.pi = (4 * Real.pi / Real.log 10) * Real.log 10 := by
        field_simp [hlog10_pos.ne']
      _ ≤ (4 * Real.pi / Real.log 10) * Real.log (10 * s) :=
        mul_le_mul_of_nonneg_left hlog10_le (by positivity)
  nlinarith

/-- Numeric consolidation for the non-interaction fallback on `1 / 2 ≤ s ≤ 1`. -/
theorem lemma_M1_numeric_small_s {s : ℝ} (hs1 : 1 / 2 ≤ s) (hs2 : s ≤ 1) :
    2 * Real.pi * (s - 1 / 2) + 4 * Real.log (6 * s) ≤
      (20 + 4 * Real.pi / Real.log 10) * Real.log (10 * s) := by
  have hpi_hi : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog5_lo : 1.6094379123 < Real.log 5 := Real.log_five_gt_d9
  have hlog5_le : Real.log 5 ≤ Real.log (10 * s) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog_6_le_10 : Real.log (6 * s) ≤ Real.log (10 * s) :=
    Real.log_le_log (by linarith) (by linarith)
  have hnonneg : 0 ≤ (4 * Real.pi / Real.log 10) * Real.log (10 * s) := by
    have : 0 < Real.log (10 * s) := by linarith
    positivity
  nlinarith

/-- Numeric consolidation for the symmetric interaction-dependent half-contour (`s ≥ 1 / 2`). -/
theorem symm_interaction_contour_numeric_bound {s : ℝ} (hs : 1 / 2 ≤ s) :
    ((20 + 4 * Real.pi / Real.log 10) * Real.log (10 * s) +
        (2 * Real.sqrt 2 + 2 * Real.pi + 4 * Real.log 6)) / (2 * Real.pi) ≤
      6 * Real.log (10 * s) := by
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h2pi_pos : 0 < 2 * Real.pi := by linarith
  have hlog2_lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog3_hi : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
  have hlog5_lo : 1.6094379123 < Real.log 5 := Real.log_five_gt_d9
  have hlog6_hi : Real.log 6 < 1.7918 := by rw [log_six_eq_add]; linarith
  have hlog10_lo : 2.3025 < Real.log 10 := by rw [Real.log_ten_eq]; linarith
  have hsqrt2_hi : Real.sqrt 2 < 1.4143 := sqrt_two_lt_14143
  have hlog5_le : Real.log 5 ≤ Real.log (10 * s) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog10s_pos : 0 < Real.log (10 * s) := by linarith
  have hdiv_pi : 4 * Real.pi / Real.log 10 ≤ 5.46 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [div_le_iff₀ h2pi_pos]
  nlinarith

/-- Numeric consolidation for the PSD interaction-dependent contour when `3 / 2 ≤ s`. -/
theorem psd_interaction_contour_numeric_large_s {s : ℝ} (hs : 3 / 2 ≤ s) :
    (4 * Real.pi + 2 * Real.log (6 * s) + 16 * Real.log (10 * s) +
        2 * Real.sqrt 2 + 2 * Real.sqrt 2 * Real.pi) / (2 * Real.pi) ≤
      6 * Real.log (6 * s) := by
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h2pi_pos : 0 < 2 * Real.pi := by linarith
  have hlog3_lo : 1.0986122885 < Real.log 3 := Real.log_three_gt_d9
  have hlog5_hi : Real.log 5 < 1.6094379126 := Real.log_five_lt_d9
  have hsqrt2_hi : Real.sqrt 2 < 1.4143 := sqrt_two_lt_14143
  have h6s_pos : 0 < 6 * s := by linarith
  have hlog10s : Real.log (10 * s) = Real.log 5 - Real.log 3 + Real.log (6 * s) := by
    rw [show 10 * s = (5 / 3 : ℝ) * (6 * s) by ring, Real.log_mul (by norm_num) h6s_pos.ne',
        Real.log_div (by norm_num) (by norm_num)]
  have hlog9_le : 2 * Real.log 3 ≤ Real.log (6 * s) := by
    have h := Real.log_le_log (by norm_num) (by linarith : (3 : ℝ) ^ 2 ≤ 6 * s)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  rw [div_le_iff₀ h2pi_pos, hlog10s]
  nlinarith

/-- Numeric consolidation `3 * (log (6 * s) + s) ≤ 6 * log (6 * s)` on `1 / 2 ≤ s ≤ 2`. -/
theorem psd_interaction_contour_numeric_small_s {s : ℝ} (hs1 : 1 / 2 ≤ s) (hs2 : s ≤ 2) :
    3 * (Real.log (6 * s) + s) ≤ 6 * Real.log (6 * s) := by
  have hlog2_lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog3_lo : 1.0986122885 < Real.log 3 := Real.log_three_gt_d9
  suffices hs_le : s ≤ Real.log (6 * s) by linarith
  rcases le_total s 1 with hs_one | hs_one
  · linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ 6 * s)]
  · rcases le_total s (3 / 2) with hs_32 | hs_32
    · have h := Real.log_le_log (by norm_num : (0 : ℝ) < 6) (by linarith : (6 : ℝ) ≤ 6 * s)
      rw [log_six_eq_add] at h; linarith
    · have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3 ^ 2)
        (by linarith : (3 : ℝ) ^ 2 ≤ 6 * s)
      rw [Real.log_pow, Nat.cast_ofNat] at h; linarith

end Papers.arxiv_2510_25670
