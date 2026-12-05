module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On the Orthorecursive
   Expansion of Unity", arXiv:2505.09645, https://arxiv.org/abs/2505.09645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2505_09645.AltDigammaDefs

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Vertical Asymptotics, Real/Left-Half-Plane Zero-Freeness, and Wall Estimates for `D_∞(z)`

This module formalizes Sections 3.1–3.4 and the vertical-wall positivity/negativity estimates
for Sections 3.5–3.7 of Benoit Cloitre's *On the Orthorecursive Expansion of Unity*
(`arXiv:2505.09645`), entirely within `namespace Papers.arxiv_2505_09645`:
1. Vertical strip asymptotic `D_∞(z) = 1 / (2z) - 1 / (4z²) + O(‖z‖⁻³)`.
2. Absence of real zeros: `D_∞(x) < 0` for `x < 0` and
   `(-1)^p D_∞(x) > 0` for `x ∈ (p, p + 1)`.
3. Zero-free closed left half-plane `Re(z) ≤ 0`: `Im D_∞(z) < 0`
   for `Re(z) ≤ 0, Im(z) > 0`, `Im D_∞(z) > 0` for `Re(z) ≤ 0, Im(z) < 0`, hence
   `Im D_∞(z) ≠ 0` for `Im(z) ≠ 0` and `D_∞(z) ≠ 0` for `Re(z) ≤ 0` with `z ≠ 0`.
4. Vertical wall estimates along `Re(z) = 1`, `3/2`, `2`, `5/2` (`y > 0`).

## Main declarations

- `Papers.arxiv_2505_09645.altDigammaSeries_asymp_isBigO`: vertical strip `O(‖z‖⁻³)` asymptotic.
- `Papers.arxiv_2505_09645.altDigammaSeries_real_neg_of_lt_zero`,
  `altDigammaSeries_real_sign_Ioo`, `altDigammaSeries_ne_zero_of_im_eq_zero`: real-axis sign and
  zero-freeness.
- `Papers.arxiv_2505_09645.altDigammaSeries_im_lt_zero_of_re_le_zero`,
  `altDigammaSeries_im_gt_zero_of_re_le_zero`, `altDigammaSeries_im_ne_zero_of_re_le_zero`,
  `altDigammaSeries_ne_zero_of_re_le_zero`: zero-freeness on `Re(z) ≤ 0`.
- `Papers.arxiv_2505_09645.altDigammaSeries_one_add_mul_I_re_pos`,
  `altDigammaSeries_one_add_mul_I_im_neg`, `altDigammaSeries_one_add_mul_I_ne_zero`,
  `altDigammaSeries_three_halves_add_mul_I_im_neg`, `altDigammaSeries_two_add_mul_I_im_neg`,
  `altDigammaSeries_five_halves_add_mul_I_im_neg`: vertical wall estimates.

## Source correspondence

- Section 3.1: `altDigammaSeries_asymp_isBigO`.
- Section 3.3: `altDigammaSeries_real_neg_of_lt_zero`,
  `altDigammaSeries_real_sign_Ioo`, `altDigammaSeries_ne_zero_of_im_eq_zero`.
- Section 3.4: `altDigammaSeries_im_lt_zero_of_re_le_zero`,
  `altDigammaSeries_im_gt_zero_of_re_le_zero`, `altDigammaSeries_im_ne_zero_of_re_le_zero`,
  `altDigammaSeries_ne_zero_of_re_le_zero`.
- Sections 3.5–3.7:
  `altDigammaSeries_one_add_mul_I_re_pos`, `altDigammaSeries_one_add_mul_I_im_neg`,
  `altDigammaSeries_one_add_mul_I_ne_zero`, `altDigammaSeries_three_halves_add_mul_I_im_neg`,
  `altDigammaSeries_two_add_mul_I_im_neg`, `altDigammaSeries_five_halves_add_mul_I_im_neg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Real Set Topology intervalIntegral
open scoped ComplexConjugate

namespace Papers.arxiv_2505_09645

/-! ### 1. Leibniz alternating-sum bounds -/

private theorem alternating_sum_even_nonneg {a : ℕ → ℝ} (ha_anti : Antitone a) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, pow_mul, neg_one_sq,
      one_pow, one_mul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    linarith [ha_anti (by omega : 2 * m ≤ 2 * m + 1)]

private theorem alternating_sum_nonneg {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nonneg : ∀ k, 0 ≤ a k) (N : ℕ) :
    0 ≤ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k := by
  rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
  · rw [show N = 2 * (N / 2) by omega]; exact alternating_sum_even_nonneg ha_anti (N / 2)
  · rw [show N = 2 * (N / 2) + 1 by omega, Finset.sum_range_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
    linarith [alternating_sum_even_nonneg ha_anti (N / 2), ha_nonneg (2 * (N / 2))]

private theorem alternating_sum_le_first {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nonneg : ∀ k, 0 ≤ a k) (N : ℕ) :
    ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k ≤ a 0 := by
  cases N with
  | zero => simp [ha_nonneg 0]
  | succ M =>
    rw [Finset.sum_range_succ']; simp only [pow_zero, one_mul]
    have hshift : (∑ j ∈ Finset.range M, (-1 : ℝ) ^ (j + 1) * a (j + 1)) =
        -∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * a (j + 1) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    rw [hshift]
    linarith [alternating_sum_nonneg (fun _ _ hij ↦ ha_anti (Nat.add_le_add_right hij 1))
      (fun j ↦ ha_nonneg (j + 1)) M]

private theorem alternating_sum_ge_sub_two {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nonneg : ∀ k, 0 ≤ a k) {N : ℕ} (hN : 2 ≤ N) :
    a 0 - a 1 ≤ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul, zero_add, pow_one, neg_one_mul]
  have hshift : (∑ j ∈ Finset.range M, (-1 : ℝ) ^ (j + 1 + 1) * a (j + 1 + 1)) =
      ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * a (j + 2) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ, pow_succ]; ring
  rw [hshift]
  linarith [alternating_sum_nonneg (fun _ _ hij ↦ ha_anti (Nat.add_le_add_right hij 2))
    (fun j ↦ ha_nonneg (j + 2)) M]

private theorem le_lim_alternating_sum {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nonneg : ∀ k, 0 ≤ a k) {L : ℝ}
    (hL : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k) atTop (nhds L)) :
    a 0 - a 1 ≤ L :=
  ge_of_tendsto hL (Filter.eventually_atTop.mpr
    ⟨2, fun _ hN ↦ alternating_sum_ge_sub_two ha_anti ha_nonneg hN⟩)

private theorem antitone_inv_shift_sq {c y : ℝ} (hc : 0 < c) :
    Antitone (fun k : ℕ ↦ 1 / (((k : ℝ) + c) ^ 2 + y ^ 2)) := fun i j hij ↦ by
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  refine one_div_le_one_div_of_le (by positivity) ?_; nlinarith [Nat.cast_nonneg (α := ℝ) i]

/-! ### 2. Vertical strip asymptotic of `D_∞(z)` -/

private theorem sub_line_mem_slitPlane {z c : ℂ} (hz : z.im ≠ 0) (hc : c.im = 0) (t : ℝ) :
    z - 2 * (t : ℂ) - c ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa [hc] using hz))

private theorem sub_line_ne_zero {z c : ℂ} (hz : z.im ≠ 0) (hc : c.im = 0) (t : ℝ) :
    z - 2 * (t : ℂ) - c ≠ 0 :=
  Complex.slitPlane_ne_zero (sub_line_mem_slitPlane hz hc t)

private def pairedKernel (z : ℂ) (t : ℝ) : ℂ :=
  1 / (z - 2 * (t : ℂ)) - 1 / (z - 2 * (t : ℂ) - 1)

private def pairedKernelSecondDeriv (z : ℂ) (t : ℝ) : ℂ :=
  8 / (z - 2 * (t : ℂ)) ^ 3 - 8 / (z - 2 * (t : ℂ) - 1) ^ 3

private theorem continuous_pairedKernel {z : ℂ} (hz : z.im ≠ 0) : Continuous (pairedKernel z) :=
  (continuous_const.div (continuous_const.sub (continuous_const.mul continuous_ofReal))
    fun t ↦ by simpa using sub_line_ne_zero hz (c := 0) (by simp) t).sub
    (continuous_const.div ((continuous_const.sub (continuous_const.mul continuous_ofReal)).sub
      continuous_const) fun t ↦ sub_line_ne_zero hz (c := 1) (by simp) t)

private theorem continuous_pairedKernelSecondDeriv {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (pairedKernelSecondDeriv z) :=
  (continuous_const.div ((continuous_const.sub (continuous_const.mul continuous_ofReal)).pow 3)
    fun t ↦ pow_ne_zero 3 (by simpa using sub_line_ne_zero hz (c := 0) (by simp) t)).sub
    (continuous_const.div (((continuous_const.sub (continuous_const.mul continuous_ofReal)).sub
      continuous_const).pow 3) fun t ↦ pow_ne_zero 3 (sub_line_ne_zero hz (c := 1) (by simp) t))

private theorem intervalIntegrable_inv_line_rem {z c : ℂ} (hz : z.im ≠ 0) (hc : c.im = 0) (k : ℕ) :
    IntervalIntegrable
      (fun s : ℝ ↦ (z - 2 * (((k : ℝ) + s : ℝ) : ℂ) - c)⁻¹ -
        (((s ^ 2 - s) / 2 : ℝ) : ℂ) * (8 / (z - 2 * (((k : ℝ) + s : ℝ) : ℂ) - c) ^ 3))
      volume 0 1 := by
  have hw : Continuous (fun s : ℝ ↦ z - 2 * (((k : ℝ) + s : ℝ) : ℂ) - c) :=
    (continuous_const.sub (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)))).sub continuous_const
  exact ((hw.inv₀ fun s ↦ sub_line_ne_zero hz hc _).sub
    ((Complex.continuous_ofReal.comp (((continuous_id.pow 2).sub continuous_id).div_const 2)).mul
      (continuous_const.div (hw.pow 3) fun s ↦
        pow_ne_zero 3 (sub_line_ne_zero hz hc _)))).intervalIntegrable 0 1

private theorem eulerMaclaurin_inv_line {z c : ℂ} (hz : z.im ≠ 0) (hc : c.im = 0) (k : ℕ) :
    ∫ s : ℝ in (0 : ℝ)..1,
        ((z - 2 * (((k : ℝ) + s : ℝ) : ℂ) - c)⁻¹ -
          (((s ^ 2 - s) / 2 : ℝ) : ℂ) * (8 / (z - 2 * (((k : ℝ) + s : ℝ) : ℂ) - c) ^ 3)) =
      ((z - 2 * (k : ℂ) - c)⁻¹ + (z - 2 * ((k : ℂ) + 1) - c)⁻¹) / 2 := by
  let w : ℝ → ℂ := fun u ↦ z - 2 * (((k : ℝ) + u : ℝ) : ℂ) - c
  let F : ℝ → ℂ := fun s ↦
    (((s - 1 / 2 : ℝ) : ℂ) * (w s)⁻¹ - (((s ^ 2 - s) / 2 : ℝ) : ℂ) * (2 / (w s) ^ 2))
  have hw_ne (s : ℝ) : w s ≠ 0 := sub_line_ne_zero hz hc ((k : ℝ) + s)
  have hF (s : ℝ) (_ : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt F ((w s)⁻¹ - (((s ^ 2 - s) / 2 : ℝ) : ℂ) * (8 / (w s) ^ 3)) s := by
    have hw : HasDerivAt w (-2) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (((k : ℝ) + u : ℝ) : ℂ)) 1 s := by
        simpa using ((hasDerivAt_id s).const_add (k : ℝ)).ofReal_comp
      convert ((h1.const_mul (2 : ℂ)).const_sub z).sub_const c using 1; ring
    have hinv : HasDerivAt (fun u : ℝ ↦ (w u)⁻¹) (2 / (w s) ^ 2) s := by
      refine (hw.inv (hw_ne s)).congr_deriv ?_; field_simp [hw_ne s]
    have hinv2 : HasDerivAt (fun u : ℝ ↦ 2 / (w u) ^ 2) (8 / (w s) ^ 3) s := by
      refine (((hw.fun_pow 2).inv (pow_ne_zero 2 (hw_ne s))).const_mul (2 : ℂ)).congr_deriv ?_
      field_simp [hw_ne s]; ring
    have ha : HasDerivAt (fun u : ℝ ↦ (((u - 1 / 2 : ℝ) : ℂ))) 1 s := by
      simpa using ((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).ofReal_comp
    have hb : HasDerivAt (fun u : ℝ ↦ (((u ^ 2 - u) / 2 : ℝ) : ℂ)) (((s - 1 / 2 : ℝ) : ℂ)) s := by
      have hd : HasDerivAt (fun u : ℝ ↦ (u ^ 2 - u) / 2) (s - 1 / 2) s := by
        convert (((hasDerivAt_id s).fun_pow 2).fun_sub (hasDerivAt_id s)).div_const (2 : ℝ)
          using 1
        · rfl
        · simp [id_eq]; ring
      exact hd.ofReal_comp
    refine ((ha.mul hinv).fun_sub (hb.mul hinv2)).congr_deriv ?_; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (intervalIntegrable_inv_line_rem hz hc k)]
  dsimp only [F, w]; push_cast; rw [add_zero]; ring

private theorem eulerMaclaurin_unit_step {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    ∫ s : ℝ in (0 : ℝ)..1,
        (pairedKernel z ((k : ℝ) + s) -
          (((s ^ 2 - s) / 2 : ℝ) : ℂ) * pairedKernelSecondDeriv z ((k : ℝ) + s)) =
      (pairedKernel z (k : ℝ) + pairedKernel z ((k : ℝ) + 1)) / 2 := by
  have hsub :
      (∫ s : ℝ in (0 : ℝ)..1,
          (pairedKernel z ((k : ℝ) + s) -
            (((s ^ 2 - s) / 2 : ℝ) : ℂ) * pairedKernelSecondDeriv z ((k : ℝ) + s))) =
        (∫ s : ℝ in (0 : ℝ)..1,
            ((z - 2 * (((k : ℝ) + s : ℝ) : ℂ) - 0)⁻¹ -
              (((s ^ 2 - s) / 2 : ℝ) : ℂ) * (8 / (z - 2 * (((k : ℝ) + s : ℝ) : ℂ) - 0) ^ 3))) -
          ∫ s : ℝ in (0 : ℝ)..1,
            ((z - 2 * (((k : ℝ) + s : ℝ) : ℂ) - 1)⁻¹ -
              (((s ^ 2 - s) / 2 : ℝ) : ℂ) * (8 / (z - 2 * (((k : ℝ) + s : ℝ) : ℂ) - 1) ^ 3)) := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_inv_line_rem hz (c := 0) (by simp) k)
      (intervalIntegrable_inv_line_rem hz (c := 1) (by simp) k)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [pairedKernel, pairedKernelSecondDeriv]
    push_cast; simp only [sub_zero, one_div]; ring
  rw [hsub, eulerMaclaurin_inv_line hz (c := 0) (by simp) k,
    eulerMaclaurin_inv_line hz (c := 1) (by simp) k]
  dsimp only [pairedKernel]; push_cast; simp only [sub_zero, one_div]; ring

private theorem eulerMaclaurin_partial_sum {z : ℂ} (hz : z.im ≠ 0) (N : ℕ) :
    ∑ k ∈ Finset.range N, pairedKernel z (k : ℝ) =
      (pairedKernel z 0 - pairedKernel z (N : ℝ)) / 2 +
        (∫ t : ℝ in (0 : ℝ)..(N : ℝ), pairedKernel z t) -
        ∑ k ∈ Finset.range N,
          ∫ s : ℝ in (0 : ℝ)..1,
            (((s ^ 2 - s) / 2 : ℝ) : ℂ) * pairedKernelSecondDeriv z ((k : ℝ) + s) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    let f1 : ℝ → ℂ := fun s ↦ pairedKernel z ((N : ℝ) + s)
    let f2 : ℝ → ℂ := fun s ↦
      (((s ^ 2 - s) / 2 : ℝ) : ℂ) * pairedKernelSecondDeriv z ((N : ℝ) + s)
    have hf1 : IntervalIntegrable f1 volume 0 1 :=
      ((continuous_pairedKernel hz).comp (continuous_const.add continuous_id)).intervalIntegrable
        0 1
    have hf2 : IntervalIntegrable f2 volume 0 1 :=
      ((Complex.continuous_ofReal.comp (((continuous_id.pow 2).sub continuous_id).div_const 2)).mul
        ((continuous_pairedKernelSecondDeriv hz).comp
          (continuous_const.add continuous_id))).intervalIntegrable 0 1
    have hstep : (∫ s : ℝ in (0 : ℝ)..1, f1 s) - (∫ s : ℝ in (0 : ℝ)..1, f2 s) =
        (pairedKernel z (N : ℝ) + pairedKernel z ((N + 1 : ℕ) : ℝ)) / 2 := by
      rw [← intervalIntegral.integral_sub hf1 hf2]
      simpa [f1, f2, Nat.cast_add] using eulerMaclaurin_unit_step hz N
    have h1 : (∫ s : ℝ in (0 : ℝ)..1, f1 s) =
        ∫ t : ℝ in (N : ℝ)..((N + 1 : ℕ) : ℝ), pairedKernel z t := by
      dsimp only [f1]
      rw [intervalIntegral.integral_comp_add_left (f := pairedKernel z) (a := (0 : ℝ)) (b := 1)]
      push_cast; ring_nf
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((continuous_pairedKernel hz).intervalIntegrable 0 (N : ℝ))
      ((continuous_pairedKernel hz).intervalIntegrable (N : ℝ) ((N + 1 : ℕ) : ℝ))
    linear_combination -hstep + h1 + hadj

private theorem integral_pairedKernel_eq_log_diff {z : ℂ} (hz : z.im ≠ 0) (N : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..(N : ℝ), pairedKernel z t) =
      (1 / 2 : ℂ) *
        (Complex.log (z - 2 * (N : ℂ) - 1) - Complex.log (z - 2 * (N : ℂ)) -
          (Complex.log (z - 1) - Complex.log z)) := by
  let G : ℝ → ℂ := fun t ↦
    (1 / 2 : ℂ) * (Complex.log (z - 2 * (t : ℂ) - 1) - Complex.log (z - 2 * (t : ℂ)))
  have hG (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) (N : ℝ)) : HasDerivAt G (pairedKernel z t) t := by
    have hlin1 : HasDerivAt (fun u : ℝ ↦ z - 2 * (u : ℂ)) (-2) t := by
      simpa using (((hasDerivAt_id (t : ℂ)).const_mul (2 : ℂ)).const_sub z).comp_ofReal
    have hlin2 : HasDerivAt (fun u : ℝ ↦ z - 2 * (u : ℂ) - 1) (-2) t := by
      simpa using
        ((((hasDerivAt_id (t : ℂ)).const_mul (2 : ℂ)).const_sub z).sub_const (1 : ℂ)).comp_ofReal
    have hl1 := (Complex.hasDerivAt_log
      (by simpa using sub_line_mem_slitPlane hz (c := 0) (by simp) t)).comp t hlin1
    have hl2 := (Complex.hasDerivAt_log
      (sub_line_mem_slitPlane hz (c := 1) (by simp) t)).comp t hlin2
    refine ((hl2.fun_sub hl1).const_mul (1 / 2 : ℂ)).congr_deriv ?_
    dsimp only [Function.comp_apply, pairedKernel]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((continuous_pairedKernel hz).intervalIntegrable 0 (N : ℝ))]
  dsimp only [G]; simp only [ofReal_zero, mul_zero, sub_zero, ofReal_natCast]; ring

private theorem tendsto_log_diff_atTop {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun N : ℕ ↦ Complex.log (z - 2 * (N : ℂ) - 1) - Complex.log (z - 2 * (N : ℂ)))
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (g := fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) ?_ tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨M, hM⟩ := exists_nat_gt (‖z‖ + 1)
  refine Filter.eventually_atTop.mpr ⟨M + 1, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let γ : ℝ → ℂ := fun u ↦ z - 2 * (N : ℂ) - 1 + (u : ℂ)
  have hγ_norm (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (N : ℝ) ≤ ‖γ u‖ := by
    have htri := norm_sub_le_norm_add (2 * (N : ℂ)) (-(z - 1 + (u : ℂ)))
    rw [show 2 * (N : ℂ) + -(z - 1 + (u : ℂ)) = -γ u by dsimp [γ]; ring, norm_neg, norm_neg,
      norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at htri
    have hu1 : ‖z - 1 + (u : ℂ)‖ ≤ ‖z‖ + 1 + 1 := by
      calc ‖z - 1 + (u : ℂ)‖ ≤ ‖z - 1‖ + ‖(u : ℂ)‖ := norm_add_le _ _
        _ ≤ (‖z‖ + ‖(1 : ℂ)‖) + ‖(u : ℂ)‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖z‖ + 1 + 1 := by
          rw [norm_one, Complex.norm_real, Real.norm_of_nonneg hu.1]; linarith [hu.2]
    have hN1 : (M : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hd (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (Complex.log ∘ γ) ((γ u)⁻¹) (Icc (0 : ℝ) 1) u := by
    have hlin : HasDerivAt γ 1 u := by
      simpa [γ] using ((hasDerivAt_id (u : ℂ)).const_add (z - 2 * (N : ℂ) - 1)).comp_ofReal
    simpa using ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr
      (Or.inr (by simpa [γ] using hz)))).comp u hlin).hasDerivWithinAt
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun u hu ↦ by rw [norm_inv]; exact inv_anti₀ hNpos (hγ_norm u hu))
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have h1 : (Complex.log ∘ γ) 1 = Complex.log (z - 2 * (N : ℂ)) := by
    dsimp [Function.comp_apply, γ]; congr 1; ring
  have h0 : (Complex.log ∘ γ) 0 = Complex.log (z - 2 * (N : ℂ) - 1) := by
    dsimp [Function.comp_apply, γ]; congr 1; ring
  rw [h1, h0, Real.norm_eq_abs, abs_sub_comm, sub_zero, abs_one, mul_one, ← one_div] at hmv
  exact hmv

private theorem norm_pairedKernelSecondDeriv_le {z : ℂ} (hy : 2 ≤ |z.im|) (t : ℝ) :
    ‖pairedKernelSecondDeriv z t‖ ≤ 320 / ((z.re - 2 * t) ^ 2 + z.im ^ 2) ^ 2 := by
  let w : ℂ := z - 2 * (t : ℂ)
  have hw_ge2 : 2 ≤ ‖w‖ := by
    have : w.im = z.im := by simp [w]
    rw [← this] at hy; exact hy.trans (Complex.abs_im_le_norm w)
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw1 : w - 1 ≠ 0 := fun h ↦ by
    have := sub_eq_zero.mp h; rw [this, norm_one] at hw_ge2; linarith
  have hw1_ge : ‖w‖ / 2 ≤ ‖w - 1‖ := by
    have := norm_sub_norm_le w 1; rw [norm_one] at this; linarith
  have hnum : ‖8 * ((w - 1) ^ 3 - w ^ 3)‖ ≤ 40 * ‖w‖ ^ 2 := by
    rw [show 8 * ((w - 1) ^ 3 - w ^ 3) = -24 * w ^ 2 + 24 * w - 8 by ring]
    calc ‖-24 * w ^ 2 + 24 * w - 8‖ ≤ ‖-24 * w ^ 2 + 24 * w‖ + ‖(8 : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖-24 * w ^ 2‖ + ‖24 * w‖ + ‖(8 : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = 24 * ‖w‖ ^ 2 + 24 * ‖w‖ + 8 := by rw [norm_mul, norm_mul, norm_pow]; norm_num
      _ ≤ 40 * ‖w‖ ^ 2 := by nlinarith
  have hden : ‖w‖ ^ 6 / 8 ≤ ‖w ^ 3 * (w - 1) ^ 3‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    have := pow_le_pow_left₀ (by positivity) hw1_ge 3; nlinarith [pow_pos (by linarith : 0 < ‖w‖) 3]
  have hfrac : pairedKernelSecondDeriv z t =
      (8 * ((w - 1) ^ 3 - w ^ 3)) / (w ^ 3 * (w - 1) ^ 3) := by
    dsimp only [pairedKernelSecondDeriv]
    change 8 / w ^ 3 - 8 / (w - 1) ^ 3 = _; field_simp [hw0, hw1]
  have hw_sq : ‖w‖ ^ 2 = (z.re - 2 * t) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; ring
  rw [hfrac, norm_div]
  calc ‖8 * ((w - 1) ^ 3 - w ^ 3)‖ / ‖w ^ 3 * (w - 1) ^ 3‖
      ≤ (40 * ‖w‖ ^ 2) / (‖w‖ ^ 6 / 8) := div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 320 / ((z.re - 2 * t) ^ 2 + z.im ^ 2) ^ 2 := by
      rw [← hw_sq]; field_simp [norm_ne_zero_iff.mpr hw0]; norm_num

private theorem integral_inv_quad_sq_le (x y : ℝ) (hy : y ≠ 0) (N : ℕ) :
    ∫ t : ℝ in (0 : ℝ)..(N : ℝ), 1 / ((x - 2 * t) ^ 2 + y ^ 2) ^ 2 ≤ 4 / |y| ^ 3 := by
  let ay : ℝ := |y|
  have hay : 0 < ay := abs_pos.mpr hy
  let Φ : ℝ → ℝ := fun t ↦
    (2 * t - x) / (4 * ay ^ 2 * ((2 * t - x) ^ 2 + ay ^ 2)) +
      Real.arctan ((2 * t - x) / ay) / (4 * ay ^ 3)
  have hΦ (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) (N : ℝ)) :
      HasDerivAt Φ (1 / ((x - 2 * t) ^ 2 + y ^ 2) ^ 2) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u - x) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const x
    have hq : HasDerivAt (fun u : ℝ ↦ (2 * u - x) ^ 2 + ay ^ 2) (4 * (2 * t - x)) t := by
      convert ((hlin.fun_pow 2).add_const (ay ^ 2)) using 1; ring
    have hq_ne : (2 * t - x) ^ 2 + ay ^ 2 ≠ 0 := by positivity
    refine ((hlin.div (hq.const_mul (4 * ay ^ 2))
      (by positivity : 4 * ay ^ 2 * ((2 * t - x) ^ 2 + ay ^ 2) ≠ 0)).add
      (((Real.hasDerivAt_arctan ((2 * t - x) / ay)).comp t
        (hlin.div_const ay)).div_const (4 * ay ^ 3))).congr_deriv ?_
    have hden1 : 1 + ((2 * t - x) / ay) ^ 2 = ((2 * t - x) ^ 2 + ay ^ 2) / ay ^ 2 := by
      field_simp [hay.ne']; ring
    rw [hden1, ← sq_abs y, show (x - 2 * t) ^ 2 = (2 * t - x) ^ 2 by ring]
    field_simp [hay.ne', hq_ne]; ring
  have hcont : Continuous (fun t : ℝ ↦ 1 / ((x - 2 * t) ^ 2 + y ^ 2) ^ 2) :=
    continuous_const.div ((((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).add
      continuous_const).pow 2) fun t ↦ by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ (hcont.intervalIntegrable 0 (N : ℝ))]
  have hΦ_bound (t : ℝ) : |Φ t| ≤ 2 / ay ^ 3 := by
    dsimp only [Φ]
    have h1 : |(2 * t - x) / (4 * ay ^ 2 * ((2 * t - x) ^ 2 + ay ^ 2))| ≤ 1 / (4 * ay ^ 3) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * ay ^ 2 * ((2 * t - x) ^ 2 + ay ^ 2)),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have habs : |2 * t - x| * ay ≤ (2 * t - x) ^ 2 + ay ^ 2 := by
        nlinarith [sq_nonneg (|2 * t - x| - ay), sq_abs (2 * t - x)]
      nlinarith [sq_pos_of_pos hay]
    have h2 : |Real.arctan ((2 * t - x) / ay) / (4 * ay ^ 3)| ≤ 1 / (2 * ay ^ 3) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * ay ^ 3),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have harc : |Real.arctan ((2 * t - x) / ay)| ≤ 2 := abs_le.mpr
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((2 * t - x) / ay), Real.pi_le_four],
         by linarith [Real.arctan_lt_pi_div_two ((2 * t - x) / ay), Real.pi_le_four]⟩
      nlinarith [pow_pos hay 3]
    calc |((2 * t - x) / (4 * ay ^ 2 * ((2 * t - x) ^ 2 + ay ^ 2))) +
            Real.arctan ((2 * t - x) / ay) / (4 * ay ^ 3)|
        ≤ |(2 * t - x) / (4 * ay ^ 2 * ((2 * t - x) ^ 2 + ay ^ 2))| +
            |Real.arctan ((2 * t - x) / ay) / (4 * ay ^ 3)| := abs_add_le _ _
      _ ≤ 1 / (4 * ay ^ 3) + 1 / (2 * ay ^ 3) := add_le_add h1 h2
      _ = (3 / 4) * (1 / ay ^ 3) := by ring
      _ ≤ 2 * (1 / ay ^ 3) := by gcongr; norm_num
      _ = 2 / ay ^ 3 := by ring
  linarith [(abs_le.mp (hΦ_bound (N : ℝ))).2, (abs_le.mp (hΦ_bound 0)).1,
    show 2 / ay ^ 3 + 2 / ay ^ 3 = 4 / |y| ^ 3 by dsimp [ay]; ring]

private theorem norm_lead_expansion_err_le {z : ℂ} (hzim : z.im ≠ 0) (hz : 2 ≤ ‖z‖) :
    ‖pairedKernel z 0 / 2 - (1 / 2 : ℂ) * (Complex.log (z - 1) - Complex.log z) -
        (1 / (2 * z) - 1 / (4 * z ^ 2))‖ ≤ 2 / ‖z‖ ^ 3 := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hz1 : z - 1 ≠ 0 := fun h ↦ by
    have := sub_eq_zero.mp h; rw [this, norm_one] at hz; linarith
  let f1 : ℝ → ℂ := fun u ↦ 1 / (z - 1 + (u : ℂ))
  let f2 : ℝ → ℂ := fun u ↦ 1 / z + ((1 - u : ℝ) : ℂ) / z ^ 2
  have hf1_int : IntervalIntegrable f1 volume 0 1 :=
    (continuous_const.div (continuous_const.add continuous_ofReal) fun u h ↦
      hzim (by simpa using congrArg Complex.im h)).intervalIntegrable 0 1
  have hf2_int : IntervalIntegrable f2 volume 0 1 :=
    (continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).div_const
        _)).intervalIntegrable 0 1
  have hlog : Complex.log z - Complex.log (z - 1) = ∫ u : ℝ in (0 : ℝ)..1, f1 u := by
    have hd (u : ℝ) (_ : u ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ ↦ Complex.log (z - 1 + (s : ℂ))) (f1 u) u := by
      have hslit : z - 1 + (u : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hzim))
      have hlin : HasDerivAt (fun s : ℝ ↦ z - 1 + (s : ℂ)) 1 u := by
        simpa using ((hasDerivAt_id (u : ℂ)).const_add (z - 1)).comp_ofReal
      refine ((Complex.hasDerivAt_log hslit).comp u hlin).congr_deriv ?_
      simp [f1, one_div]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hf1_int]; simp
  have hpoly : 1 / z + 1 / (2 * z ^ 2) = ∫ u : ℝ in (0 : ℝ)..1, f2 u := by
    have hd (u : ℝ) (_ : u ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ ↦ (s : ℂ) / z - (((1 - s) ^ 2 / 2 : ℝ) : ℂ) / z ^ 2) (f2 u) u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) / z) (1 / z) u := by
        simpa using (hasDerivAt_id (u : ℂ)).comp_ofReal.div_const z
      have hl : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hr : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2) (-(1 - u)) u := by
        convert ((hl.fun_pow 2).div_const (2 : ℝ)) using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ (((1 - s) ^ 2 / 2 : ℝ) : ℂ) / z ^ 2)
          (-(((1 - u : ℝ) : ℂ) / z ^ 2)) u := by
        convert hr.ofReal_comp.div_const (z ^ 2) using 1; push_cast; ring
      convert h1.fun_sub h2 using 1; dsimp only [f2]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hf2_int]; simp; ring
  have hlog_err :
      ‖(1 / 2 : ℂ) * (Complex.log z - Complex.log (z - 1)) -
          (1 / (2 * z) + 1 / (4 * z ^ 2))‖ ≤ 1 / ‖z‖ ^ 3 := by
    have heq : (1 / 2 : ℂ) * (Complex.log z - Complex.log (z - 1)) -
        (1 / (2 * z) + 1 / (4 * z ^ 2)) =
        (1 / 2 : ℂ) *
          ∫ u : ℝ in (0 : ℝ)..1,
            (((1 - u : ℝ) : ℂ) ^ 2 / (z ^ 2 * (z - 1 + (u : ℂ)))) := by
      rw [show 1 / (2 * z) + 1 / (4 * z ^ 2) = (1 / 2 : ℂ) * (1 / z + 1 / (2 * z ^ 2)) by ring,
        ← mul_sub, hlog, hpoly, ← intervalIntegral.integral_sub hf1_int hf2_int]
      congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [f1, f2]
      have hu_ne : z - 1 + (u : ℂ) ≠ 0 := fun h ↦ hzim (by simpa using congrArg Complex.im h)
      field_simp [hz0, hu_ne]; push_cast; ring
    rw [heq, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hb : ‖∫ u : ℝ in (0 : ℝ)..1,
        (((1 - u : ℝ) : ℂ) ^ 2 / (z ^ 2 * (z - 1 + (u : ℂ))))‖ ≤ 2 / ‖z‖ ^ 3 := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / ‖z‖ ^ 3)
        fun u hu ↦ ?_).trans (by simp)
      rw [uIoc_of_le zero_le_one] at hu
      rw [norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
      have hu1 : (1 - u) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      have hzu : ‖z‖ / 2 ≤ ‖z - 1 + (u : ℂ)‖ := by
        have h1 : ‖z - 1 + (u : ℂ)‖ ≥ ‖z‖ - ‖(1 : ℂ) - (u : ℂ)‖ := by
          have := norm_sub_norm_le z (1 - (u : ℂ)); convert this using 2; ring
        have h2 : ‖(1 : ℂ) - (u : ℂ)‖ = 1 - u := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
        linarith [hu.1]
      have hden : ‖z‖ ^ 3 / 2 ≤ ‖z‖ ^ 2 * ‖z - 1 + (u : ℂ)‖ := by
        nlinarith [sq_pos_of_pos (by linarith : 0 < ‖z‖)]
      calc (1 - u) ^ 2 / (‖z‖ ^ 2 * ‖z - 1 + (u : ℂ)‖)
          ≤ 1 / (‖z‖ ^ 3 / 2) := div_le_div₀ zero_le_one hu1 (by positivity) hden
        _ = 2 / ‖z‖ ^ 3 := by ring
    calc 1 / 2 * ‖∫ u : ℝ in (0 : ℝ)..1, (((1 - u : ℝ) : ℂ) ^ 2 / (z ^ 2 * (z - 1 + (u : ℂ))))‖
        ≤ 1 / 2 * (2 / ‖z‖ ^ 3) := by gcongr
      _ = 1 / ‖z‖ ^ 3 := by ring
  have hpk_err : ‖pairedKernel z 0 / 2 + 1 / (2 * z ^ 2)‖ ≤ 1 / ‖z‖ ^ 3 := by
    have heq : pairedKernel z 0 / 2 + 1 / (2 * z ^ 2) = -1 / (2 * z ^ 2 * (z - 1)) := by
      dsimp [pairedKernel]; simp only [mul_zero, sub_zero]; field_simp [hz0, hz1]; ring
    rw [heq, norm_div, norm_neg, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
    have hz1_ge : ‖z‖ / 2 ≤ ‖z - 1‖ := by
      have := norm_sub_norm_le z 1; rw [norm_one] at this; linarith
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [sq_pos_of_pos (by linarith : 0 < ‖z‖)])
  rw [show pairedKernel z 0 / 2 - (1 / 2 : ℂ) * (Complex.log (z - 1) - Complex.log z) -
      (1 / (2 * z) - 1 / (4 * z ^ 2)) =
    ((1 / 2 : ℂ) * (Complex.log z - Complex.log (z - 1)) - (1 / (2 * z) + 1 / (4 * z ^ 2))) +
      (pairedKernel z 0 / 2 + 1 / (2 * z ^ 2)) by ring,
    show 2 / ‖z‖ ^ 3 = 1 / ‖z‖ ^ 3 + 1 / ‖z‖ ^ 3 by ring]
  exact (norm_add_le _ _).trans (add_le_add hlog_err hpk_err)

private theorem norm_altDigammaSeries_sub_lead_le {z : ℂ} (hy : 2 ≤ |z.im|) (hz : 2 ≤ ‖z‖) :
    ‖altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2))‖ ≤
      160 / |z.im| ^ 3 + 2 / ‖z‖ ^ 3 := by
  have hzim : z.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at hy; linarith
  have hnat : ∀ n : ℕ, z ≠ (n : ℂ) := fun n h ↦ hzim (by rw [h]; simp)
  have hrem (N : ℕ) :
      ‖(∑ k ∈ Finset.range N, pairedKernel z (k : ℝ)) -
          ((pairedKernel z 0 - pairedKernel z (N : ℝ)) / 2 +
            (1 / 2 : ℂ) * (Complex.log (z - 2 * (N : ℂ) - 1) - Complex.log (z - 2 * (N : ℂ)) -
              (Complex.log (z - 1) - Complex.log z)))‖ ≤ 160 / |z.im| ^ 3 := by
    rw [eulerMaclaurin_partial_sum hzim N, integral_pairedKernel_eq_log_diff hzim N,
      sub_sub_cancel_left, norm_neg]
    let g : ℝ → ℝ := fun t ↦ 40 / ((z.re - 2 * t) ^ 2 + z.im ^ 2) ^ 2
    have hg_cont : Continuous g := continuous_const.div
      ((((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).add
        continuous_const).pow 2) fun t ↦ by positivity
    calc ‖∑ k ∈ Finset.range N,
            ∫ s : ℝ in (0 : ℝ)..1,
              (((s ^ 2 - s) / 2 : ℝ) : ℂ) * pairedKernelSecondDeriv z ((k : ℝ) + s)‖
        ≤ ∑ k ∈ Finset.range N,
            ‖∫ s : ℝ in (0 : ℝ)..1,
              (((s ^ 2 - s) / 2 : ℝ) : ℂ) * pairedKernelSecondDeriv z ((k : ℝ) + s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, ∫ s : ℝ in (0 : ℝ)..1, g ((k : ℝ) + s) := by
          refine Finset.sum_le_sum fun k _ ↦ intervalIntegral.norm_integral_le_of_norm_le
            zero_le_one (Filter.Eventually.of_forall fun s hs ↦ ?_)
            ((hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 1)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hs_bound : |(s ^ 2 - s) / 2| ≤ 1 / 8 := by
            rw [abs_div, abs_two, abs_of_nonpos (by nlinarith [hs.1, hs.2])]
            nlinarith [sq_nonneg (s - 1 / 2)]
          calc |(s ^ 2 - s) / 2| * ‖pairedKernelSecondDeriv z ((k : ℝ) + s)‖
              ≤ (1 / 8) * (320 / ((z.re - 2 * ((k : ℝ) + s)) ^ 2 + z.im ^ 2) ^ 2) :=
                mul_le_mul hs_bound (norm_pairedKernelSecondDeriv_le hy _) (norm_nonneg _)
                  (by norm_num)
            _ = g ((k : ℝ) + s) := by dsimp [g]; ring
      _ = 40 * ∫ t : ℝ in (0 : ℝ)..(N : ℝ), 1 / ((z.re - 2 * t) ^ 2 + z.im ^ 2) ^ 2 := by
          have hadj : (∑ k ∈ Finset.range N, ∫ s : ℝ in (0 : ℝ)..1, g ((k : ℝ) + s)) =
              ∑ k ∈ Finset.range N, ∫ t : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [intervalIntegral.integral_comp_add_left (f := g) (a := (0 : ℝ)) (b := 1)]
            push_cast; ring_nf
          rw [hadj, intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g)
            (fun k _ ↦ hg_cont.intervalIntegrable _ _), Nat.cast_zero,
            ← intervalIntegral.integral_const_mul]
          congr 1; ext t; dsimp [g]; ring
      _ ≤ 40 * (4 / |z.im| ^ 3) := by gcongr; exact integral_inv_quad_sq_le z.re z.im hzim N
      _ = 160 / |z.im| ^ 3 := by ring
  have ht_pkN : Tendsto (fun N : ℕ ↦ pairedKernel z (N : ℝ)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) + (1 : ℝ) / (N : ℝ)) ?_ ?_
    · obtain ⟨M, hM⟩ := exists_nat_gt (‖z‖ + 1)
      refine Filter.eventually_atTop.mpr ⟨M + 1, fun N hN ↦ ?_⟩
      have hN1 : (M : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb1 : (N : ℝ) ≤ ‖z - 2 * (N : ℂ)‖ := by
        have := norm_sub_norm_le (2 * (N : ℂ)) z
        rw [show 2 * (N : ℂ) - z = -(z - 2 * (N : ℂ)) by ring, norm_neg, norm_mul,
          Complex.norm_ofNat, Complex.norm_natCast] at this; linarith
      have hb2 : (N : ℝ) ≤ ‖z - 2 * (N : ℂ) - 1‖ := by
        have := norm_sub_norm_le (2 * (N : ℂ)) (z - 1)
        rw [show 2 * (N : ℂ) - (z - 1) = -(z - 2 * (N : ℂ) - 1) by ring, norm_neg, norm_mul,
          Complex.norm_ofNat, Complex.norm_natCast] at this
        linarith [norm_sub_le z 1, norm_one (α := ℂ)]
      dsimp only [pairedKernel]
      calc ‖1 / (z - 2 * (N : ℂ)) - 1 / (z - 2 * (N : ℂ) - 1)‖
          ≤ ‖1 / (z - 2 * (N : ℂ))‖ + ‖1 / (z - 2 * (N : ℂ) - 1)‖ := norm_sub_le _ _
        _ = 1 / ‖z - 2 * (N : ℂ)‖ + 1 / ‖z - 2 * (N : ℂ) - 1‖ := by simp [one_div]
        _ ≤ 1 / (N : ℝ) + 1 / (N : ℝ) := by gcongr
    · rw [← add_zero (0 : ℝ)]
      exact tendsto_one_div_atTop_nhds_zero_nat.add tendsto_one_div_atTop_nhds_zero_nat
  have ht_lim :
      Tendsto
        (fun N : ℕ ↦
          ‖(∑ k ∈ Finset.range N, pairedKernel z (k : ℝ)) -
            ((pairedKernel z 0 - pairedKernel z (N : ℝ)) / 2 +
              (1 / 2 : ℂ) * (Complex.log (z - 2 * (N : ℂ) - 1) - Complex.log (z - 2 * (N : ℂ)) -
                (Complex.log (z - 1) - Complex.log z)))‖)
        atTop
        (nhds ‖altDigammaSeries z -
          (pairedKernel z 0 / 2 - (1 / 2 : ℂ) * (Complex.log (z - 1) - Complex.log z))‖) := by
    have ht_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, pairedKernel z (k : ℝ))
        atTop (nhds (altDigammaSeries z)) := by
      rw [altDigammaSeries_of_forall_ne_nat hnat]
      exact summable_altDigammaPaired.hasSum.tendsto_sum_nat
    refine Tendsto.norm (ht_sum.sub ?_)
    have h1 := ((tendsto_const_nhds (x := pairedKernel z 0)).sub ht_pkN).div_const (2 : ℂ)
    have h2 := ((tendsto_log_diff_atTop hzim).sub_const
      (Complex.log (z - 1) - Complex.log z)).const_mul (1 / 2 : ℂ)
    convert h1.add h2 using 2; ring
  have hmain_err := le_of_tendsto ht_lim (Filter.eventually_atTop.mpr ⟨0, fun N _ ↦ hrem N⟩)
  rw [show altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2)) =
    (altDigammaSeries z -
        (pairedKernel z 0 / 2 - (1 / 2 : ℂ) * (Complex.log (z - 1) - Complex.log z))) +
      (pairedKernel z 0 / 2 - (1 / 2 : ℂ) * (Complex.log (z - 1) - Complex.log z) -
        (1 / (2 * z) - 1 / (4 * z ^ 2))) by ring]
  exact (norm_add_le _ _).trans (add_le_add hmain_err (norm_lead_expansion_err_le hzim hz))

/-- Vertical strip asymptotic `D_∞(z) = 1 / (2z) - 1 / (4z²) + O(‖z‖⁻³)`. -/
theorem altDigammaSeries_asymp_isBigO (σ₁ σ₂ : ℝ) :
    (fun z : ℂ ↦ altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2)))
      =O[Filter.cocompact ℂ ⊓ Filter.principal {z : ℂ | σ₁ ≤ z.re ∧ z.re ≤ σ₂}]
        (fun z : ℂ ↦ ‖z‖ ^ (-3 : ℝ)) := by
  let M : ℝ := max |σ₁| |σ₂| + 2
  refine IsBigO.of_bound 1282 ?_
  rw [eventually_inf_principal]
  filter_upwards [(tendsto_norm_cocompact_atTop.eventually_ge_atTop (2 * M))] with z hz hstrip
  have hM_pos : 2 ≤ M := by linarith [abs_nonneg σ₁, le_max_left |σ₁| |σ₂|]
  have hre : |z.re| ≤ M := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le σ₁, le_abs_self σ₂, hstrip.1, hstrip.2,
      le_max_left |σ₁| |σ₂|, le_max_right |σ₁| |σ₂|]
  have him_ge : ‖z‖ / 2 ≤ |z.im| := by
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hre_sq : z.re ^ 2 ≤ (‖z‖ / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have hquarter : (‖z‖ / 2) ^ 2 = ‖z‖ ^ 2 / 4 := by ring
    have him_sq : (‖z‖ / 2) ^ 2 ≤ |z.im| ^ 2 := by rw [sq_abs]; nlinarith
    nlinarith [norm_nonneg z, abs_nonneg z.im]
  have hy2 : 2 ≤ |z.im| := by linarith
  have hz2 : 2 ≤ ‖z‖ := by linarith
  have hbound := norm_altDigammaSeries_sub_lead_le hy2 hz2
  have hrpow : ‖z‖ ^ (-3 : ℝ) = 1 / ‖z‖ ^ 3 := by
    rw [Real.rpow_neg (norm_nonneg z), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), hrpow]
  have him_cube : ‖z‖ ^ 3 / 8 ≤ |z.im| ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) him_ge 3; linarith
  have h1 : 160 / |z.im| ^ 3 ≤ 1280 / ‖z‖ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by linarith : 0 < ‖z‖) 3]
  have hsum : 1280 / ‖z‖ ^ 3 + 2 / ‖z‖ ^ 3 = 1282 * (1 / ‖z‖ ^ 3) := by ring
  linarith

/-! ### 3. Absence of real zeros -/

/-- For `x < 0`, `D_∞(x)` is real and strictly negative. -/
theorem altDigammaSeries_real_neg_of_lt_zero {x : ℝ} (hx : x < 0) :
    (altDigammaSeries (x : ℂ)).re < 0 ∧ (altDigammaSeries (x : ℂ)).im = 0 := by
  have hnat : ∀ n : ℕ, (x : ℂ) ≠ (n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [ofReal_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let a : ℕ → ℝ := fun k ↦ -1 / ((x - 2 * (k : ℝ)) * (x - 2 * (k : ℝ) - 1))
  have ha_cast (k : ℕ) :
      -1 / (((x : ℂ) - 2 * (k : ℂ)) * ((x : ℂ) - 2 * (k : ℂ) - 1)) = (a k : ℂ) := by
    dsimp [a]; push_cast; rfl
  have hsum_r : Summable a :=
    Complex.summable_ofReal.mp ((summable_altDigammaNegDiv hnat).congr ha_cast)
  have hval : altDigammaSeries (x : ℂ) = ((∑' k : ℕ, a k : ℝ) : ℂ) := by
    rw [altDigammaSeries_eq_tsum_neg_div hnat, tsum_congr ha_cast, Complex.ofReal_tsum]
  have ha_neg (k : ℕ) : a k < 0 := by
    dsimp [a]
    have h1 : x - 2 * (k : ℝ) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : x - 2 * (k : ℝ) - 1 < 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos_of_neg_of_neg h1 h2)
  have htsum_neg : ∑' k : ℕ, a k < 0 := by
    simpa using hsum_r.tsum_lt_tsum (fun k ↦ (ha_neg k).le) (ha_neg 0) summable_zero
  rw [hval]
  exact ⟨by simpa using htsum_neg, by simp⟩

/-- For `p : ℕ` and `x ∈ (p, p + 1)`, `D_∞(x)` is real with sign `(-1)^p`. -/
theorem altDigammaSeries_real_sign_Ioo (p : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (p : ℝ) ((p : ℝ) + 1)) :
    0 < (-1 : ℝ) ^ p * (altDigammaSeries (x : ℂ)).re ∧ (altDigammaSeries (x : ℂ)).im = 0 := by
  have hnat : ∀ n : ℕ, (x : ℂ) ≠ (n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [ofReal_re, natCast_re] at hre
    have h1 : p < n := Nat.cast_lt.mp (hre ▸ hx.1)
    have h2 : n < p + 1 := by exact_mod_cast (hre ▸ hx.2 : (n : ℝ) < (p : ℝ) + 1)
    omega
  have him : (altDigammaSeries (x : ℂ)).im = 0 := by
    have ht := tendsto_sum_im_altDigammaSeries hnat
    simp only [ofReal_im, neg_zero, zero_mul] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  refine ⟨?_, him⟩
  let δ : ℝ := x - (p : ℝ)
  have hδ0 : 0 < δ := sub_pos.mpr hx.1
  have hδ1 : 0 < 1 - δ := by dsimp [δ]; linarith [hx.2]
  let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + δ)
  let b : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1 - δ)
  have ha_anti : Antitone a := fun _ _ hij ↦ one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hb_anti : Antitone b := fun i _ hij ↦
    one_div_le_one_div_of_le (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by gcongr)
  have ha_nonneg (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have hb_nonneg (k : ℕ) : 0 ≤ b k := by
    dsimp [b]; exact div_nonneg zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ht_re :
      Tendsto
        (fun N : ℕ ↦ (-1 : ℝ) ^ p * ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / (x - (j : ℝ)))
        atTop (nhds ((-1 : ℝ) ^ p * (altDigammaSeries (x : ℂ)).re)) := by
    refine ((tendsto_sum_re_altDigammaSeries hnat).const_mul ((-1 : ℝ) ^ p)).congr fun N ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ofReal_re, ofReal_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    have hne : x - (j : ℝ) ≠ 0 := fun h ↦
      hnat j (Complex.ext (by simp [sub_eq_zero.mp h]) (by simp))
    field_simp [hne]
  have hsplit (M : ℕ) :
      ((-1 : ℝ) ^ p * ∑ j ∈ Finset.range (p + 1 + (M + 2)), (-1 : ℝ) ^ j / (x - (j : ℝ))) =
        (∑ k ∈ Finset.range (p + 1), (-1 : ℝ) ^ k * a k) +
          ∑ k ∈ Finset.range (M + 2), (-1 : ℝ) ^ k * b k := by
    rw [Finset.sum_range_add, mul_add]
    congr 1
    · rw [← Finset.sum_range_reflect (fun j ↦ (-1 : ℝ) ^ j / (x - (j : ℝ))) (p + 1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show p + 1 - 1 - k = p - k by omega]
      have hpow : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (p - k) = (-1 : ℝ) ^ k := by
        rw [← pow_add, show p + (p - k) = 2 * (p - k) + k by omega, pow_add, pow_mul,
          neg_one_sq, one_pow, one_mul]
      have hden : x - ((p - k : ℕ) : ℝ) = (k : ℝ) + δ := by
        rw [Nat.cast_sub hkp]; dsimp [δ]; ring
      rw [mul_div_assoc', hpow, hden, mul_one_div]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (p + 1 + k) = -((-1 : ℝ) ^ k) := by
        rw [← pow_add, show p + (p + 1 + k) = 2 * p + (k + 1) by omega, pow_add, pow_mul,
          neg_one_sq, one_pow, one_mul, pow_succ]; ring
      have hden : x - ((p + 1 + k : ℕ) : ℝ) = -((k : ℝ) + 1 - δ) := by
        push_cast; dsimp [δ]; ring
      rw [mul_div_assoc', hpow, hden, neg_div_neg_eq, mul_one_div]
  have hb_pos : 0 < b 0 - b 1 := by
    dsimp [b]; push_cast; rw [sub_pos]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hlim : b 0 - b 1 ≤ (-1 : ℝ) ^ p * (altDigammaSeries (x : ℂ)).re := by
    refine ge_of_tendsto (ht_re.comp (tendsto_add_atTop_nat (p + 1 + 2)))
      (Filter.eventually_atTop.mpr ⟨0, fun M _ ↦ ?_⟩)
    dsimp only [Function.comp_apply]
    rw [show M + (p + 1 + 2) = p + 1 + (M + 2) by omega, hsplit M]
    linarith [alternating_sum_nonneg ha_anti ha_nonneg (p + 1),
      alternating_sum_ge_sub_two hb_anti hb_nonneg (N := M + 2) (by omega)]
  linarith

/-- `D_∞(x) ≠ 0` for every real `x ∉ ℕ`. -/
theorem altDigammaSeries_ne_zero_of_im_eq_zero {x : ℝ}
    (hz : ∀ n : ℕ, (x : ℂ) ≠ (n : ℂ)) :
    altDigammaSeries (x : ℂ) ≠ 0 := by
  by_cases hx : x < 0
  · intro h0
    have hneg := (altDigammaSeries_real_neg_of_lt_zero hx).1
    rw [h0, zero_re] at hneg; exact lt_irrefl 0 hneg
  · push Not at hx
    let p : ℕ := ⌊x⌋₊
    have hx_ne_p : x ≠ (p : ℝ) := fun h ↦ hz p (by rw [h]; simp)
    have hsign := (altDigammaSeries_real_sign_Ioo p
      ⟨lt_of_le_of_ne (Nat.floor_le hx) hx_ne_p.symm, Nat.lt_floor_add_one x⟩).1
    intro h0
    rw [h0, zero_re, mul_zero] at hsign; exact lt_irrefl 0 hsign

/-! ### 4. Zero-free half-plane `Re(z) ≤ 0` and vertical wall estimates -/

private theorem im_lt_zero_of_im_sum_bound {z : ℂ} (hy : 0 < z.im) {K : ℕ} {c : ℝ}
    (hc : 0 < c)
    (hbound : ∀ M : ℕ,
      c ≤ ∑ j ∈ Finset.range (M + K), (-1 : ℝ) ^ j / ((z.re - (j : ℝ)) ^ 2 + z.im ^ 2)) :
    (altDigammaSeries z).im < 0 := by
  have hnat : ∀ n : ℕ, z ≠ (n : ℂ) := fun n h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hne : -z.im ≠ 0 := by linarith
  have ht := ((tendsto_sum_im_altDigammaSeries hnat).div_const (-z.im)).comp
    (tendsto_add_atTop_nat K)
  have hlim : c ≤ (altDigammaSeries z).im / (-z.im) := by
    refine ge_of_tendsto ht (Filter.Eventually.of_forall fun M ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [mul_div_cancel_left₀ _ hne]
    exact hbound M
  rw [show (altDigammaSeries z).im = (-z.im) * ((altDigammaSeries z).im / (-z.im)) by
    rw [mul_div_cancel₀ _ hne]]
  exact mul_neg_of_neg_of_pos (by linarith) (lt_of_lt_of_le hc hlim)

/-- For `Re(z) ≤ 0` and `Im(z) > 0`, `Im D_∞(z) < 0`. -/
theorem altDigammaSeries_im_lt_zero_of_re_le_zero {z : ℂ} (hzre : z.re ≤ 0) (hzim : 0 < z.im) :
    (altDigammaSeries z).im < 0 := by
  let a : ℕ → ℝ := fun j ↦ ((z.re - (j : ℝ)) ^ 2 + z.im ^ 2)⁻¹
  have ha_anti : Antitone a := fun i j hij ↦ by
    dsimp [a]; refine inv_anti₀ (by positivity) ?_
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    nlinarith
  have ha_lt : a 1 < a 0 := by
    dsimp [a]; push_cast; refine inv_lt_inv₀ (by positivity) (by positivity) |>.mpr ?_; nlinarith
  refine im_lt_zero_of_im_sum_bound hzim (K := 2) (sub_pos.mpr ha_lt) fun M ↦ ?_
  simpa only [a, div_eq_mul_inv] using
    alternating_sum_ge_sub_two ha_anti (fun j ↦ by dsimp [a]; positivity) (N := M + 2) (by omega)

/-- For `Re(z) ≤ 0` and `Im(z) < 0`, `Im D_∞(z) > 0`. -/
theorem altDigammaSeries_im_gt_zero_of_re_le_zero {z : ℂ} (hzre : z.re ≤ 0) (hzim : z.im < 0) :
    0 < (altDigammaSeries z).im := by
  have hc := altDigammaSeries_im_lt_zero_of_re_le_zero (z := conj z)
    (by simpa using hzre) (by simpa using hzim)
  rw [altDigammaSeries_conj, conj_im] at hc
  linarith

/-- For `Re(z) ≤ 0` and `Im(z) ≠ 0`, `Im D_∞(z) ≠ 0`. -/
theorem altDigammaSeries_im_ne_zero_of_re_le_zero {z : ℂ} (hzre : z.re ≤ 0) (hzim : z.im ≠ 0) :
    (altDigammaSeries z).im ≠ 0 := by
  rcases lt_or_gt_of_ne hzim with hneg | hpos
  · exact (altDigammaSeries_im_gt_zero_of_re_le_zero hzre hneg).ne'
  · exact (altDigammaSeries_im_lt_zero_of_re_le_zero hzre hpos).ne

/-- `D_∞(z) ≠ 0` for every nonzero `z` with `Re(z) ≤ 0`. -/
theorem altDigammaSeries_ne_zero_of_re_le_zero {z : ℂ} (hzre : z.re ≤ 0) (hz0 : z ≠ 0) :
    altDigammaSeries z ≠ 0 := by
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · have hpos' := altDigammaSeries_im_gt_zero_of_re_le_zero hzre hneg
    intro h0; rw [h0, zero_im] at hpos'; exact lt_irrefl 0 hpos'
  · have hz_real : z = (z.re : ℂ) := Complex.ext rfl hzero
    have hx_lt : z.re < 0 := lt_of_le_of_ne hzre fun h ↦ hz0 (by rw [hz_real, h, ofReal_zero])
    rw [hz_real]
    intro h0
    have hneg := (altDigammaSeries_real_neg_of_lt_zero hx_lt).1
    rw [h0, zero_re] at hneg; exact lt_irrefl 0 hneg
  · intro h0
    have hneg := altDigammaSeries_im_lt_zero_of_re_le_zero hzre hpos
    rw [h0, zero_im] at hneg; exact lt_irrefl 0 hneg

private theorem im_lt_zero_of_odd_head {x₀ y : ℝ} (hy : 0 < y) (m : ℕ)
    (hx₀ : x₀ < ((2 * m + 1 : ℕ) : ℝ))
    (hhead : 0 < (∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j / ((x₀ - (j : ℝ)) ^ 2 + y ^ 2)) -
      1 / ((((2 * m + 1 : ℕ) : ℝ) - x₀) ^ 2 + y ^ 2)) :
    (altDigammaSeries ((x₀ : ℂ) + (y : ℂ) * Complex.I)).im < 0 := by
  let K : ℕ := 2 * m + 1
  have hc : 0 < (K : ℝ) - x₀ := sub_pos.mpr hx₀
  let a : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + ((K : ℝ) - x₀)) ^ 2 + y ^ 2)
  refine im_lt_zero_of_im_sum_bound (by simp [hy]) (K := K) (by exact hhead) fun M ↦ ?_
  have hre : ((x₀ : ℂ) + (y : ℂ) * Complex.I).re = x₀ := by simp
  have him : ((x₀ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  rw [hre, him, Nat.add_comm M K]
  have htail :
      (∑ k ∈ Finset.range M, (-1 : ℝ) ^ (K + k) / ((x₀ - ((K + k : ℕ) : ℝ)) ^ 2 + y ^ 2)) =
        -∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * a k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (-1 : ℝ) ^ (K + k) = -((-1 : ℝ) ^ k) := by
      dsimp [K]; rw [pow_add, pow_succ, pow_mul, neg_one_sq]; ring
    have hden : (x₀ - ((K + k : ℕ) : ℝ)) ^ 2 + y ^ 2 = ((k : ℝ) + ((K : ℝ) - x₀)) ^ 2 + y ^ 2 := by
      push_cast; ring
    simp only [a]; rw [hpow, hden]; ring
  have hle : ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * a k ≤ a 0 :=
    alternating_sum_le_first (antitone_inv_shift_sq hc) (fun _ ↦ by positivity) M
  calc (∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j / ((x₀ - (j : ℝ)) ^ 2 + y ^ 2)) -
        1 / ((((2 * m + 1 : ℕ) : ℝ) - x₀) ^ 2 + y ^ 2)
      ≤ (∑ j ∈ Finset.range K, (-1 : ℝ) ^ j / ((x₀ - (j : ℝ)) ^ 2 + y ^ 2)) +
          (-∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * a k) := by
        have ha0 : a 0 = 1 / ((((2 * m + 1 : ℕ) : ℝ) - x₀) ^ 2 + y ^ 2) := by simp [a, K]
        dsimp only [K]; linarith
    _ = ∑ j ∈ Finset.range (K + M), (-1 : ℝ) ^ j / ((x₀ - (j : ℝ)) ^ 2 + y ^ 2) := by
        rw [Finset.sum_range_add (n := K) (m := M), htail]

private theorem im_lt_zero_of_even_head {x₀ y : ℝ} (hy : 0 < y) (m : ℕ)
    (hx₀ : x₀ < ((2 * m : ℕ) : ℝ))
    (hhead : 0 ≤ ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j / ((x₀ - (j : ℝ)) ^ 2 + y ^ 2)) :
    (altDigammaSeries ((x₀ : ℂ) + (y : ℂ) * Complex.I)).im < 0 := by
  let K : ℕ := 2 * m
  have hc : 0 < (K : ℝ) - x₀ := sub_pos.mpr hx₀
  let a : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + ((K : ℝ) - x₀)) ^ 2 + y ^ 2)
  have ha_lt : a 1 < a 0 := by
    dsimp [a]; push_cast; refine one_div_lt_one_div_of_lt (by positivity) ?_; nlinarith
  refine im_lt_zero_of_im_sum_bound (by simp [hy]) (K := K + 2) (sub_pos.mpr ha_lt) fun M ↦ ?_
  have hre : ((x₀ : ℂ) + (y : ℂ) * Complex.I).re = x₀ := by simp
  have him : ((x₀ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  rw [hre, him, show M + (K + 2) = K + (M + 2) by omega]
  have htail :
      (∑ k ∈ Finset.range (M + 2),
          (-1 : ℝ) ^ (K + k) / ((x₀ - ((K + k : ℕ) : ℝ)) ^ 2 + y ^ 2)) =
        ∑ k ∈ Finset.range (M + 2), (-1 : ℝ) ^ k * a k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (-1 : ℝ) ^ (K + k) = (-1 : ℝ) ^ k := by
      dsimp [K]; rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    have hden : (x₀ - ((K + k : ℕ) : ℝ)) ^ 2 + y ^ 2 = ((k : ℝ) + ((K : ℝ) - x₀)) ^ 2 + y ^ 2 := by
      push_cast; ring
    simp only [a]; rw [hpow, hden]; ring
  have hge : a 0 - a 1 ≤ ∑ k ∈ Finset.range (M + 2), (-1 : ℝ) ^ k * a k :=
    alternating_sum_ge_sub_two (antitone_inv_shift_sq hc)
      (fun _ ↦ by positivity) (N := M + 2) (by omega)
  calc a 0 - a 1
      ≤ (∑ j ∈ Finset.range K, (-1 : ℝ) ^ j / ((x₀ - (j : ℝ)) ^ 2 + y ^ 2)) +
          ∑ k ∈ Finset.range (M + 2), (-1 : ℝ) ^ k * a k := by dsimp only [K]; linarith
    _ = ∑ j ∈ Finset.range (K + (M + 2)), (-1 : ℝ) ^ j / ((x₀ - (j : ℝ)) ^ 2 + y ^ 2) := by
        rw [Finset.sum_range_add (n := K) (m := M + 2), htail]

/-- Along `z = 1 + iy` with `0 < y ≤ 2`, `Re D_∞(1 + iy) > 0`. -/
theorem altDigammaSeries_one_add_mul_I_re_pos {y : ℝ} (hy0 : 0 < y) (hy2 : y ≤ 2) :
    0 < (altDigammaSeries (1 + (y : ℂ) * Complex.I)).re := by
  let z : ℂ := 1 + (y : ℂ) * Complex.I
  have hz_re : z.re = 1 := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hnat : ∀ n : ℕ, z ≠ (n : ℂ) := fun n h ↦ by
    have := congrArg Complex.im h; simp [hz_im] at this; linarith
  let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) / (((k : ℝ) + 2) ^ 2 + y ^ 2)
  have hb_anti : Antitone b := fun i j hij ↦ by
    dsimp [b]
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hu : 2 ≤ (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hv : (i : ℝ) + 2 ≤ (j : ℝ) + 2 := by linarith
    have hy_sq : y ^ 2 ≤ ((i : ℝ) + 2) * ((j : ℝ) + 2) := by nlinarith
    nlinarith
  have hb_lt : b 1 < b 0 := by
    dsimp [b]; push_cast; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hsum_eq (M : ℕ) :
      (∑ j ∈ Finset.range (M + 3),
          (-1 : ℝ) ^ j * (z.re - (j : ℝ)) / ((z.re - (j : ℝ)) ^ 2 + z.im ^ 2)) =
        ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * b k := by
    rw [Nat.add_comm M 3, Finset.sum_range_add]
    have hhead : (∑ j ∈ Finset.range 3,
        (-1 : ℝ) ^ j * (z.re - (j : ℝ)) / ((z.re - (j : ℝ)) ^ 2 + z.im ^ 2)) = 0 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hz_re, hz_im]
      norm_num; ring
    rw [hhead, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (-1 : ℝ) ^ (3 + k) = -((-1 : ℝ) ^ k) := by
      rw [pow_add]; norm_num
    dsimp [b]; rw [hz_re, hz_im, hpow]; push_cast; ring
  have ht_b : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * b k)
      atTop (nhds (altDigammaSeries z).re) := by
    refine ((tendsto_sum_re_altDigammaSeries hnat).comp (tendsto_add_atTop_nat 3)).congr fun M ↦ ?_
    simpa only [Function.comp_apply] using hsum_eq M
  exact lt_of_lt_of_le (sub_pos.mpr hb_lt)
    (le_lim_alternating_sum hb_anti (fun k ↦ by dsimp [b]; positivity) ht_b)

/-- Along `z = 1 + iy` with `√2 < y` (in particular `2 ≤ y`), `Im D_∞(1 + iy) < 0`. -/
theorem altDigammaSeries_one_add_mul_I_im_neg {y : ℝ} (hy : Real.sqrt 2 < y) :
    (altDigammaSeries (1 + (y : ℂ) * Complex.I)).im < 0 := by
  have hy0 : 0 < y := lt_of_le_of_lt (Real.sqrt_nonneg 2) hy
  have hy_sq : 2 < y ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 < y ^ 2 := pow_lt_pow_left₀ hy (Real.sqrt_nonneg 2) (by decide)
    rwa [Real.sq_sqrt (by norm_num)] at h2
  have h := im_lt_zero_of_odd_head (x₀ := 1) hy0 1 (by norm_num) ?_
  · simpa using h
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    rw [show (4 + y ^ 2)⁻¹ < (1 + y ^ 2)⁻¹ + -1 / y ^ 2 + (1 + y ^ 2)⁻¹ ↔
      0 < (2 * y ^ 2 - 4) / (y ^ 2 * (1 + y ^ 2) * (4 + y ^ 2)) by
        rw [← sub_pos]; field_simp [hy0.ne']; constructor <;> intro h <;> linarith]
    exact div_pos (by linarith) (by positivity)

/-- Along `z = 1 + iy` with `y > 0`, `D_∞(1 + iy)` is nonzero and avoids `(-∞, 0]`. -/
theorem altDigammaSeries_one_add_mul_I_ne_zero {y : ℝ} (hy : 0 < y) :
    altDigammaSeries (1 + (y : ℂ) * Complex.I) ≠ 0 ∧
      ¬ ((altDigammaSeries (1 + (y : ℂ) * Complex.I)).im = 0 ∧
          (altDigammaSeries (1 + (y : ℂ) * Complex.I)).re ≤ 0) := by
  by_cases hy2 : y ≤ 2
  · have hre := altDigammaSeries_one_add_mul_I_re_pos hy hy2
    refine ⟨fun h0 ↦ ?_, fun ⟨_, hle⟩ ↦ by linarith⟩
    rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
  · push Not at hy2
    have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have him := altDigammaSeries_one_add_mul_I_im_neg (lt_trans hsqrt hy2)
    refine ⟨fun h0 ↦ ?_, fun ⟨him0, _⟩ ↦ by linarith⟩
    rw [h0, zero_im] at him; exact lt_irrefl 0 him

/-- Along `z = 3 / 2 + iy` with `y > 0`, `Im D_∞(3 / 2 + iy) < 0`. -/
theorem altDigammaSeries_three_halves_add_mul_I_im_neg {y : ℝ} (hy : 0 < y) :
    (altDigammaSeries ((3 / 2 : ℂ) + (y : ℂ) * Complex.I)).im < 0 := by
  have h := im_lt_zero_of_even_head (x₀ := 3 / 2) hy 2 (by norm_num) ?_
  · simpa using h
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num; ring_nf; rfl

/-- Along `z = 2 + iy` with `y > 0`, `Im D_∞(2 + iy) < 0`. -/
theorem altDigammaSeries_two_add_mul_I_im_neg {y : ℝ} (hy : 0 < y) :
    (altDigammaSeries ((2 : ℂ) + (y : ℂ) * Complex.I)).im < 0 := by
  have h := im_lt_zero_of_odd_head (x₀ := 2) hy 2 (by norm_num) ?_
  · simpa using h
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    rw [show (9 + y ^ 2)⁻¹ <
        (4 + y ^ 2)⁻¹ + -1 / (1 + y ^ 2) + (y ^ 2)⁻¹ + -1 / (1 + y ^ 2) + (4 + y ^ 2)⁻¹ ↔
      0 < (3 * (y ^ 2 - 3 / 2) ^ 2 + 117 / 4) /
        (y ^ 2 * (1 + y ^ 2) * (4 + y ^ 2) * (9 + y ^ 2)) by
        rw [← sub_pos]; field_simp [hy.ne']; constructor <;> intro h <;> linarith]
    exact div_pos (by positivity) (by positivity)

/-- Along `z = 5 / 2 + iy` with `y > 0`, `Im D_∞(5 / 2 + iy) < 0`. -/
theorem altDigammaSeries_five_halves_add_mul_I_im_neg {y : ℝ} (hy : 0 < y) :
    (altDigammaSeries ((5 / 2 : ℂ) + (y : ℂ) * Complex.I)).im < 0 := by
  have h := im_lt_zero_of_even_head (x₀ := 5 / 2) hy 3 (by norm_num) ?_
  · simpa using h
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num; ring_nf; rfl

end Papers.arxiv_2505_09645
