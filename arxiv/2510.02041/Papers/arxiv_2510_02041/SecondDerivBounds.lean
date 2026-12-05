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

public import Papers.arxiv_2510_02041.VanDerCorputBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Second-Derivative van der Corput Oscillatory Integral Bounds

This module formalizes the second-derivative oscillatory integral estimate underlying Lemma 4.1
(`\label{lemma4.1}`, `riemann-zeta.tex` lines 399–408) of Liu, Ma, Chang, and Xiong
(`arXiv:2510.02041v1`):

- `Papers.arxiv_2510_02041.norm_integral_exp_two_pi_mul_I_le_of_second_deriv_nonneg`:
  one-sided bound `‖∫_c^d exp(2π i g(x)) dx‖ ≤ (4 / 5) r^{-1/2}` when `g''(x) ≥ r > 0` and
  `g'(c) ≥ 0`.
- `Papers.arxiv_2510_02041.norm_integral_exp_two_pi_mul_I_le_of_second_deriv`:
  two-sided bound `‖∫_a^b exp(2π i g(x)) dx‖ ≤ (8 / 5) r^{-1/2}` when `g''(x) ≥ r > 0`.

## Source correspondence

- Analytical ingredient for `riemann-zeta.tex` Section 4.1, Lemma `\label{lemma4.1}` (Eq.
  `\label{89}`, lines 399–408; see `SawtoothOscillatoryBound.lean` and `SecondDerivSum.lean`).
-/

@[expose] public section

open Complex Real Filter Topology Set MeasureTheory Finset
open scoped Interval

namespace Papers.arxiv_2510_02041

private lemma sin_le_sub_cube_of_nonneg_le_pi_div_two {x : ℝ} (hx0 : 0 ≤ x)
    (hxpi : x ≤ Real.pi / 2) :
    Real.sin x ≤ x - ((4 - 8 / Real.pi) / Real.pi ^ 2) * x ^ 3 := by
  let c₀ : ℝ := (4 - 8 / Real.pi) / Real.pi ^ 2
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hc₀_bound : 3 * c₀ ≤ 445 / 1000 := by
    have h8 : 8 / (3.15 : ℝ) < 8 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) hpi_pos hpi_lt
    have hnum : 4 - 8 / Real.pi < 4 - 8 / (3.15 : ℝ) := sub_lt_sub_left h8 4
    have hden : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    dsimp [c₀]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 3 * (4 - 8 / Real.pi) * 1000 ≤ 3 * (4 - 8 / (3.15 : ℝ)) * 1000 := by
      linarith [hnum]
    have h2 : 3 * (4 - 8 / (3.15 : ℝ)) * 1000 ≤ 445 * (3.14 : ℝ) ^ 2 := by norm_num
    nlinarith
  have hc₀_lower : 878 / 1000 ≤ 6 * c₀ := by
    have h8 : 8 / Real.pi < 8 / (3.14 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
    have hnum : 4 - 8 / (3.14 : ℝ) < 4 - 8 / Real.pi := sub_lt_sub_left h8 4
    have hden : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
    dsimp [c₀]
    rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : 6 * (4 - 8 / (3.14 : ℝ)) * 1000 ≤ 6 * (4 - 8 / Real.pi) * 1000 := by
      linarith [hnum]
    have h2 : 878 * (3.15 : ℝ) ^ 2 ≤ 6 * (4 - 8 / (3.14 : ℝ)) * 1000 := by norm_num
    nlinarith
  have hsin_poly : ∀ u : ℝ, 0 ≤ u → u - u ^ 3 / 6 ≤ Real.sin u := by
    intro u hu
    let g : ℝ → ℝ := fun z ↦ Real.sin z - z + (1 / 6 : ℝ) * z ^ 3
    have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Ici (0 : ℝ))
      (fun t _ ↦ ((Real.continuous_sin.continuousAt.sub continuousAt_id).add
        (continuousAt_const.mul (continuousAt_id.pow 3))).continuousWithinAt)
      (fun t _ ↦ (((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by
        have hd : HasDerivAt g (Real.cos t - (1 - t ^ 2 / 2)) t :=
          (((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).congr_deriv (by dsimp [g]; ring)
        rw [hd.deriv]
        exact sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos)
    have h0 := hm (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ)) hu hu
    dsimp [g] at h0
    simp only [Real.sin_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at h0
    linarith
  have hcos_poly : ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
    intro u hu
    let g : ℝ → ℝ := fun z ↦ 1 - (1 / 2 : ℝ) * z ^ 2 + (1 / 24 : ℝ) * z ^ 4 - Real.cos z
    have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Ici (0 : ℝ))
      (fun t _ ↦ (((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).add
        (continuousAt_const.mul (continuousAt_id.pow 4))).sub
        Real.continuous_cos.continuousAt).continuousWithinAt)
      (fun t _ ↦ (((((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
        ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))).sub
        (Real.hasDerivAt_cos t))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have hd : HasDerivAt g (Real.sin t - (t - t ^ 3 / 6)) t :=
          ((((hasDerivAt_const t (1 : ℝ)).sub
            ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
            ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))).sub
            (Real.hasDerivAt_cos t)).congr_deriv (by dsimp [g]; ring)
        rw [hd.deriv]
        exact sub_nonneg.mpr (hsin_poly t (interior_subset ht)))
    have h0 := hm (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ)) hu hu
    dsimp [g] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      add_zero, Real.cos_zero] at h0
    linarith
  let f : ℝ → ℝ := fun u ↦ u - c₀ * u ^ 3 - Real.sin u
  let f' : ℝ → ℝ := fun u ↦ 1 - 3 * c₀ * u ^ 2 - Real.cos u
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦
    (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).const_mul c₀)).sub
      (Real.hasDerivAt_sin u)).congr_deriv (by dsimp [f']; ring)
  have hf_mono_left : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (f := f) (convex_Icc 0 1)
      (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hf_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ ?_)
    have hu_ic := interior_subset hu
    have hu_lo : (0 : ℝ) ≤ u := hu_ic.1
    have hu_hi : u ≤ (1 : ℝ) := hu_ic.2
    rw [(hf_deriv u).deriv]
    dsimp [f']
    have hcos := hcos_poly u hu_lo
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hu4 : u ^ 4 ≤ u ^ 2 := by
      calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
        _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hu2
        _ = u ^ 2 := mul_one _
    have hdiff : 1 - 3 * c₀ * u ^ 2 - Real.cos u =
        ((1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) +
        ((1 / 2 - 3 * c₀ - 1 / 24) * u ^ 2) + (1 / 24) * (u ^ 2 - u ^ 4) := by ring
    rw [hdiff]
    exact add_nonneg (add_nonneg (sub_nonneg.mpr hcos)
      (mul_nonneg (by linarith) hu2)) (by linarith)
  have hf1_nonneg : 0 ≤ f 1 := by
    have h0 := hf_mono_left ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp [f] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      Real.sin_zero] at h0
    exact h0
  by_cases hx1 : x ≤ 1
  · have h0 := hf_mono_left ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
    dsimp [f, c₀] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      Real.sin_zero] at h0
    linarith
  · push Not at hx1
    have hf'_anti : AntitoneOn f' (Icc 1 (Real.pi / 2)) := by
      refine antitoneOn_of_deriv_nonpos (f := f') (convex_Icc 1 (Real.pi / 2))
        (fun u _ ↦ (((hasDerivAt_const u (1 : ℝ)).sub
          ((hasDerivAt_pow 2 u).const_mul (3 * c₀))).sub
          (Real.hasDerivAt_cos u)).continuousAt.continuousWithinAt)
        (fun u _ ↦ (((hasDerivAt_const u (1 : ℝ)).sub
          ((hasDerivAt_pow 2 u).const_mul (3 * c₀))).sub
          (Real.hasDerivAt_cos u)).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ ?_)
      have hu_ic := interior_subset hu
      have hu_lo : (1 : ℝ) ≤ u := hu_ic.1
      have hd : HasDerivAt f' (Real.sin u - 6 * c₀ * u) u :=
        (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).const_mul (3 * c₀))).sub
          (Real.hasDerivAt_cos u)).congr_deriv (by ring)
      rw [hd.deriv]
      have hsin_lin : Real.sin u ≤ Real.sin 1 + Real.cos 1 * (u - 1) := by
        let g : ℝ → ℝ := fun z ↦ Real.sin 1 + Real.cos 1 * (z - 1) - Real.sin z
        have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc (1 : ℝ) (Real.pi / 2))
          (fun t _ ↦ ((continuousAt_const.add
            (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).sub
            Real.continuous_sin.continuousAt).continuousWithinAt)
          (fun t _ ↦ ((((hasDerivAt_const t (Real.sin 1)).add
            (((hasDerivAt_id t).sub_const 1).const_mul (Real.cos 1))).sub
            (Real.hasDerivAt_sin t))).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have ht_ic := interior_subset ht
            have ht_lo : (1 : ℝ) ≤ t := ht_ic.1
            have ht_hi : t ≤ Real.pi / 2 := ht_ic.2
            have hd2 : HasDerivAt g (Real.cos 1 - Real.cos t) t :=
              (((hasDerivAt_const t (Real.sin 1)).add
                (((hasDerivAt_id t).sub_const 1).const_mul (Real.cos 1))).sub
                (Real.hasDerivAt_sin t)).congr_deriv (by ring)
            rw [hd2.deriv]
            exact sub_nonneg.mpr (Real.antitoneOn_cos
              ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht_lo))
        have h1 := hm ⟨le_rfl, by linarith⟩ ⟨hu_ic.1, hu_ic.2⟩ hu_lo
        dsimp [g] at h1
        simp only [sub_self, mul_zero, add_zero] at h1
        linarith
      have hsin1 : Real.sin 1 ≤ 1 - (1 : ℝ) ^ 3 / 6 + (1 : ℝ) ^ 5 / 120 := by
        let g : ℝ → ℝ := fun z ↦ z - (1 / 6 : ℝ) * z ^ 3 + (1 / 120 : ℝ) * z ^ 5 - Real.sin z
        have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Ici (0 : ℝ))
          (fun t _ ↦ (((continuousAt_id.sub (continuousAt_const.mul (continuousAt_id.pow 3))).add
            (continuousAt_const.mul (continuousAt_id.pow 5))).sub
            Real.continuous_sin.continuousAt).continuousWithinAt)
          (fun t _ ↦ (((((hasDerivAt_id t).sub
            ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
            ((hasDerivAt_pow 5 t).const_mul (1 / 120 : ℝ))).sub
            (Real.hasDerivAt_sin t))).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have hd2 : HasDerivAt g ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t :=
              ((((hasDerivAt_id t).sub
                ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
                ((hasDerivAt_pow 5 t).const_mul (1 / 120 : ℝ))).sub
                (Real.hasDerivAt_sin t)).congr_deriv (by dsimp [g]; ring)
            rw [hd2.deriv]
            exact sub_nonneg.mpr (hcos_poly t (interior_subset ht)))
        have h0 := hm (le_rfl : (0 : ℝ) ∈ Set.Ici (0 : ℝ)) zero_le_one zero_le_one
        dsimp [g] at h0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
          add_zero, Real.sin_zero] at h0
        linarith
      have hcos1 : Real.cos 1 ≤ 1 - (1 : ℝ) ^ 2 / 2 + (1 : ℝ) ^ 4 / 24 :=
        hcos_poly 1 zero_le_one
      have hslope : Real.cos 1 - 6 * c₀ ≤ 0 := by linarith
      have hdiff2 : Real.sin u - 6 * c₀ * u =
          (Real.sin u - (Real.sin 1 + Real.cos 1 * (u - 1))) +
          (Real.sin 1 - 6 * c₀) + (Real.cos 1 - 6 * c₀) * (u - 1) := by ring
      rw [hdiff2]
      have hterm1 : Real.sin u - (Real.sin 1 + Real.cos 1 * (u - 1)) ≤ 0 := by linarith
      have hterm2 : Real.sin 1 - 6 * c₀ ≤ 0 := by linarith
      have hterm3 : (Real.cos 1 - 6 * c₀) * (u - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hslope (by linarith)
      linarith
    have hfpi_eq : f (Real.pi / 2) = 0 := by
      dsimp [f, c₀]
      rw [Real.sin_pi_div_two]
      field_simp [hpi_pos.ne']
      ring
    by_cases hfx_sign : 0 ≤ f' x
    · have hm_sub : MonotoneOn f (Icc 1 x) :=
        monotoneOn_of_deriv_nonneg (f := f) (convex_Icc 1 x)
          (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hf_deriv u).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ by
            have hu_ic := interior_subset hu
            have hu_lo : (1 : ℝ) ≤ u := hu_ic.1
            have hu_hi : u ≤ x := hu_ic.2
            rw [(hf_deriv u).deriv]
            exact hfx_sign.trans
              (hf'_anti ⟨hu_lo, hu_hi.trans hxpi⟩ ⟨hx1.le, hxpi⟩ hu_hi))
      have h1 := hm_sub ⟨le_rfl, hx1.le⟩ ⟨hx1.le, le_rfl⟩ hx1.le
      dsimp [f, c₀] at h1 hf1_nonneg
      linarith
    · push Not at hfx_sign
      have ha_sub : AntitoneOn f (Icc x (Real.pi / 2)) :=
        antitoneOn_of_deriv_nonpos (f := f) (convex_Icc x (Real.pi / 2))
          (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hf_deriv u).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ by
            have hu_ic := interior_subset hu
            have hu_lo : x ≤ u := hu_ic.1
            have hu_hi : u ≤ Real.pi / 2 := hu_ic.2
            rw [(hf_deriv u).deriv]
            exact (hf'_anti ⟨hx1.le, hxpi⟩
              ⟨hx1.le.trans hu_lo, hu_hi⟩ hu_lo).trans hfx_sign.le)
      have h2 := ha_sub ⟨le_rfl, hxpi⟩ ⟨hxpi, le_rfl⟩ hxpi
      dsimp [f, c₀] at h2 hfpi_eq
      linarith

private noncomputable def vdcC0 : ℝ := 4 - 8 / Real.pi

private noncomputable def vdcH (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then u - vdcC0 * u ^ 3 else 1 / Real.pi

private noncomputable def vdcH' (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then 1 - 3 * vdcC0 * u ^ 2 else 0

private noncomputable def vdcPhi (u : ℝ) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - 1) / (2 * Real.pi * Complex.I)

private noncomputable def vdcU1 : ℝ := 1 / Real.sqrt (3 * vdcC0)

private noncomputable def vdcJ (r u : ℝ) : ℝ :=
  (2 * r) ^ (-(1 / 2 : ℝ)) *
    if u ≤ vdcU1 then 2 * u ^ (1 / 2 : ℝ) - (6 / 5 : ℝ) * vdcC0 * u ^ (5 / 2 : ℝ)
    else (8 / 5 : ℝ) * vdcU1 ^ (1 / 2 : ℝ)

private lemma vdc_aux_bounds {r : ℝ} (hr : 0 < r) :
    0 < vdcC0 ∧
      ((1 / 2 : ℝ) - vdcC0 * (1 / 2 : ℝ) ^ 3 = 1 / Real.pi) ∧
      Continuous vdcH ∧
      (∀ u : ℝ, u ≠ 1 / 2 → HasDerivAt vdcH (vdcH' u) u) ∧
      (∀ u : ℝ, HasDerivAt vdcPhi (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))) u) ∧
      (∀ u : ℝ, 0 ≤ u → ‖vdcPhi u‖ ≤ vdcH u) ∧
      (∀ u : ℝ, 0 ≤ u → 0 ≤ vdcH u) ∧
      (∀ u : ℝ, 0 ≤ u → vdcH u ≤ u) ∧
      0 < vdcU1 ∧
      vdcU1 < 1 / 2 ∧
      3 * vdcC0 * vdcU1 ^ 2 = 1 ∧
      (∀ u : ℝ, 0 < u → 0 ≤ vdcJ r u ∧ vdcJ r u ≤ (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ))) := by
  have hc₀_pos : 0 < vdcC0 := by
    dsimp [vdcC0]
    have : 3 < Real.pi := Real.pi_gt_three
    rw [sub_pos, div_lt_iff₀ Real.pi_pos]
    linarith
  have hh_half : (1 / 2 : ℝ) - vdcC0 * (1 / 2 : ℝ) ^ 3 = 1 / Real.pi := by
    dsimp [vdcC0]; ring
  have hh_cont : Continuous vdcH := by
    unfold vdcH
    refine Continuous.if_le ?_ continuous_const continuous_id continuous_const fun u hu ↦ ?_
    · exact continuous_id.sub (continuous_const.mul (continuous_id.pow 3))
    · rw [hu, hh_half]
  have hh_deriv : ∀ u : ℝ, u ≠ 1 / 2 → HasDerivAt vdcH (vdcH' u) u := by
    intro u hu
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hev : ∀ᶠ v in 𝓝 u, vdcH v = v - vdcC0 * v ^ 3 := by
        filter_upwards [eventually_lt_nhds hlt] with v hv
        simp only [vdcH, hv.le, ↓reduceIte]
      have hd : HasDerivAt (fun v : ℝ ↦ v - vdcC0 * v ^ 3) (1 - 3 * vdcC0 * u ^ 2) u :=
        ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).const_mul vdcC0)).congr_deriv (by ring)
      simp only [vdcH', hlt.le, ↓reduceIte]
      exact hd.congr_of_eventuallyEq hev
    · have hev : ∀ᶠ v in 𝓝 u, vdcH v = 1 / Real.pi := by
        filter_upwards [eventually_gt_nhds hgt] with v hv
        simp only [vdcH, not_le.mpr hv, ↓reduceIte]
      simp only [vdcH', not_le.mpr hgt, ↓reduceIte]
      exact (hasDerivAt_const u (1 / Real.pi)).congr_of_eventuallyEq hev
  have hΦ_deriv : ∀ u : ℝ,
      HasDerivAt vdcPhi (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))) u := by
    intro u
    have hk_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    refine (((hasDerivAt_id u).ofReal_comp.const_mul (2 * Real.pi * Complex.I)).cexp.sub_const 1
      |>.div_const (2 * Real.pi * Complex.I)).congr_deriv ?_
    simp only [id_eq, Complex.ofReal_one, mul_one]
    field_simp [hk_ne]
  have hΦ_norm : ∀ u : ℝ, 0 ≤ u → ‖vdcPhi u‖ ≤ vdcH u := by
    intro u hu
    have hsin_id : Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - 1 =
        Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) *
          (2 * Complex.I * (Real.sin (Real.pi * u) : ℂ)) := by
      have ha1 : 2 * Real.pi * Complex.I * (u : ℂ) =
          ((Real.pi * u : ℝ) : ℂ) * Complex.I + ((Real.pi * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have ha2 : -(((Real.pi * u : ℝ) : ℂ) * Complex.I) =
          ((-Real.pi * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
      calc Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - 1
          = Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) *
              (Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) -
                Complex.exp (-(((Real.pi * u : ℝ) : ℂ) * Complex.I))) := by
            rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel,
              Complex.exp_zero, ha1]
        _ = Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) *
              (2 * Complex.I * (Real.sin (Real.pi * u) : ℂ)) := by
            congr 1
            rw [ha2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
            push_cast
            have hneg1 : (-↑Real.pi * (u : ℂ)) = -(↑Real.pi * (u : ℂ)) := by ring
            rw [hneg1, Complex.cos_neg, Complex.sin_neg]
            ring
    have hnorm_eq : ‖vdcPhi u‖ = |Real.sin (Real.pi * u)| / Real.pi := by
      dsimp [vdcPhi]
      rw [hsin_id, norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs,
        norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      field_simp [Real.pi_ne_zero]
    rw [hnorm_eq]
    dsimp [vdcH]
    split_ifs with hu_half
    · have hsin_le : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * u) :=
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu)
          (by nlinarith [Real.pi_pos]))
      rw [hsin_le]
      have hs := sin_le_sub_cube_of_nonneg_le_pi_div_two (mul_nonneg Real.pi_pos.le hu)
        (by nlinarith [Real.pi_pos])
      have hdiv : Real.sin (Real.pi * u) / Real.pi ≤
          (Real.pi * u - ((4 - 8 / Real.pi) / Real.pi ^ 2) * (Real.pi * u) ^ 3) / Real.pi :=
        div_le_div_of_nonneg_right hs Real.pi_pos.le
      refine hdiv.trans_eq ?_
      dsimp [vdcC0]
      field_simp [Real.pi_ne_zero]
    · exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) Real.pi_pos.le
  have hh_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ vdcH u := fun u hu ↦
    (norm_nonneg (vdcPhi u)).trans (hΦ_norm u hu)
  have hh_le_id : ∀ u : ℝ, 0 ≤ u → vdcH u ≤ u := by
    intro u hu
    dsimp [vdcH]
    split_ifs with hu_half
    · have : 0 ≤ vdcC0 * u ^ 3 := mul_nonneg hc₀_pos.le (pow_nonneg hu 3)
      linarith
    · push Not at hu_half
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have : 1 / Real.pi < 1 / 2 := div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith)
      linarith
  have hu₁_pos : 0 < vdcU1 := by dsimp [vdcU1]; positivity
  have hu₁_lt_half : vdcU1 < 1 / 2 := by
    dsimp [vdcU1]
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num), one_mul, one_mul,
      Real.lt_sqrt (by norm_num)]
    dsimp [vdcC0]
    have h8 : 8 / Real.pi < 8 / (3.14 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d2
    have hlt : 4 - 8 / (3.14 : ℝ) < 4 - 8 / Real.pi := sub_lt_sub_left h8 4
    have hnum : (2 : ℝ) ^ 2 < 3 * (4 - 8 / (3.14 : ℝ)) := by norm_num
    linarith
  have hu₁_sq : 3 * vdcC0 * vdcU1 ^ 2 = 1 := by
    dsimp [vdcU1]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    field_simp [hc₀_pos.ne']
  have hJ_u₁ : 2 * vdcU1 ^ (1 / 2 : ℝ) - (6 / 5 : ℝ) * vdcC0 * vdcU1 ^ (5 / 2 : ℝ) =
      (8 / 5 : ℝ) * vdcU1 ^ (1 / 2 : ℝ) := by
    have hpow : vdcU1 ^ (5 / 2 : ℝ) = vdcU1 ^ 2 * vdcU1 ^ (1 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 2 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hu₁_pos, Real.rpow_two]
    rw [hpow]
    linear_combination -(2 / 5 : ℝ) * vdcU1 ^ (1 / 2 : ℝ) * hu₁_sq
  have hJ_cont : ContinuousOn (vdcJ r) (Ioi 0) := by
    unfold vdcJ
    refine continuousOn_const.mul (Continuous.continuousOn ?_)
    refine Continuous.if_le ?_ continuous_const continuous_id continuous_const fun u hu ↦ ?_
    · exact ((Real.continuous_rpow_const (by norm_num)).const_mul 2).sub
        ((Real.continuous_rpow_const (by norm_num)).const_mul ((6 / 5 : ℝ) * vdcC0))
    · rw [hu, hJ_u₁]
  have hJ_deriv : ∀ u : ℝ, 0 < u → u ≠ vdcU1 →
      HasDerivAt (vdcJ r) (max (vdcH' u) 0 * (2 * r * u) ^ (-(1 / 2 : ℝ))) u := by
    intro u hu hu_ne
    have h2ru : (2 * r * u) ^ (-(1 / 2 : ℝ)) =
        (2 * r) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) := Real.mul_rpow (by positivity) hu.le
    rcases lt_or_gt_of_ne hu_ne with hlt | hgt
    · have hev : ∀ᶠ v in 𝓝 u, vdcJ r v = (2 * r) ^ (-(1 / 2 : ℝ)) *
          (2 * v ^ (1 / 2 : ℝ) - (6 / 5 : ℝ) * vdcC0 * v ^ (5 / 2 : ℝ)) := by
        filter_upwards [eventually_lt_nhds hlt] with v hv
        simp only [vdcJ, hv.le, ↓reduceIte]
      have hd1 : HasDerivAt (fun v : ℝ ↦ v ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ))) u := by
        convert Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hu.ne') using 2; norm_num
      have hd2 : HasDerivAt (fun v : ℝ ↦ v ^ (5 / 2 : ℝ)) ((5 / 2 : ℝ) * u ^ (3 / 2 : ℝ)) u := by
        convert Real.hasDerivAt_rpow_const (p := (5 / 2 : ℝ)) (Or.inl hu.ne') using 2; norm_num
      have hd_comb : HasDerivAt (fun v : ℝ ↦ (2 * r) ^ (-(1 / 2 : ℝ)) *
          (2 * v ^ (1 / 2 : ℝ) - (6 / 5 : ℝ) * vdcC0 * v ^ (5 / 2 : ℝ)))
          ((1 - 3 * vdcC0 * u ^ 2) * (2 * r * u) ^ (-(1 / 2 : ℝ))) u := by
        refine (((hd1.const_mul 2).sub (hd2.const_mul ((6 / 5 : ℝ) * vdcC0))).const_mul
          ((2 * r) ^ (-(1 / 2 : ℝ)))).congr_deriv ?_
        have hpow : u ^ (3 / 2 : ℝ) = u ^ 2 * u ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hu]; norm_num
        rw [h2ru, hpow]
        ring
      have hh'_pos : 0 ≤ 1 - 3 * vdcC0 * u ^ 2 := by
        rw [sub_nonneg]
        have hu2 : u ^ 2 ≤ vdcU1 ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 3 * vdcC0 by positivity)
        linarith
      simp only [vdcH', hlt.le.trans hu₁_lt_half.le, ↓reduceIte, max_eq_left hh'_pos]
      exact hd_comb.congr_of_eventuallyEq hev
    · have hev : ∀ᶠ v in 𝓝 u, vdcJ r v = (2 * r) ^ (-(1 / 2 : ℝ)) *
          ((8 / 5 : ℝ) * vdcU1 ^ (1 / 2 : ℝ)) := by
        filter_upwards [eventually_gt_nhds hgt] with v hv
        simp only [vdcJ, not_le.mpr hv, ↓reduceIte]
      have hh'_np : vdcH' u ≤ 0 := by
        dsimp [vdcH']
        split_ifs with hu_half
        · rw [sub_nonpos]
          have hu2 : vdcU1 ^ 2 ≤ u ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 3 * vdcC0 by positivity)
          linarith
        · exact le_rfl
      rw [max_eq_right hh'_np, zero_mul]
      exact (hasDerivAt_const u _).congr_of_eventuallyEq hev
  have hJ_bound : ∀ u : ℝ, 0 < u → 0 ≤ vdcJ r u ∧ vdcJ r u ≤ (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
    have hJu₁_le : vdcJ r vdcU1 ≤ (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
      simp only [vdcJ, le_rfl, ↓reduceIte, hJ_u₁]
      have hu₁_rpow : vdcU1 ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hu₁_pos.le hu₁_lt_half.le (by norm_num)
      have hmul : (2 * r) ^ (-(1 / 2 : ℝ)) * ((8 / 5 : ℝ) * vdcU1 ^ (1 / 2 : ℝ)) ≤
          (2 * r) ^ (-(1 / 2 : ℝ)) * ((8 / 5 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu₁_rpow (by norm_num)) (by positivity)
      refine hmul.trans_eq ?_
      have h2r : (2 * r) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) :=
        Real.mul_rpow zero_le_two hr.le
      have hhalf : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, ← mul_inv,
          ← Real.rpow_add zero_lt_two]
        norm_num
      calc (2 * r) ^ (-(1 / 2 : ℝ)) * ((8 / 5 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ))
          = (8 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) *
              ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by rw [h2r]; ring
        _ = (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by rw [hhalf]; ring
    intro u hu
    by_cases hu_le : u ≤ vdcU1
    · constructor
      · simp only [vdcJ, hu_le, ↓reduceIte]
        refine mul_nonneg (by positivity) ?_
        have hpow : u ^ (5 / 2 : ℝ) = u ^ 2 * u ^ (1 / 2 : ℝ) := by
          rw [show (5 / 2 : ℝ) = 2 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hu, Real.rpow_two]
        rw [hpow]
        have hu2 : 3 * vdcC0 * u ^ 2 ≤ 1 := by
          have : u ^ 2 ≤ vdcU1 ^ 2 := by nlinarith
          nlinarith [hu₁_sq]
        have : 0 ≤ (2 - (6 / 5 : ℝ) * vdcC0 * u ^ 2) * u ^ (1 / 2 : ℝ) :=
          mul_nonneg (by linarith) (Real.rpow_nonneg hu.le _)
        linarith
      · refine le_trans ?_ hJu₁_le
        have hmono_left : MonotoneOn (vdcJ r) (Ioc 0 vdcU1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 vdcU1)
            (hJ_cont.mono Ioc_subset_Ioi_self) ?_ ?_
          · intro v hv
            rw [interior_Ioc] at hv
            exact (hJ_deriv v hv.1 hv.2.ne).differentiableAt.differentiableWithinAt
          · intro v hv
            rw [interior_Ioc] at hv
            rw [(hJ_deriv v hv.1 hv.2.ne).deriv]
            exact mul_nonneg (le_max_right _ _)
              (Real.rpow_nonneg (mul_nonneg (by positivity) hv.1.le) _)
        exact hmono_left ⟨hu, hu_le⟩ ⟨hu₁_pos, le_rfl⟩ hu_le
    · push Not at hu_le
      have hJu_eq : vdcJ r u = vdcJ r vdcU1 := by
        simp only [vdcJ, not_le.mpr hu_le, le_rfl, ↓reduceIte, hJ_u₁]
      rw [hJu_eq]
      refine ⟨?_, hJu₁_le⟩
      simp only [vdcJ, le_rfl, ↓reduceIte, hJ_u₁]; positivity
  exact ⟨hc₀_pos, hh_half, hh_cont, hh_deriv, hΦ_deriv, hΦ_norm, hh_nonneg, hh_le_id,
    hu₁_pos, hu₁_lt_half, hu₁_sq, hJ_bound⟩

/-- One-sided second-derivative oscillatory integral bound: if `c ≤ d`, `0 < r ≤ g'' x` on `[c, d]`,
and `0 ≤ g' c`, then `‖∫ x in c..d, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤
(4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ))`. -/
theorem norm_integral_exp_two_pi_mul_I_le_of_second_deriv_nonneg {c d r : ℝ} (hcd : c ≤ d)
    (hr : 0 < r) {g g' g'' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc c d, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc c d, HasDerivAt g' (g'' x) x)
    (hg''_cont : ContinuousOn g'' (Icc c d))
    (hg'_c : 0 ≤ g' c)
    (hg''_ge : ∀ x ∈ Icc c d, r ≤ g'' x) :
    ‖∫ x in c..d, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤
      (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · simp only [intervalIntegral.integral_same, norm_zero]
    positivity
  let φ : ℝ → ℝ := fun x ↦ g x - g c
  have hφ_deriv : ∀ x ∈ Icc c d, HasDerivAt φ (g' x) x := fun x hx ↦
    (hg x hx).sub_const (g c)
  have hg'_ge : ∀ x ∈ Icc c d, r * (x - c) ≤ g' x := by
    have hmono : MonotoneOn (fun u : ℝ ↦ g' u - r * u) (Icc c d) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc c d) ?_ ?_ ?_
      · intro x hx
        exact ((hg' x hx).continuousAt.sub
          (continuousAt_const.mul continuousAt_id)).continuousWithinAt
      · intro x hx
        exact ((hg' x (interior_subset hx)).sub
          ((hasDerivAt_id x).const_mul r)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hd : HasDerivAt (fun u : ℝ ↦ g' u - r * u) (g'' x - r) x :=
          ((hg' x (interior_subset hx)).sub ((hasDerivAt_id x).const_mul r)).congr_deriv (by ring)
        rw [hd.deriv]
        linarith [hg''_ge x (interior_subset hx)]
    intro x hx
    have h1 := hmono ⟨le_rfl, hcd⟩ hx hx.1
    linarith
  have hg'_nonneg : ∀ x ∈ Icc c d, 0 ≤ g' x := fun x hx ↦
    le_trans (mul_nonneg hr.le (sub_nonneg.mpr hx.1)) (hg'_ge x hx)
  have hφ_nonneg : ∀ x ∈ Icc c d, 0 ≤ φ x := by
    have hmono : MonotoneOn φ (Icc c d) :=
      monotoneOn_of_deriv_nonneg (convex_Icc c d)
        (fun x hx ↦ (hφ_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hφ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hφ_deriv x (interior_subset hx)).deriv]
          exact hg'_nonneg x (interior_subset hx))
    intro x hx
    have h1 := hmono ⟨le_rfl, hcd⟩ hx hx.1
    dsimp [φ] at h1
    linarith
  have hφ_upper : ∀ x ∈ Icc c d, φ x ≤ g' x * (x - c) := by
    intro x hx
    have hmono : MonotoneOn (fun u : ℝ ↦ g' x * u - φ u) (Icc c x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc c x) ?_ ?_ ?_
      · intro u hu
        exact ((continuousAt_const.mul continuousAt_id).sub
          (hφ_deriv u ⟨hu.1, hu.2.trans hx.2⟩).continuousAt).continuousWithinAt
      · intro u hu
        have hu' : u ∈ Icc c d := ⟨(interior_subset hu).1, (interior_subset hu).2.trans hx.2⟩
        exact (((hasDerivAt_id u).const_mul (g' x)).sub
          (hφ_deriv u hu')).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Icc c d := ⟨(interior_subset hu).1, (interior_subset hu).2.trans hx.2⟩
        have hd : HasDerivAt (fun v : ℝ ↦ g' x * v - φ v) (g' x - g' u) u :=
          (((hasDerivAt_id u).const_mul (g' x)).sub (hφ_deriv u hu')).congr_deriv (by ring)
        rw [hd.deriv]
        have hg'_inc : g' u ≤ g' x := by
          have hm : MonotoneOn g' (Icc c d) :=
            monotoneOn_of_deriv_nonneg (convex_Icc c d)
              (fun v hv ↦ (hg' v hv).continuousAt.continuousWithinAt)
              (fun v hv ↦ (hg' v (interior_subset hv)).differentiableAt.differentiableWithinAt)
              (fun v hv ↦ by
                rw [(hg' v (interior_subset hv)).deriv]
                linarith [hg''_ge v (interior_subset hv)])
          exact hm hu' hx (interior_subset hu).2
        linarith
    have h1 := hmono ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
    dsimp [φ] at h1
    linarith
  have hg'_sq_ge : ∀ x ∈ Icc c d, 2 * r * φ x ≤ g' x ^ 2 := by
    have hmono : MonotoneOn (fun u : ℝ ↦ g' u ^ 2 - 2 * r * φ u) (Icc c d) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc c d) ?_ ?_ ?_
      · intro x hx
        exact (((hg' x hx).continuousAt.pow 2).sub
          (continuousAt_const.mul (hφ_deriv x hx).continuousAt)).continuousWithinAt
      · intro x hx
        have hx' := interior_subset hx
        exact (((hg' x hx').pow 2).sub
          ((hφ_deriv x hx').const_mul (2 * r))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hd : HasDerivAt (fun u : ℝ ↦ g' u ^ 2 - 2 * r * φ u)
            (2 * g' x * (g'' x - r)) x :=
          (((hg' x hx').pow 2).sub ((hφ_deriv x hx').const_mul (2 * r))).congr_deriv (by ring)
        rw [hd.deriv]
        have h1 : 0 ≤ g' x := hg'_nonneg x hx'
        have h2 : 0 ≤ g'' x - r := sub_nonneg.mpr (hg''_ge x hx')
        positivity
    intro x hx
    have h1 := hmono ⟨le_rfl, hcd⟩ hx hx.1
    dsimp only at h1
    have hc0 : φ c = 0 := by simp [φ]
    rw [hc0, mul_zero, sub_zero] at h1
    have hsq : 0 ≤ g' c ^ 2 := sq_nonneg _
    linarith
  obtain ⟨hc₀_pos, hh_half, hh_cont, _hh_deriv, hΦ_deriv, hΦ_norm, _hh_nonneg, hh_le_id,
    hu₁_pos, _hu₁_lt_half, hu₁_sq, hJ_bound⟩ := vdc_aux_bounds hr
  have hφ_cont : ContinuousOn φ (Icc c d) := fun x hx ↦
    (hφ_deriv x hx).continuousAt.continuousWithinAt
  have hφ_smono : StrictMonoOn φ (Icc c d) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc c d) hφ_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hφ_deriv x (Ioo_subset_Icc_self hx)).deriv]
    have : 0 < r * (x - c) := mul_pos hr (sub_pos.mpr hx.1)
    linarith [hg'_ge x (Ioo_subset_Icc_self hx)]
  have hstep2_le_half : ∀ u v : ℝ, c < u → u ≤ v → v ≤ d → φ v ≤ 1 / 2 →
      (g' v)⁻¹ * vdcH (φ v) + ∫ x in u..v, (g'' x / g' x ^ 2) * vdcH (φ x) =
        (g' u)⁻¹ * vdcH (φ u) + ∫ x in u..v, (1 - 3 * vdcC0 * φ x ^ 2) := by
    intro u v hcu huv hvd hφv
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp
    have hsub_cd : Icc u v ⊆ Icc c d := fun x hx ↦ ⟨hcu.le.trans hx.1, hx.2.trans hvd⟩
    have hg'_pos_uv : ∀ x ∈ Icc u v, 0 < g' x := fun x hx ↦ by
      have : 0 < r * (u - c) := mul_pos hr (sub_pos.mpr hcu)
      have : r * (u - c) ≤ r * (x - c) := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hr.le
      linarith [hg'_ge x (hsub_cd hx)]
    have hφ_le_uv : ∀ x ∈ Icc u v, φ x ≤ 1 / 2 := fun x hx ↦
      (hφ_smono.monotoneOn (hsub_cd hx) (hsub_cd ⟨huv, le_rfl⟩) hx.2).trans hφv
    have hh_eq_uv : ∀ x ∈ Icc u v, vdcH (φ x) = φ x - vdcC0 * φ x ^ 3 := fun x hx ↦ by
      simp only [vdcH, hφ_le_uv x hx, ↓reduceIte]
    have hd_fh : ∀ x ∈ uIcc u v,
        HasDerivAt (fun z : ℝ ↦ -(g' z)⁻¹ * (φ z - vdcC0 * φ z ^ 3))
          ((g'' x / g' x ^ 2) * (φ x - vdcC0 * φ x ^ 3) - (1 - 3 * vdcC0 * φ x ^ 2)) x := by
      intro x hx; rw [uIcc_of_le huv] at hx
      have hx' := hsub_cd hx
      have hgx_ne : g' x ≠ 0 := (hg'_pos_uv x hx).ne'
      have hd1 : HasDerivAt (fun z : ℝ ↦ -(g' z)⁻¹) (g'' x / g' x ^ 2) x := by
        refine ((hg' x hx').inv hgx_ne).neg.congr_deriv ?_
        field_simp [hgx_ne]
      have hd2 : HasDerivAt (fun z : ℝ ↦ φ z - vdcC0 * φ z ^ 3)
          ((1 - 3 * vdcC0 * φ x ^ 2) * g' x) x :=
        ((hφ_deriv x hx').sub (((hφ_deriv x hx').pow 3).const_mul vdcC0)).congr_deriv (by ring)
      refine (hd1.mul hd2).congr_deriv ?_
      field_simp [hgx_ne]
      ring
    have hc_fh : ContinuousOn (fun x : ℝ ↦
        (g'' x / g' x ^ 2) * (φ x - vdcC0 * φ x ^ 3) - (1 - 3 * vdcC0 * φ x ^ 2)) (uIcc u v) := by
      rw [uIcc_of_le huv]; intro x hx
      have hx' := hsub_cd hx
      have hgx_ne : g' x ≠ 0 := (hg'_pos_uv x hx).ne'
      have hc1 : ContinuousWithinAt (fun z : ℝ ↦ g'' z / g' z ^ 2) (Icc u v) x :=
        (hg''_cont.mono hsub_cd x hx).div
          (((hg' x hx').continuousAt.pow 2).continuousWithinAt) (pow_ne_zero 2 hgx_ne)
      have hc2 : ContinuousWithinAt (fun z : ℝ ↦ φ z - vdcC0 * φ z ^ 3) (Icc u v) x :=
        ((hφ_cont.mono hsub_cd) x hx).sub
          (continuousWithinAt_const.mul
            ((Continuous.continuousAt (continuous_pow 3)).comp_continuousWithinAt
              (hφ_cont.mono hsub_cd x hx)))
      have hc3 : ContinuousWithinAt (fun z : ℝ ↦ 1 - 3 * vdcC0 * φ z ^ 2) (Icc u v) x :=
        continuousWithinAt_const.sub
          (continuousWithinAt_const.mul
            ((Continuous.continuousAt (continuous_pow 2)).comp_continuousWithinAt
              (hφ_cont.mono hsub_cd x hx)))
      exact (hc1.mul hc2).sub hc3
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_fh hc_fh.intervalIntegrable
    have hφ_uv : ContinuousOn φ (uIcc u v) := hφ_cont.mono (by rw [uIcc_of_le huv]; exact hsub_cd)
    have hi_a : IntervalIntegrable (fun x : ℝ ↦
        (g'' x / g' x ^ 2) * (φ x - vdcC0 * φ x ^ 3)) volume u v := by
      refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      have hx_icc : x ∈ Icc u v := by rwa [uIcc_of_le huv] at hx
      have hx' := hsub_cd hx_icc
      have hgx_ne : g' x ≠ 0 := (hg'_pos_uv x hx_icc).ne'
      have hc1 : ContinuousWithinAt (fun z : ℝ ↦ g'' z / g' z ^ 2) (uIcc u v) x := by
        rw [uIcc_of_le huv]
        exact (hg''_cont.mono hsub_cd x hx_icc).div
          (((hg' x hx').continuousAt.pow 2).continuousWithinAt) (pow_ne_zero 2 hgx_ne)
      have hc2 : ContinuousWithinAt (fun z : ℝ ↦ φ z - vdcC0 * φ z ^ 3) (uIcc u v) x :=
        (hφ_uv x hx).sub
          (continuousWithinAt_const.mul
            ((Continuous.continuousAt (continuous_pow 3)).comp_continuousWithinAt (hφ_uv x hx)))
      exact hc1.mul hc2
    have hi_b : IntervalIntegrable (fun x : ℝ ↦ 1 - 3 * vdcC0 * φ x ^ 2) volume u v := by
      refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      exact continuousWithinAt_const.sub
        (continuousWithinAt_const.mul
          ((Continuous.continuousAt (continuous_pow 2)).comp_continuousWithinAt (hφ_uv x hx)))
    rw [intervalIntegral.integral_sub hi_a hi_b] at hftc
    have hint_congr : (∫ x in u..v, (g'' x / g' x ^ 2) * vdcH (φ x)) =
        ∫ x in u..v, (g'' x / g' x ^ 2) * (φ x - vdcC0 * φ x ^ 3) := by
      rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [hh_eq_uv x ⟨hx.1.le, hx.2⟩]
    rw [hint_congr, hh_eq_uv v ⟨huv, le_rfl⟩, hh_eq_uv u ⟨le_rfl, huv⟩]
    linarith
  have hstep2_ge_half : ∀ u v : ℝ, c < u → u ≤ v → v ≤ d → 1 / 2 ≤ φ u →
      (g' v)⁻¹ * vdcH (φ v) + ∫ x in u..v, (g'' x / g' x ^ 2) * vdcH (φ x) =
        (g' u)⁻¹ * vdcH (φ u) := by
    intro u v hcu huv hvd hφu
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp
    have hsub_cd : Icc u v ⊆ Icc c d := fun x hx ↦ ⟨hcu.le.trans hx.1, hx.2.trans hvd⟩
    have hg'_pos_uv : ∀ x ∈ Icc u v, 0 < g' x := fun x hx ↦ by
      have : 0 < r * (u - c) := mul_pos hr (sub_pos.mpr hcu)
      have : r * (u - c) ≤ r * (x - c) := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hr.le
      linarith [hg'_ge x (hsub_cd hx)]
    have hφ_ge_uv : ∀ x ∈ Icc u v, 1 / 2 ≤ φ x := fun x hx ↦
      hφu.trans (hφ_smono.monotoneOn (hsub_cd ⟨le_rfl, huv⟩) (hsub_cd hx) hx.1)
    have hh_eq_uv : ∀ x ∈ Icc u v, vdcH (φ x) = 1 / Real.pi := fun x hx ↦ by
      by_cases heq : φ x = 1 / 2
      · simp only [vdcH, heq, le_rfl, ↓reduceIte]; exact hh_half
      · have hgt : ¬ φ x ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne (hφ_ge_uv x hx) (Ne.symm heq))
        simp only [vdcH, hgt, ↓reduceIte]
    have hd_fh : ∀ x ∈ uIcc u v,
        HasDerivAt (fun z : ℝ ↦ -(g' z)⁻¹ * (1 / Real.pi))
          ((g'' x / g' x ^ 2) * (1 / Real.pi)) x := by
      intro x hx; rw [uIcc_of_le huv] at hx
      have hx' := hsub_cd hx
      have hgx_ne : g' x ≠ 0 := (hg'_pos_uv x hx).ne'
      have hd1 : HasDerivAt (fun z : ℝ ↦ -(g' z)⁻¹) (g'' x / g' x ^ 2) x := by
        refine ((hg' x hx').inv hgx_ne).neg.congr_deriv ?_
        field_simp [hgx_ne]
      exact (hd1.mul_const (1 / Real.pi)).congr_deriv (by ring)
    have hc_fh : ContinuousOn (fun x : ℝ ↦ (g'' x / g' x ^ 2) * (1 / Real.pi)) (uIcc u v) := by
      rw [uIcc_of_le huv]; intro x hx
      have hx' := hsub_cd hx
      have hgx_ne : g' x ≠ 0 := (hg'_pos_uv x hx).ne'
      exact ((hg''_cont.mono hsub_cd x hx).div
        (((hg' x hx').continuousAt.pow 2).continuousWithinAt) (pow_ne_zero 2 hgx_ne)).mul_const _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_fh hc_fh.intervalIntegrable
    have hint_congr : (∫ x in u..v, (g'' x / g' x ^ 2) * vdcH (φ x)) =
        ∫ x in u..v, (g'' x / g' x ^ 2) * (1 / Real.pi) := by
      rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [hh_eq_uv x ⟨hx.1.le, hx.2⟩]
    rw [hint_congr, hh_eq_uv v ⟨huv, le_rfl⟩, hh_eq_uv u ⟨le_rfl, huv⟩]
    linarith
  have hstep3_le_u₁ : ∀ u v : ℝ, c < u → u ≤ v → v ≤ d → φ v ≤ vdcU1 →
      ∫ x in u..v, (1 - 3 * vdcC0 * φ x ^ 2) ≤ vdcJ r (φ v) - vdcJ r (φ u) := by
    intro u v hcu huv hvd hφv
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp
    have hsub_cd : Icc u v ⊆ Icc c d := fun x hx ↦ ⟨hcu.le.trans hx.1, hx.2.trans hvd⟩
    have hφ_uv : ContinuousOn φ (uIcc u v) := hφ_cont.mono (by rw [uIcc_of_le huv]; exact hsub_cd)
    have hφ_pos_uv : ∀ x ∈ Icc u v, 0 < φ x := fun x hx ↦ by
      have h1 : 0 < r * (u - c) := mul_pos hr (sub_pos.mpr hcu)
      have h2 : φ c < φ u := hφ_smono ⟨le_rfl, hcd⟩ (hsub_cd ⟨le_rfl, huv⟩) hcu
      have h3 : φ u ≤ φ x := hφ_smono.monotoneOn (hsub_cd ⟨le_rfl, huv⟩) (hsub_cd hx) hx.1
      have hc0 : φ c = 0 := by simp [φ]
      linarith
    have hφ_le_uv : ∀ x ∈ Icc u v, φ x ≤ vdcU1 := fun x hx ↦
      (hφ_smono.monotoneOn (hsub_cd hx) (hsub_cd ⟨huv, le_rfl⟩) hx.2).trans hφv
    have hJ_eq_uv : ∀ x ∈ Icc u v, vdcJ r (φ x) = (2 * r) ^ (-(1 / 2 : ℝ)) *
        (2 * φ x ^ (1 / 2 : ℝ) - (6 / 5 : ℝ) * vdcC0 * φ x ^ (5 / 2 : ℝ)) := fun x hx ↦ by
      simp only [vdcJ, hφ_le_uv x hx, ↓reduceIte]
    let derivJ : ℝ → ℝ := fun x ↦
      (1 - 3 * vdcC0 * φ x ^ 2) * (2 * r * φ x) ^ (-(1 / 2 : ℝ)) * g' x
    have hd_j : ∀ x ∈ uIcc u v,
        HasDerivAt (fun z : ℝ ↦ (2 * r) ^ (-(1 / 2 : ℝ)) *
          (2 * φ z ^ (1 / 2 : ℝ) - (6 / 5 : ℝ) * vdcC0 * φ z ^ (5 / 2 : ℝ))) (derivJ x) x := by
      intro x hx; rw [uIcc_of_le huv] at hx
      have hx' := hsub_cd hx
      have hφx := hφ_pos_uv x hx
      have hd1 : HasDerivAt (fun z : ℝ ↦ φ z ^ (1 / 2 : ℝ))
          ((1 / 2 : ℝ) * φ x ^ (-(1 / 2 : ℝ)) * g' x) x := by
        convert HasDerivAt.rpow_const (hφ_deriv x hx') (p := (1 / 2 : ℝ)) (Or.inl hφx.ne') using 1
        norm_num; ring
      have hd2 : HasDerivAt (fun z : ℝ ↦ φ z ^ (5 / 2 : ℝ))
          ((5 / 2 : ℝ) * φ x ^ (3 / 2 : ℝ) * g' x) x := by
        convert HasDerivAt.rpow_const (hφ_deriv x hx') (p := (5 / 2 : ℝ)) (Or.inl hφx.ne') using 1
        norm_num; ring
      refine (((hd1.const_mul 2).sub (hd2.const_mul ((6 / 5 : ℝ) * vdcC0))).const_mul
        ((2 * r) ^ (-(1 / 2 : ℝ)))).congr_deriv ?_
      dsimp [derivJ]
      have hpow1 : (2 * r * φ x) ^ (-(1 / 2 : ℝ)) =
          (2 * r) ^ (-(1 / 2 : ℝ)) * φ x ^ (-(1 / 2 : ℝ)) :=
        Real.mul_rpow (by positivity) hφx.le
      have hpow2 : φ x ^ (3 / 2 : ℝ) = φ x ^ 2 * φ x ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hφx]
        norm_num
      rw [hpow1, hpow2]
      ring
    have hc_j : ContinuousOn derivJ (uIcc u v) := by
      rw [uIcc_of_le huv]; intro x hx
      have hx' := hsub_cd hx
      have hφx := hφ_pos_uv x hx
      dsimp [derivJ]
      have hc1 : ContinuousWithinAt (fun z : ℝ ↦ 1 - 3 * vdcC0 * φ z ^ 2) (Icc u v) x :=
        continuousWithinAt_const.sub
          (continuousWithinAt_const.mul
            ((Continuous.continuousAt (continuous_pow 2)).comp_continuousWithinAt
              (hφ_cont.mono hsub_cd x hx)))
      have hc2 : ContinuousWithinAt (fun z : ℝ ↦ (2 * r * φ z) ^ (-(1 / 2 : ℝ))) (Icc u v) x :=
        ContinuousAt.comp_continuousWithinAt
          (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity)))
          (continuousWithinAt_const.mul ((hφ_cont.mono hsub_cd) x hx))
      exact (hc1.mul hc2).mul (hg' x hx').continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_j hc_j.intervalIntegrable
    have hi_lhs : IntervalIntegrable (fun x : ℝ ↦ 1 - 3 * vdcC0 * φ x ^ 2) volume u v := by
      refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      exact continuousWithinAt_const.sub
        (continuousWithinAt_const.mul
          ((Continuous.continuousAt (continuous_pow 2)).comp_continuousWithinAt (hφ_uv x hx)))
    rw [hJ_eq_uv v ⟨huv, le_rfl⟩, hJ_eq_uv u ⟨le_rfl, huv⟩, ← hftc]
    refine intervalIntegral.integral_mono_on huv hi_lhs hc_j.intervalIntegrable fun x hx ↦ ?_
    have hx' := hsub_cd hx
    have hφx := hφ_pos_uv x hx
    have hnum_nn : 0 ≤ 1 - 3 * vdcC0 * φ x ^ 2 := by
      have hle := hφ_le_uv x hx
      have hsq : φ x ^ 2 ≤ vdcU1 ^ 2 := by nlinarith
      nlinarith [hu₁_sq]
    have hsq_g : Real.sqrt (2 * r * φ x) ≤ g' x := by
      rw [Real.sqrt_le_iff]
      exact ⟨hg'_nonneg x hx', hg'_sq_ge x hx'⟩
    have hprod_ge : 1 ≤ (2 * r * φ x) ^ (-(1 / 2 : ℝ)) * g' x := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        inv_mul_eq_div, one_le_div (Real.sqrt_pos.mpr (by positivity))]
      exact hsq_g
    dsimp [derivJ]
    calc 1 - 3 * vdcC0 * φ x ^ 2
        = (1 - 3 * vdcC0 * φ x ^ 2) * 1 := (mul_one _).symm
      _ ≤ (1 - 3 * vdcC0 * φ x ^ 2) * ((2 * r * φ x) ^ (-(1 / 2 : ℝ)) * g' x) :=
          mul_le_mul_of_nonneg_left hprod_ge hnum_nn
      _ = (1 - 3 * vdcC0 * φ x ^ 2) * (2 * r * φ x) ^ (-(1 / 2 : ℝ)) * g' x := by ring
  have hstep3_ge_u₁ : ∀ u v : ℝ, c < u → u ≤ v → v ≤ d → vdcU1 ≤ φ u →
      ∫ x in u..v, (1 - 3 * vdcC0 * φ x ^ 2) ≤ 0 := by
    intro u v hcu huv hvd hφu
    have hsub_cd : Icc u v ⊆ Icc c d := fun x hx ↦ ⟨hcu.le.trans hx.1, hx.2.trans hvd⟩
    have hφ_uv : ContinuousOn φ (uIcc u v) := hφ_cont.mono (by rw [uIcc_of_le huv]; exact hsub_cd)
    have hi_lhs : IntervalIntegrable (fun x : ℝ ↦ 1 - 3 * vdcC0 * φ x ^ 2) volume u v := by
      refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      exact continuousWithinAt_const.sub
        (continuousWithinAt_const.mul
          ((Continuous.continuousAt (continuous_pow 2)).comp_continuousWithinAt (hφ_uv x hx)))
    have hzero : (∫ _x in u..v, (0 : ℝ)) = 0 := by simp
    rw [← hzero]
    refine intervalIntegral.integral_mono_on huv hi_lhs intervalIntegrable_const fun x hx ↦ ?_
    have hφ_ge : vdcU1 ≤ φ x :=
      hφu.trans (hφ_smono.monotoneOn (hsub_cd ⟨le_rfl, huv⟩) (hsub_cd hx) hx.1)
    have hsq : vdcU1 ^ 2 ≤ φ x ^ 2 := by nlinarith
    nlinarith [hu₁_sq]
  have hbound_eps : ∀ ε : ℝ, c < ε → ε < d →
      ‖∫ x in c..d, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤
        3 * (ε - c) + (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
    intro ε hce hεd
    have hsub_cd : Icc ε d ⊆ Icc c d := fun x hx ↦ ⟨hce.le.trans hx.1, hx.2⟩
    have hg'_pos_εd : ∀ x ∈ Icc ε d, 0 < g' x := fun x hx ↦ by
      have : 0 < r * (ε - c) := mul_pos hr (sub_pos.mpr hce)
      have : r * (ε - c) ≤ r * (x - c) := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hr.le
      linarith [hg'_ge x (hsub_cd hx)]
    have hφ_pos_ε : 0 < φ ε := by
      have hc0 : φ c = 0 := by simp [φ]
      linarith [hφ_smono ⟨le_rfl, hcd⟩ ⟨hce.le, hεd.le⟩ hce]
    have hφ_pos_d : 0 < φ d := hφ_pos_ε.trans (hφ_smono ⟨hce.le, hεd.le⟩ ⟨hcd, le_rfl⟩ hεd)
    have hi_exp_cd : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))) volume c d := by
      refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      rw [uIcc_of_le hcd] at hx
      exact (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp
          (hφ_deriv x hx).continuousAt))).continuousWithinAt
    have hsplit_c : (∫ x in c..d, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))) =
        (∫ x in c..ε, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))) +
        ∫ x in ε..d, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hi_exp_cd.mono_set
          (uIcc_subset_uIcc_left (by rw [uIcc_of_le hcd]; exact ⟨hce.le, hεd.le⟩)))
        (hi_exp_cd.mono_set
          (uIcc_subset_uIcc_right (by rw [uIcc_of_le hcd]; exact ⟨hce.le, hεd.le⟩)))).symm
    have hhead_norm :
        ‖∫ x in c..ε, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))‖ ≤ ε - c := by
      calc ‖∫ x in c..ε, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))‖
          ≤ ∫ x in c..ε, ‖Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hce.le
        _ = ∫ _x in c..ε, (1 : ℝ) := by
            refine intervalIntegral.integral_congr fun x _ ↦ ?_
            have ha : 2 * Real.pi * Complex.I * (φ x : ℂ) =
                ((2 * Real.pi * φ x : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [ha, Complex.norm_exp_ofReal_mul_I]
        _ = ε - c := by simp
    have hibp1 : (∫ x in ε..d, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))) =
        ((g' d)⁻¹ : ℂ) * vdcPhi (φ d) - ((g' ε)⁻¹ : ℂ) * vdcPhi (φ ε) -
        ∫ x in ε..d, ((-(g'' x / g' x ^ 2) : ℝ) : ℂ) * vdcPhi (φ x) := by
      have hu_d : ∀ x ∈ uIcc ε d, HasDerivAt (fun z : ℝ ↦ ((g' z)⁻¹ : ℂ))
          (((-(g'' x / g' x ^ 2) : ℝ) : ℂ)) x := by
        intro x hx; rw [uIcc_of_le hεd.le] at hx
        have hx' := hsub_cd hx
        have hgx_ne : g' x ≠ 0 := (hg'_pos_εd x hx).ne'
        have hd1 : HasDerivAt (fun z : ℝ ↦ (g' z)⁻¹) (-(g'' x / g' x ^ 2)) x := by
          refine ((hg' x hx').inv hgx_ne).congr_deriv ?_
          field_simp [hgx_ne]
        simpa using hd1.ofReal_comp
      have hv_d : ∀ x ∈ uIcc ε d, HasDerivAt (fun z : ℝ ↦ vdcPhi (φ z))
          (((g' x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))) x := by
        intro x hx; rw [uIcc_of_le hεd.le] at hx
        refine ((hΦ_deriv (φ x)).scomp x (hφ_deriv x (hsub_cd hx))).congr_deriv ?_
        rw [Complex.real_smul]
      have hu'_c : IntervalIntegrable
          (fun x : ℝ ↦ (((-(g'' x / g' x ^ 2) : ℝ) : ℂ))) volume ε d := by
        refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
        rw [uIcc_of_le hεd.le] at hx
        have hx' := hsub_cd hx
        have hgx_ne : g' x ≠ 0 := (hg'_pos_εd x hx).ne'
        have hquot : ContinuousWithinAt (fun z : ℝ ↦ g'' z / g' z ^ 2) [[ε, d]] x := by
          rw [uIcc_of_le hεd.le]
          exact (hg''_cont.mono hsub_cd x hx).div
            (((hg' x hx').continuousAt.pow 2).continuousWithinAt) (pow_ne_zero 2 hgx_ne)
        exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (continuousAt_neg.comp_continuousWithinAt hquot)
      have hv'_c : IntervalIntegrable (fun x : ℝ ↦
          ((g' x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))) volume ε d := by
        refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
        rw [uIcc_of_le hεd.le] at hx
        have hx' := hsub_cd hx
        exact ((Complex.continuous_ofReal.continuousAt.comp (hg' x hx').continuousAt).mul
          (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
            (Complex.continuous_ofReal.continuousAt.comp
              (hφ_deriv x hx').continuousAt)))).continuousWithinAt
      have hmul_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_d hv_d hu'_c hv'_c
      have hcongr_l : (∫ x in ε..d, ((g' x)⁻¹ : ℂ) *
          (((g' x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ)))) =
          ∫ x in ε..d, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ)) := by
        rw [intervalIntegral.integral_of_le hεd.le, intervalIntegral.integral_of_le hεd.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        have hgx_ne : (g' x : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (hg'_pos_εd x ⟨hx.1.le, hx.2⟩).ne'
        field_simp [hgx_ne]
      rw [← hcongr_l]
      exact hmul_ibp
    have htail_norm :
        ‖∫ x in ε..d, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))‖ ≤
          (g' ε)⁻¹ * vdcH (φ ε) +
          ((g' d)⁻¹ * vdcH (φ d) + ∫ x in ε..d, (g'' x / g' x ^ 2) * vdcH (φ x)) := by
      rw [hibp1]
      have hR_le : ‖∫ x in ε..d, ((-(g'' x / g' x ^ 2) : ℝ) : ℂ) * vdcPhi (φ x)‖ ≤
          ∫ x in ε..d, (g'' x / g' x ^ 2) * vdcH (φ x) := by
        calc ‖∫ x in ε..d, ((-(g'' x / g' x ^ 2) : ℝ) : ℂ) * vdcPhi (φ x)‖
            ≤ ∫ x in ε..d, ‖((-(g'' x / g' x ^ 2) : ℝ) : ℂ) * vdcPhi (φ x)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hεd.le
          _ ≤ ∫ x in ε..d, (g'' x / g' x ^ 2) * vdcH (φ x) := by
              have hi_l : IntervalIntegrable (fun x : ℝ ↦
                  ‖((-(g'' x / g' x ^ 2) : ℝ) : ℂ) * vdcPhi (φ x)‖) volume ε d := by
                refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
                have hx_icc : x ∈ Icc ε d := by rwa [uIcc_of_le hεd.le] at hx
                have hx' := hsub_cd hx_icc
                have hgx_ne : g' x ≠ 0 := (hg'_pos_εd x hx_icc).ne'
                have hquot : ContinuousWithinAt (fun z : ℝ ↦ g'' z / g' z ^ 2) [[ε, d]] x := by
                  rw [uIcc_of_le hεd.le]
                  exact (hg''_cont.mono hsub_cd x hx_icc).div
                    (((hg' x hx').continuousAt.pow 2).continuousWithinAt) (pow_ne_zero 2 hgx_ne)
                exact ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
                  (continuousAt_neg.comp_continuousWithinAt hquot)).mul
                  ((hΦ_deriv (φ x)).continuousAt.comp
                    (hφ_deriv x hx').continuousAt).continuousWithinAt).norm
              have hi_r : IntervalIntegrable (fun x : ℝ ↦
                  (g'' x / g' x ^ 2) * vdcH (φ x)) volume ε d := by
                refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
                have hx_icc : x ∈ Icc ε d := by rwa [uIcc_of_le hεd.le] at hx
                have hx' := hsub_cd hx_icc
                have hgx_ne : g' x ≠ 0 := (hg'_pos_εd x hx_icc).ne'
                have hquot : ContinuousWithinAt (fun z : ℝ ↦ g'' z / g' z ^ 2) [[ε, d]] x := by
                  rw [uIcc_of_le hεd.le]
                  exact (hg''_cont.mono hsub_cd x hx_icc).div
                    (((hg' x hx').continuousAt.pow 2).continuousWithinAt) (pow_ne_zero 2 hgx_ne)
                have hhφ : ContinuousWithinAt (fun z : ℝ ↦ vdcH (φ z)) [[ε, d]] x := by
                  rw [uIcc_of_le hεd.le]
                  exact hh_cont.continuousAt.comp_continuousWithinAt (hφ_cont.mono hsub_cd x hx_icc)
                exact hquot.mul hhφ
              refine intervalIntegral.integral_mono_on hεd.le hi_l hi_r fun x hx ↦ ?_
              have hx' := hsub_cd hx
              have hnn : 0 ≤ g'' x / g' x ^ 2 :=
                div_nonneg (hr.le.trans (hg''_ge x hx')) (sq_nonneg _)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_left (hΦ_norm (φ x) (hφ_nonneg x hx')) hnn
      have hb_d : ‖((g' d)⁻¹ : ℂ) * vdcPhi (φ d)‖ ≤ (g' d)⁻¹ * vdcH (φ d) := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hg'_pos_εd d ⟨hεd.le, le_rfl⟩)]
        exact mul_le_mul_of_nonneg_left (hΦ_norm (φ d) hφ_pos_d.le)
          (inv_nonneg.mpr (hg'_pos_εd d ⟨hεd.le, le_rfl⟩).le)
      have hb_ε : ‖((g' ε)⁻¹ : ℂ) * vdcPhi (φ ε)‖ ≤ (g' ε)⁻¹ * vdcH (φ ε) := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hg'_pos_εd ε ⟨le_rfl, hεd.le⟩)]
        exact mul_le_mul_of_nonneg_left (hΦ_norm (φ ε) hφ_pos_ε.le)
          (inv_nonneg.mpr (hg'_pos_εd ε ⟨le_rfl, hεd.le⟩).le)
      calc ‖((g' d)⁻¹ : ℂ) * vdcPhi (φ d) - ((g' ε)⁻¹ : ℂ) * vdcPhi (φ ε) -
            ∫ x in ε..d, ((-(g'' x / g' x ^ 2) : ℝ) : ℂ) * vdcPhi (φ x)‖
          ≤ ‖((g' d)⁻¹ : ℂ) * vdcPhi (φ d) - ((g' ε)⁻¹ : ℂ) * vdcPhi (φ ε)‖ +
            ‖∫ x in ε..d, ((-(g'' x / g' x ^ 2) : ℝ) : ℂ) * vdcPhi (φ x)‖ := norm_sub_le _ _
        _ ≤ ‖((g' d)⁻¹ : ℂ) * vdcPhi (φ d)‖ + ‖((g' ε)⁻¹ : ℂ) * vdcPhi (φ ε)‖ +
            ‖∫ x in ε..d, ((-(g'' x / g' x ^ 2) : ℝ) : ℂ) * vdcPhi (φ x)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (g' ε)⁻¹ * vdcH (φ ε) + ((g' d)⁻¹ * vdcH (φ d) +
            ∫ x in ε..d, (g'' x / g' x ^ 2) * vdcH (φ x)) := by linarith
    have hstep2_comb : (g' d)⁻¹ * vdcH (φ d) + ∫ x in ε..d, (g'' x / g' x ^ 2) * vdcH (φ x) ≤
        (g' ε)⁻¹ * vdcH (φ ε) + (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
      have hstep3_comb : ∀ u v : ℝ, c < u → u ≤ v → v ≤ d → φ v ≤ 1 / 2 →
          ∫ x in u..v, (1 - 3 * vdcC0 * φ x ^ 2) ≤ (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
        intro u v hcu huv hvd _
        have hsub_uv : Icc u v ⊆ Icc c d := fun x hx ↦ ⟨hcu.le.trans hx.1, hx.2.trans hvd⟩
        have hφu_pos : 0 < φ u := by
          have hc0 : φ c = 0 := by simp [φ]
          linarith [hφ_smono ⟨le_rfl, hcd⟩ (hsub_uv ⟨le_rfl, huv⟩) hcu]
        have hφv_pos : 0 < φ v :=
          hφu_pos.trans_le (hφ_smono.monotoneOn (hsub_uv ⟨le_rfl, huv⟩) (hsub_uv ⟨huv, le_rfl⟩) huv)
        by_cases hvu₁ : φ v ≤ vdcU1
        · exact (hstep3_le_u₁ u v hcu huv hvd hvu₁).trans
            (by linarith [(hJ_bound (φ v) hφv_pos).2, (hJ_bound (φ u) hφu_pos).1])
        push Not at hvu₁
        by_cases huu₁ : vdcU1 ≤ φ u
        · exact (hstep3_ge_u₁ u v hcu huv hvd huu₁).trans (by positivity)
        push Not at huu₁
        obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc huv (hφ_cont.mono hsub_uv)
          ⟨huu₁.le, hvu₁.le⟩
        have hi_p : IntervalIntegrable (fun x : ℝ ↦ 1 - 3 * vdcC0 * φ x ^ 2) volume u v := by
          refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
          rw [uIcc_of_le huv] at hx
          rw [uIcc_of_le huv]
          exact continuousWithinAt_const.sub
            (continuousWithinAt_const.mul
              ((Continuous.continuousAt (continuous_pow 2)).comp_continuousWithinAt
                (hφ_cont.mono hsub_uv x hx)))
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi_p.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le huv]; exact hx₁_mem)))
          (hi_p.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le huv]; exact hx₁_mem)))]
        have h1 := hstep3_le_u₁ u x₁ hcu hx₁_mem.1 (hx₁_mem.2.trans hvd) hx₁_eq.le
        have h2 := hstep3_ge_u₁ x₁ v (hcu.trans_le hx₁_mem.1) hx₁_mem.2 hvd hx₁_eq.ge
        linarith [(hJ_bound (φ x₁) (hx₁_eq ▸ hu₁_pos)).2, (hJ_bound (φ u) hφu_pos).1]
      by_cases hφd_half : φ d ≤ 1 / 2
      · rw [hstep2_le_half ε d hce hεd.le le_rfl hφd_half]
        linarith [hstep3_comb ε d hce hεd.le le_rfl hφd_half]
      push Not at hφd_half
      by_cases hφε_half : 1 / 2 ≤ φ ε
      · rw [hstep2_ge_half ε d hce hεd.le le_rfl hφε_half]
        linarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) by positivity]
      push Not at hφε_half
      obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hεd.le (hφ_cont.mono hsub_cd)
        ⟨hφε_half.le, hφd_half.le⟩
      have hi_q : IntervalIntegrable
          (fun x : ℝ ↦ (g'' x / g' x ^ 2) * vdcH (φ x)) volume ε d := by
        refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
        have hx_icc : x ∈ Icc ε d := by rwa [uIcc_of_le hεd.le] at hx
        have hx' := hsub_cd hx_icc
        have hgx_ne : g' x ≠ 0 := (hg'_pos_εd x hx_icc).ne'
        have hquot : ContinuousWithinAt (fun z : ℝ ↦ g'' z / g' z ^ 2) [[ε, d]] x := by
          rw [uIcc_of_le hεd.le]
          exact (hg''_cont.mono hsub_cd x hx_icc).div
            (((hg' x hx').continuousAt.pow 2).continuousWithinAt) (pow_ne_zero 2 hgx_ne)
        have hhφ : ContinuousWithinAt (fun z : ℝ ↦ vdcH (φ z)) [[ε, d]] x := by
          rw [uIcc_of_le hεd.le]
          exact hh_cont.continuousAt.comp_continuousWithinAt (hφ_cont.mono hsub_cd x hx_icc)
        exact hquot.mul hhφ
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi_q.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hεd.le]; exact hx₀_mem)))
        (hi_q.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hεd.le]; exact hx₀_mem)))]
      have h1 := hstep2_le_half ε x₀ hce hx₀_mem.1 hx₀_mem.2 hx₀_eq.le
      have h2 := hstep2_ge_half x₀ d (hce.trans_le hx₀_mem.1) hx₀_mem.2 le_rfl hx₀_eq.ge
      have h3 := hstep3_comb ε x₀ hce hx₀_mem.1 hx₀_mem.2 hx₀_eq.le
      linarith
    have heps_term : (g' ε)⁻¹ * vdcH (φ ε) ≤ ε - c := by
      have hg'ε_pos : 0 < g' ε := hg'_pos_εd ε ⟨le_rfl, hεd.le⟩
      calc (g' ε)⁻¹ * vdcH (φ ε)
          ≤ (g' ε)⁻¹ * φ ε := mul_le_mul_of_nonneg_left (hh_le_id (φ ε) hφ_pos_ε.le)
            (inv_nonneg.mpr hg'ε_pos.le)
        _ ≤ (g' ε)⁻¹ * (g' ε * (ε - c)) :=
            mul_le_mul_of_nonneg_left (hφ_upper ε ⟨hce.le, hεd.le⟩) (inv_nonneg.mpr hg'ε_pos.le)
        _ = ε - c := inv_mul_cancel_left₀ hg'ε_pos.ne' _
    have hnorm_g_φ :
        ‖∫ x in c..d, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ =
          ‖∫ x in c..d, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))‖ := by
      have hfactor : (∫ x in c..d, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (g c : ℂ)) *
            ∫ x in c..d, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [← Complex.exp_add]
        congr 1
        dsimp [φ]
        push_cast
        ring
      have ha : 2 * Real.pi * Complex.I * (g c : ℂ) =
          ((2 * Real.pi * g c : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hfactor, norm_mul, ha, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hnorm_g_φ, hsplit_c]
    calc ‖(∫ x in c..ε, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))) +
          ∫ x in ε..d, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))‖
        ≤ ‖∫ x in c..ε, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))‖ +
          ‖∫ x in ε..d, Complex.exp (2 * Real.pi * Complex.I * (φ x : ℂ))‖ := norm_add_le _ _
      _ ≤ 3 * (ε - c) + (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by linarith
  let seq : ℕ → ℝ := fun n ↦ 3 * ((d - c) / ((n : ℝ) + 2)) + (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ))
  have htend : Tendsto seq atTop (𝓝 ((4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)))) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h0 : Tendsto (fun n : ℕ ↦ (3 * (d - c)) * (((n : ℝ) + 2)⁻¹)) atTop (𝓝 0) := by
      simpa [mul_zero] using (h1.const_mul (3 * (d - c))).congr fun n ↦ by push_cast; ring
    simpa [zero_add] using (h0.add_const ((4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)))).congr fun n ↦ by
      dsimp [seq]; ring
  refine ge_of_tendsto' htend fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hce : c < c + (d - c) / ((n : ℝ) + 2) := by
    linarith [div_pos (sub_pos.mpr hcd_lt) hn_pos]
  have hεd : c + (d - c) / ((n : ℝ) + 2) < d := by
    have : (d - c) / ((n : ℝ) + 2) < d - c := div_lt_self (sub_pos.mpr hcd_lt) hn_gt1
    linarith
  have hb := hbound_eps (c + (d - c) / ((n : ℝ) + 2)) hce hεd
  dsimp [seq]
  linarith

/-- Two-sided second-derivative oscillatory integral bound: if `a ≤ b` and `0 < r ≤ g'' x` on
`[a, b]`, then `‖∫ x in a..b, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤
(8 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ))`. -/
theorem norm_integral_exp_two_pi_mul_I_le_of_second_deriv {a b r : ℝ} (hab : a ≤ b)
    (hr : 0 < r) {g g' g'' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg''_cont : ContinuousOn g'' (Icc a b))
    (hg''_ge : ∀ x ∈ Icc a b, r ≤ g'' x) :
    ‖∫ x in a..b, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤
      (8 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
  have hrefl : ∀ u v : ℝ, u ≤ v → (∀ x ∈ Icc u v, HasDerivAt g (g' x) x) →
      (∀ x ∈ Icc u v, HasDerivAt g' (g'' x) x) → ContinuousOn g'' (Icc u v) →
      (∀ x ∈ Icc u v, r ≤ g'' x) → g' v ≤ 0 →
      ‖∫ x in u..v, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤
        (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
    intro u v huv hgu hg'u hg''cu hg''geu hgv_np
    have hmap : ∀ x ∈ Icc u v, u + v - x ∈ Icc u v := fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hd_rev : ∀ x ∈ Icc u v, HasDerivAt (fun z : ℝ ↦ u + v - z) (-1) x := fun x _ ↦
      ((hasDerivAt_const x (u + v)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have h1 := norm_integral_exp_two_pi_mul_I_le_of_second_deriv_nonneg huv hr
      (g := fun x ↦ g (u + v - x)) (g' := fun x ↦ -g' (u + v - x))
      (g'' := fun x ↦ g'' (u + v - x))
      (fun x hx ↦ ((hgu _ (hmap x hx)).comp x (hd_rev x hx)).congr_deriv (by ring))
      (fun x hx ↦ (((hg'u _ (hmap x hx)).comp x (hd_rev x hx)).neg).congr_deriv (by ring))
      (fun x hx ↦ (hg''cu _ (hmap x hx)).comp (hd_rev x hx).continuousAt.continuousWithinAt
        (fun z hz ↦ hmap z hz))
      (by simp; linarith)
      (fun x hx ↦ hg''geu _ (hmap x hx))
    have hcomp : (∫ x in u..v, Complex.exp (2 * Real.pi * Complex.I * (g (u + v - x) : ℂ))) =
        ∫ x in u..v, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ)) := by
      rw [intervalIntegral.integral_comp_sub_left
        (fun z : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (g z : ℂ))) (u + v) (a := u) (b := v)]
      simp only [add_sub_cancel_right, add_sub_cancel_left]
    rwa [hcomp] at h1
  by_cases hga_nn : 0 ≤ g' a
  · exact (norm_integral_exp_two_pi_mul_I_le_of_second_deriv_nonneg hab hr hg hg' hg''_cont
      hga_nn hg''_ge).trans (by
      have : 0 ≤ r ^ (-(1 / 2 : ℝ)) := by positivity
      linarith)
  push Not at hga_nn
  by_cases hgb_np : g' b ≤ 0
  · exact (hrefl a b hab hg hg' hg''_cont hg''_ge hgb_np).trans (by
      have : 0 ≤ r ^ (-(1 / 2 : ℝ)) := by positivity
      linarith)
  push Not at hgb_np
  have hg'_cont : ContinuousOn g' (Icc a b) := fun x hx ↦ (hg' x hx).continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hab hg'_cont ⟨hga_nn.le, hgb_np.le⟩
  have hi_exp : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))) volume a b := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    exact (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp (hg x hx).continuousAt))).continuousWithinAt
  have hsub1 : Icc a x₀ ⊆ Icc a b := fun x hx ↦ ⟨hx.1, hx.2.trans hx₀_mem.2⟩
  have hsub2 : Icc x₀ b ⊆ Icc a b := fun x hx ↦ ⟨hx₀_mem.1.trans hx.1, hx.2⟩
  have hb1 := hrefl a x₀ hx₀_mem.1 (fun x hx ↦ hg x (hsub1 hx)) (fun x hx ↦ hg' x (hsub1 hx))
    (hg''_cont.mono hsub1) (fun x hx ↦ hg''_ge x (hsub1 hx)) hx₀_eq.le
  have hb2 := norm_integral_exp_two_pi_mul_I_le_of_second_deriv_nonneg hx₀_mem.2 hr
    (fun x hx ↦ hg x (hsub2 hx)) (fun x hx ↦ hg' x (hsub2 hx))
    (hg''_cont.mono hsub2) hx₀_eq.ge (fun x hx ↦ hg''_ge x (hsub2 hx))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi_exp.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact hx₀_mem)))
    (hi_exp.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hab]; exact hx₀_mem)))]
  calc ‖(∫ x in a..x₀, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))) +
        ∫ x in x₀..b, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖
      ≤ ‖∫ x in a..x₀, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ +
        ‖∫ x in x₀..b, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ := norm_add_le _ _
    _ ≤ (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) + (4 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) := add_le_add hb1 hb2
    _ = (8 / 5 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by ring

end Papers.arxiv_2510_02041
