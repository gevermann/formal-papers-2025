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

public import Papers.arxiv_2510_02041.TrigIntegrals

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Sawtooth Oscillatory Integral Bound for Bounded First Derivative

This module formalizes the Fourier-series sawtooth oscillatory integral estimates used in the proof
of Lemma 4.1 (`\label{lemma4.1}`, `riemann-zeta.tex` lines 399–408) of Liu, Ma, Chang, and Xiong
(`arXiv:2510.02041v1`):

- `Papers.arxiv_2510_02041.norm_integral_sawtooth_mul_deriv_exp_le`:
  `‖∫_a^b (x - ⌊x⌋ - 1/2) (2π i g'(x)) exp(2π i g(x)) dx‖ ≤ 4 / π` whenever
  `-1/2 ≤ g'(x) ≤ 1/2` and `g''(x) ≥ 0` on `[a, b]`.
- `Papers.arxiv_2510_02041.norm_integral_sawtooth_mul_deriv_exp_le_eta`:
  the corresponding bound `≤ 11 / 5 + (15 / 2) * η` when `-(1/2 + η/2) ≤ g'(x) ≤ 1/2 + η/2` for
  `0 ≤ η ≤ 1/2`.
- `Papers.arxiv_2510_02041.norm_integral_sawtooth_mul_deriv_exp_le_three_quarters`:
  uniform bound `≤ 6.01` when `-(0.76) ≤ g'(x) ≤ 0.76` and `g''(x) ≥ 0` on `[a, b]`.

## Source correspondence

- Analytical ingredient for `riemann-zeta.tex` Section 4.1, Lemma `\label{lemma4.1}` (Eq.
  `\label{89}`, lines 399–408).
-/

@[expose] public section

open Complex Real Filter Topology Set MeasureTheory Finset
open scoped Interval

namespace Papers.arxiv_2510_02041

private lemma ratio_pair_abs_le_eta (v : ℕ) {u η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hu_lo : -(1 / 2 + η / 2) ≤ u) (hu_hi : u ≤ 1 / 2 + η / 2) :
    let m : ℝ := (v : ℝ) + 1
    |u / (u + m)| + |u / (u - m)| ≤
      if v = 0 then 4 / 3 + (16 / 3) * η
      else (12 / 11) * (1 + η) * (1 / (2 * m + 1) + 1 / (2 * m - 1)) := by
  intro m
  have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) v]
  have hm_pos : 0 < m := by linarith
  have hden_p : 0 < m + u := by linarith
  have hden_m : 0 < m - u := by linarith
  have h1 : |u / (u + m)| = |u| / (m + u) := by
    rw [abs_div, abs_of_pos (by linarith : 0 < u + m), add_comm]
  have h2 : |u / (u - m)| = |u| / (m - u) := by
    have hneg : u - m = -(m - u) := by ring
    rw [hneg, div_neg, abs_neg, abs_div, abs_of_pos hden_m]
  rw [h1, h2]
  have habs_le : |u| ≤ 1 / 2 + η / 2 := abs_le.mpr ⟨hu_lo, hu_hi⟩
  have habs_nn : 0 ≤ |u| := abs_nonneg u
  have hsum_l : |u| / (m + u) + |u| / (m - u) = (2 * m * |u|) / ((m + u) * (m - u)) := by
    field_simp [hden_p.ne', hden_m.ne']
    ring
  rw [hsum_l]
  cases v with
  | zero =>
    have hm1 : m = 1 := by simp [m]
    simp only [hm1, ↓reduceIte]
    have hden1 : 0 < 1 - u ^ 2 := by nlinarith
    have hprod1 : (1 + u) * (1 - u) = 1 - u ^ 2 := by ring
    rw [hprod1, div_le_iff₀ hden1]
    have hu_sq : u ^ 2 ≤ (1 / 2 + η / 2) ^ 2 := by nlinarith
    have h1_u : 1 - u ^ 2 ≥ 3 / 4 - η / 2 - η ^ 2 / 4 := by linarith
    have hpoly : 4 * (1 + η) ≤ (4 / 3 + (16 / 3) * η) * (3 - 2 * η - η ^ 2) := by
      have : (4 / 3 + (16 / 3) * η) * (3 - 2 * η - η ^ 2) - 4 * (1 + η) =
          (4 / 3) * η * (7 - 9 * η - 4 * η ^ 2) := by ring
      nlinarith
    nlinarith
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hm2 : 2 ≤ m := by
      dsimp [m]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden_2p : 0 < 2 * m + 1 := by linarith
    have hden_2m : 0 < 2 * m - 1 := by linarith
    have hsum_r : (12 / 11) * (1 + η) * (1 / (2 * m + 1) + 1 / (2 * m - 1)) =
        ((48 / 11) * (1 + η) * m) / ((2 * m + 1) * (2 * m - 1)) := by
      field_simp [hden_2p.ne', hden_2m.ne']
      ring
    rw [hsum_r, div_le_div_iff₀ (mul_pos hden_p hden_m) (mul_pos hden_2p hden_2m)]
    have hu_sq : u ^ 2 ≤ 9 / 16 := by nlinarith
    have hprod_ge : 12 * ((m + u) * (m - u)) ≥ 11 * ((2 * m + 1) * (2 * m - 1)) / 4 := by
      have hdiff : 48 * ((m + u) * (m - u)) - 11 * ((2 * m + 1) * (2 * m - 1)) =
          4 * (m ^ 2 - 4) + (27 - 48 * u ^ 2) := by ring
      have hm_sq : 4 ≤ m ^ 2 := by nlinarith
      linarith
    have hnum_le : 2 * m * |u| ≤ m * (1 + η) := by nlinarith
    have hprod_pos : 0 < (2 * m + 1) * (2 * m - 1) := by positivity
    have hstep1 : 2 * m * |u| * ((2 * m + 1) * (2 * m - 1)) ≤
        m * (1 + η) * ((2 * m + 1) * (2 * m - 1)) :=
      mul_le_mul_of_nonneg_right hnum_le hprod_pos.le
    have hstep2 : m * (1 + η) * ((2 * m + 1) * (2 * m - 1)) ≤
        (48 / 11) * (1 + η) * m * ((m + u) * (m - u)) := by
      calc m * (1 + η) * ((2 * m + 1) * (2 * m - 1))
          = (m * (1 + η)) * ((2 * m + 1) * (2 * m - 1)) := by ring
        _ ≤ (m * (1 + η)) * ((48 / 11) * ((m + u) * (m - u))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (48 / 11) * (1 + η) * m * ((m + u) * (m - u)) := by ring
    linarith

private lemma ratio_pair_abs_le {u m : ℝ} (hm : 1 ≤ m) (hu_lo : -1 / 2 ≤ u) (hu_hi : u ≤ 1 / 2) :
    |u / (u + m)| + |u / (u - m)| ≤ 1 / (2 * m + 1) + 1 / (2 * m - 1) := by
  have hm_pos : 0 < m := by linarith
  have hden_p : 0 < m + u := by linarith
  have hden_m : 0 < m - u := by linarith
  have hden_2p : 0 < 2 * m + 1 := by linarith
  have hden_2m : 0 < 2 * m - 1 := by linarith
  have h1 : |u / (u + m)| = |u| / (m + u) := by
    rw [abs_div, abs_of_pos (by linarith : 0 < u + m), add_comm]
  have h2 : |u / (u - m)| = |u| / (m - u) := by
    have hneg : u - m = -(m - u) := by ring
    rw [hneg, div_neg, abs_neg, abs_div, abs_of_pos hden_m]
  rw [h1, h2]
  have habs_le : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hu_hi⟩
  have habs_nn : 0 ≤ |u| := abs_nonneg u
  have hsum_l : |u| / (m + u) + |u| / (m - u) = (2 * m * |u|) / ((m + u) * (m - u)) := by
    field_simp [hden_p.ne', hden_m.ne']
    ring
  have hsum_r : 1 / (2 * m + 1) + 1 / (2 * m - 1) = (4 * m) / ((2 * m + 1) * (2 * m - 1)) := by
    field_simp [hden_2p.ne', hden_2m.ne']
    ring
  rw [hsum_l, hsum_r, div_le_div_iff₀ (mul_pos hden_p hden_m) (mul_pos hden_2p hden_2m)]
  have hu_sq : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hprod_ge : 4 * ((m + u) * (m - u)) ≥ (2 * m + 1) * (2 * m - 1) := by
    have : 4 * ((m + u) * (m - u)) - (2 * m + 1) * (2 * m - 1) = 1 - 4 * u ^ 2 := by ring
    linarith
  have hnum_le : 2 * m * |u| ≤ m := by nlinarith
  have hprod_pos : 0 < (2 * m + 1) * (2 * m - 1) := by positivity
  nlinarith

private lemma norm_integral_sin_weighted_exp_le_of_ratio_bound {a b m B : ℝ} (hab : a ≤ b)
    (hm : 1 ≤ m)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg''_cont : ContinuousOn g'' (Icc a b))
    (hden_p : ∀ x ∈ Icc a b, g' x + m ≠ 0)
    (hden_m : ∀ x ∈ Icc a b, g' x - m ≠ 0)
    (hratio : ∀ x ∈ Icc a b, |g' x / (g' x + m)| + |g' x / (g' x - m)| ≤ B)
    (hg''_nn : ∀ x ∈ Icc a b, 0 ≤ g'' x) :
    ‖∫ x in a..b,
      ((Real.sin (2 * Real.pi * m * x) * (2 * Real.pi * g' x) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤ 2 * B := by
  have hm_pos : 0 < m := by linarith
  let wp : ℝ → ℝ := fun x ↦ g' x / (g' x + m)
  let wm : ℝ → ℝ := fun x ↦ g' x / (g' x - m)
  let wp' : ℝ → ℝ := fun x ↦ m * g'' x / (g' x + m) ^ 2
  let wm' : ℝ → ℝ := fun x ↦ -m * g'' x / (g' x - m) ^ 2
  have hwp_deriv : ∀ x ∈ Icc a b, HasDerivAt wp (wp' x) x := fun x hx ↦ by
    refine ((hg' x hx).div ((hg' x hx).add_const m) (hden_p x hx)).congr_deriv ?_
    dsimp [wp']
    field_simp [hden_p x hx]
    ring
  have hwm_deriv : ∀ x ∈ Icc a b, HasDerivAt wm (wm' x) x := fun x hx ↦ by
    refine ((hg' x hx).div ((hg' x hx).sub_const m) (hden_m x hx)).congr_deriv ?_
    dsimp [wm']
    field_simp [hden_m x hx]
    ring
  let ep : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * ((g x + m * x : ℝ) : ℂ))
  let em : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * ((g x - m * x : ℝ) : ℂ))
  let F : ℝ → ℂ := fun x ↦ ((wp x : ℂ) * ep x - (wm x : ℂ) * em x) / Complex.I
  let R : ℝ → ℂ := fun x ↦ ((wp' x : ℂ) * ep x - (wm' x : ℂ) * em x) / Complex.I
  have hF_deriv : ∀ x ∈ uIcc a b,
      HasDerivAt F (((2 * Real.pi * g' x : ℝ) : ℂ) * (ep x - em x) + R x) x := by
    intro x hx; rw [uIcc_of_le hab] at hx
    have hdp : HasDerivAt ep (ep x * (2 * Real.pi * Complex.I * ((g' x + m : ℝ) : ℂ))) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ g u + m * u) (g' x + m) x :=
        ((hg x hx).add ((hasDerivAt_id x).const_mul m)).congr_deriv (by ring)
      exact (h1.ofReal_comp.const_mul (2 * Real.pi * Complex.I)).cexp
    have hdm : HasDerivAt em (em x * (2 * Real.pi * Complex.I * ((g' x - m : ℝ) : ℂ))) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ g u - m * u) (g' x - m) x :=
        ((hg x hx).sub ((hasDerivAt_id x).const_mul m)).congr_deriv (by ring)
      exact (h1.ofReal_comp.const_mul (2 * Real.pi * Complex.I)).cexp
    have hd_sub := ((hwp_deriv x hx).ofReal_comp.mul hdp).sub ((hwm_deriv x hx).ofReal_comp.mul hdm)
    refine (hd_sub.div_const Complex.I).congr_deriv ?_
    have hwp_id : (wp x : ℂ) * ((g' x + m : ℝ) : ℂ) = (g' x : ℂ) := by
      rw [← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (div_mul_cancel₀ _ (hden_p x hx))
    have hwm_id : (wm x : ℂ) * ((g' x - m : ℝ) : ℂ) = (g' x : ℂ) := by
      rw [← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (div_mul_cancel₀ _ (hden_m x hx))
    dsimp [R]
    calc ((wp' x : ℂ) * ep x +
          (wp x : ℂ) * (ep x * (2 * Real.pi * Complex.I * ((g' x + m : ℝ) : ℂ))) -
          ((wm' x : ℂ) * em x +
            (wm x : ℂ) * (em x * (2 * Real.pi * Complex.I * ((g' x - m : ℝ) : ℂ))))) /
          Complex.I
        = ((wp' x : ℂ) * ep x - (wm' x : ℂ) * em x) / Complex.I +
            (2 * Real.pi * Complex.I * ((wp x : ℂ) * ((g' x + m : ℝ) : ℂ)) * ep x -
             2 * Real.pi * Complex.I * ((wm x : ℂ) * ((g' x - m : ℝ) : ℂ)) * em x) /
              Complex.I := by ring
      _ = ((wp' x : ℂ) * ep x - (wm' x : ℂ) * em x) / Complex.I +
            (2 * Real.pi * Complex.I * (g' x : ℂ) * ep x -
             2 * Real.pi * Complex.I * (g' x : ℂ) * em x) / Complex.I := by rw [hwp_id, hwm_id]
      _ = ((2 * Real.pi * g' x : ℝ) : ℂ) * (ep x - em x) +
            ((wp' x : ℂ) * ep x - (wm' x : ℂ) * em x) / Complex.I := by
          push_cast
          field_simp [Complex.I_ne_zero]
          ring
  have hR_cont : ContinuousOn R (uIcc a b) := by
    rw [uIcc_of_le hab]; intro x hx
    have hc_g : ContinuousAt g x := (hg x hx).continuousAt
    have hc_g' : ContinuousAt g' x := (hg' x hx).continuousAt
    have hc_wp' : ContinuousWithinAt wp' (Icc a b) x := by
      dsimp [wp']
      exact (continuousWithinAt_const.mul (hg''_cont x hx)).div
        (((hc_g'.add continuousAt_const).pow 2).continuousWithinAt)
        (pow_ne_zero 2 (hden_p x hx))
    have hc_wm' : ContinuousWithinAt wm' (Icc a b) x := by
      dsimp [wm']
      exact (continuousWithinAt_const.mul (hg''_cont x hx)).div
        (((hc_g'.sub continuousAt_const).pow 2).continuousWithinAt)
        (pow_ne_zero 2 (hden_m x hx))
    have hc_ep : ContinuousAt ep x :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp
          (hc_g.add (continuousAt_const.mul continuousAt_id))))
    have hc_em : ContinuousAt em x :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp
          (hc_g.sub (continuousAt_const.mul continuousAt_id))))
    exact (((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hc_wp').mul
      hc_ep.continuousWithinAt).sub
      ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hc_wm').mul
      hc_em.continuousWithinAt)).div_const Complex.I
  have hmain_cont : ContinuousOn
      (fun x : ℝ ↦ ((2 * Real.pi * g' x : ℝ) : ℂ) * (ep x - em x)) (uIcc a b) := by
    rw [uIcc_of_le hab]; intro x hx
    have hc_g : ContinuousAt g x := (hg x hx).continuousAt
    have hc_g' : ContinuousAt g' x := (hg' x hx).continuousAt
    have hc_ep : ContinuousAt ep x :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp
          (hc_g.add (continuousAt_const.mul continuousAt_id))))
    have hc_em : ContinuousAt em x :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp
          (hc_g.sub (continuousAt_const.mul continuousAt_id))))
    exact ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hc_g')).mul
      (hc_ep.sub hc_em)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hmain_cont.add hR_cont).intervalIntegrable
  rw [intervalIntegral.integral_add
    hmain_cont.intervalIntegrable hR_cont.intervalIntegrable] at hftc
  have hmain_eq : (∫ x in a..b, ((2 * Real.pi * g' x : ℝ) : ℂ) * (ep x - em x)) =
      F b - F a - ∫ x in a..b, R x := eq_sub_of_add_eq hftc
  have hep_norm : ∀ x : ℝ, ‖ep x‖ = 1 := fun x ↦ by
    have ha : 2 * Real.pi * Complex.I * ((g x + m * x : ℝ) : ℂ) =
        ((2 * Real.pi * (g x + m * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [ep]
    rw [ha, Complex.norm_exp_ofReal_mul_I]
  have hem_norm : ∀ x : ℝ, ‖em x‖ = 1 := fun x ↦ by
    have ha : 2 * Real.pi * Complex.I * ((g x - m * x : ℝ) : ℂ) =
        ((2 * Real.pi * (g x - m * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [em]
    rw [ha, Complex.norm_exp_ofReal_mul_I]
  have hF_bound : ∀ x ∈ Icc a b, ‖F x‖ ≤ B := fun x hx ↦ by
    dsimp [F]
    rw [norm_div, Complex.norm_I, div_one]
    calc ‖(wp x : ℂ) * ep x - (wm x : ℂ) * em x‖
        ≤ ‖(wp x : ℂ) * ep x‖ + ‖(wm x : ℂ) * em x‖ := norm_sub_le _ _
      _ = |wp x| + |wm x| := by
          rw [norm_mul, norm_mul, hep_norm, hem_norm, mul_one, mul_one,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ B := hratio x hx
  have hw_ftc : (∫ x in a..b, (wp' x - wm' x)) = (wp b - wm b) - (wp a - wm a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ (hwp_deriv x ((uIcc_of_le hab) ▸ hx)).sub
        (hwm_deriv x ((uIcc_of_le hab) ▸ hx))) ?_
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    have hc_g' : ContinuousOn g' (Icc a b) := fun x hx ↦
      (hg' x hx).continuousAt.continuousWithinAt
    have hc_wp' : ContinuousOn wp' (Icc a b) :=
      (continuousOn_const.mul hg''_cont).div ((hc_g'.add continuousOn_const).pow 2)
        (fun x hx ↦ pow_ne_zero 2 (hden_p x hx))
    have hc_wm' : ContinuousOn wm' (Icc a b) :=
      (continuousOn_const.mul hg''_cont).div ((hc_g'.sub continuousOn_const).pow 2)
        (fun x hx ↦ pow_ne_zero 2 (hden_m x hx))
    exact hc_wp'.sub hc_wm'
  have hR_norm : ‖∫ x in a..b, R x‖ ≤ 2 * B := by
    have hpt : ∀ x ∈ Ioc a b, ‖R x‖ ≤ wp' x - wm' x := fun x hx ↦ by
      have hxicc : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
      dsimp [R]
      rw [norm_div, Complex.norm_I, div_one]
      have h1 : 0 ≤ wp' x := div_nonneg (mul_nonneg hm_pos.le (hg''_nn x hxicc)) (sq_nonneg _)
      have h2 : wm' x ≤ 0 := by
        dsimp [wm']
        refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
        nlinarith [hg''_nn x hxicc]
      calc ‖(wp' x : ℂ) * ep x - (wm' x : ℂ) * em x‖
          ≤ ‖(wp' x : ℂ) * ep x‖ + ‖(wm' x : ℂ) * em x‖ := norm_sub_le _ _
        _ = |wp' x| + |wm' x| := by
            rw [norm_mul, norm_mul, hep_norm, hem_norm, mul_one, mul_one,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = wp' x - wm' x := by rw [abs_of_nonneg h1, abs_of_nonpos h2]; ring
    have hint_ub : IntervalIntegrable (fun x : ℝ ↦ wp' x - wm' x) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      have hc_g' : ContinuousOn g' (Icc a b) := fun x hx ↦
        (hg' x hx).continuousAt.continuousWithinAt
      have hc_wp' : ContinuousOn wp' (Icc a b) :=
        (continuousOn_const.mul hg''_cont).div ((hc_g'.add continuousOn_const).pow 2)
          (fun x hx ↦ pow_ne_zero 2 (hden_p x hx))
      have hc_wm' : ContinuousOn wm' (Icc a b) :=
        (continuousOn_const.mul hg''_cont).div ((hc_g'.sub continuousOn_const).pow 2)
          (fun x hx ↦ pow_ne_zero 2 (hden_m x hx))
      exact hc_wp'.sub hc_wm'
    calc ‖∫ x in a..b, R x‖
        ≤ ∫ x in a..b, (wp' x - wm' x) :=
          intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hpt) hint_ub
      _ = (wp b - wm b) - (wp a - wm a) := hw_ftc
      _ ≤ (|wp b| + |wm b|) + (|wp a| + |wm a|) := by
          linarith [le_abs_self (wp b), neg_le_abs (wm b), neg_le_abs (wp a), le_abs_self (wm a)]
      _ ≤ 2 * B := by
          have hb := hratio b ⟨hab, le_rfl⟩
          have ha := hratio a ⟨le_rfl, hab⟩
          linarith
  have hdiff_bound : ‖∫ x in a..b, ((2 * Real.pi * g' x : ℝ) : ℂ) * (ep x - em x)‖ ≤ 4 * B := by
    rw [hmain_eq]
    have hFb := hF_bound b ⟨hab, le_rfl⟩
    have hFa := hF_bound a ⟨le_rfl, hab⟩
    calc ‖F b - F a - ∫ x in a..b, R x‖
        ≤ ‖F b - F a‖ + ‖∫ x in a..b, R x‖ := norm_sub_le _ _
      _ ≤ ‖F b‖ + ‖F a‖ + ‖∫ x in a..b, R x‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 4 * B := by linarith
  have hpt_sin : ∀ x : ℝ, ((2 * Real.pi * g' x : ℝ) : ℂ) * (ep x - em x) =
      2 * Complex.I *
        (((Real.sin (2 * Real.pi * m * x) * (2 * Real.pi * g' x) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))) := fun x ↦ by
    have ha1 : 2 * Real.pi * Complex.I * ((g x + m * x : ℝ) : ℂ) =
        ((2 * Real.pi * g x + 2 * Real.pi * m * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have ha2 : 2 * Real.pi * Complex.I * ((g x - m * x : ℝ) : ℂ) =
        ((2 * Real.pi * g x - 2 * Real.pi * m * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have ha0 : 2 * Real.pi * Complex.I * (g x : ℂ) =
        ((2 * Real.pi * g x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [ep, em]
    rw [ha1, ha2, ha0, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    push_cast
    rw [Complex.cos_add, Complex.sin_add, Complex.cos_sub, Complex.sin_sub]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(4 * (Real.pi : ℂ) * (g' x : ℂ) *
      Complex.sin (2 * (Real.pi : ℂ) * (m : ℂ) * (x : ℂ)) *
      Complex.sin (2 * (Real.pi : ℂ) * (g x : ℂ))) * hI
  simp_rw [hpt_sin] at hdiff_bound
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one] at hdiff_bound
  linarith

private lemma norm_integral_sawtooth_mul_deriv_exp_le_of_majorant {a b M_tot : ℝ} (hab : a ≤ b)
    (majorant : ℕ → ℝ) (hmaj_sum : HasSum majorant M_tot)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg''_cont : ContinuousOn g'' (Icc a b))
    (hmode : ∀ v : ℕ,
      let m : ℝ := (v : ℝ) + 1
      ‖∫ x in a..b,
        ((Real.sin (2 * Real.pi * m * x) * (2 * Real.pi * g' x) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤
        (Real.pi * m) * majorant v) :
    ‖∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
      (2 * Real.pi * Complex.I * (g' x : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤ M_tot := by
  let cTerm : ℕ → ℝ := fun v ↦ -(1 / (Real.pi * ((v : ℝ) + 1))) *
    ∫ x in a..b, Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) *
      (2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x))
  let sTerm : ℕ → ℝ := fun v ↦ -(1 / (Real.pi * ((v : ℝ) + 1))) *
    ∫ x in a..b, Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) *
      (2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x))
  have hterm_complex : ∀ v : ℕ,
      ‖(cTerm v : ℂ) + Complex.I * (sTerm v : ℂ)‖ ≤ majorant v := by
    intro v
    set m : ℝ := (v : ℝ) + 1
    have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) v]
    have hm_pos : 0 < m := by linarith
    have hsin_bound : ‖∫ x in a..b,
        ((Real.sin (2 * Real.pi * m * x) * (2 * Real.pi * g' x) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤ (Real.pi * m) * majorant v :=
      hmode v
    have hri1 : IntervalIntegrable (fun x : ℝ ↦
        ((Real.sin (2 * Real.pi * m * x) *
          (2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x)) : ℝ) : ℂ)) volume a b := by
      refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      rw [uIcc_of_le hab] at hx
      exact (Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuous_sin.continuousAt.comp (continuousAt_const.mul continuousAt_id)).mul
          ((continuousAt_const.mul (hg' x hx).continuousAt).mul
            (Real.continuous_cos.continuousAt.comp
              (continuousAt_const.mul (hg x hx).continuousAt))))).continuousWithinAt
    have hri2 : IntervalIntegrable (fun x : ℝ ↦
        Complex.I * ((Real.sin (2 * Real.pi * m * x) *
          (2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x)) : ℝ) : ℂ)) volume a b := by
      refine IntervalIntegrable.const_mul ?_ Complex.I
      refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      rw [uIcc_of_le hab] at hx
      exact (Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuous_sin.continuousAt.comp (continuousAt_const.mul continuousAt_id)).mul
          ((continuousAt_const.mul (hg' x hx).continuousAt).mul
            (Real.continuous_sin.continuousAt.comp
              (continuousAt_const.mul (hg x hx).continuousAt))))).continuousWithinAt
    have hpt_integrand : ∀ x : ℝ,
        ((Real.sin (2 * Real.pi * m * x) * (2 * Real.pi * g' x) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ)) =
        ((Real.sin (2 * Real.pi * m * x) *
          (2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x)) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (2 * Real.pi * m * x) *
          (2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x)) : ℝ) : ℂ) := fun x ↦ by
      have ha : 2 * Real.pi * Complex.I * (g x : ℂ) =
          ((2 * Real.pi * g x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [ha, Complex.exp_ofReal_mul_I]
      push_cast
      ring
    simp_rw [hpt_integrand] at hsin_bound
    have hfactor : (cTerm v : ℂ) + Complex.I * (sTerm v : ℂ) =
        ((-(1 / (Real.pi * m)) : ℝ) : ℂ) *
          ∫ x in a..b, (((Real.sin (2 * Real.pi * m * x) *
            (2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x)) : ℝ) : ℂ) +
            Complex.I * ((Real.sin (2 * Real.pi * m * x) *
              (2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x)) : ℝ) : ℂ)) := by
      have hc : (cTerm v : ℂ) =
          ((-(1 / (Real.pi * m)) : ℝ) : ℂ) *
            ∫ x in a..b, ((Real.sin (2 * Real.pi * m * x) *
              (2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x)) : ℝ) : ℂ) := by
        dsimp [cTerm]
        change ((-(1 / (Real.pi * m)) *
          ∫ x in a..b, Real.sin (2 * Real.pi * m * x) *
            (2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x)) : ℝ) : ℂ) = _
        rw [intervalIntegral.integral_ofReal]
        push_cast
        ring
      have hs : Complex.I * (sTerm v : ℂ) =
          ((-(1 / (Real.pi * m)) : ℝ) : ℂ) *
            ∫ x in a..b, Complex.I * ((Real.sin (2 * Real.pi * m * x) *
              (2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x)) : ℝ) : ℂ) := by
        dsimp [sTerm]
        change Complex.I * ((-(1 / (Real.pi * m)) *
          ∫ x in a..b, Real.sin (2 * Real.pi * m * x) *
            (2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x)) : ℝ) : ℂ) = _
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
        push_cast
        ring
      rw [hc, hs, intervalIntegral.integral_add hri1 hri2, ← mul_add]
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (one_div_pos.mpr (mul_pos Real.pi_pos hm_pos))]
    calc (1 / (Real.pi * m)) * ‖∫ x in a..b,
          (((Real.sin (2 * Real.pi * m * x) *
            (2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x)) : ℝ) : ℂ) +
            Complex.I * ((Real.sin (2 * Real.pi * m * x) *
              (2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x)) : ℝ) : ℂ))‖
        ≤ (1 / (Real.pi * m)) * ((Real.pi * m) * majorant v) :=
          mul_le_mul_of_nonneg_left hsin_bound (by positivity)
      _ = majorant v := by
          have hpim : Real.pi * m ≠ 0 := mul_ne_zero Real.pi_ne_zero hm_pos.ne'
          field_simp [hpim]
  have hreal_series : ∀ isSin : Bool,
      (∫ x in a..b, (x - (⌊x⌋ : ℝ) - 1 / 2) *
        (2 * Real.pi * g' x *
          (if isSin then Real.sin (2 * Real.pi * g x) else Real.cos (2 * Real.pi * g x)))) =
        ∑' v : ℕ, if isSin then sTerm v else cTerm v := by
    intro isSin
    let h : ℝ → ℝ := fun x ↦ 2 * Real.pi * g' x *
      (if isSin then Real.sin (2 * Real.pi * g x) else Real.cos (2 * Real.pi * g x))
    let h' : ℝ → ℝ := fun x ↦ 2 * Real.pi * g'' x *
      (if isSin then Real.sin (2 * Real.pi * g x) else Real.cos (2 * Real.pi * g x)) +
      2 * Real.pi * g' x * (2 * Real.pi * g' x *
        (if isSin then Real.cos (2 * Real.pi * g x) else -Real.sin (2 * Real.pi * g x)))
    have hh_deriv : ∀ x ∈ uIcc a b, HasDerivAt h (h' x) x := by
      intro x hx; rw [uIcc_of_le hab] at hx
      cases isSin
      · simp only [h, h', Bool.false_eq_true, ↓reduceIte]
        have hd1 : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * g' u) (2 * Real.pi * g'' x) x :=
          (hg' x hx).const_mul (2 * Real.pi)
        have hd2 : HasDerivAt (fun u : ℝ ↦ Real.cos (2 * Real.pi * g u))
            (-Real.sin (2 * Real.pi * g x) * (2 * Real.pi * g' x)) x := by
          have hcomp := HasDerivAt.comp x (Real.hasDerivAt_cos (2 * Real.pi * g x))
            ((hg x hx).const_mul (2 * Real.pi))
          exact hcomp.congr_deriv (by ring)
        exact (hd1.mul hd2).congr_deriv (by ring)
      · simp only [h, h', ↓reduceIte]
        have hd1 : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * g' u) (2 * Real.pi * g'' x) x :=
          (hg' x hx).const_mul (2 * Real.pi)
        have hd2 : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * Real.pi * g u))
            (Real.cos (2 * Real.pi * g x) * (2 * Real.pi * g' x)) x := by
          have hcomp := HasDerivAt.comp x (Real.hasDerivAt_sin (2 * Real.pi * g x))
            ((hg x hx).const_mul (2 * Real.pi))
          exact hcomp.congr_deriv (by ring)
        exact (hd1.mul hd2).congr_deriv (by ring)
    have hh'_int : IntervalIntegrable h' volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      have hc_g : ContinuousOn g (Icc a b) := fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
      have hc_g' : ContinuousOn g' (Icc a b) := fun x hx ↦
        (hg' x hx).continuousAt.continuousWithinAt
      have hc_cos : ContinuousOn (fun x : ℝ ↦ Real.cos (2 * Real.pi * g x)) (Icc a b) :=
        Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hc_g)
      have hc_sin : ContinuousOn (fun x : ℝ ↦ Real.sin (2 * Real.pi * g x)) (Icc a b) :=
        Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hc_g)
      cases isSin
      · simp only [h', Bool.false_eq_true, ↓reduceIte]
        exact ((continuousOn_const.mul hg''_cont).mul hc_cos).add
          ((continuousOn_const.mul hc_g').mul ((continuousOn_const.mul hc_g').mul hc_sin.neg))
      · simp only [h', ↓reduceIte]
        exact ((continuousOn_const.mul hg''_cont).mul hc_sin).add
          ((continuousOn_const.mul hc_g').mul ((continuousOn_const.mul hc_g').mul hc_cos))
    have hfour := sawtooth_fourier_integral_eq hab hh_deriv hh'_int
    cases isSin
    · simpa [h, cTerm] using hfour
    · simpa [h, sTerm] using hfour
  let intCos : ℝ := ∫ x in a..b, (x - (⌊x⌋ : ℝ) - 1 / 2) *
    (2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x))
  let intSin : ℝ := ∫ x in a..b, (x - (⌊x⌋ : ℝ) - 1 / 2) *
    (2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x))
  have hsplit : (∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
      (2 * Real.pi * Complex.I * (g' x : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))) =
      Complex.I * ((intCos : ℂ) + Complex.I * (intSin : ℂ)) := by
    have hpt : ∀ x : ℝ, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
        (2 * Real.pi * Complex.I * (g' x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ)) =
        Complex.I * (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x)) : ℝ) : ℂ) +
        Complex.I * (Complex.I * (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x)) : ℝ) : ℂ)) := fun x ↦ by
      have ha : 2 * Real.pi * Complex.I * (g x : ℂ) =
          ((2 * Real.pi * g x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [ha, Complex.exp_ofReal_mul_I]
      push_cast
      ring
    have hfl_meas : Measurable (fun x : ℝ ↦ (⌊x⌋ : ℝ)) :=
      Monotone.measurable (fun _ _ hxy ↦ Int.cast_le.mpr (Int.floor_mono hxy))
    have hm1 : Measurable (fun x : ℝ ↦ ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_id.sub hfl_meas).sub measurable_const)
    have hi_cos : IntervalIntegrable (fun x : ℝ ↦
        (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x)) : ℝ) : ℂ)) volume a b := by
      have heq : (fun x : ℝ ↦ (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x)) : ℝ) : ℂ)) =
          fun x : ℝ ↦ ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
            ((2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x) : ℝ) : ℂ) := by
        ext x; exact Complex.ofReal_mul _ _
      rw [heq]
      refine IntegrableOn.intervalIntegrable (uIcc_of_le hab ▸ ?_)
      have hc : ContinuousOn (fun x : ℝ ↦
          ((2 * Real.pi * g' x * Real.cos (2 * Real.pi * g x) : ℝ) : ℂ)) (Icc a b) := by
        intro x hx
        exact (Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_const.mul (hg' x hx).continuousAt).mul
            (Real.continuous_cos.continuousAt.comp
              (continuousAt_const.mul (hg x hx).continuousAt)))).continuousWithinAt
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      refine ⟨hm1.aestronglyMeasurable.restrict.mul (hc.aestronglyMeasurable measurableSet_Icc),
        .restrict_of_bounded (C := M) measure_Icc_lt_top ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsaw : |x - (⌊x⌋ : ℝ) - 1 / 2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
      exact (mul_le_mul hsaw (hM x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
    have hi_sin : IntervalIntegrable (fun x : ℝ ↦
        (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x)) : ℝ) : ℂ)) volume a b := by
      have heq : (fun x : ℝ ↦ (((x - (⌊x⌋ : ℝ) - 1 / 2) *
          (2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x)) : ℝ) : ℂ)) =
          fun x : ℝ ↦ ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
            ((2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x) : ℝ) : ℂ) := by
        ext x; exact Complex.ofReal_mul _ _
      rw [heq]
      refine IntegrableOn.intervalIntegrable (uIcc_of_le hab ▸ ?_)
      have hc : ContinuousOn (fun x : ℝ ↦
          ((2 * Real.pi * g' x * Real.sin (2 * Real.pi * g x) : ℝ) : ℂ)) (Icc a b) := by
        intro x hx
        exact (Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_const.mul (hg' x hx).continuousAt).mul
            (Real.continuous_sin.continuousAt.comp
              (continuousAt_const.mul (hg x hx).continuousAt)))).continuousWithinAt
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      refine ⟨hm1.aestronglyMeasurable.restrict.mul (hc.aestronglyMeasurable measurableSet_Icc),
        .restrict_of_bounded (C := M) measure_Icc_lt_top ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsaw : |x - (⌊x⌋ : ℝ) - 1 / 2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
      exact (mul_le_mul hsaw (hM x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (hi_cos.const_mul Complex.I)
        ((hi_sin.const_mul Complex.I).const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, mul_add]
  have hcos_eq : intCos = ∑' v : ℕ, cTerm v := by simpa [intCos] using hreal_series false
  have hsin_eq : intSin = ∑' v : ℕ, sTerm v := by simpa [intSin] using hreal_series true
  have hc_summ : Summable cTerm := by
    refine Summable.of_norm_bounded hmaj_sum.summable fun v ↦ ?_
    calc ‖cTerm v‖ = |((cTerm v : ℂ) + Complex.I * (sTerm v : ℂ)).re| := by simp
      _ ≤ ‖(cTerm v : ℂ) + Complex.I * (sTerm v : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ majorant v := hterm_complex v
  have hs_summ : Summable sTerm := by
    refine Summable.of_norm_bounded hmaj_sum.summable fun v ↦ ?_
    calc ‖sTerm v‖ = |((cTerm v : ℂ) + Complex.I * (sTerm v : ℂ)).im| := by simp
      _ ≤ ‖(cTerm v : ℂ) + Complex.I * (sTerm v : ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ majorant v := hterm_complex v
  have hcomb_eq : (intCos : ℂ) + Complex.I * (intSin : ℂ) =
      ∑' v : ℕ, ((cTerm v : ℂ) + Complex.I * (sTerm v : ℂ)) := by
    rw [hcos_eq, hsin_eq, Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_mul_left,
      ← (Complex.summable_ofReal.mpr hc_summ).tsum_add
        ((Complex.summable_ofReal.mpr hs_summ).mul_left Complex.I)]
  have hcomb_summ : Summable (fun v : ℕ ↦ ‖(cTerm v : ℂ) + Complex.I * (sTerm v : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_complex hmaj_sum.summable
  rw [hsplit, norm_mul, Complex.norm_I, one_mul, hcomb_eq]
  calc ‖∑' v : ℕ, ((cTerm v : ℂ) + Complex.I * (sTerm v : ℂ))‖
      ≤ ∑' v : ℕ, ‖(cTerm v : ℂ) + Complex.I * (sTerm v : ℂ)‖ := norm_tsum_le_tsum_norm hcomb_summ
    _ ≤ ∑' v : ℕ, majorant v := hcomb_summ.tsum_le_tsum hterm_complex hmaj_sum.summable
    _ = M_tot := hmaj_sum.tsum_eq

private lemma hasSum_telescoping_odd_recip :
    HasSum (fun v : ℕ ↦ 1 / (2 * (v : ℝ) + 1) - 1 / (2 * ((v : ℝ) + 1) + 1)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun v ↦ by
    have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)))]
  have hpart : ∀ N : ℕ,
      (∑ v ∈ Finset.range N, (1 / (2 * (v : ℝ) + 1) - 1 / (2 * ((v : ℝ) + 1) + 1))) =
        1 - 1 / (2 * (N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  simp_rw [hpart]
  have hden : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  have h0 : Tendsto (fun N : ℕ ↦ 1 / (2 * (N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa using Filter.Tendsto.sub tendsto_const_nhds h0

/-- Oscillatory integral bound against the sawtooth kernel `x - ⌊x⌋ - 1/2` when `-1/2 ≤ g'(x) ≤ 1/2`
and `g''(x) ≥ 0` on `[a, b]`:
`‖∫ x in a..b, (x - ⌊x⌋ - 1/2) * (2π i g'(x)) * exp(2π i g(x))‖ ≤ 4 / π`. -/
theorem norm_integral_sawtooth_mul_deriv_exp_le {a b : ℝ} (hab : a ≤ b)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg''_cont : ContinuousOn g'' (Icc a b))
    (hg'_bound : ∀ x ∈ Icc a b, -1 / 2 ≤ g' x ∧ g' x ≤ 1 / 2)
    (hg''_nn : ∀ x ∈ Icc a b, 0 ≤ g'' x) :
    ‖∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
      (2 * Real.pi * Complex.I * (g' x : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤ 4 / Real.pi := by
  let majorant : ℕ → ℝ := fun v ↦
    (4 / Real.pi) * (1 / (2 * (v : ℝ) + 1) - 1 / (2 * ((v : ℝ) + 1) + 1))
  have hmaj_sum : HasSum majorant (4 / Real.pi) := by
    convert hasSum_telescoping_odd_recip.mul_left (4 / Real.pi) using 1
    ring
  refine norm_integral_sawtooth_mul_deriv_exp_le_of_majorant hab majorant hmaj_sum hg hg'
    hg''_cont fun v ↦ ?_
  intro m
  have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) v]
  have hm_pos : 0 < m := by linarith
  have hden_2m : 0 < 2 * m - 1 := by linarith
  have hbase := norm_integral_sin_weighted_exp_le_of_ratio_bound hab hm hg hg' hg''_cont
    (fun x hx ↦ by linarith [(hg'_bound x hx).1])
    (fun x hx ↦ by linarith [(hg'_bound x hx).2])
    (fun x hx ↦ ratio_pair_abs_le hm (hg'_bound x hx).1 (hg'_bound x hx).2)
    hg''_nn
  refine hbase.trans_eq ?_
  dsimp [majorant, m]
  have hd1 : (v : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) v]
  have hd2 : 2 * ((v : ℝ) + 1) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) v]
  have hd3 : 2 * ((v : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) v]
  have hd4 : 2 * (v : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) v]
  field_simp [Real.pi_ne_zero, hd1, hd2, hd3, hd4]
  ring

/-- Extension of `norm_integral_sawtooth_mul_deriv_exp_le` for `|g'(x)| ≤ 1/2 + η/2` with
`0 ≤ η ≤ 1/2`, used when a short interval `[a, b]` straddles a single half-integer crossing. -/
theorem norm_integral_sawtooth_mul_deriv_exp_le_eta {a b η : ℝ} (hab : a ≤ b)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg''_cont : ContinuousOn g'' (Icc a b))
    (hg'_bound : ∀ x ∈ Icc a b, -(1 / 2 + η / 2) ≤ g' x ∧ g' x ≤ 1 / 2 + η / 2)
    (hg''_nn : ∀ x ∈ Icc a b, 0 ≤ g'' x) :
    ‖∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
      (2 * Real.pi * Complex.I * (g' x : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤ 11 / 5 + (15 / 2 : ℝ) * η := by
  let tailTerm : ℕ → ℝ := fun v ↦
    if v = 0 then 0
    else (48 / 11) * (1 + η) / Real.pi * (1 / (2 * (v : ℝ) + 1) - 1 / (2 * ((v : ℝ) + 1) + 1))
  let headTerm : ℕ → ℝ := fun v ↦
    if v = 0 then (4 / Real.pi) * (4 / 3 + (16 / 3) * η) else 0
  let majorant : ℕ → ℝ := fun v ↦ headTerm v + tailTerm v
  have hhead_sum : HasSum headTerm ((4 / Real.pi) * (4 / 3 + (16 / 3) * η)) := by
    have h := hasSum_single (0 : ℕ) (f := headTerm) (fun b hb ↦ by simp [headTerm, hb])
    simpa [headTerm] using h
  have htail_sum : HasSum tailTerm ((48 / 11) * (1 + η) / Real.pi * (1 / 3)) := by
    have h1 : HasSum (fun k : ℕ ↦
        1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) - 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1) + 1)) (1 / 3) := by
      have h := (hasSum_nat_add_iff 1).mpr
        (by convert hasSum_telescoping_odd_recip using 1; norm_num :
          HasSum (fun v : ℕ ↦ 1 / (2 * (v : ℝ) + 1) - 1 / (2 * ((v : ℝ) + 1) + 1))
            ((1 / 3 : ℝ) + ∑ i ∈ Finset.range 1,
              (1 / (2 * (i : ℝ) + 1) - 1 / (2 * ((i : ℝ) + 1) + 1))))
      exact h
    have h2 : HasSum (fun k : ℕ ↦ tailTerm (k + 1))
        ((48 / 11) * (1 + η) / Real.pi * (1 / 3)) := by
      refine (h1.mul_left ((48 / 11) * (1 + η) / Real.pi)).congr_fun fun k ↦ ?_
      simp [tailTerm]
    have h0 : tailTerm 0 = 0 := by simp [tailTerm]
    have hsum1 : ((48 / 11) * (1 + η) / Real.pi * (1 / 3)) + ∑ i ∈ Finset.range 1, tailTerm i =
        (48 / 11) * (1 + η) / Real.pi * (1 / 3) := by
      simp [h0]
    rw [← hsum1]
    exact (hasSum_nat_add_iff 1).mp h2
  have hmaj_sum : HasSum majorant
      ((4 / Real.pi) * (4 / 3 + (16 / 3) * η) + (48 / 11) * (1 + η) / Real.pi * (1 / 3)) :=
    hhead_sum.add htail_sum
  have hbound_int := norm_integral_sawtooth_mul_deriv_exp_le_of_majorant hab majorant hmaj_sum
    hg hg' hg''_cont (fun v ↦ ?_)
  · refine hbound_int.trans ?_
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h1 : (4 / Real.pi) * (4 / 3 + (16 / 3) * η) +
        (48 / 11) * (1 + η) / Real.pi * (1 / 3) =
        (224 + 752 * η) / (33 * Real.pi) := by ring
    rw [h1, div_le_iff₀ (by positivity)]
    have hpos : 0 < 33 * (11 / 5 + (15 / 2 : ℝ) * η) := by positivity
    nlinarith
  · intro m
    have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) v]
    have hm_pos : 0 < m := by linarith
    let B : ℝ := if v = 0 then 4 / 3 + (16 / 3) * η
      else (12 / 11) * (1 + η) * (1 / (2 * m + 1) + 1 / (2 * m - 1))
    have hbase := norm_integral_sin_weighted_exp_le_of_ratio_bound hab hm hg hg' hg''_cont
      (fun x hx ↦ by linarith [(hg'_bound x hx).1])
      (fun x hx ↦ by linarith [(hg'_bound x hx).2])
      (fun x hx ↦ ratio_pair_abs_le_eta v hη0 hη (hg'_bound x hx).1 (hg'_bound x hx).2)
      hg''_nn
    cases v with
    | zero =>
      have hm1 : m = 1 := by simp [m]
      refine hbase.trans ?_
      dsimp [B, majorant, headTerm, tailTerm]
      simp only [hm1, mul_one, add_zero]
      have hdiv : Real.pi * ((4 / Real.pi) * (4 / 3 + (16 / 3) * η)) =
          4 * (4 / 3 + (16 / 3) * η) := by field_simp [Real.pi_ne_zero]
      rw [hdiv]
      linarith
    | succ k =>
      refine hbase.trans_eq ?_
      dsimp [B, majorant, headTerm, tailTerm, m]
      simp only [zero_add]
      push_cast
      have hd1 : (k : ℝ) + 1 + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hd2 : 2 * ((k : ℝ) + 1 + 1) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hd3 : 2 * ((k : ℝ) + 1 + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hd4 : 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp [Real.pi_ne_zero, hd1, hd2, hd3, hd4]
      ring

/-- Extension of `norm_integral_sawtooth_mul_deriv_exp_le` for `|g'(x)| ≤ 0.76` on `[a, b]`,
giving the uniform bound `≤ 6.01`. -/
theorem norm_integral_sawtooth_mul_deriv_exp_le_three_quarters {a b : ℝ} (hab : a ≤ b)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg''_cont : ContinuousOn g'' (Icc a b))
    (hg'_bound : ∀ x ∈ Icc a b, -(0.76 : ℝ) ≤ g' x ∧ g' x ≤ 0.76)
    (hg''_nn : ∀ x ∈ Icc a b, 0 ≤ g'' x) :
    ‖∫ x in a..b, ((x - (⌊x⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) *
      (2 * Real.pi * Complex.I * (g' x : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤ 6.01 := by
  let tailT : ℕ → ℝ := fun v ↦
    if v = 0 then 0
    else (4 / Real.pi) * (3.34 : ℝ) *
      (1 / (2 * (v : ℝ) + 1) - 1 / (2 * ((v : ℝ) + 1) + 1))
  let headT : ℕ → ℝ := fun v ↦ if v = 0 then (4 / Real.pi) * (3.60 : ℝ) else 0
  let maj : ℕ → ℝ := fun v ↦ headT v + tailT v
  have hhead_s : HasSum headT ((4 / Real.pi) * (3.60 : ℝ)) := by
    simpa [headT] using hasSum_single (0 : ℕ) (f := headT) (fun b hb ↦ by simp [headT, hb])
  have htail_s : HasSum tailT ((4 / Real.pi) * (3.34 : ℝ) * (1 / 3)) := by
    have h1 : HasSum (fun k : ℕ ↦
        1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) - 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1) + 1)) (1 / 3) :=
      (hasSum_nat_add_iff 1).mpr
        (by convert hasSum_telescoping_odd_recip using 1; norm_num :
          HasSum (fun v : ℕ ↦ 1 / (2 * (v : ℝ) + 1) - 1 / (2 * ((v : ℝ) + 1) + 1))
            ((1 / 3 : ℝ) + ∑ i ∈ Finset.range 1,
              (1 / (2 * (i : ℝ) + 1) - 1 / (2 * ((i : ℝ) + 1) + 1))))
    have h2 : HasSum (fun k : ℕ ↦ tailT (k + 1)) ((4 / Real.pi) * (3.34 : ℝ) * (1 / 3)) := by
      refine (h1.mul_left ((4 / Real.pi) * (3.34 : ℝ))).congr_fun fun k ↦ ?_
      simp [tailT]
    have hsum1 : ((4 / Real.pi) * (3.34 : ℝ) * (1 / 3)) + ∑ i ∈ Finset.range 1, tailT i =
        (4 / Real.pi) * (3.34 : ℝ) * (1 / 3) := by simp [tailT]
    rw [← hsum1]
    exact (hasSum_nat_add_iff 1).mp h2
  have hmaj_bound := norm_integral_sawtooth_mul_deriv_exp_le_of_majorant hab maj
    (hhead_s.add htail_s) hg hg' hg''_cont (fun v ↦ ?_)
  · refine hmaj_bound.trans ?_
    have hpi : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
    have hdiv : 4 / Real.pi ≤ 4 / 3.14159 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
    have heq : (4 / Real.pi) * (3.60 : ℝ) + (4 / Real.pi) * (3.34 : ℝ) * (1 / 3) =
        (4 / Real.pi) * (3.60 + 3.34 / 3) := by ring
    rw [heq]
    nlinarith only [hdiv]
  · intro m
    have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) v]
    refine (norm_integral_sin_weighted_exp_le_of_ratio_bound (B := (Real.pi * m * maj v) / 2)
      hab hm hg hg' hg''_cont
      (fun x hx ↦ by linarith [(hg'_bound x hx).1])
      (fun x hx ↦ by linarith [(hg'_bound x hx).2])
      (fun y hy ↦ ?_) hg''_nn).trans_eq (by ring)
    set u : ℝ := g' y
    obtain ⟨hu_lo, hu_hi⟩ := hg'_bound y hy
    have hden_p : 0 < m + u := by linarith only [hm, hu_lo]
    have hden_m : 0 < m - u := by linarith only [hm, hu_hi]
    have h1 : |u / (u + m)| = |u| / (m + u) := by
      rw [abs_div, abs_of_pos (by linarith only [hden_p] : 0 < u + m), add_comm]
    have h2 : |u / (u - m)| = |u| / (m - u) := by
      have hneg : u - m = -(m - u) := by ring
      rw [hneg, div_neg, abs_neg, abs_div, abs_of_pos hden_m]
    rw [h1, h2]
    have habs_le : |u| ≤ 0.76 := abs_le.mpr ⟨hu_lo, hu_hi⟩
    have hsum_l : |u| / (m + u) + |u| / (m - u) = (2 * m * |u|) / ((m + u) * (m - u)) := by
      field_simp [hden_p.ne', hden_m.ne']; ring
    rw [hsum_l]
    cases v with
    | zero =>
      have hm1 : m = 1 := by simp [m]
      dsimp [maj, headT, tailT]
      simp only [hm1, add_zero]
      have hrhs0 : Real.pi * 1 * (4 / Real.pi * 3.60) / 2 = 2 * 3.60 := by
        field_simp [Real.pi_ne_zero]; ring
      have hden1 : 0 < 1 - u ^ 2 := by nlinarith only [hu_lo, hu_hi]
      have hprod1 : (1 + u) * (1 - u) = 1 - u ^ 2 := by ring
      rw [hrhs0, hprod1, div_le_iff₀ hden1]
      have hu_sq : u ^ 2 ≤ 0.76 ^ 2 := by nlinarith only [hu_lo, hu_hi]
      nlinarith only [habs_le, hu_sq]
    | succ k =>
      dsimp [maj, headT, tailT, m]
      simp only [zero_add]
      push_cast
      have hm2 : 2 ≤ (k : ℝ) + 1 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden_2p : 0 < 2 * ((k : ℝ) + 1 + 1) + 1 := by linarith only [hm2]
      have hden_2m : 0 < 2 * ((k : ℝ) + 1 + 1) - 1 := by linarith only [hm2]
      have hdiff_frac : 1 / (2 * ((k : ℝ) + 1) + 1) - 1 / (2 * ((k : ℝ) + 1 + 1) + 1) =
          2 / ((2 * ((k : ℝ) + 1 + 1) + 1) * (2 * ((k : ℝ) + 1 + 1) - 1)) := by
        rw [div_sub_div _ _ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hden_2p.ne']
        congr 1 <;> ring
      have hrhs_s : Real.pi * ((k : ℝ) + 1 + 1) *
          (4 / Real.pi * 3.34 *
            (1 / (2 * ((k : ℝ) + 1) + 1) - 1 / (2 * ((k : ℝ) + 1 + 1) + 1))) / 2 =
          (13.36 * ((k : ℝ) + 1 + 1)) /
            ((2 * ((k : ℝ) + 1 + 1) + 1) * (2 * ((k : ℝ) + 1 + 1) - 1)) := by
        rw [hdiff_frac]; field_simp [Real.pi_ne_zero]; ring
      rw [hrhs_s, div_le_div_iff₀
        (mul_pos (by linarith only [hm2, hu_lo]) (by linarith only [hm2, hu_hi]))
        (mul_pos hden_2p hden_2m)]
      have hu_sq : u ^ 2 ≤ 0.76 ^ 2 := by nlinarith only [hu_lo, hu_hi]
      have hm_sq : 4 ≤ ((k : ℝ) + 1 + 1) ^ 2 := by nlinarith only [hm2]
      have hprod_pos : 0 < (2 * ((k : ℝ) + 1 + 1) + 1) * (2 * ((k : ℝ) + 1 + 1) - 1) := by
        positivity
      have h1 : 2 * ((k : ℝ) + 1 + 1) * |u| *
          ((2 * ((k : ℝ) + 1 + 1) + 1) * (2 * ((k : ℝ) + 1 + 1) - 1)) ≤
          (1.52 * ((k : ℝ) + 1 + 1)) *
            ((2 * ((k : ℝ) + 1 + 1) + 1) * (2 * ((k : ℝ) + 1 + 1) - 1)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hm2, habs_le]) hprod_pos.le
      have h2 : (1.52 * ((k : ℝ) + 1 + 1)) *
          ((2 * ((k : ℝ) + 1 + 1) + 1) * (2 * ((k : ℝ) + 1 + 1) - 1)) ≤
          13.36 * ((k : ℝ) + 1 + 1) *
            ((((k : ℝ) + 1 + 1) + u) * (((k : ℝ) + 1 + 1) - u)) := by
        have h_diff : 13.36 * ((k : ℝ) + 1 + 1) *
            ((((k : ℝ) + 1 + 1) + u) * (((k : ℝ) + 1 + 1) - u)) -
            (1.52 * ((k : ℝ) + 1 + 1)) *
              ((2 * ((k : ℝ) + 1 + 1) + 1) * (2 * ((k : ℝ) + 1 + 1) - 1)) =
            ((k : ℝ) + 1 + 1) *
              (7.28 * ((k : ℝ) + 1 + 1) ^ 2 - 13.36 * u ^ 2 + 1.52) := by ring
        nlinarith only [hm2, hm_sq, hu_sq, h_diff]
      linarith only [h1, h2]

end Papers.arxiv_2510_02041
