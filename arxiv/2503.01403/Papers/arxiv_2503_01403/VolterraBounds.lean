module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2503_01403.VolterraPicard

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted A Priori Bounds for Gauge-Transformed Volterra Systems

Establishes uniform exponential a priori estimates (`gaugeVolterraSol_weighted_bound`) and
forced Volterra stability bounds (`forced_volterra_weighted_bound`) weighted by
$e^{|\mathrm{Im}\mu| (x - a)}$ for the gauge-transformed Dirac Volterra equations.

## Main declarations

- `Papers.«arxiv-2503.01403».gaugeVolterraSol_weighted_bound`: uniform exponential bound on the
  gauge-transformed Volterra solution $(w_1, w_2)$ across $[a, b]$.
- `Papers.«arxiv-2503.01403».forced_volterra_weighted_bound`: Grönwall stability estimate for the
  forced gauge-transformed Volterra integral system with exponentially weighted forcing.

## Source correspondence

- Uniform exponential a priori estimates supporting Theorem 1 in Section 2:
  `main.tex`, lines 259–437.

## Formalization notes

None in the weighted Volterra a priori estimates.
-/

@[expose] public section

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace Papers.arxiv_2503_01403

private lemma norm_exp_two_I_mul_ofReal (s : ℝ) (μ : ℂ) (u : ℝ) :
    ‖Complex.exp ((s : ℂ) * 2 * I * μ * (u : ℂ))‖ = Real.exp (-2 * s * μ.im * u) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_re, mul_im, re_ofNat, im_ofNat]
  ring

/-- Uniform exponentially weighted a priori bound for the gauge-transformed Volterra solution on
$[a, b]$. -/
theorem gaugeVolterraSol_weighted_bound (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (μ : ℂ) {a b : ℝ} (hab : a ≤ b) (w₁₀ w₂₀ : ℂ) :
    let M₀ : ℝ := max ‖w₁₀‖ ‖w₂₀‖
    let B : ℝ := 2 * M₀ * Real.exp (|m| * (b - a))
    ∀ x ∈ Icc a b,
      ‖(gaugeVolterraSol m V μ a w₁₀ w₂₀ x).1‖ ≤ B * Real.exp (|μ.im| * (x - a)) ∧
      ‖(gaugeVolterraSol m V μ a w₁₀ w₂₀ x).2‖ ≤ B * Real.exp (|μ.im| * (x - a)) := by
  intro M₀ B
  have hrho : Continuous (rho V) := continuous_rho hV
  have hM₀ : 0 ≤ M₀ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hB : 0 ≤ B := by positivity
  let p₁ : ℝ := max (-μ.im) 0
  let p₂ : ℝ := max μ.im 0
  have hp₁ : 0 ≤ p₁ := le_max_right _ _
  have hp₂ : 0 ≤ p₂ := le_max_right _ _
  have hp₁_id : μ.im + 2 * p₁ = |μ.im| := by
    have : p₁ = (-μ.im + |μ.im|) / 2 := by
      rcases le_total 0 μ.im with h | h
      · simp [p₁, abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]
      · simp [p₁, abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]
    linarith
  have hp₂_id : -μ.im + 2 * p₂ = |μ.im| := by
    have : p₂ = (μ.im + |μ.im|) / 2 := by
      rcases le_total 0 μ.im with h | h
      · simp [p₂, abs_of_nonneg h, max_eq_left h]
      · simp [p₂, abs_of_nonpos h, max_eq_right h]
    linarith
  have hind : ∀ (k : ℕ) (x : ℝ), x ∈ Icc a b →
      Real.exp (-2 * p₁ * (x - a)) *
          ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
            (gaugePicardIter m V μ a w₁₀ w₂₀ k x).1‖ +
        Real.exp (-2 * p₂ * (x - a)) *
          ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
            (gaugePicardIter m V μ a w₁₀ w₂₀ k x).2‖ ≤
        2 * M₀ * (∑ j ∈ Finset.range (k + 1), (|m| * (x - a)) ^ j / (j.factorial : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
      have hn1 : ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₁₀‖ =
          Real.exp (-μ.im * (x - a)) * ‖w₁₀‖ := by
        rw [norm_mul, Complex.norm_exp]
        congr 2; simp [Complex.mul_re, Complex.mul_im]
      have hn2 : ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₂₀‖ =
          Real.exp (μ.im * (x - a)) * ‖w₂₀‖ := by
        rw [norm_mul, Complex.norm_exp]
        congr 2; simp [Complex.mul_re, Complex.mul_im]
      have he1 : Real.exp (-2 * p₁ * (x - a)) * Real.exp (-μ.im * (x - a)) ≤ 1 := by
        rw [← Real.exp_add]
        refine Real.exp_le_one_iff.mpr ?_
        have : -2 * p₁ * (x - a) + -μ.im * (x - a) = -|μ.im| * (x - a) := by
          linear_combination -(x - a) * hp₁_id
        rw [this]; nlinarith [abs_nonneg μ.im]
      have he2 : Real.exp (-2 * p₂ * (x - a)) * Real.exp (μ.im * (x - a)) ≤ 1 := by
        rw [← Real.exp_add]
        refine Real.exp_le_one_iff.mpr ?_
        have : -2 * p₂ * (x - a) + μ.im * (x - a) = -|μ.im| * (x - a) := by
          linear_combination -(x - a) * hp₂_id
        rw [this]; nlinarith [abs_nonneg μ.im]
      simp only [gaugePicardIter, hn1, hn2, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
      have h1 : Real.exp (-2 * p₁ * (x - a)) * (Real.exp (-μ.im * (x - a)) * ‖w₁₀‖) ≤ M₀ := by
        rw [← mul_assoc]
        exact (mul_le_of_le_one_left (norm_nonneg _) he1).trans (le_max_left _ _)
      have h2 : Real.exp (-2 * p₂ * (x - a)) * (Real.exp (μ.im * (x - a)) * ‖w₂₀‖) ≤ M₀ := by
        rw [← mul_assoc]
        exact (mul_le_of_le_one_left (norm_nonneg _) he2).trans (le_max_right _ _)
      linarith
    | succ k ih =>
      intro x hx
      have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
      have hcont_iter := continuous_gaugePicardIter m hV μ a w₁₀ w₂₀ k
      have hstep1 : Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
          (gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x).1 =
          w₁₀ + I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho V t : ℂ)) *
              (Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2) := by
        simp only [gaugePicardIter, gaugePicardStep]
        rw [mul_add, ← mul_assoc, ← Complex.exp_add]
        have h0 : I * μ * ((x - a : ℝ) : ℂ) + -I * μ * ((x - a : ℝ) : ℂ) = 0 := by ring
        rw [h0, Complex.exp_zero, one_mul, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
          ← intervalIntegral.integral_const_mul]
        congr 2
        refine integral_congr fun t _ ↦ ?_
        have h1 : Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
            Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) =
            Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) *
              Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        calc Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
              (Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
                Complex.exp (-2 * I * (rho V t : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2)
            = (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
                Complex.exp (-I * μ * ((x - t : ℝ) : ℂ))) *
              Complex.exp (-2 * I * (rho V t : ℂ)) *
              (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2 := by ring
          _ = Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho V t : ℂ)) *
              (Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2) := by rw [h1]; ring
      have hstep2 : Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
          (gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x).2 =
          w₂₀ - I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho V t : ℂ)) *
              (Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1) := by
        simp only [gaugePicardIter, gaugePicardStep]
        rw [mul_sub, ← mul_assoc, ← Complex.exp_add]
        have h0 : -I * μ * ((x - a : ℝ) : ℂ) + I * μ * ((x - a : ℝ) : ℂ) = 0 := by ring
        rw [h0, Complex.exp_zero, one_mul, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
          ← intervalIntegral.integral_const_mul]
        congr 2
        refine integral_congr fun t _ ↦ ?_
        have h1 : Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
            Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) =
            Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) *
              Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        calc Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
              (Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
                Complex.exp (2 * I * (rho V t : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1)
            = (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
                Complex.exp (I * μ * ((x - t : ℝ) : ℂ))) *
              Complex.exp (2 * I * (rho V t : ℂ)) *
              (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1 := by ring
          _ = Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho V t : ℂ)) *
              (Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1) := by rw [h1]; ring
      let g : ℝ → ℝ := fun t ↦
        2 * M₀ * (∑ j ∈ Finset.range (k + 1), (|m| * (t - a)) ^ j / (j.factorial : ℝ))
      have hg_cont : Continuous g := by dsimp only [g]; fun_prop
      have hp_diff : -2 * μ.im = 2 * p₁ - 2 * p₂ := by
        linarith [hp₁_id, hp₂_id]
      have hb1 : Real.exp (-2 * p₁ * (x - a)) *
          ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
            (gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x).1‖ ≤
          M₀ + |m| * ∫ t in a..x, Real.exp (-2 * p₂ * (t - a)) *
            ‖Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) *
              (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2‖ := by
        rw [hstep1]
        set int₁ : ℂ := ∫ t in a..x,
          Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho V t : ℂ)) *
            (Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) *
              (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2)
        have htri : ‖w₁₀ + I * (m : ℂ) * int₁‖ ≤ ‖w₁₀‖ + |m| * ‖int₁‖ := by
          calc ‖w₁₀ + I * (m : ℂ) * int₁‖
              ≤ ‖w₁₀‖ + ‖I * (m : ℂ) * int₁‖ := norm_add_le _ _
            _ = ‖w₁₀‖ + |m| * ‖int₁‖ := by
                rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs]
        have hint_le : ‖int₁‖ ≤
            ∫ t in a..x, Real.exp (-2 * μ.im * (t - a)) *
              ‖Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2‖ := by
          refine intervalIntegral.norm_integral_le_of_norm_le hx.1
            (Eventually.of_forall fun t _ ↦ ?_)
            (Continuous.intervalIntegrable (by fun_prop (disch := exact hcont_iter)) a x)
          rw [norm_mul, norm_mul]
          have hn1 : ‖Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ))‖ =
              Real.exp (-2 * μ.im * (t - a)) := by
            have h := norm_exp_two_I_mul_ofReal 1 μ (t - a)
            simpa using h
          have hn2 : ‖Complex.exp (-2 * I * (rho V t : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]; simp
          rw [hn1, hn2, mul_one]
        have hscale : Real.exp (-2 * p₁ * (x - a)) *
            (∫ t in a..x, Real.exp (-2 * μ.im * (t - a)) *
              ‖Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2‖) ≤
            ∫ t in a..x, Real.exp (-2 * p₂ * (t - a)) *
              ‖Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hx.1
            (Continuous.intervalIntegrable (by fun_prop (disch := exact hcont_iter)) a x)
            (Continuous.intervalIntegrable (by fun_prop (disch := exact hcont_iter)) a x)
            fun t ht ↦ ?_
          rw [← mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          have htx : 0 ≤ x - t := sub_nonneg.mpr ht.2
          have hexp_eq : -2 * p₁ * (x - a) + -2 * μ.im * (t - a) =
              -2 * p₁ * (x - t) + -2 * p₂ * (t - a) := by
            linear_combination (t - a) * hp_diff
          rw [hexp_eq]
          nlinarith
        have he1 : Real.exp (-2 * p₁ * (x - a)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have hw1 : Real.exp (-2 * p₁ * (x - a)) * ‖w₁₀‖ ≤ M₀ :=
          (mul_le_of_le_one_left (norm_nonneg _) he1).trans (le_max_left _ _)
        have hm1 : |m| * (Real.exp (-2 * p₁ * (x - a)) * ‖int₁‖) ≤
            |m| * ∫ t in a..x, Real.exp (-2 * p₂ * (t - a)) *
              ‖Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg m)
          exact (mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le).trans hscale
        calc Real.exp (-2 * p₁ * (x - a)) * ‖w₁₀ + I * (m : ℂ) * int₁‖
            ≤ Real.exp (-2 * p₁ * (x - a)) * (‖w₁₀‖ + |m| * ‖int₁‖) :=
              mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
          _ = Real.exp (-2 * p₁ * (x - a)) * ‖w₁₀‖ +
                |m| * (Real.exp (-2 * p₁ * (x - a)) * ‖int₁‖) := by ring
          _ ≤ M₀ + |m| * ∫ t in a..x, Real.exp (-2 * p₂ * (t - a)) *
                ‖Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) *
                  (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2‖ := add_le_add hw1 hm1
      have hb2 : Real.exp (-2 * p₂ * (x - a)) *
          ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
            (gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x).2‖ ≤
          M₀ + |m| * ∫ t in a..x, Real.exp (-2 * p₁ * (t - a)) *
            ‖Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) *
              (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1‖ := by
        rw [hstep2]
        set int₂ : ℂ := ∫ t in a..x,
          Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho V t : ℂ)) *
            (Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) *
              (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1)
        have htri : ‖w₂₀ - I * (m : ℂ) * int₂‖ ≤ ‖w₂₀‖ + |m| * ‖int₂‖ := by
          calc ‖w₂₀ - I * (m : ℂ) * int₂‖
              ≤ ‖w₂₀‖ + ‖I * (m : ℂ) * int₂‖ := norm_sub_le _ _
            _ = ‖w₂₀‖ + |m| * ‖int₂‖ := by
                rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs]
        have hint_le : ‖int₂‖ ≤
            ∫ t in a..x, Real.exp (2 * μ.im * (t - a)) *
              ‖Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1‖ := by
          refine intervalIntegral.norm_integral_le_of_norm_le hx.1
            (Eventually.of_forall fun t _ ↦ ?_)
            (Continuous.intervalIntegrable (by fun_prop (disch := exact hcont_iter)) a x)
          rw [norm_mul, norm_mul]
          have hn1 : ‖Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ))‖ =
              Real.exp (2 * μ.im * (t - a)) := by
            have h := norm_exp_two_I_mul_ofReal (-1) μ (t - a)
            simpa using h
          have hn2 : ‖Complex.exp (2 * I * (rho V t : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]; simp
          rw [hn1, hn2, mul_one]
        have hscale : Real.exp (-2 * p₂ * (x - a)) *
            (∫ t in a..x, Real.exp (2 * μ.im * (t - a)) *
              ‖Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1‖) ≤
            ∫ t in a..x, Real.exp (-2 * p₁ * (t - a)) *
              ‖Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hx.1
            (Continuous.intervalIntegrable (by fun_prop (disch := exact hcont_iter)) a x)
            (Continuous.intervalIntegrable (by fun_prop (disch := exact hcont_iter)) a x)
            fun t ht ↦ ?_
          rw [← mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          have htx : 0 ≤ x - t := sub_nonneg.mpr ht.2
          have hexp_eq : -2 * p₂ * (x - a) + 2 * μ.im * (t - a) =
              -2 * p₂ * (x - t) + -2 * p₁ * (t - a) := by
            linear_combination -(t - a) * hp_diff
          rw [hexp_eq]
          nlinarith
        have he2 : Real.exp (-2 * p₂ * (x - a)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have hw2 : Real.exp (-2 * p₂ * (x - a)) * ‖w₂₀‖ ≤ M₀ :=
          (mul_le_of_le_one_left (norm_nonneg _) he2).trans (le_max_right _ _)
        have hm2 : |m| * (Real.exp (-2 * p₂ * (x - a)) * ‖int₂‖) ≤
            |m| * ∫ t in a..x, Real.exp (-2 * p₁ * (t - a)) *
              ‖Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg m)
          exact (mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le).trans hscale
        calc Real.exp (-2 * p₂ * (x - a)) * ‖w₂₀ - I * (m : ℂ) * int₂‖
            ≤ Real.exp (-2 * p₂ * (x - a)) * (‖w₂₀‖ + |m| * ‖int₂‖) :=
              mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
          _ = Real.exp (-2 * p₂ * (x - a)) * ‖w₂₀‖ +
                |m| * (Real.exp (-2 * p₂ * (x - a)) * ‖int₂‖) := by ring
          _ ≤ M₀ + |m| * ∫ t in a..x, Real.exp (-2 * p₁ * (t - a)) *
                ‖Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) *
                  (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1‖ := add_le_add hw2 hm2
      have hint_sum : (∫ t in a..x, Real.exp (-2 * p₂ * (t - a)) *
            ‖Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) *
              (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2‖) +
          (∫ t in a..x, Real.exp (-2 * p₁ * (t - a)) *
            ‖Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) *
              (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1‖) ≤
          ∫ t in a..x, g t := by
        rw [← intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop (disch := exact hcont_iter)) a x)
          (Continuous.intervalIntegrable (by fun_prop (disch := exact hcont_iter)) a x)]
        refine intervalIntegral.integral_mono_on hx.1
          (Continuous.intervalIntegrable (by fun_prop (disch := exact hcont_iter)) a x)
          (hg_cont.intervalIntegrable a x) fun t ht ↦ ?_
        have hih := ih t ⟨ht.1, ht.2.trans hx.2⟩
        linarith
      have hsum_int : ∀ N : ℕ,
          (∫ t in a..x, ∑ j ∈ Finset.range N, (|m| * (t - a)) ^ j / (j.factorial : ℝ)) =
          ∑ j ∈ Finset.range N, ∫ t in a..x, (|m| * (t - a)) ^ j / (j.factorial : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ N ihN =>
          simp only [Finset.sum_range_succ]
          rw [intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) a x)
            (Continuous.intervalIntegrable (by fun_prop) a x), ihN]
      have hg_int : |m| * ∫ t in a..x, g t =
          2 * M₀ * (∑ j ∈ Finset.range (k + 1), (|m| * (x - a)) ^ (j + 1) /
            ((j + 1).factorial : ℝ)) := by
        dsimp only [g]
        rw [intervalIntegral.integral_const_mul, hsum_int, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [mul_pow, intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
        have hpow : (∫ t in a..x, (t - a) ^ j) = (x - a) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
          have hd : ∀ t ∈ uIcc a x,
              HasDerivAt (fun s : ℝ ↦ (s - a) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) ((t - a) ^ j) t := by
            intro t _
            have hsub : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
            convert (hsub.pow (j + 1)).div_const ((j + 1 : ℕ) : ℝ) using 1
            simp [Nat.cast_add_one_ne_zero]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (Continuous.intervalIntegrable (by fun_prop) a x)]
          simp
        rw [hpow, Nat.factorial_succ, Nat.cast_mul]
        field_simp [Nat.cast_add_one_ne_zero j, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
        ring
      have hm_hint : |m| * ((∫ t in a..x, Real.exp (-2 * p₂ * (t - a)) *
            ‖Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) *
              (gaugePicardIter m V μ a w₁₀ w₂₀ k t).2‖) +
          (∫ t in a..x, Real.exp (-2 * p₁ * (t - a)) *
            ‖Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) *
              (gaugePicardIter m V μ a w₁₀ w₂₀ k t).1‖)) ≤ |m| * ∫ t in a..x, g t :=
        mul_le_mul_of_nonneg_left hint_sum (abs_nonneg m)
      calc Real.exp (-2 * p₁ * (x - a)) *
              ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x).1‖ +
            Real.exp (-2 * p₂ * (x - a)) *
              ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
                (gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x).2‖
          ≤ 2 * M₀ + |m| * ∫ t in a..x, g t := by linarith
        _ = 2 * M₀ * (1 + ∑ j ∈ Finset.range (k + 1), (|m| * (x - a)) ^ (j + 1) /
              ((j + 1).factorial : ℝ)) := by rw [hg_int]; ring
        _ = 2 * M₀ * (∑ j ∈ Finset.range (k + 2), (|m| * (x - a)) ^ j / (j.factorial : ℝ)) := by
              congr 1
              rw [Finset.sum_range_succ' (fun j ↦ (|m| * (x - a)) ^ j / (j.factorial : ℝ)) (k + 1)]
              simp [add_comm]
  intro x hx
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have hxa_le : x - a ≤ b - a := sub_le_sub_right hx.2 a
  have hlim_iter : Tendsto (fun k : ℕ ↦ gaugePicardIter m V μ a w₁₀ w₂₀ k x)
      atTop (𝓝 (gaugeVolterraSol m V μ a w₁₀ w₂₀ x)) := by
    obtain ⟨C, _, hdiff⟩ := gaugePicardIter_diff_bound m hV μ hab w₁₀ w₂₀
    set K := |m| * Real.exp (|μ.im| * (b - a)) * (b - a)
    have hsum : Summable fun k : ℕ ↦
        gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x - gaugePicardIter m V μ a w₁₀ w₂₀ k x := by
      refine Summable.of_norm_bounded (g := fun k : ℕ ↦ C * (K ^ k / (k.factorial : ℝ))) ?_ ?_
      · exact (Real.summable_pow_div_factorial K).mul_left C
      · intro k; exact hdiff k x hx
    have htel := hsum.hasSum.tendsto_sum_nat
    have hrew : ∀ n : ℕ, (w₁₀, w₂₀) + ∑ k ∈ Finset.range n,
        (gaugePicardIter m V μ a w₁₀ w₂₀ (k + 1) x - gaugePicardIter m V μ a w₁₀ w₂₀ k x) =
        gaugePicardIter m V μ a w₁₀ w₂₀ n x := by
      intro n
      induction n with
      | zero => simp [gaugePicardIter]
      | succ n ihn => rw [Finset.sum_range_succ, ← add_assoc, ihn]; abel
    have hlim := (tendsto_const_nhds (x := (w₁₀, w₂₀))).add htel
    simp only [hrew] at hlim
    simpa [gaugeVolterraSol] using hlim
  have hbound_k : ∀ k : ℕ,
      Real.exp (-2 * p₁ * (x - a)) *
          ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
            (gaugePicardIter m V μ a w₁₀ w₂₀ k x).1‖ +
        Real.exp (-2 * p₂ * (x - a)) *
          ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
            (gaugePicardIter m V μ a w₁₀ w₂₀ k x).2‖ ≤ B := by
    intro k
    have hsum_le : ∑ j ∈ Finset.range (k + 1), (|m| * (x - a)) ^ j / (j.factorial : ℝ) ≤
        Real.exp (|m| * (b - a)) := by
      calc ∑ j ∈ Finset.range (k + 1), (|m| * (x - a)) ^ j / (j.factorial : ℝ)
          ≤ Real.exp (|m| * (x - a)) :=
            Real.sum_le_exp_of_nonneg (by positivity) (k + 1)
        _ ≤ Real.exp (|m| * (b - a)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxa_le (abs_nonneg _))
    calc _ ≤ 2 * M₀ * (∑ j ∈ Finset.range (k + 1), (|m| * (x - a)) ^ j / (j.factorial : ℝ)) :=
          hind k x hx
      _ ≤ 2 * M₀ * Real.exp (|m| * (b - a)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hcont_lhs : Continuous fun w : ℂ × ℂ ↦
      Real.exp (-2 * p₁ * (x - a)) * ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w.1‖ +
        Real.exp (-2 * p₂ * (x - a)) * ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w.2‖ := by
    fun_prop
  have hbound_sol :
      Real.exp (-2 * p₁ * (x - a)) *
          ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
            (gaugeVolterraSol m V μ a w₁₀ w₂₀ x).1‖ +
        Real.exp (-2 * p₂ * (x - a)) *
          ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
            (gaugeVolterraSol m V μ a w₁₀ w₂₀ x).2‖ ≤ B :=
    le_of_tendsto' (hcont_lhs.tendsto _ |>.comp hlim_iter) hbound_k
  have hnonneg1 : 0 ≤ Real.exp (-2 * p₁ * (x - a)) *
      ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * (gaugeVolterraSol m V μ a w₁₀ w₂₀ x).1‖ :=
    by positivity
  have hnonneg2 : 0 ≤ Real.exp (-2 * p₂ * (x - a)) *
      ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * (gaugeVolterraSol m V μ a w₁₀ w₂₀ x).2‖ :=
    by positivity
  refine ⟨?_, ?_⟩
  · have hn : ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ))‖ = Real.exp (-μ.im * (x - a)) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
    have h1 : Real.exp (-2 * p₁ * (x - a)) *
        (Real.exp (-μ.im * (x - a)) * ‖(gaugeVolterraSol m V μ a w₁₀ w₂₀ x).1‖) ≤ B := by
      have hb := hbound_sol
      rw [norm_mul, hn] at hb
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((μ.im + 2 * p₁) * (x - a))).le
    calc ‖(gaugeVolterraSol m V μ a w₁₀ w₂₀ x).1‖
        = Real.exp ((μ.im + 2 * p₁) * (x - a)) *
            (Real.exp (-2 * p₁ * (x - a)) *
              (Real.exp (-μ.im * (x - a)) * ‖(gaugeVolterraSol m V μ a w₁₀ w₂₀ x).1‖)) := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          have : (μ.im + 2 * p₁) * (x - a) + -2 * p₁ * (x - a) + -μ.im * (x - a) = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
      _ ≤ Real.exp ((μ.im + 2 * p₁) * (x - a)) * B := hmul
      _ = B * Real.exp (|μ.im| * (x - a)) := by rw [hp₁_id, mul_comm]
  · have hn : ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ))‖ = Real.exp (μ.im * (x - a)) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
    have h2 : Real.exp (-2 * p₂ * (x - a)) *
        (Real.exp (μ.im * (x - a)) * ‖(gaugeVolterraSol m V μ a w₁₀ w₂₀ x).2‖) ≤ B := by
      have hb := hbound_sol
      rw [norm_mul (Complex.exp (-I * μ * _)), hn] at hb
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ((-μ.im + 2 * p₂) * (x - a))).le
    calc ‖(gaugeVolterraSol m V μ a w₁₀ w₂₀ x).2‖
        = Real.exp ((-μ.im + 2 * p₂) * (x - a)) *
            (Real.exp (-2 * p₂ * (x - a)) *
              (Real.exp (μ.im * (x - a)) * ‖(gaugeVolterraSol m V μ a w₁₀ w₂₀ x).2‖)) := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          have : (-μ.im + 2 * p₂) * (x - a) + -2 * p₂ * (x - a) + μ.im * (x - a) = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
      _ ≤ Real.exp ((-μ.im + 2 * p₂) * (x - a)) * B := hmul
      _ = B * Real.exp (|μ.im| * (x - a)) := by rw [hp₂_id, mul_comm]

/-- Exponentially weighted Grönwall stability estimate for the forced gauge-transformed Volterra
integral system on $[a, b]$. -/
theorem forced_volterra_weighted_bound (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (μ : ℂ) {a b : ℝ} (hab : a ≤ b) {y₁ y₂ f₁ f₂ : ℝ → ℂ}
    (hy₁c : Continuous y₁) (hy₂c : Continuous y₂)
    {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hf : ∀ x ∈ Icc a b,
      ‖f₁ x‖ ≤ Cf * Real.exp (|μ.im| * (x - a)) ∧
      ‖f₂ x‖ ≤ Cf * Real.exp (|μ.im| * (x - a)))
    (heq : ∀ x ∈ Icc a b,
      y₁ x = f₁ x + I * (m : ℂ) * ∫ t in a..x,
        Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) * y₂ t ∧
      y₂ x = f₂ x - I * (m : ℂ) * ∫ t in a..x,
        Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) * y₁ t) :
    ∀ x ∈ Icc a b,
      ‖y₁ x‖ ≤ 2 * Cf * Real.exp (|m| * (b - a)) * Real.exp (|μ.im| * (x - a)) ∧
      ‖y₂ x‖ ≤ 2 * Cf * Real.exp (|m| * (b - a)) * Real.exp (|μ.im| * (x - a)) := by
  have hrho : Continuous (rho V) := continuous_rho hV
  let u : ℝ → ℝ := fun x ↦ Real.exp (-|μ.im| * (x - a)) * (‖y₁ x‖ + ‖y₂ x‖)
  have hu_cont : Continuous u := by
    dsimp only [u]; fun_prop (disch := first | exact hy₁c | exact hy₂c)
  have hu_int_bound : ∀ x ∈ Icc a b, u x ≤ 2 * Cf + |m| * ∫ t in a..x, u t := by
    intro x hx
    obtain ⟨heq1, heq2⟩ := heq x hx
    obtain ⟨hf1, hf2⟩ := hf x hx
    have hb1 : Real.exp (-|μ.im| * (x - a)) * ‖y₁ x‖ ≤
        Cf + |m| * ∫ t in a..x, Real.exp (-|μ.im| * (t - a)) * ‖y₂ t‖ := by
      rw [heq1]
      set int₁ := ∫ t in a..x,
        Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) * y₂ t
      have hint₁ : ‖int₁‖ ≤
          ∫ t in a..x, Real.exp (|μ.im| * (x - t)) * ‖y₂ t‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le hx.1
          (Eventually.of_forall fun t ht ↦ ?_)
          (Continuous.intervalIntegrable (by fun_prop (disch := exact hy₂c)) a x)
        rw [norm_mul, norm_mul]
        have hn1 : ‖Complex.exp (-I * μ * ((x - t : ℝ) : ℂ))‖ = Real.exp (μ.im * (x - t)) := by
          rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
        have hn2 : ‖Complex.exp (-2 * I * (rho V t : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        rw [hn1, hn2, mul_one]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr ht.2)))
          (norm_nonneg _)
      have hscale : Real.exp (-|μ.im| * (x - a)) *
          (∫ t in a..x, Real.exp (|μ.im| * (x - t)) * ‖y₂ t‖) =
          ∫ t in a..x, Real.exp (-|μ.im| * (t - a)) * ‖y₂ t‖ := by
        rw [← intervalIntegral.integral_const_mul]
        refine integral_congr fun t _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring
      have htri : ‖f₁ x + I * (m : ℂ) * int₁‖ ≤ ‖f₁ x‖ + |m| * ‖int₁‖ := by
        calc _ ≤ ‖f₁ x‖ + ‖I * (m : ℂ) * int₁‖ := norm_add_le _ _
          _ = ‖f₁ x‖ + |m| * ‖int₁‖ := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hf1' : Real.exp (-|μ.im| * (x - a)) * ‖f₁ x‖ ≤ Cf := by
        calc Real.exp (-|μ.im| * (x - a)) * ‖f₁ x‖
            ≤ Real.exp (-|μ.im| * (x - a)) * (Cf * Real.exp (|μ.im| * (x - a))) :=
              mul_le_mul_of_nonneg_left hf1 (Real.exp_pos _).le
          _ = Cf * (Real.exp (-|μ.im| * (x - a)) * Real.exp (|μ.im| * (x - a))) := by ring
          _ = Cf := by rw [← Real.exp_add]; simp
      calc Real.exp (-|μ.im| * (x - a)) * ‖f₁ x + I * (m : ℂ) * int₁‖
          ≤ Real.exp (-|μ.im| * (x - a)) * (‖f₁ x‖ + |m| * ‖int₁‖) :=
            mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
        _ ≤ Real.exp (-|μ.im| * (x - a)) * ‖f₁ x‖ +
              |m| * (Real.exp (-|μ.im| * (x - a)) *
                ∫ t in a..x, Real.exp (|μ.im| * (x - t)) * ‖y₂ t‖) := by
              have hm := mul_le_mul_of_nonneg_left hint₁ (abs_nonneg m)
              have hm' := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-|μ.im| * (x - a))).le
              linarith
        _ ≤ Cf + |m| * ∫ t in a..x, Real.exp (-|μ.im| * (t - a)) * ‖y₂ t‖ := by
              rw [hscale]; linarith
    have hb2 : Real.exp (-|μ.im| * (x - a)) * ‖y₂ x‖ ≤
        Cf + |m| * ∫ t in a..x, Real.exp (-|μ.im| * (t - a)) * ‖y₁ t‖ := by
      rw [heq2]
      set int₂ := ∫ t in a..x,
        Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) * y₁ t
      have hint₂ : ‖int₂‖ ≤
          ∫ t in a..x, Real.exp (|μ.im| * (x - t)) * ‖y₁ t‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le hx.1
          (Eventually.of_forall fun t ht ↦ ?_)
          (Continuous.intervalIntegrable (by fun_prop (disch := exact hy₁c)) a x)
        rw [norm_mul, norm_mul]
        have hn1 : ‖Complex.exp (I * μ * ((x - t : ℝ) : ℂ))‖ = Real.exp (-μ.im * (x - t)) := by
          rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
        have hn2 : ‖Complex.exp (2 * I * (rho V t : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        rw [hn1, hn2, mul_one]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs _) (sub_nonneg.mpr ht.2)))
          (norm_nonneg _)
      have hscale : Real.exp (-|μ.im| * (x - a)) *
          (∫ t in a..x, Real.exp (|μ.im| * (x - t)) * ‖y₁ t‖) =
          ∫ t in a..x, Real.exp (-|μ.im| * (t - a)) * ‖y₁ t‖ := by
        rw [← intervalIntegral.integral_const_mul]
        refine integral_congr fun t _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring
      have htri : ‖f₂ x - I * (m : ℂ) * int₂‖ ≤ ‖f₂ x‖ + |m| * ‖int₂‖ := by
        calc _ ≤ ‖f₂ x‖ + ‖I * (m : ℂ) * int₂‖ := norm_sub_le _ _
          _ = ‖f₂ x‖ + |m| * ‖int₂‖ := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hf2' : Real.exp (-|μ.im| * (x - a)) * ‖f₂ x‖ ≤ Cf := by
        calc Real.exp (-|μ.im| * (x - a)) * ‖f₂ x‖
            ≤ Real.exp (-|μ.im| * (x - a)) * (Cf * Real.exp (|μ.im| * (x - a))) :=
              mul_le_mul_of_nonneg_left hf2 (Real.exp_pos _).le
          _ = Cf * (Real.exp (-|μ.im| * (x - a)) * Real.exp (|μ.im| * (x - a))) := by ring
          _ = Cf := by rw [← Real.exp_add]; simp
      calc Real.exp (-|μ.im| * (x - a)) * ‖f₂ x - I * (m : ℂ) * int₂‖
          ≤ Real.exp (-|μ.im| * (x - a)) * (‖f₂ x‖ + |m| * ‖int₂‖) :=
            mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
        _ ≤ Real.exp (-|μ.im| * (x - a)) * ‖f₂ x‖ +
              |m| * (Real.exp (-|μ.im| * (x - a)) *
                ∫ t in a..x, Real.exp (|μ.im| * (x - t)) * ‖y₁ t‖) := by
              have hm := mul_le_mul_of_nonneg_left hint₂ (abs_nonneg m)
              have hm' := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-|μ.im| * (x - a))).le
              linarith
        _ ≤ Cf + |m| * ∫ t in a..x, Real.exp (-|μ.im| * (t - a)) * ‖y₁ t‖ := by
              rw [hscale]; linarith
    have hint_add : (∫ t in a..x, Real.exp (-|μ.im| * (t - a)) * ‖y₂ t‖) +
        (∫ t in a..x, Real.exp (-|μ.im| * (t - a)) * ‖y₁ t‖) = ∫ t in a..x, u t := by
      rw [← intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop (disch := exact hy₂c)) a x)
        (Continuous.intervalIntegrable (by fun_prop (disch := exact hy₁c)) a x)]
      refine integral_congr fun t _ ↦ ?_
      dsimp only [u]; ring
    dsimp only [u]
    calc Real.exp (-|μ.im| * (x - a)) * (‖y₁ x‖ + ‖y₂ x‖)
        = Real.exp (-|μ.im| * (x - a)) * ‖y₁ x‖ + Real.exp (-|μ.im| * (x - a)) * ‖y₂ x‖ := by ring
      _ ≤ 2 * Cf + |m| * ((∫ t in a..x, Real.exp (-|μ.im| * (t - a)) * ‖y₂ t‖) +
            (∫ t in a..x, Real.exp (-|μ.im| * (t - a)) * ‖y₁ t‖)) := by linarith
      _ = 2 * Cf + |m| * ∫ t in a..x, u t := by rw [hint_add]
  let z : ℝ → ℝ := fun x ↦ ∫ t in a..x, u t
  let h : ℝ → ℝ := fun x ↦ (2 * Cf + |m| * z x) * Real.exp (-|m| * (x - a))
  have hz_deriv : ∀ x : ℝ, HasDerivAt z (u x) x := fun x ↦
    integral_hasDerivAt_right (hu_cont.intervalIntegrable a x)
      (hu_cont.stronglyMeasurableAtFilter _ _) hu_cont.continuousAt
  have hh_deriv : ∀ x : ℝ,
      HasDerivAt h (|m| * (u x - (2 * Cf + |m| * z x)) * Real.exp (-|m| * (x - a))) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Cf + |m| * z s) (|m| * u x) x := by
      simpa using ((hz_deriv x).const_mul |m|).const_add (2 * Cf)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-|m| * (s - a)))
        (Real.exp (-|m| * (x - a)) * (-|m|)) x := by
      have hl : HasDerivAt (fun s : ℝ ↦ -|m| * (s - a)) (-|m|) x := by
        simpa using ((hasDerivAt_id x).sub_const a).const_mul (-|m|)
      exact (Real.hasDerivAt_exp _).comp x hl
    convert h1.mul h2 using 1
    ring
  have hh_anti : AntitoneOn h (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hh_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hh_deriv x).deriv]
    have hx' : x ∈ Icc a b := interior_subset hx
    have hle : u x - (2 * Cf + |m| * z x) ≤ 0 := sub_nonpos.mpr (hu_int_bound x hx')
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hle) (Real.exp_pos _).le
  intro x hx
  have hha : h a = 2 * Cf := by simp [h, z]
  have hhx : h x ≤ 2 * Cf := hha ▸ hh_anti (left_mem_Icc.mpr hab) hx hx.1
  have huz : u x ≤ 2 * Cf * Real.exp (|m| * (x - a)) := by
    have h1 : 2 * Cf + |m| * z x ≤ 2 * Cf * Real.exp (|m| * (x - a)) := by
      have hmul := mul_le_mul_of_nonneg_right hhx (Real.exp_pos (|m| * (x - a))).le
      calc 2 * Cf + |m| * z x
          = h x * Real.exp (|m| * (x - a)) := by
            dsimp only [h]; rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 2 * Cf * Real.exp (|m| * (x - a)) := hmul
    exact (hu_int_bound x hx).trans h1
  have hu_exp : ‖y₁ x‖ + ‖y₂ x‖ ≤
      2 * Cf * Real.exp (|m| * (b - a)) * Real.exp (|μ.im| * (x - a)) := by
    have hmul := mul_le_mul_of_nonneg_left huz (Real.exp_pos (|μ.im| * (x - a))).le
    have hba : Real.exp (|m| * (x - a)) ≤ Real.exp (|m| * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) (abs_nonneg _))
    calc ‖y₁ x‖ + ‖y₂ x‖
        = Real.exp (|μ.im| * (x - a)) * u x := by
          dsimp only [u]; rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (|μ.im| * (x - a)) * (2 * Cf * Real.exp (|m| * (x - a))) := hmul
      _ ≤ Real.exp (|μ.im| * (x - a)) * (2 * Cf * Real.exp (|m| * (b - a))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hba (by positivity))
            (Real.exp_pos _).le
      _ = 2 * Cf * Real.exp (|m| * (b - a)) * Real.exp (|μ.im| * (x - a)) := by ring
  refine ⟨?_, ?_⟩
  · linarith [norm_nonneg (y₂ x)]
  · linarith [norm_nonneg (y₁ x)]

end Papers.arxiv_2503_01403
