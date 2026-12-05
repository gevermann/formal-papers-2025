module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07379.Defs

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2501_07379.ReproductionMoments
import TauCeti.Analysis.MeanInequalities

/-!
# Mortality Derivative Bounds and Central-Moment Hölder Interpolation

This module formalizes uniform global polynomial derivative and second-order Taylor-remainder
bounds for the mortality profile under the structural hypotheses `(H0)`–`(H3)`, together with
Hölder central-moment interpolation and bootstrap scaling inequalities in `arXiv:2501.07379`. All
proofs hold under standard Lean axioms.

## Main results

* `mortalityD2ZeroBound`, `mortalityD2Bound`, `mortalityD1Bound`, `mortalityRem2Bound`,
  `abs_iteratedDeriv_two_mortality_zero_le`, `abs_iteratedDeriv_two_mortality_le`,
  `abs_deriv_mortality_le`, `mortality_le_poly`, `abs_taylorRemainder2_mortality_le`: uniform
  spatial derivative and Taylor remainder bounds from structural mortality hypotheses.
* `integral_abs_sub_mean_pow_le_rpow_mul_rpow`, `absCentralMoment_le_rpow_mul_rpow`,
  `abs_centralMoment_le_absCentralMoment`, `absCentralMoment_nonneg`,
  `centralMoment_even_nonneg`, `absCentralMoment_le_mul_pow_mul`,
  `absCentralMoment_le_sublinear_K2`, `abs_centralMoment_mul_centralMoment_sub_le`: Hölder
  interpolation of central moments and bootstrap scaling inequalities.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory

/-! ### 1. Mortality Derivative and Taylor Remainder Bounds -/

private lemma pow_add_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ n ≤ (2 * b) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = (2 : ℝ) ^ n * b ^ n := mul_pow 2 b n
      _ ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by gcongr; linarith [pow_nonneg ha n]
  · calc (a + b) ^ n ≤ (2 * a) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = (2 : ℝ) ^ n * a ^ n := mul_pow 2 a n
      _ ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by gcongr; linarith [pow_nonneg hb n]

private lemma abs_pow_le_one_add_abs_pow_of_le {x : ℝ} {j N : ℕ} (hj : j ≤ N) :
    |x| ^ j ≤ 1 + |x| ^ N := by
  rcases le_or_gt |x| 1 with hx | hx
  · linarith [pow_le_one₀ (n := j) (abs_nonneg x) hx, pow_nonneg (abs_nonneg x) N]
  · linarith [pow_le_pow_right₀ hx.le hj]

/-- Explicit constant bounding `|∂ₓ² m(0, t)|` uniformly in `t ≥ 0`. -/
noncomputable def mortalityD2ZeroBound (L r_L A_m : ℝ) (p : ℕ) : ℝ :=
  2 * r_L / (min (L / 2) 1) ^ 2 + A_m * (1 + (min (L / 2) 1) ^ (p - 1)) * min (L / 2) 1

/-- Unapplied definitional equality for `mortalityD2ZeroBound`. -/
theorem mortalityD2ZeroBound_def :
    mortalityD2ZeroBound = fun L r_L A_m p ↦
      2 * r_L / (min (L / 2) 1) ^ 2 +
        A_m * (1 + (min (L / 2) 1) ^ (p - 1)) * min (L / 2) 1 := by
  rfl

/-- Pointwise evaluation of `mortalityD2ZeroBound`. -/
@[simp]
theorem mortalityD2ZeroBound_apply (L r_L A_m : ℝ) (p : ℕ) :
    mortalityD2ZeroBound L r_L A_m p =
      2 * r_L / (min (L / 2) 1) ^ 2 +
        A_m * (1 + (min (L / 2) 1) ^ (p - 1)) * min (L / 2) 1 := by
  rfl

/-- Positivity of `mortalityD2ZeroBound` for positive parameters. -/
theorem mortalityD2ZeroBound_pos {L r_L A_m : ℝ} {p : ℕ}
    (hL : 0 < L) (hrL : 0 < r_L) (hAm : 0 < A_m) :
    0 < mortalityD2ZeroBound L r_L A_m p := by
  rw [mortalityD2ZeroBound_apply]
  have hx1 : 0 < min (L / 2) 1 := lt_min (half_pos hL) zero_lt_one
  positivity

/-- Explicit polynomial constant bounding `|∂ₓ² m(x, t)| ≤ C * (1 + |x| ^ p)`. -/
noncomputable def mortalityD2Bound (L r_L A_m : ℝ) (p : ℕ) : ℝ :=
  mortalityD2ZeroBound L r_L A_m p + 2 * A_m

/-- Unapplied definitional equality for `mortalityD2Bound`. -/
theorem mortalityD2Bound_def :
    mortalityD2Bound = fun L r_L A_m p ↦ mortalityD2ZeroBound L r_L A_m p + 2 * A_m := by
  rfl

/-- Pointwise evaluation of `mortalityD2Bound`. -/
@[simp]
theorem mortalityD2Bound_apply (L r_L A_m : ℝ) (p : ℕ) :
    mortalityD2Bound L r_L A_m p = mortalityD2ZeroBound L r_L A_m p + 2 * A_m := by
  rfl

/-- Positivity of `mortalityD2Bound` for positive parameters. -/
theorem mortalityD2Bound_pos {L r_L A_m : ℝ} {p : ℕ}
    (hL : 0 < L) (hrL : 0 < r_L) (hAm : 0 < A_m) :
    0 < mortalityD2Bound L r_L A_m p := by
  rw [mortalityD2Bound_apply]
  linarith [mortalityD2ZeroBound_pos (p := p) hL hrL hAm]

/-- Explicit polynomial constant bounding `|∂ₓ m(x, t)| ≤ C * (|x| + |x| ^ (p + 1))`. -/
noncomputable def mortalityD1Bound (L r_L A_m : ℝ) (p : ℕ) : ℝ :=
  mortalityD2Bound L r_L A_m p

/-- Unapplied definitional equality for `mortalityD1Bound`. -/
theorem mortalityD1Bound_def :
    mortalityD1Bound = fun L r_L A_m p ↦ mortalityD2Bound L r_L A_m p := by
  rfl

/-- Pointwise evaluation of `mortalityD1Bound`. -/
@[simp]
theorem mortalityD1Bound_apply (L r_L A_m : ℝ) (p : ℕ) :
    mortalityD1Bound L r_L A_m p = mortalityD2Bound L r_L A_m p := by
  rfl

/-- Positivity of `mortalityD1Bound` for positive parameters. -/
theorem mortalityD1Bound_pos {L r_L A_m : ℝ} {p : ℕ}
    (hL : 0 < L) (hrL : 0 < r_L) (hAm : 0 < A_m) :
    0 < mortalityD1Bound L r_L A_m p := by
  rw [mortalityD1Bound_apply]
  exact mortalityD2Bound_pos hL hrL hAm

/-- Explicit polynomial constant bounding `|taylorRemainder2 (m · t) X x|`. -/
noncomputable def mortalityRem2Bound (L r_L A_m : ℝ) (p : ℕ) : ℝ :=
  (2 : ℝ) ^ (p - 1) * mortalityD2Bound L r_L A_m p

/-- Unapplied definitional equality for `mortalityRem2Bound`. -/
theorem mortalityRem2Bound_def :
    mortalityRem2Bound = fun L r_L A_m p ↦ (2 : ℝ) ^ (p - 1) * mortalityD2Bound L r_L A_m p := by
  rfl

/-- Pointwise evaluation of `mortalityRem2Bound`. -/
@[simp]
theorem mortalityRem2Bound_apply (L r_L A_m : ℝ) (p : ℕ) :
    mortalityRem2Bound L r_L A_m p = (2 : ℝ) ^ (p - 1) * mortalityD2Bound L r_L A_m p := by
  rfl

/-- Positivity of `mortalityRem2Bound` for positive parameters. -/
theorem mortalityRem2Bound_pos {L r_L A_m : ℝ} {p : ℕ}
    (hL : 0 < L) (hrL : 0 < r_L) (hAm : 0 < A_m) :
    0 < mortalityRem2Bound L r_L A_m p := by
  rw [mortalityRem2Bound_apply]
  exact mul_pos (by positivity) (mortalityD2Bound_pos hL hrL hAm)

private lemma abs_sub_le_mul_of_abs_deriv_le {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {x : ℝ} (hbound : ∀ y ∈ Set.uIcc (0 : ℝ) x, |deriv f y| ≤ C) :
    |f x - f 0| ≤ C * |x| := by
  have hmv := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ hf y)
    (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hbound y hy)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs, sub_zero] using hmv

private lemma abs_le_of_mem_uIcc_zero {x y : ℝ} (hy : y ∈ Set.uIcc (0 : ℝ) x) : |y| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [Set.uIcc_of_le hx] at hy
    rw [abs_of_nonneg hy.1, abs_of_nonneg hx]; exact hy.2
  · rw [Set.uIcc_of_ge hx] at hy
    rw [abs_of_nonpos hy.2, abs_of_nonpos hx]; linarith [hy.1]

private lemma intervalIntegral_one_sub_zero_one : (∫ σ in (0 : ℝ)..1, (1 - σ)) = 1 / 2 := by
  have hderiv : ∀ σ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - σ) σ := by
    intro σ _
    have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 σ := hasDerivAt_id σ
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) σ σ := by
      simpa using (hasDerivAt_pow 2 σ).div_const 2
    exact h1.sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

/-- Uniform bound on `|∂ₓ² m(0, t)|` independent of `t ≥ 0` under the structural mortality
hypotheses. -/
theorem abs_iteratedDeriv_two_mortality_zero_le
    {L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv 2 (fun y ↦ m y t) 0| ≤ mortalityD2ZeroBound L r_L A_m p := by
  rcases hasMortalityRegularity_iff.mp hreg with ⟨hmC3, _, _⟩
  rcases isMortalityNonneg_iff.mp hH0 with ⟨hm_nn, _⟩
  rcases isMortalityLocallyConvex_iff.mp hH1 with ⟨hL, hA0, hd0, hconv⟩
  rcases isBirthDominating_iff.mp hH2 with ⟨hrL, _, hm_lt, _⟩
  rcases hasThirdDerivPolyGrowth_iff.mp hH3 with ⟨_, hAm, hd3⟩
  let f : ℝ → ℝ := fun y ↦ m y t
  have hf3 : ContDiff ℝ 3 f := hmC3 t ht
  have hf2 : ContDiff ℝ 2 f := hf3.of_le (by norm_num)
  have hd2_diff : Differentiable ℝ (iteratedDeriv 2 f) :=
    hf3.differentiable_iteratedDeriv 2 (by norm_num)
  have hd2_deriv : deriv (iteratedDeriv 2 f) = iteratedDeriv 3 f :=
    (iteratedDeriv_succ (n := 2) (f := f)).symm
  let x₁ : ℝ := min (L / 2) 1
  have hx1_pos : 0 < x₁ := lt_min (half_pos hL) zero_lt_one
  have hx1_lt_L : x₁ < L := by linarith [min_le_left (L / 2) 1]
  have hf2_0_nn : 0 ≤ iteratedDeriv 2 f 0 := by
    linarith [hconv t ht 0 ⟨by linarith, hL⟩]
  have htaylor := eq_add_mul_deriv_add_sq_mul_taylorRemainder2 hf2 0 x₁
  rw [hd0 t ht, sub_zero, mul_zero, add_zero] at htaylor
  have hrem_le : taylorRemainder2 f 0 x₁ ≤ r_L / x₁ ^ 2 := by
    have hfx1 : f x₁ < r_L := hm_lt t ht x₁ ⟨by linarith, hx1_lt_L.le⟩
    have hf0 : 0 ≤ f 0 := hm_nn 0 t ht
    rw [le_div_iff₀ (sq_pos_of_pos hx1_pos)]
    nlinarith
  have hdiff_d2 : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      iteratedDeriv 2 f 0 - A_m * (1 + x₁ ^ (p - 1)) * x₁ ≤
        iteratedDeriv 2 f (0 + σ * (x₁ - 0)) := by
    intro σ hσ
    have hσx_nn : 0 ≤ σ * x₁ := mul_nonneg hσ.1 hx1_pos.le
    have hσx_le : σ * x₁ ≤ x₁ := by nlinarith [hσ.2]
    have hmv := abs_sub_le_mul_of_abs_deriv_le hd2_diff
      (C := A_m * (1 + x₁ ^ (p - 1))) (x := σ * x₁) fun y hy ↦ by
      rw [Set.uIcc_of_le hσx_nn] at hy
      rw [hd2_deriv]
      have hy_abs : |y| ≤ x₁ := by rw [abs_of_nonneg hy.1]; exact hy.2.trans hσx_le
      calc |iteratedDeriv 3 f y| ≤ A_m * (1 + |y| ^ (p - 1)) := hd3 t ht y
        _ ≤ A_m * (1 + x₁ ^ (p - 1)) := by gcongr
    have h1 : |iteratedDeriv 2 f (σ * x₁) - iteratedDeriv 2 f 0| ≤
        A_m * (1 + x₁ ^ (p - 1)) * x₁ :=
      hmv.trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hσx_nn]; exact hσx_le)
        (by positivity))
    simp only [zero_add, sub_zero]
    linarith [(abs_le.mp h1).1]
  have hrem_ge :
      (iteratedDeriv 2 f 0 - A_m * (1 + x₁ ^ (p - 1)) * x₁) / 2 ≤
        taylorRemainder2 f 0 x₁ := by
    rw [taylorRemainder2_apply]
    have hcont1 : Continuous (fun σ : ℝ ↦
        (1 - σ) * (iteratedDeriv 2 f 0 - A_m * (1 + x₁ ^ (p - 1)) * x₁)) := by fun_prop
    have hcont2 : Continuous (fun σ : ℝ ↦ (1 - σ) * iteratedDeriv 2 f (0 + σ * (x₁ - 0))) :=
      (continuous_const.sub continuous_id).mul
        ((hf2.continuous_iteratedDeriv 2 le_rfl).comp
          (continuous_const.add (continuous_id.mul continuous_const)))
    have hmono := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      (hcont1.intervalIntegrable (μ := volume) 0 1)
      (hcont2.intervalIntegrable (μ := volume) 0 1)
      fun σ hσ ↦ mul_le_mul_of_nonneg_left (hdiff_d2 σ hσ) (by linarith [hσ.2])
    rw [intervalIntegral.integral_mul_const, intervalIntegral_one_sub_zero_one] at hmono
    linarith
  rw [abs_of_nonneg hf2_0_nn, mortalityD2ZeroBound_apply]
  have h2div : 2 * (r_L / x₁ ^ 2) = 2 * r_L / x₁ ^ 2 := by ring
  dsimp only [x₁] at hrem_le hrem_ge h2div
  linarith

/-- Global polynomial bound on `|∂ₓ² m(x, t)|` uniformly for all `t ≥ 0` and `x : ℝ`. -/
theorem abs_iteratedDeriv_two_mortality_le
    {L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |iteratedDeriv 2 (fun y ↦ m y t) x| ≤
      mortalityD2Bound L r_L A_m p * (1 + |x| ^ p) := by
  rcases hasMortalityRegularity_iff.mp hreg with ⟨hmC3, _, _⟩
  rcases hasThirdDerivPolyGrowth_iff.mp hH3 with ⟨hp, hAm, hd3⟩
  let f : ℝ → ℝ := fun y ↦ m y t
  have hf3 : ContDiff ℝ 3 f := hmC3 t ht
  have hd2_diff : Differentiable ℝ (iteratedDeriv 2 f) :=
    hf3.differentiable_iteratedDeriv 2 (by norm_num)
  have hd2_deriv : deriv (iteratedDeriv 2 f) = iteratedDeriv 3 f :=
    (iteratedDeriv_succ (n := 2) (f := f)).symm
  have hd20 := abs_iteratedDeriv_two_mortality_zero_le hreg hH0 hH1 hH2 hH3 ht
  have hmv := abs_sub_le_mul_of_abs_deriv_le hd2_diff
    (C := A_m * (1 + |x| ^ (p - 1))) (x := x) fun y hy ↦ by
    rw [hd2_deriv]
    have hy_le := abs_le_of_mem_uIcc_zero hy
    calc |iteratedDeriv 3 f y| ≤ A_m * (1 + |y| ^ (p - 1)) := hd3 t ht y
      _ ≤ A_m * (1 + |x| ^ (p - 1)) := by gcongr
  have htri : |iteratedDeriv 2 f x| ≤
      |iteratedDeriv 2 f 0| + |iteratedDeriv 2 f x - iteratedDeriv 2 f 0| := by
    calc |iteratedDeriv 2 f x| =
            |iteratedDeriv 2 f 0 + (iteratedDeriv 2 f x - iteratedDeriv 2 f 0)| := by ring_nf
      _ ≤ |iteratedDeriv 2 f 0| + |iteratedDeriv 2 f x - iteratedDeriv 2 f 0| := abs_add_le _ _
  have hpow_mul : |x| ^ (p - 1) * |x| = |x| ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hx_le : |x| ≤ 1 + |x| ^ p := by
    simpa using abs_pow_le_one_add_abs_pow_of_le (x := x) (j := 1) (N := p) (by omega)
  have hd20_nn : 0 ≤ mortalityD2ZeroBound L r_L A_m p :=
    (mortalityD2ZeroBound_pos (isMortalityLocallyConvex_iff.mp hH1).1
      (isBirthDominating_iff.mp hH2).1 hAm).le
  rw [mortalityD2Bound_apply]
  have hcalc : A_m * (1 + |x| ^ (p - 1)) * |x| ≤ 2 * A_m * (1 + |x| ^ p) := by
    have h1 : A_m * (1 + |x| ^ (p - 1)) * |x| = A_m * |x| + A_m * |x| ^ p := by
      calc A_m * (1 + |x| ^ (p - 1)) * |x| = A_m * |x| + A_m * (|x| ^ (p - 1) * |x|) := by ring
        _ = A_m * |x| + A_m * |x| ^ p := by rw [hpow_mul]
    nlinarith [pow_nonneg (abs_nonneg x) p]
  nlinarith [pow_nonneg (abs_nonneg x) p]

/-- Global polynomial bound on `|∂ₓ m(x, t)|` uniformly for all `t ≥ 0` and `x : ℝ`. -/
theorem abs_deriv_mortality_le
    {L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |deriv (fun y ↦ m y t) x| ≤
      mortalityD1Bound L r_L A_m p * (|x| + |x| ^ (p + 1)) := by
  rcases hasMortalityRegularity_iff.mp hreg with ⟨hmC3, _, _⟩
  rcases isMortalityLocallyConvex_iff.mp hH1 with ⟨hL, _, hd0, _⟩
  rcases isBirthDominating_iff.mp hH2 with ⟨hrL, _, _, _⟩
  rcases hasThirdDerivPolyGrowth_iff.mp hH3 with ⟨_, hAm, _⟩
  let f : ℝ → ℝ := fun y ↦ m y t
  have hd1_diff : Differentiable ℝ (deriv f) := by
    simpa [iteratedDeriv_one] using (hmC3 t ht).differentiable_iteratedDeriv 1 (by norm_num)
  have hd1_deriv : deriv (deriv f) = iteratedDeriv 2 f := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hC2_nn : 0 ≤ mortalityD2Bound L r_L A_m p := (mortalityD2Bound_pos hL hrL hAm).le
  have hmv := abs_sub_le_mul_of_abs_deriv_le hd1_diff
    (C := mortalityD2Bound L r_L A_m p * (1 + |x| ^ p)) (x := x) fun y hy ↦ by
    rw [hd1_deriv]
    have hy_le := abs_le_of_mem_uIcc_zero hy
    calc |iteratedDeriv 2 f y| ≤ mortalityD2Bound L r_L A_m p * (1 + |y| ^ p) :=
          abs_iteratedDeriv_two_mortality_le hreg hH0 hH1 hH2 hH3 ht y
      _ ≤ mortalityD2Bound L r_L A_m p * (1 + |x| ^ p) := by gcongr
  rw [hd0 t ht, sub_zero] at hmv
  rw [mortalityD1Bound_apply]
  calc |deriv f x| ≤ mortalityD2Bound L r_L A_m p * (1 + |x| ^ p) * |x| := hmv
    _ = mortalityD2Bound L r_L A_m p * (|x| + |x| ^ (p + 1)) := by rw [pow_succ]; ring

/-- Global polynomial upper bound on `m(x, t)` uniformly for all `t ≥ 0` and `x : ℝ`. -/
theorem mortality_le_poly
    {L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    m x t ≤ r_L + mortalityD1Bound L r_L A_m p * (|x| ^ 2 + |x| ^ (p + 2)) := by
  rcases hasMortalityRegularity_iff.mp hreg with ⟨hmC3, _, _⟩
  rcases isMortalityLocallyConvex_iff.mp hH1 with ⟨hL, _, _, _⟩
  rcases isBirthDominating_iff.mp hH2 with ⟨hrL, _, hm_lt, _⟩
  rcases hasThirdDerivPolyGrowth_iff.mp hH3 with ⟨_, hAm, _⟩
  let f : ℝ → ℝ := fun y ↦ m y t
  have hf_diff : Differentiable ℝ f := by
    simpa [iteratedDeriv_zero] using (hmC3 t ht).differentiable_iteratedDeriv 0 (by norm_num)
  have hC1_nn : 0 ≤ mortalityD1Bound L r_L A_m p := (mortalityD1Bound_pos hL hrL hAm).le
  have hmv := abs_sub_le_mul_of_abs_deriv_le hf_diff
    (C := mortalityD1Bound L r_L A_m p * (|x| + |x| ^ (p + 1))) (x := x) fun y hy ↦ by
    have hy_le := abs_le_of_mem_uIcc_zero hy
    calc |deriv f y| ≤ mortalityD1Bound L r_L A_m p * (|y| + |y| ^ (p + 1)) :=
          abs_deriv_mortality_le hreg hH0 hH1 hH2 hH3 ht y
      _ ≤ mortalityD1Bound L r_L A_m p * (|x| + |x| ^ (p + 1)) := by gcongr
  have h0_lt : f 0 < r_L := hm_lt t ht 0 ⟨by linarith, hL.le⟩
  have hfx_le : f x ≤ f 0 + |f x - f 0| := by linarith [le_abs_self (f x - f 0)]
  have hmul : mortalityD1Bound L r_L A_m p * (|x| + |x| ^ (p + 1)) * |x| =
      mortalityD1Bound L r_L A_m p * (|x| ^ 2 + |x| ^ (p + 2)) := by
    rw [pow_succ |x| (p + 1), sq]; ring
  linarith

/-- Uniform polynomial bound on the second-order Taylor remainder `|taylorRemainder2 (m · t) X x|`
for all `t ≥ 0` and `X, x : ℝ`. -/
theorem abs_taylorRemainder2_mortality_le
    {L A₀ r_L A_m : ℝ} {p : ℕ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hH0 : IsMortalityNonneg m)
    (hH1 : IsMortalityLocallyConvex L A₀ m) (hH2 : IsBirthDominating L r_L r m)
    (hH3 : HasThirdDerivPolyGrowth p A_m m) {t : ℝ} (ht : 0 ≤ t) (X x : ℝ) :
    |taylorRemainder2 (fun y ↦ m y t) X x| ≤
      mortalityRem2Bound L r_L A_m p * (1 + |X| ^ p + |x - X| ^ p) := by
  rcases hasMortalityRegularity_iff.mp hreg with ⟨hmC3, _, _⟩
  rcases isMortalityLocallyConvex_iff.mp hH1 with ⟨hL, _, _, _⟩
  rcases isBirthDominating_iff.mp hH2 with ⟨hrL, _, _, _⟩
  rcases hasThirdDerivPolyGrowth_iff.mp hH3 with ⟨hp, hAm, _⟩
  let f : ℝ → ℝ := fun y ↦ m y t
  have hf2 : ContDiff ℝ 2 f := (hmC3 t ht).of_le (by norm_num)
  have hC2_nn : 0 ≤ mortalityD2Bound L r_L A_m p := (mortalityD2Bound_pos hL hrL hAm).le
  rw [taylorRemainder2_apply]
  have hnorm_le :
      ‖∫ σ in (0 : ℝ)..1, (1 - σ) * iteratedDeriv 2 f (X + σ * (x - X))‖ ≤
        ∫ σ in (0 : ℝ)..1, (1 - σ) *
          (mortalityD2Bound L r_L A_m p *
            ((2 : ℝ) ^ p * (1 + |X| ^ p + |x - X| ^ p))) := by
    have hd2c : Continuous (iteratedDeriv 2 f) := hf2.continuous_iteratedDeriv 2 le_rfl
    have hint1 : IntervalIntegrable
        (fun σ ↦ ‖(1 - σ) * iteratedDeriv 2 f (X + σ * (x - X))‖) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun σ ↦ (1 - σ) * (mortalityD2Bound L r_L A_m p *
          ((2 : ℝ) ^ p * (1 + |X| ^ p + |x - X| ^ p)))) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun σ hσ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hσ.2] : 0 ≤ 1 - σ)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [hσ.2])
    have hpt : |X + σ * (x - X)| ≤ |X| + |x - X| := by
      calc |X + σ * (x - X)| ≤ |X| + |σ * (x - X)| := abs_add_le _ _
        _ = |X| + σ * |x - X| := by rw [abs_mul, abs_of_nonneg hσ.1]
        _ ≤ |X| + 1 * |x - X| := by gcongr; exact hσ.2
        _ = |X| + |x - X| := by ring
    have hpow := (pow_le_pow_left₀ (abs_nonneg _) hpt p).trans
      (pow_add_le_two_pow_mul (abs_nonneg X) (abs_nonneg (x - X)) p)
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
    calc |iteratedDeriv 2 f (X + σ * (x - X))| ≤
            mortalityD2Bound L r_L A_m p * (1 + |X + σ * (x - X)| ^ p) :=
          abs_iteratedDeriv_two_mortality_le hreg hH0 hH1 hH2 hH3 ht _
      _ ≤ mortalityD2Bound L r_L A_m p * ((2 : ℝ) ^ p * (1 + |X| ^ p + |x - X| ^ p)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC2_nn
  rw [intervalIntegral.integral_mul_const, intervalIntegral_one_sub_zero_one] at hnorm_le
  have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ']
  rw [Real.norm_eq_abs] at hnorm_le
  rw [mortalityRem2Bound_apply]
  have hrhs : (1 / 2 : ℝ) * (mortalityD2Bound L r_L A_m p *
      ((2 : ℝ) ^ p * (1 + |X| ^ p + |x - X| ^ p))) =
      (2 : ℝ) ^ (p - 1) * mortalityD2Bound L r_L A_m p * (1 + |X| ^ p + |x - X| ^ p) := by
    rw [h2p]; ring
  linarith

/-! ### 2. Hölder Interpolation of Central Moments and Bootstrap Scaling Corollaries -/

private lemma holder_exponent_linear_comb {k₀ l : ℕ} (hk₀ : 1 < k₀) (hl2 : 2 ≤ l)
    (hlk : l ≤ 2 * k₀) :
    (2 : ℝ) * (((2 * k₀ - l : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)) +
      ((2 * k₀ : ℕ) : ℝ) * (((l - 2 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)) = (l : ℝ) := by
  have hden_pos : (0 : ℝ) < ((2 * k₀ - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ((2 * k₀ - l : ℕ) : ℝ) = 2 * (k₀ : ℝ) - (l : ℝ) := by
    rw [Nat.cast_sub hlk, Nat.cast_mul, Nat.cast_ofNat]
  have h2 : ((l - 2 : ℕ) : ℝ) = (l : ℝ) - 2 := by rw [Nat.cast_sub hl2, Nat.cast_ofNat]
  have h3 : ((2 * k₀ - 2 : ℕ) : ℝ) = 2 * (k₀ : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hden_pos.ne', h1, h2, h3,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Hölder interpolation for central moments of any nonnegative integrable density `q` on `ℝ` with
finite `2 k₀`-th moment (`1 < k₀`, `2 ≤ l ≤ 2 k₀`). -/
theorem integral_abs_sub_mean_pow_le_rpow_mul_rpow {q : ℝ → ℝ}
    (hq : Integrable q) (hq_nn : ∀ x, 0 ≤ q x)
    {k₀ l : ℕ} (hk₀ : 1 < k₀) (hl2 : 2 ≤ l) (hlk : l ≤ 2 * k₀)
    (hq2k : Integrable (fun x ↦ |x| ^ (2 * k₀) * q x)) :
    let M₁ : ℝ := ∫ x, x * q x
    let M₂ : ℝ := ∫ x, (x - M₁) ^ 2 * q x
    let M₂k : ℝ := ∫ x, (x - M₁) ^ (2 * k₀) * q x
    let Ml : ℝ := ∫ x, |x - M₁| ^ l * q x
    Ml ≤ M₂ ^ (((2 * k₀ - l : ℕ) : ℝ) / (2 * k₀ - 2 : ℕ)) *
      M₂k ^ (((l - 2 : ℕ) : ℝ) / (2 * k₀ - 2 : ℕ)) := by
  intro M₁ M₂ M₂k Ml
  have hden_pos : (0 : ℝ) < ((2 * k₀ - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2_nn : 0 ≤ M₂ := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hq_nn x)
  have hM2k_nn : 0 ≤ M₂k := integral_nonneg fun x ↦ by
    refine mul_nonneg ?_ (hq_nn x); rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k₀
  have hM2_int : Integrable (fun x ↦ (x - M₁) ^ 2 * q x) :=
    integrable_sub_pow_mul_of_le hq hq2k M₁ (by omega)
  have hM2k_int : Integrable (fun x ↦ (x - M₁) ^ (2 * k₀) * q x) :=
    integrable_sub_pow_mul_of_le hq hq2k M₁ le_rfl
  have hMl_int : Integrable (fun x ↦ |x - M₁| ^ l * q x) :=
    integrable_abs_sub_pow_mul_of_le hq hq2k M₁ hlk
  rcases eq_or_lt_of_le hl2 with rfl | hl_gt2
  · rw [div_self hden_pos.ne', show ((2 - 2 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ) = 0 by simp,
      Real.rpow_one, Real.rpow_zero, mul_one]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq_abs])).le
  · rcases eq_or_lt_of_le hlk with rfl | hl_lt2k
    · rw [show ((2 * k₀ - 2 * k₀ : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ) = 0 by simp,
        div_self hden_pos.ne', Real.rpow_zero, Real.rpow_one, one_mul]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp only [pow_mul, sq_abs])).le
    · set θ : ℝ := ((l - 2 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
      have hθ_pos : 0 < θ := div_pos (Nat.cast_pos.mpr (by omega)) hden_pos
      have h1sub : 1 - θ = ((2 * k₀ - l : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ) := by
        have hnat : ((2 * k₀ - l : ℕ) : ℝ) + ((l - 2 : ℕ) : ℝ) = ((2 * k₀ - 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (2 * k₀ - l) + (l - 2) = 2 * k₀ - 2)
        dsimp [θ]; field_simp [hden_pos.ne']; linarith
      have h1sub_pos : 0 < 1 - θ := by
        rw [h1sub]; exact div_pos (Nat.cast_pos.mpr (by omega)) hden_pos
      rw [← h1sub]
      by_cases hM2_zero : M₂ = 0
      · have hae : (fun x ↦ (x - M₁) ^ 2 * q x) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (sq_nonneg _) (hq_nn x)) hM2_int).mp
            hM2_zero
        have hMl_zero : Ml = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae] with x hx
          change |x - M₁| ^ l * q x = 0
          rcases mul_eq_zero.mp hx with hsq | hqx
          · rw [sq_eq_zero_iff.mp hsq, abs_zero, zero_pow (by omega), zero_mul]
          · rw [hqx, mul_zero]
        rw [hMl_zero]
        exact mul_nonneg (Real.rpow_nonneg hM2_nn _) (Real.rpow_nonneg hM2k_nn _)
      · by_cases hM2k_zero : M₂k = 0
        · have hae : (fun x ↦ (x - M₁) ^ (2 * k₀) * q x) =ᵐ[volume] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun x ↦ by
              refine mul_nonneg ?_ (hq_nn x)
              rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k₀) hM2k_int).mp hM2k_zero
          have hMl_zero : Ml = 0 := by
            refine integral_eq_zero_of_ae ?_
            filter_upwards [hae] with x hx
            change |x - M₁| ^ l * q x = 0
            rcases mul_eq_zero.mp hx with hpow | hqx
            · rw [eq_zero_of_pow_eq_zero hpow, abs_zero, zero_pow (by omega), zero_mul]
            · rw [hqx, mul_zero]
          rw [hMl_zero]
          exact mul_nonneg (Real.rpow_nonneg hM2_nn _) (Real.rpow_nonneg hM2k_nn _)
        · have hM2_pos : 0 < M₂ := lt_of_le_of_ne hM2_nn (Ne.symm hM2_zero)
          have hM2k_pos : 0 < M₂k := lt_of_le_of_ne hM2k_nn (Ne.symm hM2k_zero)
          have hpt : ∀ x : ℝ,
              |x - M₁| ^ l * q x ≤
                ((1 - θ) * (((x - M₁) ^ 2 * q x) / M₂) +
                  θ * (((x - M₁) ^ (2 * k₀) * q x) / M₂k)) *
                  (M₂ ^ (1 - θ) * M₂k ^ θ) := by
            intro x
            have hA : 0 ≤ (x - M₁) ^ 2 * q x := mul_nonneg (sq_nonneg _) (hq_nn x)
            have hB : 0 ≤ (x - M₁) ^ (2 * k₀) * q x := by
              refine mul_nonneg ?_ (hq_nn x); rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k₀
            have hyoung := Real.geom_mean_le_arith_mean2_weighted_div_mul
              hA hB hM2_pos hM2k_pos hθ_pos.le (by linarith)
            have hident :
                |x - M₁| ^ l * q x =
                  ((x - M₁) ^ 2 * q x) ^ (1 - θ) * ((x - M₁) ^ (2 * k₀) * q x) ^ θ := by
              rw [Real.mul_rpow (sq_nonneg _) (hq_nn x),
                Real.mul_rpow (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k₀) (hq_nn x)]
              have hq_pow : q x ^ (1 - θ) * q x ^ θ = q x := by
                rcases eq_or_lt_of_le (hq_nn x) with hqx0 | hqx_pos
                · rw [← hqx0, Real.zero_rpow h1sub_pos.ne', Real.zero_rpow hθ_pos.ne', mul_zero]
                · rw [← Real.rpow_add hqx_pos, sub_add_cancel, Real.rpow_one]
              have hx_pow :
                  ((x - M₁) ^ 2) ^ (1 - θ) * ((x - M₁) ^ (2 * k₀)) ^ θ = |x - M₁| ^ l := by
                rw [(sq_abs (x - M₁)).symm,
                  show (x - M₁) ^ (2 * k₀) = |x - M₁| ^ (2 * k₀) by rw [pow_mul, pow_mul, sq_abs],
                  ← Real.rpow_natCast, ← Real.rpow_natCast,
                  ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
                rcases eq_or_lt_of_le (abs_nonneg (x - M₁)) with hx0 | hx_pos
                · rw [← hx0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity),
                    mul_zero, zero_pow (by omega)]
                · rw [← Real.rpow_add hx_pos, ← Real.rpow_natCast]
                  congr 1; rw [h1sub]; simpa using holder_exponent_linear_comb hk₀ hl2 hlk
              calc |x - M₁| ^ l * q x =
                      (((x - M₁) ^ 2) ^ (1 - θ) * ((x - M₁) ^ (2 * k₀)) ^ θ) *
                        (q x ^ (1 - θ) * q x ^ θ) := by rw [hx_pow, hq_pow]
                _ = ((x - M₁) ^ 2) ^ (1 - θ) * q x ^ (1 - θ) *
                      (((x - M₁) ^ (2 * k₀)) ^ θ * q x ^ θ) := by ring
            linarith
          have hrhs_int : Integrable (fun x ↦
              ((1 - θ) * (((x - M₁) ^ 2 * q x) / M₂) +
                θ * (((x - M₁) ^ (2 * k₀) * q x) / M₂k)) *
                (M₂ ^ (1 - θ) * M₂k ^ θ)) :=
            (((hM2_int.div_const M₂).const_mul (1 - θ)).add
              ((hM2k_int.div_const M₂k).const_mul θ)).mul_const _
          have hmono := integral_mono hMl_int hrhs_int hpt
          rw [integral_mul_const,
            integral_add ((hM2_int.div_const M₂).const_mul (1 - θ))
              ((hM2k_int.div_const M₂k).const_mul θ),
            integral_const_mul, integral_const_mul, integral_div, integral_div] at hmono
          have h1_eval : (1 - θ) * (M₂ / M₂) + θ * (M₂k / M₂k) = 1 := by
            rw [div_self hM2_pos.ne', div_self hM2k_pos.ne']; ring
          dsimp only [Ml, M₂, M₂k] at hmono ⊢
          rw [h1_eval, one_mul] at hmono
          exact hmono

/-- Hölder interpolation packaged directly for `absCentralMoment` and `centralMoment`. -/
theorem absCentralMoment_le_rpow_mul_rpow {q : ℝ → ℝ → ℝ} {t : ℝ}
    (hq : Integrable (fun x ↦ q x t)) (hq_nn : ∀ x, 0 ≤ q x t)
    {k₀ l : ℕ} (hk₀ : 1 < k₀) (hl2 : 2 ≤ l) (hlk : l ≤ 2 * k₀)
    (hq2k : Integrable (fun x ↦ |x| ^ (2 * k₀) * q x t)) :
    absCentralMoment q l t ≤
      (centralMoment q 2 t) ^ (((2 * k₀ - l : ℕ) : ℝ) / (2 * k₀ - 2 : ℕ)) *
        (centralMoment q (2 * k₀) t) ^ (((l - 2 : ℕ) : ℝ) / (2 * k₀ - 2 : ℕ)) := by
  simpa [absCentralMoment_apply, centralMoment_apply, meanTrait_apply] using
    integral_abs_sub_mean_pow_le_rpow_mul_rpow hq hq_nn hk₀ hl2 hlk hq2k

/-- Signed central moments are bounded in magnitude by absolute central moments. -/
theorem abs_centralMoment_le_absCentralMoment (q : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ)
    (hq_nn : ∀ x, 0 ≤ q x t) :
    |centralMoment q k t| ≤ absCentralMoment q k t := by
  rw [centralMoment_apply, absCentralMoment_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change ‖(x - meanTrait q t) ^ k * q x t‖ = |x - meanTrait q t| ^ k * q x t
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hq_nn x)]

/-- Nonnegativity of `absCentralMoment` for nonnegative trait densities. -/
theorem absCentralMoment_nonneg {q : ℝ → ℝ → ℝ} {t : ℝ}
    (hq_nn : ∀ x, 0 ≤ q x t) (k : ℕ) :
    0 ≤ absCentralMoment q k t := by
  rw [absCentralMoment_apply]
  exact integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (abs_nonneg _) k) (hq_nn x)

/-- Nonnegativity of even central moments for nonnegative trait densities. -/
theorem centralMoment_even_nonneg {q : ℝ → ℝ → ℝ} {t : ℝ}
    (hq_nn : ∀ x, 0 ≤ q x t) (k : ℕ) :
    0 ≤ centralMoment q (2 * k) t := by
  rw [centralMoment_apply]
  refine integral_nonneg fun x ↦ mul_nonneg ?_ (hq_nn x)
  rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k

private lemma holder_weights_add_eq_one {k₀ l : ℕ} (hk₀ : 1 < k₀) (hl2 : 2 ≤ l)
    (hlk : l ≤ 2 * k₀) :
    ((2 * k₀ - l : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ) +
      ((l - 2 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ) = 1 := by
  have hden_pos : (0 : ℝ) < ((2 * k₀ - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← add_div]
  have hnum : ((2 * k₀ - l : ℕ) : ℝ) + ((l - 2 : ℕ) : ℝ) = ((2 * k₀ - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (2 * k₀ - l) + (l - 2) = 2 * k₀ - 2)
  rw [hnum, div_self hden_pos.ne']

private lemma rpow_interp_eps_H2 {ε H₂ : ℝ} (hε : 0 < ε) (hH₂ : 0 ≤ H₂)
    {k₀ l : ℕ} (hk₀ : 1 < k₀) (hl2 : 2 ≤ l) (hlk : l ≤ 2 * k₀) :
    let a : ℝ := ((2 * k₀ - l : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
    let b : ℝ := ((l - 2 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
    (ε ^ 2 * H₂) ^ a * (ε ^ (2 * k₀) * H₂) ^ b = ε ^ l * H₂ := by
  intro a b
  have hab : a + b = 1 := holder_weights_add_eq_one hk₀ hl2 hlk
  rw [Real.mul_rpow (pow_nonneg hε.le 2) hH₂,
    Real.mul_rpow (pow_nonneg hε.le (2 * k₀)) hH₂]
  have heps : (ε ^ 2) ^ a * (ε ^ (2 * k₀)) ^ b = ε ^ l := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_natCast ε (2 * k₀),
      ← Real.rpow_mul hε.le, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    have hcast : ((2 : ℕ) : ℝ) * a + ((2 * k₀ : ℕ) : ℝ) * b = (l : ℝ) := by
      simpa [a, b] using holder_exponent_linear_comb hk₀ hl2 hlk
    rw [hcast, Real.rpow_natCast]
  have hH : H₂ ^ a * H₂ ^ b = H₂ := by
    rcases eq_or_lt_of_le hH₂ with rfl | hH_pos
    · rcases eq_or_lt_of_le (show 0 ≤ a by dsimp [a]; positivity) with ha0 | ha_pos
      · rw [← ha0, show b = 1 by linarith, Real.rpow_zero, Real.rpow_one, one_mul]
      · rw [Real.zero_rpow ha_pos.ne', zero_mul]
    · rw [← Real.rpow_add hH_pos, hab, Real.rpow_one]
  calc (ε ^ 2) ^ a * H₂ ^ a * ((ε ^ (2 * k₀)) ^ b * H₂ ^ b) =
          ((ε ^ 2) ^ a * (ε ^ (2 * k₀)) ^ b) * (H₂ ^ a * H₂ ^ b) := by ring
    _ = ε ^ l * H₂ := by rw [heps, hH]

private lemma absCentralMoment_le_K_interp {q : ℝ → ℝ → ℝ} {t ε K₁ K₂ H₂ : ℝ}
    (hε : 0 < ε) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hH₂ : 0 ≤ H₂)
    (hq : Integrable (fun x ↦ q x t)) (hq_nn : ∀ x, 0 ≤ q x t)
    {k₀ l : ℕ} (hk₀ : 1 < k₀) (hl2 : 2 ≤ l) (hlk : l ≤ 2 * k₀)
    (hq2k : Integrable (fun x ↦ |x| ^ (2 * k₀) * q x t))
    (hM2 : centralMoment q 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment q (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    absCentralMoment q l t ≤
      K₁ ^ (((2 * k₀ - l : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)) *
        K₂ ^ (((l - 2 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)) * (ε ^ l * H₂) := by
  set a : ℝ := ((2 * k₀ - l : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  set b : ℝ := ((l - 2 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hb_nn : 0 ≤ b := by dsimp [b]; positivity
  have hM2_nn : 0 ≤ centralMoment q 2 t := centralMoment_even_nonneg hq_nn 1
  have hM2k_nn : 0 ≤ centralMoment q (2 * k₀) t := centralMoment_even_nonneg hq_nn k₀
  calc absCentralMoment q l t ≤
          (centralMoment q 2 t) ^ a * (centralMoment q (2 * k₀) t) ^ b :=
        absCentralMoment_le_rpow_mul_rpow hq hq_nn hk₀ hl2 hlk hq2k
    _ ≤ (K₁ * (ε ^ 2 * H₂)) ^ a * (K₂ * (ε ^ (2 * k₀) * H₂)) ^ b :=
        mul_le_mul (Real.rpow_le_rpow hM2_nn (by linarith) ha_nn)
          (Real.rpow_le_rpow hM2k_nn (by linarith) hb_nn)
          (Real.rpow_nonneg hM2k_nn b) (Real.rpow_nonneg (by positivity) a)
    _ = (K₁ ^ a * K₂ ^ b) * ((ε ^ 2 * H₂) ^ a * (ε ^ (2 * k₀) * H₂) ^ b) := by
        rw [Real.mul_rpow hK₁.le (by positivity), Real.mul_rpow hK₂.le (by positivity)]; ring
    _ = (K₁ ^ a * K₂ ^ b) * (ε ^ l * H₂) := by
        rw [rpow_interp_eps_H2 hε hH₂ hk₀ hl2 hlk]

/-- Bootstrap scaling corollary for intermediate moments `2 ≤ l ≤ 2 k₀` when `K₁ ≤ K₂`. -/
theorem absCentralMoment_le_mul_pow_mul {q : ℝ → ℝ → ℝ} {t ε K₁ K₂ H₂ : ℝ}
    (hε : 0 < ε) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hH₂ : 1 ≤ H₂)
    (hq : Integrable (fun x ↦ q x t)) (hq_nn : ∀ x, 0 ≤ q x t)
    {k₀ l : ℕ} (hk₀ : 1 < k₀) (hl2 : 2 ≤ l) (hlk : l ≤ 2 * k₀)
    (hq2k : Integrable (fun x ↦ |x| ^ (2 * k₀) * q x t))
    (hM2 : centralMoment q 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment q (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    absCentralMoment q l t ≤ K₂ * ε ^ l * H₂ := by
  set a : ℝ := ((2 * k₀ - l : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  set b : ℝ := ((l - 2 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  have hab : a + b = 1 := holder_weights_add_eq_one hk₀ hl2 hlk
  have hK1_pos : 0 < K₁ := by linarith
  have hK2_pos : 0 < K₂ := by linarith
  have hbase := absCentralMoment_le_K_interp hε hK1_pos hK2_pos (by linarith) hq hq_nn hk₀ hl2 hlk
    hq2k hM2 hM2k
  calc absCentralMoment q l t ≤ K₁ ^ a * K₂ ^ b * (ε ^ l * H₂) := hbase
    _ ≤ K₂ ^ a * K₂ ^ b * (ε ^ l * H₂) := by gcongr
    _ = K₂ * ε ^ l * H₂ := by rw [← Real.rpow_add hK2_pos, hab, Real.rpow_one]; ring

/-- Sublinear-in-`K₂` bootstrap estimate for intermediate moments `2 ≤ l ≤ 2 k₀ - 1`, where the
exponent `(2 k₀ - 3) / (2 k₀ - 2)` on `K₂` is strictly less than `1`. -/
theorem absCentralMoment_le_sublinear_K2 {q : ℝ → ℝ → ℝ} {t ε K₁ K₂ H₂ : ℝ}
    (hε : 0 < ε) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hH₂ : 1 ≤ H₂)
    (hq : Integrable (fun x ↦ q x t)) (hq_nn : ∀ x, 0 ≤ q x t)
    {k₀ l : ℕ} (hk₀ : 1 < k₀) (hl2 : 2 ≤ l) (hlk : l ≤ 2 * k₀ - 1)
    (hq2k : Integrable (fun x ↦ |x| ^ (2 * k₀) * q x t))
    (hM2 : centralMoment q 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment q (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    absCentralMoment q l t ≤
      K₁ ^ (1 / ((2 * k₀ - 2 : ℕ) : ℝ)) *
        K₂ ^ (((2 * k₀ - 3 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)) * ε ^ l * H₂ := by
  set a : ℝ := ((2 * k₀ - l : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  set b : ℝ := ((l - 2 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  set a₀ : ℝ := 1 / ((2 * k₀ - 2 : ℕ) : ℝ)
  set b₀ : ℝ := ((2 * k₀ - 3 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  have hden_pos : (0 : ℝ) < ((2 * k₀ - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1_pos : 0 < K₁ := by linarith
  have hK2_pos : 0 < K₂ := by linarith
  have hratio_ge : 1 ≤ K₂ / K₁ := (one_le_div hK1_pos).mpr hK₁₂
  have hb_le : b ≤ b₀ := by
    dsimp [b, b₀]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    exact_mod_cast (by omega : l - 2 ≤ 2 * k₀ - 3)
  have hab : a + b = 1 := holder_weights_add_eq_one hk₀ hl2 (by omega)
  have hab₀ : a₀ + b₀ = 1 := by
    dsimp [a₀, b₀]; rw [← add_div]
    have hnum : (1 : ℝ) + ((2 * k₀ - 3 : ℕ) : ℝ) = ((2 * k₀ - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + (2 * k₀ - 3) = 2 * k₀ - 2)
    rw [hnum, div_self hden_pos.ne']
  have hK_rew : ∀ {u v : ℝ}, u + v = 1 → K₁ ^ u * K₂ ^ v = K₁ * (K₂ / K₁) ^ v := by
    intro u v huv
    rw [Real.div_rpow hK2_pos.le hK1_pos.le, show u = 1 - v by linarith,
      Real.rpow_sub hK1_pos, Real.rpow_one]
    have hne : K₁ ^ v ≠ 0 := (Real.rpow_pos_of_pos hK1_pos v).ne'
    field_simp [hne]
  have hK_le : K₁ ^ a * K₂ ^ b ≤ K₁ ^ a₀ * K₂ ^ b₀ := by
    rw [hK_rew hab, hK_rew hab₀]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hratio_ge hb_le) hK1_pos.le
  have hbase := absCentralMoment_le_K_interp hε hK1_pos hK2_pos (by linarith) hq hq_nn hk₀ hl2
    (by omega) hq2k hM2 hM2k
  calc absCentralMoment q l t ≤ K₁ ^ a * K₂ ^ b * (ε ^ l * H₂) := hbase
    _ ≤ K₁ ^ a₀ * K₂ ^ b₀ * (ε ^ l * H₂) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = K₁ ^ a₀ * K₂ ^ b₀ * ε ^ l * H₂ := by ring

/-- Quadratic product bootstrap estimate for intermediate central moment products
`|M_c (2 k₀ - j) * M_c j|` (`2 ≤ j ≤ 2 k₀ - 2`, `2 ≤ k₀`), with strictly sublinear exponent
`(k₀ - 2) / (k₀ - 1)` on `K₂`. -/
theorem abs_centralMoment_mul_centralMoment_sub_le {q : ℝ → ℝ → ℝ} {t ε K₁ K₂ H₂ : ℝ}
    (hε : 0 < ε) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (hH₂ : 1 ≤ H₂)
    (hq : Integrable (fun x ↦ q x t)) (hq_nn : ∀ x, 0 ≤ q x t)
    {k₀ j : ℕ} (hk₀ : 2 ≤ k₀) (hj2 : 2 ≤ j) (hjk : j ≤ 2 * k₀ - 2)
    (hq2k : Integrable (fun x ↦ |x| ^ (2 * k₀) * q x t))
    (hM2 : centralMoment q 2 t ≤ K₁ * ε ^ 2 * H₂)
    (hM2k : centralMoment q (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * H₂) :
    |centralMoment q (2 * k₀ - j) t * centralMoment q j t| ≤
      K₁ ^ ((k₀ : ℝ) / ((k₀ - 1 : ℕ) : ℝ)) *
        K₂ ^ (((k₀ - 2 : ℕ) : ℝ) / ((k₀ - 1 : ℕ) : ℝ)) * ε ^ (2 * k₀) * H₂ ^ 2 := by
  have hk1 : 1 < k₀ := by omega
  have hk_den_pos : (0 : ℝ) < ((k₀ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1_pos : 0 < K₁ := by linarith
  have hK2_pos : 0 < K₂ := by linarith
  have hH2_nn : 0 ≤ H₂ := by linarith
  set a₁ : ℝ := ((2 * k₀ - (2 * k₀ - j) : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  set b₁ : ℝ := (((2 * k₀ - j) - 2 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  set a₂ : ℝ := ((2 * k₀ - j : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  set b₂ : ℝ := ((j - 2 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
  have h1 := absCentralMoment_le_K_interp hε hK1_pos hK2_pos hH2_nn hq hq_nn hk1
    (l := 2 * k₀ - j) (by omega) (by omega) hq2k hM2 hM2k
  have h2 := absCentralMoment_le_K_interp hε hK1_pos hK2_pos hH2_nn hq hq_nn hk1
    (l := j) hj2 (by omega) hq2k hM2 hM2k
  have hden : ((2 * k₀ - 2 : ℕ) : ℝ) = 2 * ((k₀ - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * k₀ - 2 = 2 * (k₀ - 1))
  have hsum_a : a₁ + a₂ = (k₀ : ℝ) / ((k₀ - 1 : ℕ) : ℝ) := by
    dsimp [a₁, a₂]; rw [← add_div, hden]
    have hnum : ((2 * k₀ - (2 * k₀ - j) : ℕ) : ℝ) + ((2 * k₀ - j : ℕ) : ℝ) = 2 * (k₀ : ℝ) := by
      exact_mod_cast (by omega : (2 * k₀ - (2 * k₀ - j)) + (2 * k₀ - j) = 2 * k₀)
    rw [hnum]; field_simp [hk_den_pos.ne']
  have hsum_b : b₁ + b₂ = ((k₀ - 2 : ℕ) : ℝ) / ((k₀ - 1 : ℕ) : ℝ) := by
    dsimp [b₁, b₂]; rw [← add_div, hden]
    have hnum : (((2 * k₀ - j) - 2 : ℕ) : ℝ) + ((j - 2 : ℕ) : ℝ) =
        2 * ((k₀ - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ((2 * k₀ - j) - 2) + (j - 2) = 2 * (k₀ - 2))
    rw [hnum]; field_simp [hk_den_pos.ne']
  have heps_mul : ε ^ (2 * k₀ - j) * ε ^ j = ε ^ (2 * k₀) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : j ≤ 2 * k₀)]
  calc |centralMoment q (2 * k₀ - j) t * centralMoment q j t| =
          |centralMoment q (2 * k₀ - j) t| * |centralMoment q j t| := abs_mul _ _
    _ ≤ absCentralMoment q (2 * k₀ - j) t * absCentralMoment q j t :=
        mul_le_mul (abs_centralMoment_le_absCentralMoment q (2 * k₀ - j) t hq_nn)
          (abs_centralMoment_le_absCentralMoment q j t hq_nn) (abs_nonneg _)
          (absCentralMoment_nonneg hq_nn _)
    _ ≤ (K₁ ^ a₁ * K₂ ^ b₁ * (ε ^ (2 * k₀ - j) * H₂)) *
          (K₁ ^ a₂ * K₂ ^ b₂ * (ε ^ j * H₂)) :=
        mul_le_mul h1 h2 (absCentralMoment_nonneg hq_nn _) (by positivity)
    _ = (K₁ ^ a₁ * K₁ ^ a₂) * (K₂ ^ b₁ * K₂ ^ b₂) * (ε ^ (2 * k₀ - j) * ε ^ j) * H₂ ^ 2 := by
        ring
    _ = K₁ ^ (a₁ + a₂) * K₂ ^ (b₁ + b₂) * ε ^ (2 * k₀) * H₂ ^ 2 := by
        rw [← Real.rpow_add hK1_pos, ← Real.rpow_add hK2_pos, heps_mul]
    _ = K₁ ^ ((k₀ : ℝ) / ((k₀ - 1 : ℕ) : ℝ)) *
          K₂ ^ (((k₀ - 2 : ℕ) : ℝ) / ((k₀ - 1 : ℕ) : ℝ)) * ε ^ (2 * k₀) * H₂ ^ 2 := by
        rw [hsum_a, hsum_b]

end Papers.arxiv_2501_07379
