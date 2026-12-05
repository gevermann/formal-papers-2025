module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Volkov, Oleksandr Volkov, Nataliia
   Voinalovych, "Mixed exponential statistical structures and their approximation operators",
   arXiv:2512.07870, https://arxiv.org/abs/2512.07870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2512_07870.Approximation
public import Papers.arxiv_2512_07870.ExamplesH2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Concrete Counterexamples for Source Discrepancies (`arXiv:2512.07870`)

Compiles explicit, non-degenerate counterexamples demonstrating each mathematical discrepancy
documented in `README.md#formalization-notes` for
`matstud__6_.tex`:
1. `erratum_betaPrime_norm_L285` and `erratum_betaPrime_norm_L498`: the Beta-prime normalization
   constants printed at `matstud__6_.tex:285` and `matstud__6_.tex:498` fail to integrate to `1`.
2. `erratum_invGamma_zero_k` and `erratum_invGamma_exp_kn`: the inverse-Gamma formula printed at
   `matstud__6_.tex:297` fails to integrate to `1` at `k = 0` and fails the defining differential
   equation at `k = 1` due to the exponent `-k / n` in place of `-k / t`.
3. `erratum_arctanCauchy_even_k0`: the even-order normalization integral formula printed at
   `matstud__6_.tex:316` evaluates to `0` at `k = 0`, whereas the integral is strictly positive.
4. `erratum_quadratic_mu2_missing_c` and `erratum_theor2_missing_c`: omitting the constant term `c`
   in `h(t) = a t^2 + b t + c` falsifies both the second central moment formula at
   `matstud__6_.tex:478` and the quantitative bound of Theorem 2 at `matstud__6_.tex:519`.
5. `erratum_modifiedPhillips_kernel_L550` and `erratum_modifiedPhillips_bound_L557`: the Modified
   Phillips kernel printed at `matstud__6_.tex:550` with `t^{k+1}` in place of `t^k` integrates
   to `(k + 1) / n ≠ 1`, and the inequality printed at `matstud__6_.tex:557` fails at `n = 1`.
6. `erratum_bernsteinDurrmeyer_kernel_L568` and `erratum_bernsteinDurrmeyer_bound_L574`: the
   Bernstein–Durrmeyer kernel printed at `matstud__6_.tex:568` fails to integrate to `1`, and the
   constant `1 / 4` printed at `matstud__6_.tex:574` is violated on `f(t) = |t - 1 / 2|`.
7. `erratum_szaszBaskakov_L582` and `erratum_durrmeyerBeta_norm_L586`: the numerator constant term
   `n - 2` printed at `matstud__6_.tex:582` differs from the exact `n - 1`, and the Durrmeyer–Beta
   discrete weights printed at `matstud__6_.tex:586` sum to `2 ≠ 1` at `n = 4, x = 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2512_07870

open scoped Topology Interval

public section

/-! ### 1. Beta-Prime Normalization (`matstud__6_.tex:285, 498`) -/

private theorem betaPrime_integral_4_1 :
    (∫ t in Set.Ioi (0 : ℝ),
      ((4 - 1 : ℕ) : ℝ) * (Nat.choose (4 + 1 - 1) 1 : ℝ) * t ^ 1 * ((1 + t) ^ (4 + 1))⁻¹) = 1 := by
  have h1 := betaPrimeStructureH.integral_density_eq_one (n := 4) (k := 1)
    (by simp) (by simp)
  have hrew : (∫ t : ℝ, betaPrimeStructureH.density 4 1 t) =
      ∫ t in Set.Ioi (0 : ℝ),
        ((4 - 1 : ℕ) : ℝ) * (Nat.choose (4 + 1 - 1) 1 : ℝ) * t ^ 1 * ((1 + t) ^ (4 + 1))⁻¹ := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [Set.indicator]
  exact hrew.symm.trans h1

/-- Counterexample to `matstud__6_.tex:285`: at `n = 4, k = 1`, the printed Beta-prime density
`(n - 1) C_{n+k}^k t^k (1 + t)^{-n-1}` integrates to `5 / 4 ≠ 1`. -/
theorem erratum_betaPrime_norm_L285 :
    (∫ t in Set.Ioi (0 : ℝ),
      ((4 - 1 : ℕ) : ℝ) * (Nat.choose (4 + 1) 1 : ℝ) * t ^ 1 * ((1 + t) ^ (4 + 1))⁻¹) = 5 / 4 ∧
    (∫ t in Set.Ioi (0 : ℝ),
      ((4 - 1 : ℕ) : ℝ) * (Nat.choose (4 + 1) 1 : ℝ) * t ^ 1 * ((1 + t) ^ (4 + 1))⁻¹) ≠ 1 := by
  have hscale : (∫ t in Set.Ioi (0 : ℝ),
      ((4 - 1 : ℕ) : ℝ) * (Nat.choose (4 + 1) 1 : ℝ) * t ^ 1 * ((1 + t) ^ (4 + 1))⁻¹) =
      (5 / 4 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
        ((4 - 1 : ℕ) : ℝ) * (Nat.choose (4 + 1 - 1) 1 : ℝ) * t ^ 1 * ((1 + t) ^ (4 + 1))⁻¹ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    norm_num; ring
  rw [hscale, betaPrime_integral_4_1]
  norm_num

/-- Counterexample to `matstud__6_.tex:498`: at `n = 4, k = 1`, the printed Beta-prime density
`(n - 1) C_{n+k+1}^k t^k (1 + t)^{-n-1}` integrates to `3 / 2 ≠ 1`. -/
theorem erratum_betaPrime_norm_L498 :
    (∫ t in Set.Ioi (0 : ℝ),
      ((4 - 1 : ℕ) : ℝ) * (Nat.choose (4 + 1 + 1) 1 : ℝ) * t ^ 1 *
        ((1 + t) ^ (4 + 1))⁻¹) = 3 / 2 ∧
    (∫ t in Set.Ioi (0 : ℝ),
      ((4 - 1 : ℕ) : ℝ) * (Nat.choose (4 + 1 + 1) 1 : ℝ) * t ^ 1 *
        ((1 + t) ^ (4 + 1))⁻¹) ≠ 1 := by
  have hscale : (∫ t in Set.Ioi (0 : ℝ),
      ((4 - 1 : ℕ) : ℝ) * (Nat.choose (4 + 1 + 1) 1 : ℝ) * t ^ 1 *
        ((1 + t) ^ (4 + 1))⁻¹) =
      (3 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
        ((4 - 1 : ℕ) : ℝ) * (Nat.choose (4 + 1 - 1) 1 : ℝ) * t ^ 1 * ((1 + t) ^ (4 + 1))⁻¹ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    norm_num; ring
  rw [hscale, betaPrime_integral_4_1]
  norm_num

/-! ### 2. Inverse-Gamma Formula (`matstud__6_.tex:297`) -/

/-- Counterexample to `matstud__6_.tex:297` (`k = 0`): for `n = 4, k = 0`, the printed formula
`k^{n-1} t^{-n} / Γ(n - 1) * exp(-k / n)` vanishes identically and integrates to `0 ≠ 1`. -/
theorem erratum_invGamma_zero_k :
    (∫ t in Set.Ioi (0 : ℝ),
      ((0 : ℝ) ^ (4 - 1) * (t ^ 4)⁻¹ / Real.Gamma (4 - 1)) * Real.exp (-(0 : ℝ) / 4)) = 0 ∧
    (∫ t in Set.Ioi (0 : ℝ),
      ((0 : ℝ) ^ (4 - 1) * (t ^ 4)⁻¹ / Real.Gamma (4 - 1)) * Real.exp (-(0 : ℝ) / 4)) ≠ 1 := by
  simp

/-- Counterexample to `matstud__6_.tex:297` (`exp(-k / n)` vs `exp(-k / t)`): at
`n = 4, k = 1, t = 1`, the function with constant exponential factor `exp(-k / n)` violates
the defining ODE `t^2 h'(t) = (k - n t) h(t)` (`matstud__6_.tex:295`). -/
theorem erratum_invGamma_exp_kn :
    let g : ℝ → ℝ := fun s ↦
      ((1 : ℝ) ^ (4 - 1) * (s ^ 4)⁻¹ / Real.Gamma (4 - 1)) * Real.exp (-(1 : ℝ) / 4)
    (1 : ℝ) ^ 2 * deriv g 1 ≠ ((1 : ℝ) - 4 * 1) * g 1 := by
  intro g
  have hderiv : HasDerivAt g
      ((-4 : ℝ) * ((1 : ℝ) ^ (4 - 1) / Real.Gamma (4 - 1) * Real.exp (-(1 : ℝ) / 4))) 1 := by
    have hpow : HasDerivAt (fun s : ℝ ↦ (s ^ 4)⁻¹) (-4 : ℝ) 1 := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 4) 4 1 := by
        simpa using hasDerivAt_pow 4 (1 : ℝ)
      convert hp.inv (by norm_num : (1 : ℝ) ^ 4 ≠ 0) using 1
      norm_num
    have hconst := hpow.mul_const
      ((1 : ℝ) ^ (4 - 1) / Real.Gamma (4 - 1) * Real.exp (-(1 : ℝ) / 4))
    refine hconst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp [g]
    ring
  rw [hderiv.deriv]
  dsimp [g]
  have hgam : Real.Gamma ((4 : ℝ) - 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hexp : Real.exp (-(1 : ℝ) / 4) ≠ 0 := Real.exp_ne_zero _
  intro heq
  have hcancel : (-4 : ℝ) = -3 := by
    have hmul : (-4 : ℝ) * ((Real.Gamma ((4 : ℝ) - 1))⁻¹ * Real.exp (-(1 : ℝ) / 4)) =
        (-3 : ℝ) * ((Real.Gamma ((4 : ℝ) - 1))⁻¹ * Real.exp (-(1 : ℝ) / 4)) := by
      linear_combination heq
    exact mul_right_cancel₀ (mul_ne_zero (inv_ne_zero hgam) hexp) hmul
  norm_num at hcancel

/-! ### 3. Arctan-Cauchy Even-Order Normalization (`matstud__6_.tex:316`) -/

/-- Counterexample to `matstud__6_.tex:316`: at `m = 2` (`n = 4`) and `k = 0`, the printed
formula `2 sinh(k π / 2) (2m - 2)! / (k^2 + 4)` evaluates to `0`, whereas
`∫_{-∞}^∞ exp(0 · arctan t) (1 + t^2)^{-2} dt > 0`. -/
theorem erratum_arctanCauchy_even_k0 :
    2 * Real.sinh ((0 : ℝ) * Real.pi / 2) * ((2 * 2 - 2).factorial : ℝ) / ((0 : ℝ) ^ 2 + 4) = 0 ∧
    (∫ t : ℝ, Real.exp ((0 : ℝ) * Real.arctan t) * (1 + t ^ 2) ^ (-(2 : ℝ))) ≠ 0 := by
  refine ⟨by simp, ?_⟩
  have hint_pos : 0 < ∫ t : ℝ, Real.exp ((0 : ℝ) * Real.arctan t) * (1 + t ^ 2) ^ (-(2 : ℝ)) := by
    have hrew : (fun t : ℝ ↦ Real.exp ((0 : ℝ) * Real.arctan t) * (1 + t ^ 2) ^ (-(2 : ℝ))) =
        fun t ↦ (∫ θ in -(Real.pi / 2)..(Real.pi / 2),
          Real.exp ((0 : ℝ) * θ) * Real.cos θ ^ (4 - 2)) *
            arctanCauchyStructureH.density 4 0 t := by
      ext t
      simp only [arctanCauchyStructureH_density, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
      have hcos_pos : 0 < ∫ θ in -(Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ 2 := by
        refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
          (Continuous.continuousOn (by fun_prop))
          (fun θ _ ↦ sq_nonneg _)
          ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩
      have hcos_ne : (∫ θ in -(Real.pi / 2)..(Real.pi / 2), Real.cos θ ^ 2) ≠ 0 := hcos_pos.ne'
      have hrpow : (1 + t ^ 2) ^ (-(2 : ℝ)) = ((Real.sqrt (1 + t ^ 2)) ^ 4)⁻¹ := by
        have hpos : 0 < 1 + t ^ 2 := by positivity
        rw [show (-(2 : ℝ)) = (-2 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat,
          show (Real.sqrt (1 + t ^ 2)) ^ 4 = ((Real.sqrt (1 + t ^ 2)) ^ 2) ^ 2 by ring,
          Real.sq_sqrt hpos.le]
      rw [hrpow]
      field_simp [hcos_ne]
    rw [hrew, MeasureTheory.integral_const_mul,
      arctanCauchyStructureH.integral_density_eq_one (n := 4) (k := 0) (by simp) (by simp),
      mul_one]
    refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      (Continuous.continuousOn (by fun_prop))
      (fun θ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩
  exact hint_pos.ne'

/-! ### 4. Omission of Constant Term `c` in `μ_2(x)` and Theorem 2 (`matstud__6_.tex:478, 519`) -/

/-- Counterexample to `matstud__6_.tex:478`: for `poissonStructureB` (`b(x) = x`) and
`gaussianStructureH` (`h(t) = 1`, `(a, b, c) = (0, 0, 1)`) at `n = 4, x = 1`, the true second
central moment is `1 / 2`, whereas the paper's formula omitting `+ c` evaluates to `1 / 4`. -/
theorem erratum_quadratic_mu2_missing_c :
    phillipsCentralMoment poissonStructureB gaussianStructureH (phillipsMean 0 0 4) 4 2 1 = 1 / 2 ∧
    (1 / ((4 : ℝ) - 3 * 0)) *
      (0 * (((4 : ℝ) * 1 + 0) / ((4 : ℝ) - 2 * 0)) ^ 2 +
        0 * (((4 : ℝ) * 1 + 0) / ((4 : ℝ) - 2 * 0)) +
        poissonStructureB.covChar 1 * ((4 : ℝ) / ((4 : ℝ) - 2 * 0))) = 1 / 4 := by
  refine ⟨?_, by simp⟩
  have h := phillipsCentralMoment_two_expanded poissonStructureB gaussianStructureH
    (a := 0) (b := 0) (c := 1) (fun t _ ↦ by simp) (n := 4) (x := 1)
    (by simp) (by simp) (fun _ ↦ Or.inr (by simp)) (by simp)
    (by norm_num) (by norm_num) (by simp)
  rw [h]
  simp
  norm_num

/-- Counterexample to `matstud__6_.tex:519` (Theorem 2 omitting `+ c`): for `poissonStructureB`,
`arctanCauchyStructureH` (`(a, b, c) = (1, 0, 1)`), `n = 4`, `x = 1 / 1000`, `ω = id`, and
`f(t) = |t|`, the paper's bound without `+ c` is `< 3 / 5`, whereas
`3 / 5 < |P_4(|·|, 1 / 1000) - |1 / 1000||`. -/
theorem erratum_theor2_missing_c :
    IsModulusOfContinuity id ∧ MemModulusClass id (fun t : ℝ ↦ |t|) ∧
    id (1 / Real.sqrt 4) *
      (1 + ((4 : ℝ) / ((4 : ℝ) - 3 * 1)) *
        (1 * (((4 : ℝ) * (1 / 1000) + 0) / ((4 : ℝ) - 2 * 1)) ^ 2 +
          0 * (((4 : ℝ) * (1 / 1000) + 0) / ((4 : ℝ) - 2 * 1)) +
          poissonStructureB.covChar (1 / 1000) * ((4 : ℝ) / ((4 : ℝ) - 2 * 1)))) +
      id |(2 * 1 * (1 / 1000) + 0) / ((4 : ℝ) - 2 * 1)| < 3 / 5 ∧
    3 / 5 < abs
      (phillipsOp poissonStructureB arctanCauchyStructureH 4 (fun t : ℝ ↦ |t|) (1 / 1000) -
        abs (1 / 1000 : ℝ)) := by
  refine ⟨isModulusOfContinuity_id, by simpa using memModulusClass_id_abs_sub 0, ?_, ?_⟩
  · simp only [id_eq, poissonStructureB_covChar]
    rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] ]
    norm_num
  · have hsumm : Summable
        (fun k : ℕ ↦ poissonStructureB.prob 4 k (1 / 1000) *
          ∫ t : ℝ, |t| * arctanCauchyStructureH.density 4 k t) := by
      have hpoly : ∀ k : ℕ, ∫ t : ℝ, |t| * arctanCauchyStructureH.density 4 k t ≤
          (2 + (k : ℝ) ^ 2) := by
        intro k
        have hdom : ∀ t : ℝ, |t| * arctanCauchyStructureH.density 4 k t ≤
            (1 + t ^ 2) * arctanCauchyStructureH.density 4 k t := fun t ↦
          mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg t, sq_abs t])
            (arctanCauchyStructureH.density_nonneg (by simp))
        have hint_abs : MeasureTheory.Integrable
            (fun t : ℝ ↦ |t| * arctanCauchyStructureH.density 4 k t) := by
          refine ((arctanCauchyStructureH.integrable_density (n := 4) (k := k) (by simp) (by simp)
            ).add (arctanCauchyStructureH.integrable_pow_mul_density (n := 4) (k := k) (m := 2)
              (by simp) (by simp) (by simp))).mono'
            ((continuous_abs.aestronglyMeasurable).mul
              (arctanCauchyStructureH.integrable_density (n := 4) (k := k) (by simp) (by simp)
                ).aestronglyMeasurable) ?_
          filter_upwards with t
          simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_abs,
            abs_of_nonneg (arctanCauchyStructureH.density_nonneg (n := 4) (by simp))]
          nlinarith [abs_nonneg t, sq_abs t, sq_nonneg (|t| - 1),
            arctanCauchyStructureH.density_nonneg (n := 4) (k := k) (t := t) (by simp)]
        have hint_rhs : MeasureTheory.Integrable
            (fun t : ℝ ↦ (1 + t ^ 2) * arctanCauchyStructureH.density 4 k t) := by
          have hfn : (fun t : ℝ ↦ (1 + t ^ 2) * arctanCauchyStructureH.density 4 k t) =
              fun t ↦ arctanCauchyStructureH.density 4 k t +
                t ^ 2 * arctanCauchyStructureH.density 4 k t := by ext t; ring
          rw [hfn]
          exact (arctanCauchyStructureH.integrable_density (n := 4) (k := k) (by simp) (by simp)
            ).add (arctanCauchyStructureH.integrable_pow_mul_density (n := 4) (k := k) (m := 2)
              (by simp) (by simp) (by simp))
        have h2_eq : (∫ t : ℝ, t ^ 2 * arctanCauchyStructureH.density 4 k t) =
            ((k : ℝ) ^ 2 + 2) / 2 := by
          have hibp := arctanCauchyStructureH.integral_covChar_mul_poly_mul_densityDeriv
            (n := 4) (k := k) (by simp) (by simp) (Polynomial.X ^ 2 + 1) 1
            (fun t _ ↦ by simp; ring) (by simp)
          have hL : (∫ t in interior arctanCauchyStructureH.support,
              ((Polynomial.X ^ 2 + 1) * 1).eval t *
                arctanCauchyStructureH.densityDeriv 4 k t) =
              ∫ t : ℝ, ((k : ℝ) - 4 * t) * arctanCauchyStructureH.density 4 k t := by
            rw [arctanCauchyStructureH_support, interior_univ, MeasureTheory.setIntegral_univ]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
            have hode := arctanCauchyStructureH.ode_eq (n := 4) (k := k) (t := t)
              (by simp) (by simp)
            simp only [arctanCauchyStructureH_covChar, Polynomial.eval_add,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, mul_one] at hode ⊢
            push_cast at hode
            linarith
          have hR : (∫ t in interior arctanCauchyStructureH.support,
              (Polynomial.derivative ((Polynomial.X ^ 2 + 1) * 1)).eval t *
                arctanCauchyStructureH.density 4 k t) =
              2 * ∫ t : ℝ, t * arctanCauchyStructureH.density 4 k t := by
            rw [arctanCauchyStructureH_support, interior_univ, MeasureTheory.setIntegral_univ,
              ← MeasureTheory.integral_const_mul]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
            simp
            ring
          rw [hL, hR] at hibp
          have hsub : (∫ t : ℝ, ((k : ℝ) - 4 * t) * arctanCauchyStructureH.density 4 k t) =
              (k : ℝ) * (∫ t : ℝ, arctanCauchyStructureH.density 4 k t) -
                4 * (∫ t : ℝ, t * arctanCauchyStructureH.density 4 k t) := by
            have hfn : (fun t : ℝ ↦ ((k : ℝ) - 4 * t) * arctanCauchyStructureH.density 4 k t) =
                fun t ↦ (k : ℝ) * arctanCauchyStructureH.density 4 k t -
                  4 * (t * arctanCauchyStructureH.density 4 k t) := by ext t; ring
            rw [hfn, MeasureTheory.integral_sub
              ((arctanCauchyStructureH.integrable_density (n := 4) (k := k) (by simp) (by simp)
                ).const_mul _)
              ((arctanCauchyStructureH.integrable_mul_density (n := 4) (k := k) (by simp) (by simp)
                ).const_mul _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
          rw [hsub, arctanCauchyStructureH.integral_density_eq_one (n := 4) (k := k)
            (by simp) (by simp)] at hibp
          have hI1 : (∫ t : ℝ, t * arctanCauchyStructureH.density 4 k t) = (k : ℝ) / 2 := by
            linarith
          have hibp2 := arctanCauchyStructureH.integral_covChar_mul_poly_mul_densityDeriv
            (n := 4) (k := k) (by simp) (by simp) (Polynomial.X ^ 2 + 1) Polynomial.X
            (fun t _ ↦ by simp; ring) (by simp)
          have hL2 : (∫ t in interior arctanCauchyStructureH.support,
              ((Polynomial.X ^ 2 + 1) * Polynomial.X).eval t *
                arctanCauchyStructureH.densityDeriv 4 k t) =
              (k : ℝ) * (∫ t : ℝ, t * arctanCauchyStructureH.density 4 k t) -
                4 * (∫ t : ℝ, t ^ 2 * arctanCauchyStructureH.density 4 k t) := by
            rw [arctanCauchyStructureH_support, interior_univ, MeasureTheory.setIntegral_univ]
            have hfn : (fun t : ℝ ↦ ((Polynomial.X ^ 2 + 1) * Polynomial.X).eval t *
                arctanCauchyStructureH.densityDeriv 4 k t) =
                fun t ↦ (k : ℝ) * (t * arctanCauchyStructureH.density 4 k t) -
                  4 * (t ^ 2 * arctanCauchyStructureH.density 4 k t) := by
              ext t
              have hode := arctanCauchyStructureH.ode_eq (n := 4) (k := k) (t := t)
                (by simp) (by simp)
              simp only [arctanCauchyStructureH_covChar, Polynomial.eval_mul, Polynomial.eval_add,
                Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hode ⊢
              calc (t ^ 2 + 1) * t * arctanCauchyStructureH.densityDeriv 4 k t
                  = t * ((1 + t ^ 2) * arctanCauchyStructureH.densityDeriv 4 k t) := by ring
                _ = t * (((k : ℝ) - 4 * t) * arctanCauchyStructureH.density 4 k t) := by
                    rw [hode]; push_cast; ring
                _ = (k : ℝ) * (t * arctanCauchyStructureH.density 4 k t) -
                      4 * (t ^ 2 * arctanCauchyStructureH.density 4 k t) := by ring
            rw [hfn, MeasureTheory.integral_sub
              ((arctanCauchyStructureH.integrable_mul_density (n := 4) (k := k) (by simp) (by simp)
                ).const_mul _)
              ((arctanCauchyStructureH.integrable_pow_mul_density (n := 4) (k := k) (m := 2)
                (by simp) (by simp) (by simp)).const_mul _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
          have hR2 : (∫ t in interior arctanCauchyStructureH.support,
              (Polynomial.derivative ((Polynomial.X ^ 2 + 1) * Polynomial.X)).eval t *
                arctanCauchyStructureH.density 4 k t) =
              3 * (∫ t : ℝ, t ^ 2 * arctanCauchyStructureH.density 4 k t) + 1 := by
            rw [arctanCauchyStructureH_support, interior_univ, MeasureTheory.setIntegral_univ]
            have hfn : (fun t : ℝ ↦
                (Polynomial.derivative ((Polynomial.X ^ 2 + 1) * Polynomial.X)).eval t *
                  arctanCauchyStructureH.density 4 k t) =
                fun t ↦ 3 * (t ^ 2 * arctanCauchyStructureH.density 4 k t) +
                  arctanCauchyStructureH.density 4 k t := by
              ext t
              simp only [Polynomial.derivative_mul, Polynomial.derivative_add,
                Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.derivative_X,
                Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                Polynomial.eval_zero, Polynomial.eval_one]
              ring
            rw [hfn, MeasureTheory.integral_add
              ((arctanCauchyStructureH.integrable_pow_mul_density (n := 4) (k := k) (m := 2)
                (by simp) (by simp) (by simp)).const_mul _)
              (arctanCauchyStructureH.integrable_density (n := 4) (k := k) (by simp) (by simp)),
              MeasureTheory.integral_const_mul,
              arctanCauchyStructureH.integral_density_eq_one (n := 4) (k := k) (by simp) (by simp)]
          rw [hL2, hR2, hI1] at hibp2
          nlinarith
        have h1_plus_2 : (∫ t : ℝ, (1 + t ^ 2) * arctanCauchyStructureH.density 4 k t) =
            1 + ((k : ℝ) ^ 2 + 2) / 2 := by
          have hfn : (fun t : ℝ ↦ (1 + t ^ 2) * arctanCauchyStructureH.density 4 k t) =
              fun t ↦ arctanCauchyStructureH.density 4 k t +
                t ^ 2 * arctanCauchyStructureH.density 4 k t := by ext t; ring
          rw [hfn, MeasureTheory.integral_add
            (arctanCauchyStructureH.integrable_density (n := 4) (k := k) (by simp) (by simp))
            (arctanCauchyStructureH.integrable_pow_mul_density (n := 4) (k := k) (m := 2)
              (by simp) (by simp) (by simp)),
            arctanCauchyStructureH.integral_density_eq_one (n := 4) (k := k) (by simp) (by simp),
            h2_eq]
        refine (MeasureTheory.integral_mono hint_abs hint_rhs hdom).trans ?_
        rw [h1_plus_2]
        nlinarith [sq_nonneg (k : ℝ)]
      have hsumm_rhs : Summable
          (fun k : ℕ ↦ poissonStructureB.prob 4 k (1 / 1000) * (2 + (k : ℝ) ^ 2)) := by
        have hfn : (fun k : ℕ ↦ poissonStructureB.prob 4 k (1 / 1000) * (2 + (k : ℝ) ^ 2)) =
            fun k ↦ (2 + (4 * (1 / 1000)) ^ 2) * poissonStructureB.prob 4 k (1 / 1000) +
              (2 * (4 * (1 / 1000))) *
                (poissonStructureB.prob 4 k (1 / 1000) * ((k : ℝ) - 4 * (1 / 1000)) ^ 1) +
              (poissonStructureB.prob 4 k (1 / 1000) * ((k : ℝ) - 4 * (1 / 1000)) ^ 2) := by
          ext k; ring
        rw [hfn]
        have hx_dom : (1 / 1000 : ℝ) ∈ poissonStructureB.domain := by
          rw [poissonStructureB_domain]; norm_num
        exact (((poissonStructureB.hasSum_prob_one (n := 4) (by simp) hx_dom).summable.mul_left _
          ).add ((poissonStructureB.summable_moment (n := 4) (by simp) hx_dom 1).mul_left _)).add
          (poissonStructureB.summable_moment (n := 4) (by simp) hx_dom 2)
      exact Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (poissonStructureB.prob_nonneg (n := 4) (by simp)
          (by rw [poissonStructureB_domain]; norm_num))
          (MeasureTheory.integral_nonneg fun t ↦ mul_nonneg (abs_nonneg t)
            (arctanCauchyStructureH.density_nonneg (by simp))))
        (fun k ↦ mul_le_mul_of_nonneg_left (hpoly k)
          (poissonStructureB.prob_nonneg (n := 4) (by simp)
            (by rw [poissonStructureB_domain]; norm_num)))
        hsumm_rhs
    have hk0_le : poissonStructureB.prob 4 0 (1 / 1000) *
        (∫ t : ℝ, |t| * arctanCauchyStructureH.density 4 0 t) ≤
        phillipsOp poissonStructureB arctanCauchyStructureH 4 (fun t : ℝ ↦ |t|) (1 / 1000) := by
      rw [phillipsOp_def]
      exact hsumm.le_tsum 0 fun k _ ↦ mul_nonneg
        (poissonStructureB.prob_nonneg (n := 4) (by simp)
          (by rw [poissonStructureB_domain]; norm_num))
        (MeasureTheory.integral_nonneg fun t ↦ mul_nonneg (abs_nonneg t)
          (arctanCauchyStructureH.density_nonneg (by simp)))
    have hcos_le : (∫ θ in -(Real.pi / 2)..(Real.pi / 2),
        Real.exp ((0 : ℝ) * θ) * Real.cos θ ^ (4 - 2)) ≤ Real.pi / 2 := by
      rw [show (4 - 2 : ℕ) = 2 by rfl]
      simp only [zero_mul, Real.exp_zero, one_mul, integral_cos_sq, Real.cos_pi_div_two,
        Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg]
      linarith
    have hcos_pos : 0 < ∫ θ in -(Real.pi / 2)..(Real.pi / 2),
        Real.exp ((0 : ℝ) * θ) * Real.cos θ ^ (4 - 2) :=
      intervalIntegral.integral_pos (by linarith [Real.pi_pos])
        (Continuous.continuousOn (by fun_prop))
        (fun θ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩
    have hint_t_eq : (∫ t : ℝ, |t| * ((Real.sqrt (1 + t ^ 2)) ^ 4)⁻¹) = 1 := by
      have hpos_int : (∫ t in Set.Ioi (0 : ℝ), t * ((1 + t ^ 2) ^ 2)⁻¹) = 1 / 2 := by
        have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * (1 + s ^ 2)⁻¹)
              (t * ((1 + t ^ 2) ^ 2)⁻¹) t := by
          intro t _
          have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
            convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t) using 1
            simp
          convert (h1.inv (by positivity : 1 + t ^ 2 ≠ 0)).const_mul (-(1 / 2 : ℝ)) using 1
          field_simp [show 1 + t ^ 2 ≠ 0 by positivity]
        have hlim : Filter.Tendsto (fun s : ℝ ↦ -(1 / 2 : ℝ) * (1 + s ^ 2)⁻¹) Filter.atTop
            (𝓝 0) := by
          have ht1 : Filter.Tendsto (fun s : ℝ ↦ 1 + s ^ 2) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_add_const_left Filter.atTop 1
              (Filter.tendsto_pow_atTop (by norm_num))
          simpa using (tendsto_inv_atTop_zero.comp ht1).const_mul (-(1 / 2 : ℝ))
        have hioi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
          (by
            have hint0 : MeasureTheory.Integrable
                (fun t : ℝ ↦ |t| * arctanCauchyStructureH.density 4 0 t) := by
              refine ((arctanCauchyStructureH.integrable_density (n := 4) (k := 0) (by simp)
                (by simp)).add (arctanCauchyStructureH.integrable_pow_mul_density (n := 4) (k := 0)
                  (m := 2) (by simp) (by simp) (by simp))).mono'
                ((continuous_abs.aestronglyMeasurable).mul
                  (arctanCauchyStructureH.integrable_density (n := 4) (k := 0) (by simp)
                    (by simp)).aestronglyMeasurable) ?_
              filter_upwards with t
              simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_abs,
                abs_of_nonneg (arctanCauchyStructureH.density_nonneg (n := 4) (by simp))]
              nlinarith [abs_nonneg t, sq_abs t, sq_nonneg (|t| - 1),
                arctanCauchyStructureH.density_nonneg (n := 4) (k := 0) (t := t) (by simp)]
            have hscale : (fun t : ℝ ↦ t * ((1 + t ^ 2) ^ 2)⁻¹) =
                fun t ↦ (∫ θ in -(Real.pi / 2)..(Real.pi / 2),
                  Real.exp ((0 : ℝ) * θ) * Real.cos θ ^ (4 - 2)) *
                    (t * arctanCauchyStructureH.density 4 0 t) := by
              ext t
              simp only [arctanCauchyStructureH_density, Nat.cast_zero, zero_mul, Real.exp_zero,
                one_mul]
              rw [show (Real.sqrt (1 + t ^ 2)) ^ 4 = (1 + t ^ 2) ^ 2 by
                rw [show (Real.sqrt (1 + t ^ 2)) ^ 4 = ((Real.sqrt (1 + t ^ 2)) ^ 2) ^ 2 by ring,
                  Real.sq_sqrt (by positivity)] ]
              field_simp [hcos_pos.ne']
            exact ((hint0.const_mul _).integrableOn.congr_fun
              (fun t (ht : 0 < t) ↦ by
                dsimp only
                rw [abs_of_pos ht, congrFun hscale t]) measurableSet_Ioi))
          hlim
        simpa using hioi
      have heven : (∫ t : ℝ, |t| * ((Real.sqrt (1 + t ^ 2)) ^ 4)⁻¹) =
          2 * ∫ t in Set.Ioi (0 : ℝ), t * ((1 + t ^ 2) ^ 2)⁻¹ := by
        have hsplit := MeasureTheory.integral_add_compl (measurableSet_Ioi (a := (0 : ℝ)))
          (f := fun t : ℝ ↦ |t| * ((Real.sqrt (1 + t ^ 2)) ^ 4)⁻¹) (by
            have hint0 : MeasureTheory.Integrable
                (fun t : ℝ ↦ |t| * arctanCauchyStructureH.density 4 0 t) := by
              refine ((arctanCauchyStructureH.integrable_density (n := 4) (k := 0) (by simp)
                (by simp)).add (arctanCauchyStructureH.integrable_pow_mul_density (n := 4) (k := 0)
                  (m := 2) (by simp) (by simp) (by simp))).mono'
                ((continuous_abs.aestronglyMeasurable).mul
                  (arctanCauchyStructureH.integrable_density (n := 4) (k := 0) (by simp)
                    (by simp)).aestronglyMeasurable) ?_
              filter_upwards with t
              simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_abs,
                abs_of_nonneg (arctanCauchyStructureH.density_nonneg (n := 4) (by simp))]
              nlinarith [abs_nonneg t, sq_abs t, sq_nonneg (|t| - 1),
                arctanCauchyStructureH.density_nonneg (n := 4) (k := 0) (t := t) (by simp)]
            refine (hint0.const_mul (∫ θ in -(Real.pi / 2)..(Real.pi / 2),
              Real.exp ((0 : ℝ) * θ) * Real.cos θ ^ (4 - 2))).congr
              (Filter.Eventually.of_forall fun t ↦ ?_)
            simp only [arctanCauchyStructureH_density, Nat.cast_zero, zero_mul, Real.exp_zero,
              one_mul]
            field_simp [hcos_pos.ne'])
        have hpos_side : (∫ t in Set.Ioi (0 : ℝ), |t| * ((Real.sqrt (1 + t ^ 2)) ^ 4)⁻¹) =
            ∫ t in Set.Ioi (0 : ℝ), t * ((1 + t ^ 2) ^ 2)⁻¹ := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          rw [abs_of_pos ht, show (Real.sqrt (1 + t ^ 2)) ^ 4 = (1 + t ^ 2) ^ 2 by
            rw [show (Real.sqrt (1 + t ^ 2)) ^ 4 = ((Real.sqrt (1 + t ^ 2)) ^ 2) ^ 2 by ring,
              Real.sq_sqrt (by positivity)] ]
        have hneg_side : (∫ t in (Set.Ioi (0 : ℝ))ᶜ, |t| * ((Real.sqrt (1 + t ^ 2)) ^ 4)⁻¹) =
            1 / 2 := by
          rw [Set.compl_Ioi]
          have hderiv_neg : ∀ t ∈ Set.Iic (0 : ℝ),
              HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 + s ^ 2)⁻¹)
                ((-t) * ((1 + t ^ 2) ^ 2)⁻¹) t := by
            intro t _
            have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
              convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t) using 1
              simp
            convert (h1.inv (by positivity : 1 + t ^ 2 ≠ 0)).const_mul (1 / 2 : ℝ) using 1
            field_simp [show 1 + t ^ 2 ≠ 0 by positivity]
          have hlim_neg : Filter.Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 + s ^ 2)⁻¹) Filter.atBot
              (𝓝 0) := by
            have ht1 : Filter.Tendsto (fun s : ℝ ↦ 1 + (-s) ^ 2) Filter.atBot Filter.atTop :=
              Filter.tendsto_atTop_add_const_left Filter.atBot 1
                ((Filter.tendsto_pow_atTop (by norm_num)).comp Filter.tendsto_neg_atBot_atTop)
            simpa using (tendsto_inv_atTop_zero.comp ht1).const_mul (1 / 2 : ℝ)
          have hiic := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv_neg
            (by
              have hint0 : MeasureTheory.Integrable
                  (fun t : ℝ ↦ |t| * arctanCauchyStructureH.density 4 0 t) := by
                refine ((arctanCauchyStructureH.integrable_density (n := 4) (k := 0) (by simp)
                  (by simp)).add (arctanCauchyStructureH.integrable_pow_mul_density (n := 4)
                    (k := 0) (m := 2) (by simp) (by simp) (by simp))).mono'
                  ((continuous_abs.aestronglyMeasurable).mul
                    (arctanCauchyStructureH.integrable_density (n := 4) (k := 0) (by simp)
                      (by simp)).aestronglyMeasurable) ?_
                filter_upwards with t
                simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_abs,
                  abs_of_nonneg (arctanCauchyStructureH.density_nonneg (n := 4) (by simp))]
                nlinarith [abs_nonneg t, sq_abs t, sq_nonneg (|t| - 1),
                  arctanCauchyStructureH.density_nonneg (n := 4) (k := 0) (t := t) (by simp)]
              have hscale : (fun t : ℝ ↦ (-t) * ((1 + t ^ 2) ^ 2)⁻¹) =
                  fun t ↦ (∫ θ in -(Real.pi / 2)..(Real.pi / 2),
                    Real.exp ((0 : ℝ) * θ) * Real.cos θ ^ (4 - 2)) *
                      ((-t) * arctanCauchyStructureH.density 4 0 t) := by
                ext t
                simp only [arctanCauchyStructureH_density, Nat.cast_zero, zero_mul, Real.exp_zero,
                  one_mul]
                rw [show (Real.sqrt (1 + t ^ 2)) ^ 4 = (1 + t ^ 2) ^ 2 by
                  rw [show (Real.sqrt (1 + t ^ 2)) ^ 4 = ((Real.sqrt (1 + t ^ 2)) ^ 2) ^ 2 by ring,
                    Real.sq_sqrt (by positivity)] ]
                field_simp [hcos_pos.ne']
              exact ((hint0.const_mul _).integrableOn.congr_fun
                (fun t (ht : t ≤ 0) ↦ by
                  dsimp only
                  rw [abs_of_nonpos ht, congrFun hscale t]) measurableSet_Iic))
            hlim_neg
          have hcongr : (∫ t in Set.Iic (0 : ℝ), |t| * ((Real.sqrt (1 + t ^ 2)) ^ 4)⁻¹) =
              ∫ t in Set.Iic (0 : ℝ), (-t) * ((1 + t ^ 2) ^ 2)⁻¹ := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun t (ht : t ≤ 0) ↦ ?_
            rw [abs_of_nonpos ht, show (Real.sqrt (1 + t ^ 2)) ^ 4 = (1 + t ^ 2) ^ 2 by
              rw [show (Real.sqrt (1 + t ^ 2)) ^ 4 = ((Real.sqrt (1 + t ^ 2)) ^ 2) ^ 2 by ring,
                Real.sq_sqrt (by positivity)] ]
          rw [hcongr, hiic]
          norm_num
        rw [← hsplit, hpos_side, hneg_side, hpos_int]
        ring
      rw [heven, hpos_int]
      ring
    have hint0_eq : (∫ t : ℝ, |t| * arctanCauchyStructureH.density 4 0 t) =
        (∫ θ in -(Real.pi / 2)..(Real.pi / 2),
          Real.exp ((0 : ℝ) * θ) * Real.cos θ ^ (4 - 2))⁻¹ := by
      have hfn : (fun t : ℝ ↦ |t| * arctanCauchyStructureH.density 4 0 t) =
          fun t ↦ (∫ θ in -(Real.pi / 2)..(Real.pi / 2),
            Real.exp ((0 : ℝ) * θ) * Real.cos θ ^ (4 - 2))⁻¹ *
              (|t| * ((Real.sqrt (1 + t ^ 2)) ^ 4)⁻¹) := by
        ext t
        simp only [arctanCauchyStructureH_density, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
        ring
      rw [hfn, MeasureTheory.integral_const_mul, hint_t_eq, mul_one]
    have hexp_ge : (249 / 250 : ℝ) ≤ poissonStructureB.prob 4 0 (1 / 1000) := by
      simp only [poissonStructureB_prob, Nat.cast_ofNat, pow_zero, mul_one, Nat.factorial_zero,
        Nat.cast_one, div_one]
      linarith [Real.add_one_le_exp (-(4 : ℝ) * (1 / 1000))]
    have hinv_ge : (2 / Real.pi : ℝ) ≤
        (∫ θ in -(Real.pi / 2)..(Real.pi / 2),
          Real.exp ((0 : ℝ) * θ) * Real.cos θ ^ (4 - 2))⁻¹ :=
      (inv_anti₀ hcos_pos hcos_le).trans_eq' (by field_simp)
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hprod_gt : (3 / 5 : ℝ) + (1 / 1000 : ℝ) <
        poissonStructureB.prob 4 0 (1 / 1000) *
          (∫ t : ℝ, |t| * arctanCauchyStructureH.density 4 0 t) := by
      rw [hint0_eq]
      have h1 : (249 / 250 : ℝ) * (2 / Real.pi) ≤
          poissonStructureB.prob 4 0 (1 / 1000) *
            (∫ θ in -(Real.pi / 2)..(Real.pi / 2),
              Real.exp ((0 : ℝ) * θ) * Real.cos θ ^ (4 - 2))⁻¹ :=
        mul_le_mul hexp_ge hinv_ge (by positivity) (by positivity)
      have h2 : (3 / 5 : ℝ) + (1 / 1000 : ℝ) < (249 / 250 : ℝ) * (2 / Real.pi) := by
        rw [mul_div_assoc', lt_div_iff₀ Real.pi_pos]
        have hmul : ((3 / 5 : ℝ) + (1 / 1000 : ℝ)) * Real.pi <
            ((3 / 5 : ℝ) + (1 / 1000 : ℝ)) * 3.15 :=
          mul_lt_mul_of_pos_left hpi_lt (by norm_num)
        norm_num at hmul ⊢
        linarith
      linarith
    have habs_val : |(1 / 1000 : ℝ)| = 1 / 1000 := abs_of_pos (by norm_num)
    rw [habs_val]
    linarith [le_abs_self
      (phillipsOp poissonStructureB arctanCauchyStructureH 4 (fun t : ℝ ↦ |t|) (1 / 1000) -
        (1 / 1000 : ℝ))]

/-! ### 5. Modified Phillips Kernel and Approximation Bound (`matstud__6_.tex:550, 557`) -/

/-- Counterexample to `matstud__6_.tex:550`: at `n = 2, k = 0`, the printed kernel
`e^{-n t} n^{k+1} t^{k+1} / k!` integrates on `(0, ∞)` to `1 / 2 ≠ 1`. -/
theorem erratum_modifiedPhillips_kernel_L550 :
    (∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(2 : ℝ) * t) * ((2 : ℝ) ^ (0 + 1) * t ^ (0 + 1) / ((0 : ℕ).factorial : ℝ))) =
      1 / 2 ∧
    (∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(2 : ℝ) * t) * ((2 : ℝ) ^ (0 + 1) * t ^ (0 + 1) / ((0 : ℕ).factorial : ℝ))) ≠
      1 := by
  have hg := gammaStructureH.integral_density_eq_one (n := 2) (k := 1) (by simp) (by simp)
  have hrew : (∫ t : ℝ, gammaStructureH.density 2 1 t) =
      2 * ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(2 : ℝ) * t) *
          ((2 : ℝ) ^ (0 + 1) * t ^ (0 + 1) / ((0 : ℕ).factorial : ℝ)) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp [Set.indicator, ht]
      ring
    · simp [Set.indicator, ht]
  have hval : (∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(2 : ℝ) * t) *
        ((2 : ℝ) ^ (0 + 1) * t ^ (0 + 1) / ((0 : ℕ).factorial : ℝ))) = 1 / 2 := by
    linarith
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample to `matstud__6_.tex:557`: at `n = 1, x = 1 / 100`,
`ω(δ) = if δ ≤ 0 then 0 else ⌈δ⌉`, and `f(t) = ⌈max (|t| - 1 / 10) 0⌉`, the paper's bound
`ω(1 / √n) (1 + x + x^2)` equals `10101 / 10000`, whereas
`10101 / 10000 < |P_1(f, 1 / 100) - f(1 / 100)|`. -/
theorem erratum_modifiedPhillips_bound_L557 :
    let ω : ℝ → ℝ := fun δ ↦ if δ ≤ 0 then 0 else (Nat.ceil δ : ℝ)
    let f : ℝ → ℝ := fun t ↦ (Nat.ceil (max (|t| - 1 / 10) 0) : ℝ)
    IsModulusOfContinuity ω ∧ MemModulusClass ω f ∧
    ω (1 / Real.sqrt 1) * (1 + (1 / 100 : ℝ) + (1 / 100 : ℝ) ^ 2) = 10101 / 10000 ∧
    10101 / 10000 < abs
      (phillipsOp poissonStructureB gammaStructureH 1 f (1 / 100) - f (1 / 100)) := by
  intro ω f
  have hmod : IsModulusOfContinuity ω := by
    rw [isModulusOfContinuity_def]
    refine ⟨by simp [ω], ?_, ?_⟩
    · intro δ₁ δ₂ h12
      dsimp only [ω]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact Nat.cast_nonneg _
      · linarith
      · exact Nat.cast_le.mpr (Nat.ceil_mono h12)
    · intro δ₁ δ₂ h1 h2
      rcases eq_or_lt_of_le h1 with rfl | h1p
      · simp [ω]
      · rcases eq_or_lt_of_le h2 with rfl | h2p
        · simp [ω]
        · have h12p : ¬(δ₁ + δ₂ ≤ 0) := by linarith
          have h1n : ¬(δ₁ ≤ 0) := by linarith
          have h2n : ¬(δ₂ ≤ 0) := by linarith
          simp only [ω, h12p, h1n, h2n, ↓reduceIte]
          exact_mod_cast Nat.ceil_add_le δ₁ δ₂
  have hcls : MemModulusClass ω f := by
    rw [memModulusClass_def]
    intro t₁ t₂
    rcases eq_or_ne t₁ t₂ with rfl | hne
    · simp [f, ω]
    · have hd_pos : 0 < |t₁ - t₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hd_nle : ¬(|t₁ - t₂| ≤ 0) := not_le.mpr hd_pos
      simp only [f, ω, hd_nle, ↓reduceIte]
      have hlip : ∀ u v : ℝ,
          max (|u| - 1 / 10) 0 ≤ max (|v| - 1 / 10) 0 + |u - v| := by
        intro u v
        have habs : |u| ≤ |v| + |u - v| := by
          simpa [sub_add_cancel, add_comm] using abs_add_le (u - v) v
        exact max_le (by linarith [le_max_left (|v| - 1 / 10) (0 : ℝ)])
          (add_nonneg (le_max_right _ _) (abs_nonneg _))
      have h12 : Nat.ceil (max (|t₁| - 1 / 10) 0) ≤
          Nat.ceil (max (|t₂| - 1 / 10) 0) + Nat.ceil |t₁ - t₂| :=
        (Nat.ceil_mono (hlip t₁ t₂)).trans (Nat.ceil_add_le _ _)
      have h21 : Nat.ceil (max (|t₂| - 1 / 10) 0) ≤
          Nat.ceil (max (|t₁| - 1 / 10) 0) + Nat.ceil |t₁ - t₂| := by
        rw [abs_sub_comm]
        exact (Nat.ceil_mono (hlip t₂ t₁)).trans (Nat.ceil_add_le _ _)
      rw [abs_le]
      constructor <;>
        { have : ((Nat.ceil (max (|t₁| - 1 / 10) 0) : ℕ) : ℝ) ≤
              (Nat.ceil (max (|t₂| - 1 / 10) 0) : ℝ) + (Nat.ceil |t₁ - t₂| : ℝ) := by
            exact_mod_cast h12
          have : ((Nat.ceil (max (|t₂| - 1 / 10) 0) : ℕ) : ℝ) ≤
              (Nat.ceil (max (|t₁| - 1 / 10) 0) : ℝ) + (Nat.ceil |t₁ - t₂| : ℝ) := by
            exact_mod_cast h21
          linarith }
  refine ⟨hmod, hcls, ?_, ?_⟩
  · simp only [ω, Real.sqrt_one, div_one]
    norm_num
  · have hf_meas : Measurable f :=
      Measurable.comp measurable_from_nat
        (Measurable.comp (Monotone.measurable fun _ _ h ↦ Nat.ceil_mono h)
          ((continuous_abs.sub continuous_const).max continuous_const).measurable)
    have hf_nonneg : ∀ t : ℝ, 0 ≤ f t := fun _ ↦ Nat.cast_nonneg _
    have hf_le : ∀ t : ℝ, f t ≤ |t| + 1 := by
      intro t
      dsimp only [f]
      have hceil : (Nat.ceil (max (|t| - 1 / 10) 0) : ℝ) ≤ max (|t| - 1 / 10) 0 + 1 :=
        (Nat.ceil_lt_add_one (le_max_right _ _)).le
      have hmax : max (|t| - 1 / 10) 0 ≤ |t| :=
        max_le (by linarith) (abs_nonneg t)
      linarith
    have hint_f : ∀ k : ℕ, MeasureTheory.Integrable
        (fun t : ℝ ↦ f t * gammaStructureH.density 1 k t) := by
      intro k
      refine ((gammaStructureH.integrable_density (n := 1) (k := k) (by simp) (by simp)
        ).const_mul 2 |>.add (gammaStructureH.integrable_pow_mul_density (n := 1) (k := k)
          (m := 2) (by simp) (by simp) (by simp))).mono'
        (hf_meas.aestronglyMeasurable.mul
          (gammaStructureH.integrable_density (n := 1) (k := k) (by simp) (by simp)
            ).aestronglyMeasurable) ?_
      filter_upwards with t
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hf_nonneg t),
        abs_of_nonneg (gammaStructureH.density_nonneg (n := 1) (by simp))]
      have hft := hf_le t
      nlinarith [abs_nonneg t, sq_abs t, sq_nonneg (|t| - 1),
        gammaStructureH.density_nonneg (n := 1) (k := k) (t := t) (by simp)]
    have hsumm : Summable (fun k : ℕ ↦
        poissonStructureB.prob 1 k (1 / 100) *
          ∫ t : ℝ, f t * gammaStructureH.density 1 k t) := by
      have hx_dom : (1 / 100 : ℝ) ∈ poissonStructureB.domain := by
        rw [poissonStructureB_domain]; norm_num
      have hpoly : ∀ k : ℕ, ∫ t : ℝ, f t * gammaStructureH.density 1 k t ≤ (k : ℝ) + 2 := by
        intro k
        have hdom : ∀ t : ℝ, f t * gammaStructureH.density 1 k t ≤
            (t + 1) * gammaStructureH.density 1 k t := by
          intro t
          by_cases ht : 0 < t
          · refine mul_le_mul_of_nonneg_right ?_ (gammaStructureH.density_nonneg (by simp))
            have := hf_le t
            rw [abs_of_pos ht] at this
            linarith
          · simp [gammaStructureH_density, ht]
        have hrhs_int : MeasureTheory.Integrable
            (fun t : ℝ ↦ (t + 1) * gammaStructureH.density 1 k t) := by
          have hfn : (fun t : ℝ ↦ (t + 1) * gammaStructureH.density 1 k t) =
              fun t ↦ t * gammaStructureH.density 1 k t + gammaStructureH.density 1 k t := by
            ext t; ring
          rw [hfn]
          exact (gammaStructureH.integrable_mul_density (n := 1) (k := k) (by simp) (by simp)
            ).add (gammaStructureH.integrable_density (n := 1) (k := k) (by simp) (by simp))
        refine (MeasureTheory.integral_mono (hint_f k) hrhs_int hdom).trans ?_
        have hfn : (fun t : ℝ ↦ (t + 1) * gammaStructureH.density 1 k t) =
            fun t ↦ t * gammaStructureH.density 1 k t + gammaStructureH.density 1 k t := by
          ext t; ring
        rw [hfn, MeasureTheory.integral_add
          (gammaStructureH.integrable_mul_density (n := 1) (k := k) (by simp) (by simp))
          (gammaStructureH.integrable_density (n := 1) (k := k) (by simp) (by simp)),
          gammaStructureH.integral_density_eq_one (n := 1) (k := k) (by simp) (by simp)]
        have hinit := initialMomentH_eq gammaStructureH (a := 0) (b := 1) (c := 0)
          (fun t _ ↦ by simp) (n := 1) (k := k) (by simp) (by simp) (by norm_num)
        rw [initialMomentH_def] at hinit
        norm_num at hinit
        have hmean1 : (∫ t : ℝ, t * gammaStructureH.density 1 k t) = (k : ℝ) + 1 := by
          have hcongr : (fun t : ℝ ↦ t * gammaStructureH.density 1 k t) =
              fun t : ℝ ↦ if 0 < t then t * ((↑k.factorial)⁻¹ * t ^ k * Real.exp (-t)) else 0 := by
            ext t; by_cases ht : 0 < t <;> simp [gammaStructureH_density, ht]
          rw [hcongr, hinit]
        linarith
      have hsumm_rhs : Summable
          (fun k : ℕ ↦ poissonStructureB.prob 1 k (1 / 100) * ((k : ℝ) + 2)) := by
        have hfn : (fun k : ℕ ↦ poissonStructureB.prob 1 k (1 / 100) * ((k : ℝ) + 2)) =
            fun k ↦ (2 + 1 * (1 / 100 : ℝ)) * poissonStructureB.prob 1 k (1 / 100) +
              poissonStructureB.prob 1 k (1 / 100) * ((k : ℝ) - 1 * (1 / 100)) ^ 1 := by
          ext k; ring
        rw [hfn]
        exact ((poissonStructureB.hasSum_prob_one (n := 1) (by simp) hx_dom).summable.mul_left _
          ).add (by simpa using poissonStructureB.summable_moment (n := 1) (by simp) hx_dom 1)
      exact Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (poissonStructureB.prob_nonneg (n := 1) (by simp) hx_dom)
          (MeasureTheory.integral_nonneg fun t ↦ mul_nonneg (hf_nonneg t)
            (gammaStructureH.density_nonneg (by simp))))
        (fun k ↦ mul_le_mul_of_nonneg_left (hpoly k)
          (poissonStructureB.prob_nonneg (n := 1) (by simp) hx_dom))
        hsumm_rhs
    have hk0_le : poissonStructureB.prob 1 0 (1 / 100) *
        (∫ t : ℝ, f t * gammaStructureH.density 1 0 t) ≤
        phillipsOp poissonStructureB gammaStructureH 1 f (1 / 100) := by
      rw [phillipsOp_def]
      exact hsumm.le_tsum 0 fun k _ ↦ mul_nonneg
        (poissonStructureB.prob_nonneg (n := 1) (by simp)
          (by rw [poissonStructureB_domain]; norm_num))
        (MeasureTheory.integral_nonneg fun t ↦ mul_nonneg (hf_nonneg t)
          (gammaStructureH.density_nonneg (by simp)))
    have hexp_ioi : ∀ c : ℝ, 0 < c →
        (∫ t in Set.Ioi c, Real.exp (-t)) = Real.exp (-c) := by
      intro c hc
      have hderiv : ∀ t ∈ Set.Ici c,
          HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
        intro t _
        convert (hasDerivAt_neg t).exp.neg using 1
        simp
      have hlim : Filter.Tendsto (fun s : ℝ ↦ -Real.exp (-s)) Filter.atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).neg
      have hint_on : MeasureTheory.IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi c) := by
        have hg0 := (gammaStructureH.integrable_density (n := 1) (k := 0) (by simp) (by simp)
          ).integrableOn (s := Set.Ioi c)
        refine hg0.congr_fun (fun t (ht : c < t) ↦ ?_) measurableSet_Ioi
        have ht0 : 0 < t := hc.trans ht
        simp [gammaStructureH_density, ht0]
      have hioi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_on hlim
      linarith
    have hint0_ge : (9 / 8 : ℝ) ≤ ∫ t : ℝ, f t * gammaStructureH.density 1 0 t := by
      have hint_ind1 : MeasureTheory.Integrable
          ((Set.Ioi (1 / 10 : ℝ)).indicator fun t : ℝ ↦ Real.exp (-t)) := by
        refine ((gammaStructureH.integrable_density (n := 1) (k := 0) (by simp) (by simp)
          ).integrableOn (s := Set.Ioi (1 / 10 : ℝ)).integrable_indicator measurableSet_Ioi).congr
          (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [Set.indicator_apply, Set.mem_Ioi]
        split_ifs with ht
        · have ht0 : 0 < t := by linarith
          simp [gammaStructureH_density, ht0]
        · rfl
      have hint_ind2 : MeasureTheory.Integrable
          ((Set.Ioi (11 / 10 : ℝ)).indicator fun t : ℝ ↦ Real.exp (-t)) := by
        refine ((gammaStructureH.integrable_density (n := 1) (k := 0) (by simp) (by simp)
          ).integrableOn (s := Set.Ioi (11 / 10 : ℝ)).integrable_indicator measurableSet_Ioi).congr
          (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [Set.indicator_apply, Set.mem_Ioi]
        split_ifs with ht
        · have ht0 : 0 < t := by linarith
          simp [gammaStructureH_density, ht0]
        · rfl
      have h1 : (∫ t in Set.Ioi (1 / 10 : ℝ), Real.exp (-t)) +
          (∫ t in Set.Ioi (11 / 10 : ℝ), Real.exp (-t)) ≤
          ∫ t : ℝ, f t * gammaStructureH.density 1 0 t := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_add hint_ind1 hint_ind2]
        refine MeasureTheory.integral_mono (hint_ind1.add hint_ind2) (hint_f 0) fun t ↦ ?_
        dsimp only [Pi.add_apply]
        simp only [Set.indicator_apply, Set.mem_Ioi]
        by_cases ht0 : 0 < t
        · simp only [gammaStructureH_density, ht0, ↓reduceIte, Nat.cast_one, one_pow,
            pow_zero, mul_one, one_mul, Nat.factorial_zero, div_one, neg_mul]
          by_cases ht1 : 1 / 10 < t
          · by_cases ht2 : 11 / 10 < t
            · have hc2 : (2 : ℝ) ≤ f t := by
                dsimp only [f]
                have hgt : (1 : ℝ) < max (|t| - 1 / 10) 0 := by
                  rw [abs_of_pos ht0]
                  exact lt_max_of_lt_left (by linarith)
                exact_mod_cast (Nat.lt_ceil.mpr (by exact_mod_cast hgt))
              simp only [ht1, ht2, ↓reduceIte]
              nlinarith [Real.exp_pos (-t)]
            · have hc1 : (1 : ℝ) ≤ f t := by
                dsimp only [f]
                have hgt : (0 : ℝ) < max (|t| - 1 / 10) 0 := by
                  rw [abs_of_pos ht0]
                  exact lt_max_of_lt_left (by linarith)
                exact_mod_cast (Nat.ceil_pos.mpr hgt)
              simp only [ht1, ht2, ↓reduceIte, add_zero]
              nlinarith [Real.exp_pos (-t)]
          · have ht2 : ¬(11 / 10 < t) := by linarith
            simp only [ht1, ht2, ↓reduceIte, add_zero]
            exact mul_nonneg (hf_nonneg t) (Real.exp_nonneg (-t))
        · have ht1 : ¬(1 / 10 < t) := by linarith
          have ht2 : ¬(11 / 10 < t) := by linarith
          simp only [ht0, ht1, ht2, ↓reduceIte, add_zero, gammaStructureH_density, mul_zero, le_rfl]
      rw [hexp_ioi (1 / 10) (by norm_num), hexp_ioi (11 / 10) (by norm_num)] at h1
      have he1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
      have he_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have he_one : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
        have hsp : (-1 : ℝ) = -(1 / 2 : ℝ) + -(1 / 2 : ℝ) := by norm_num
        rw [hsp, Real.exp_add]
        nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
      have he11 : (9 / 40 : ℝ) ≤ Real.exp (-(11 / 10 : ℝ)) := by
        have hsp : (-(11 / 10 : ℝ)) = (-1 : ℝ) + -(1 / 10 : ℝ) := by norm_num
        rw [hsp, Real.exp_add]
        nlinarith [Real.exp_pos (-1 : ℝ), Real.exp_pos (-(1 / 10 : ℝ))]
      linarith
    have hb0_ge : (99 / 100 : ℝ) ≤ poissonStructureB.prob 1 0 (1 / 100) := by
      simp only [poissonStructureB_prob, Nat.cast_one, one_mul, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one]
      linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
    have hf_x : f (1 / 100) = 0 := by
      dsimp only [f]
      have hle : max (|(1 / 100 : ℝ)| - 1 / 10) 0 ≤ 0 := by
        rw [abs_of_pos (by norm_num)]
        exact max_le (by norm_num) le_rfl
      rw [Nat.ceil_eq_zero.mpr hle, Nat.cast_zero]
    rw [hf_x, sub_zero]
    have hprod : (891 / 800 : ℝ) ≤
        poissonStructureB.prob 1 0 (1 / 100) *
          ∫ t : ℝ, f t * gammaStructureH.density 1 0 t := by
      nlinarith [Real.exp_pos (-(1 / 100 : ℝ))]
    linarith [le_abs_self (phillipsOp poissonStructureB gammaStructureH 1 f (1 / 100))]

/-! ### 6. Bernstein–Durrmeyer Kernel and Constant `1 / 4` (`matstud__6_.tex:568, 574`) -/

/-- Counterexample to `matstud__6_.tex:568`: at `n = 2, k = 0`, the printed kernel
`(n + 1) C_n^k t^k (1 - t)^k` integrates on `(0, 1)` to `3 ≠ 1`. -/
theorem erratum_bernsteinDurrmeyer_kernel_L568 :
    (∫ t in Set.Ioo (0 : ℝ) 1,
      ((2 + 1 : ℕ) : ℝ) * (Nat.choose 2 0 : ℝ) * t ^ 0 * (1 - t) ^ 0) = 3 ∧
    (∫ t in Set.Ioo (0 : ℝ) 1,
      ((2 + 1 : ℕ) : ℝ) * (Nat.choose 2 0 : ℝ) * t ^ 0 * (1 - t) ^ 0) ≠ 1 := by
  have hval : (∫ t in Set.Ioo (0 : ℝ) 1,
      ((2 + 1 : ℕ) : ℝ) * (Nat.choose 2 0 : ℝ) * t ^ 0 * (1 - t) ^ 0) = 3 := by
    simp
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample to `matstud__6_.tex:574`: at `n = 900, x = 1 / 2`, `ω = id`, and
`f(t) = |t - 1 / 2|`, the paper's bound `(1 / 4) ω(1 / √n) + ω(1 / n)` evaluates to `17 / 1800`,
whereas `17 / 1800 < |P_{900}(f, 1 / 2) - f(1 / 2)|`. -/
theorem erratum_bernsteinDurrmeyer_bound_L574 :
    IsModulusOfContinuity id ∧ MemModulusClass id (fun t : ℝ ↦ |t - 1 / 2|) ∧
    (1 / 4 : ℝ) * id (1 / Real.sqrt 900) + id (1 / (900 : ℝ)) = 17 / 1800 ∧
    17 / 1800 < abs (phillipsOp binomialStructureB betaStructureH 900
      (fun t : ℝ ↦ |t - 1 / 2|) (1 / 2) - abs ((1 / 2 : ℝ) - 1 / 2)) := by
  refine ⟨isModulusOfContinuity_id, memModulusClass_id_abs_sub (1 / 2), ?_, ?_⟩
  · simp only [id_eq]
    rw [show Real.sqrt 900 = 30 by
      rw [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] ]
    norm_num
  · have hmean : phillipsMean (-1) 1 900 (1 / 2) = 1 / 2 := by
      rw [phillipsMean_def]
      norm_num
    have hvalid : ∀ k, (∀ y ∈ binomialStructureB.domain, binomialStructureB.prob 900 k y = 0) ∨
        betaStructureH.validIndex 900 k := by
      intro k
      by_cases hk : k ≤ 900
      · exact Or.inr (by simpa using hk)
      · left
        intro y _
        simp [Nat.choose_eq_zero_of_lt (by omega : 900 < k)]
    have hx_half : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    let P2 : ℝ → ℝ := fun x ↦
      (1 / 903 : ℝ) * (-(((900 : ℝ) * x + 1) / 902) ^ 2 + ((900 : ℝ) * x + 1) / 902 +
        x * (1 - x) * (900 / 902))
    let P2' : ℝ → ℝ := fun x ↦ (135150 / 61223701 : ℝ) * (1 - 2 * x)
    have hP2_deriv : ∀ x : ℝ, HasDerivAt P2 (P2' x) x := by
      intro x
      have ha : HasDerivAt (fun y : ℝ ↦ ((900 : ℝ) * y + 1) / 902) (900 / 902 : ℝ) x := by
        simpa using (((hasDerivAt_id x).const_mul (900 : ℝ)).add_const (1 : ℝ)).div_const (902 : ℝ)
      have hb : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 * (1 - x) + x * (-1)) x := by
        simpa using (hasDerivAt_id x).fun_mul
          ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x))
      convert (((ha.pow 2).neg.add ha).add (hb.mul_const (900 / 902 : ℝ))).const_mul (1 / 903 : ℝ)
        using 1
      dsimp [P2']
      ring
    have hmom2_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        phillipsCentralMoment binomialStructureB betaStructureH
          (phillipsMean (-1) 1 900) 900 2 x = P2 x := by
      intro x hx
      have h := phillipsCentralMoment_two_expanded binomialStructureB betaStructureH
        (a := -1) (b := 1) (c := 0) (fun t _ ↦ by simp; ring) (n := 900) (x := x)
        (by simp) (by simp) hvalid (by simp) (by norm_num) (by norm_num)
        (by rw [binomialStructureB_domain]; exact hx)
      rw [h]
      simp only [binomialStructureB_covChar]
      dsimp [P2]
      norm_num
    have hmom2_half : phillipsCentralMoment binomialStructureB betaStructureH
        (phillipsMean (-1) 1 900) 900 2 (1 / 2) = 901 / 1629012 := by
      rw [hmom2_eq (1 / 2) hx_half]
      dsimp [P2]
      norm_num
    have hderiv2_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv (phillipsCentralMoment binomialStructureB betaStructureH
          (phillipsMean (-1) 1 900) 900 2) x = P2' x := by
      intro x hx
      have hev : phillipsCentralMoment binomialStructureB betaStructureH
          (phillipsMean (-1) 1 900) 900 2 =ᶠ[nhds x] P2 := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact hmom2_eq y hy
      rw [hev.deriv_eq, (hP2_deriv x).deriv]
    let P3 : ℝ → ℝ := fun x ↦
      (1 / 904 : ℝ) * (x * (1 - x) * P2' x +
        P2 x * (3 * (-2 * ((900 * x + 1) / 902) + 1) - 900 * (((900 * x + 1) / 902) - x)))
    have hmom3_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        phillipsCentralMoment binomialStructureB betaStructureH
          (phillipsMean (-1) 1 900) 900 3 x = P3 x := by
      intro x hx
      have hrec := phillipsCentralMoment_quadratic_rec binomialStructureB betaStructureH
        (a := -1) (b := 1) (c := 0) (m := 2) (fun t _ ↦ by simp; ring)
        (by simp) (by simp) hvalid (by simp)
        (fun j hj1 hj2 ↦ by
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl <;> norm_num)
        (by rw [binomialStructureB_domain]; exact hx)
        (hasDerivAt_phillipsMean (-1) 1 900 x)
      rw [hderiv2_eq x hx, hmom2_eq x hx, phillipsMean_def, phillipsMeanDeriv_def,
        binomialStructureB_covChar,
        show (2 : ℕ) - 1 = 1 by rfl,
        phillipsCentralMoment_one_quadratic binomialStructureB betaStructureH
          (a := -1) (b := 1) (c := 0) (fun t _ ↦ by simp; ring) (by simp) (by simp)
          (by rw [binomialStructureB_domain]; exact hx)
          (fun k ↦ (hvalid k).imp (· x (by rw [binomialStructureB_domain]; exact hx)) id)
          (by norm_num)] at hrec
      dsimp [P3]
      norm_num at hrec ⊢
      linarith
    have hmom3_half : phillipsCentralMoment binomialStructureB betaStructureH
        (phillipsMean (-1) 1 900) 900 3 (1 / 2) = 0 := by
      rw [hmom3_eq (1 / 2) hx_half]
      dsimp [P3, P2, P2']
      norm_num
    have hP3_deriv : HasDerivAt P3 (-202725 / 55346225704 : ℝ) (1 / 2) := by
      have hb : HasDerivAt (fun y : ℝ ↦ y * (1 - y))
          ((1 : ℝ) * (1 - 1 / 2) + (1 / 2) * (-1)) (1 / 2) := by
        simpa using (hasDerivAt_id (1 / 2 : ℝ)).fun_mul
          ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ)))
      have hP2'_d : HasDerivAt P2' ((135150 / 61223701 : ℝ) * (-2)) (1 / 2) := by
        have hlin : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) - 2 * y) (-2 : ℝ) (1 / 2) := by
          simpa using (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub
            ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 : ℝ))
        simpa [P2'] using hlin.const_mul (135150 / 61223701 : ℝ)
      have hfac : HasDerivAt
          (fun y : ℝ ↦ 3 * (-2 * ((900 * y + 1) / 902) + 1) - 900 * (((900 * y + 1) / 902) - y))
          (-1800 / 451 : ℝ) (1 / 2) := by
        have ha : HasDerivAt (fun y : ℝ ↦ (900 * y + 1) / 902) (900 / 902 : ℝ) (1 / 2) := by
          simpa using
            (((hasDerivAt_id (1 / 2 : ℝ)).const_mul (900 : ℝ)).add_const (1 : ℝ)).div_const
              (902 : ℝ)
        have h1 : HasDerivAt (fun y : ℝ ↦ 3 * (-2 * ((900 * y + 1) / 902) + 1))
            (3 * (-2 * (900 / 902 : ℝ))) (1 / 2) :=
          ((ha.const_mul (-2 : ℝ)).add_const (1 : ℝ)).const_mul (3 : ℝ)
        have h2 : HasDerivAt (fun y : ℝ ↦ 900 * (((900 * y + 1) / 902) - y))
            (900 * ((900 / 902 : ℝ) - 1)) (1 / 2) :=
          (ha.fun_sub (hasDerivAt_id (1 / 2 : ℝ))).const_mul (900 : ℝ)
        exact ((h1.fun_sub h2).congr_deriv (by norm_num))
      have hraw := ((hb.fun_mul hP2'_d).fun_add ((hP2_deriv (1 / 2)).fun_mul hfac)).const_mul
        (1 / 904 : ℝ)
      exact hraw.congr_deriv (by dsimp [P2, P2']; norm_num)
    have hderiv3_half : deriv (phillipsCentralMoment binomialStructureB betaStructureH
        (phillipsMean (-1) 1 900) 900 3) (1 / 2) = -202725 / 55346225704 := by
      have hev : phillipsCentralMoment binomialStructureB betaStructureH
          (phillipsMean (-1) 1 900) 900 3 =ᶠ[nhds (1 / 2)] P3 := by
        filter_upwards [isOpen_Ioo.mem_nhds hx_half] with y hy
        exact hmom3_eq y hy
      rw [hev.deriv_eq, hP3_deriv.deriv]
    have hmom4_half : ∃ v : ℝ,
        phillipsCentralMoment binomialStructureB betaStructureH
          (phillipsMean (-1) 1 900) 900 4 (1 / 2) = v ∧
        (17 / 1800 : ℝ) < 36 * ((901 / 1629012 : ℝ) - 192 * v) := by
      have hrec := phillipsCentralMoment_quadratic_rec binomialStructureB betaStructureH
        (a := -1) (b := 1) (c := 0) (m := 3) (fun t _ ↦ by simp; ring)
        (by simp) (by simp) hvalid (by simp)
        (fun j hj1 hj2 ↦ by
          have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> norm_num)
        (by rw [binomialStructureB_domain]; exact hx_half)
        (hasDerivAt_phillipsMean (-1) 1 900 (1 / 2))
      rw [hderiv3_half, hmom3_half, show (3 : ℕ) - 1 = 2 by rfl, hmom2_half,
        phillipsMean_def, phillipsMeanDeriv_def, binomialStructureB_covChar] at hrec
      norm_num at hrec
      exact ⟨_, rfl, by linarith⟩
    rcases hmom4_half with ⟨v4, hmom4_eq, hv4_bound⟩
    have hlow : 36 * ((phillipsCentralMoment binomialStructureB betaStructureH
          (phillipsMean (-1) 1 900) 900 2 (1 / 2)) -
        192 * (phillipsCentralMoment binomialStructureB betaStructureH
          (phillipsMean (-1) 1 900) 900 4 (1 / 2))) ≤
        phillipsOp binomialStructureB betaStructureH 900 (fun t : ℝ ↦ |t - 1 / 2|) (1 / 2) := by
      rw [phillipsCentralMoment_def, phillipsCentralMoment_def, phillipsOp_def, hmean,
        ← tsum_mul_left]
      have hfin : ∀ f : ℕ → ℝ, (∀ k, 900 < k → f k = 0) →
          Summable f := fun f hf ↦ summable_of_ne_finset_zero (s := Finset.range 901)
        fun k hk ↦ hf k (by simp at hk; omega)
      have hs2 : Summable (fun k : ℕ ↦
          binomialStructureB.prob 900 k (1 / 2) *
            ∫ t : ℝ, (t - 1 / 2) ^ 2 * betaStructureH.density 900 k t) :=
        hfin _ fun k hk ↦ by simp [binomialStructureB_prob, Nat.choose_eq_zero_of_lt hk]
      have hs4 : Summable (fun k : ℕ ↦
          192 * (binomialStructureB.prob 900 k (1 / 2) *
            ∫ t : ℝ, (t - 1 / 2) ^ 4 * betaStructureH.density 900 k t)) :=
        hfin _ fun k hk ↦ by simp [binomialStructureB_prob, Nat.choose_eq_zero_of_lt hk]
      rw [← hs2.tsum_sub hs4, ← tsum_mul_left]
      refine ((hs2.sub hs4).mul_left 36).tsum_le_tsum (fun k ↦ ?_)
        (hfin _ fun k hk ↦ by
          simp [binomialStructureB_prob, Nat.choose_eq_zero_of_lt hk])
      by_cases hk : k ≤ 900
      · have hp0 : 0 ≤ binomialStructureB.prob 900 k (1 / 2) :=
          binomialStructureB.prob_nonneg (n := 900) (by simp)
            (by rw [binomialStructureB_domain]; exact hx_half)
        have hstep : 36 * ((binomialStructureB.prob 900 k (1 / 2) *
              ∫ t : ℝ, (t - 1 / 2) ^ 2 * betaStructureH.density 900 k t) -
            192 * (binomialStructureB.prob 900 k (1 / 2) *
              ∫ t : ℝ, (t - 1 / 2) ^ 4 * betaStructureH.density 900 k t)) =
            binomialStructureB.prob 900 k (1 / 2) *
              ∫ t : ℝ, (36 * (t - 1 / 2) ^ 2 - 6912 * (t - 1 / 2) ^ 4) *
                betaStructureH.density 900 k t := by
          have hint2 := betaStructureH.integrable_pow_mul_density (n := 900) (k := k) (m := 2)
            (by simp) (by simpa using hk) (by simp)
          have hint1 := betaStructureH.integrable_pow_mul_density (n := 900) (k := k) (m := 1)
            (by simp) (by simpa using hk) (by simp)
          have hint0 := betaStructureH.integrable_pow_mul_density (n := 900) (k := k) (m := 0)
            (by simp) (by simpa using hk) (by simp)
          have hint3 := betaStructureH.integrable_pow_mul_density (n := 900) (k := k) (m := 3)
            (by simp) (by simpa using hk) (by simp)
          have hint4 := betaStructureH.integrable_pow_mul_density (n := 900) (k := k) (m := 4)
            (by simp) (by simpa using hk) (by simp)
          have hi_sq : MeasureTheory.Integrable
              (fun t : ℝ ↦ (t - 1 / 2) ^ 2 * betaStructureH.density 900 k t) := by
            have hfn : (fun t : ℝ ↦ (t - 1 / 2) ^ 2 * betaStructureH.density 900 k t) =
                fun t ↦ t ^ 2 * betaStructureH.density 900 k t -
                  t ^ 1 * betaStructureH.density 900 k t +
                  (1 / 4 : ℝ) * (t ^ 0 * betaStructureH.density 900 k t) := by ext t; ring
            rw [hfn]
            exact (hint2.sub hint1).add (hint0.const_mul _)
          have hi_four : MeasureTheory.Integrable
              (fun t : ℝ ↦ (t - 1 / 2) ^ 4 * betaStructureH.density 900 k t) := by
            have hfn : (fun t : ℝ ↦ (t - 1 / 2) ^ 4 * betaStructureH.density 900 k t) =
                fun t ↦ (((t ^ 4 * betaStructureH.density 900 k t -
                  2 * (t ^ 3 * betaStructureH.density 900 k t)) +
                  (3 / 2 : ℝ) * (t ^ 2 * betaStructureH.density 900 k t)) -
                  (1 / 2 : ℝ) * (t ^ 1 * betaStructureH.density 900 k t)) +
                  (1 / 16 : ℝ) * (t ^ 0 * betaStructureH.density 900 k t) := by ext t; ring
            rw [hfn]
            exact (((hint4.sub (hint3.const_mul _)).add (hint2.const_mul _)).sub
              (hint1.const_mul _)).add (hint0.const_mul _)
          have hfn_comb : (fun t : ℝ ↦ (36 * (t - 1 / 2) ^ 2 - 6912 * (t - 1 / 2) ^ 4) *
              betaStructureH.density 900 k t) =
              fun t ↦ 36 * ((t - 1 / 2) ^ 2 * betaStructureH.density 900 k t) -
                6912 * ((t - 1 / 2) ^ 4 * betaStructureH.density 900 k t) := by ext t; ring
          rw [hfn_comb, MeasureTheory.integral_sub (hi_sq.const_mul _) (hi_four.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
          ring
        rw [hstep]
        refine mul_le_mul_of_nonneg_left ?_ hp0
        have hint_lhs : MeasureTheory.Integrable
            (fun t : ℝ ↦ (36 * (t - 1 / 2) ^ 2 - 6912 * (t - 1 / 2) ^ 4) *
              betaStructureH.density 900 k t) := by
          have hint2 := betaStructureH.integrable_pow_mul_density (n := 900) (k := k) (m := 2)
            (by simp) (by simpa using hk) (by simp)
          have hint1 := betaStructureH.integrable_pow_mul_density (n := 900) (k := k) (m := 1)
            (by simp) (by simpa using hk) (by simp)
          have hint0 := betaStructureH.integrable_pow_mul_density (n := 900) (k := k) (m := 0)
            (by simp) (by simpa using hk) (by simp)
          have hint3 := betaStructureH.integrable_pow_mul_density (n := 900) (k := k) (m := 3)
            (by simp) (by simpa using hk) (by simp)
          have hint4 := betaStructureH.integrable_pow_mul_density (n := 900) (k := k) (m := 4)
            (by simp) (by simpa using hk) (by simp)
          have hfn : (fun t : ℝ ↦ (36 * (t - 1 / 2) ^ 2 - 6912 * (t - 1 / 2) ^ 4) *
              betaStructureH.density 900 k t) =
              fun t ↦ (((-6912 : ℝ) * (t ^ 4 * betaStructureH.density 900 k t) +
                13824 * (t ^ 3 * betaStructureH.density 900 k t)) -
                10332 * (t ^ 2 * betaStructureH.density 900 k t)) +
                3420 * (t ^ 1 * betaStructureH.density 900 k t) -
                423 * (t ^ 0 * betaStructureH.density 900 k t) := by ext t; ring
          rw [hfn]
          exact ((((hint4.const_mul _).add (hint3.const_mul _)).sub (hint2.const_mul _)).add
            (hint1.const_mul _)).sub (hint0.const_mul _)
        have hint_rhs : MeasureTheory.Integrable
            (fun t : ℝ ↦ |t - 1 / 2| * betaStructureH.density 900 k t) := by
          refine ((betaStructureH.integrable_density (n := 900) (k := k) (by simp)
            (by simpa using hk)).const_mul 1).mono'
            (((continuous_id.sub continuous_const).abs.aestronglyMeasurable).mul
              (betaStructureH.integrable_density (n := 900) (k := k) (by simp)
                (by simpa using hk)).aestronglyMeasurable) ?_
          filter_upwards with t
          rw [Real.norm_eq_abs, abs_mul, abs_abs,
            abs_of_nonneg (betaStructureH.density_nonneg (by simp))]
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
          · have habs1 : |t - 1 / 2| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
            exact mul_le_mul_of_nonneg_right (by linarith)
              (betaStructureH.density_nonneg (by simp))
          · simp [betaStructureH_density, ht]
        refine MeasureTheory.integral_mono hint_lhs hint_rhs fun t ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (betaStructureH.density_nonneg (by simp))
        have hnonneg : 0 ≤ 6912 * |t - 1 / 2| *
            (|t - 1 / 2| - 1 / 24) ^ 2 * (|t - 1 / 2| + 1 / 12) := by
          have ha : 0 ≤ 6912 * |t - 1 / 2| := mul_nonneg (by norm_num) (abs_nonneg _)
          have hb : 0 ≤ (|t - 1 / 2| - 1 / 24) ^ 2 := sq_nonneg _
          have hc : 0 ≤ |t - 1 / 2| + 1 / 12 := by linarith [abs_nonneg (t - 1 / 2)]
          exact mul_nonneg (mul_nonneg ha hb) hc
        have hsq : |t - 1 / 2| ^ 2 = (t - 1 / 2) ^ 2 := sq_abs _
        have hpow4 : |t - 1 / 2| ^ 4 = (t - 1 / 2) ^ 4 := by
          calc |t - 1 / 2| ^ 4 = (|t - 1 / 2| ^ 2) ^ 2 := by ring
            _ = ((t - 1 / 2) ^ 2) ^ 2 := by rw [hsq]
            _ = (t - 1 / 2) ^ 4 := by ring
        have hid : 6912 * |t - 1 / 2| *
            (|t - 1 / 2| - 1 / 24) ^ 2 * (|t - 1 / 2| + 1 / 12) =
            |t - 1 / 2| - (36 * |t - 1 / 2| ^ 2 - 6912 * |t - 1 / 2| ^ 4) := by ring
        rw [← hsq, ← hpow4]
        linarith
      · simp [binomialStructureB_prob, Nat.choose_eq_zero_of_lt (by omega : 900 < k)]
    rw [hmom2_half, hmom4_eq] at hlow
    have hsub0 : |(1 / 2 : ℝ) - 1 / 2| = 0 := by norm_num
    rw [hsub0, sub_zero]
    linarith [le_abs_self
      (phillipsOp binomialStructureB betaStructureH 900 (fun t : ℝ ↦ |t - 1 / 2|) (1 / 2))]

/-! ### 7. Szász–Baskakov Constant Term and Durrmeyer–Beta Weights (`matstud__6_.tex:582, 586`) -/

/-- Counterexample to `matstud__6_.tex:582`: at `n = 4, x = 0`, the printed numerator constant
term `n - 2` evaluates to `2`, whereas the exact numerator constant term `n - 1` evaluates to
`3`. -/
theorem erratum_szaszBaskakov_L582 :
    (4 : ℝ) ^ 2 * 0 ^ 2 + 2 * (4 : ℝ) ^ 2 * 0 - 2 * (4 : ℝ) * 0 + 4 - 2 ≠
      (4 : ℝ) ^ 2 * 0 ^ 2 + 2 * (4 : ℝ) ^ 2 * 0 - 2 * (4 : ℝ) * 0 + 4 - 1 := by
  norm_num

/-- Counterexample to `matstud__6_.tex:586`: at `n = 4, x = 1`, the printed discrete weights
`C_{n+k}^k x^k (1 + x)^{-n-k}` sum to `2 ≠ 1`. -/
theorem erratum_durrmeyerBeta_norm_L586 :
    (∑' k : ℕ, (Nat.choose (4 + k) k : ℝ) * (1 : ℝ) ^ k * ((1 + (1 : ℝ)) ^ (4 + k))⁻¹) = 2 ∧
    (∑' k : ℕ, (Nat.choose (4 + k) k : ℝ) * (1 : ℝ) ^ k * ((1 + (1 : ℝ)) ^ (4 + k))⁻¹) ≠ 1 := by
  have h5 := (negBinomialStructureB.hasSum_prob_one (n := 5) (x := 1)
    (by simp) (by rw [negBinomialStructureB_domain]; norm_num)).tsum_eq
  simp only [negBinomialStructureB_prob] at h5
  have hscale : (∑' k : ℕ,
      (Nat.choose (4 + k) k : ℝ) * (1 : ℝ) ^ k * ((1 + (1 : ℝ)) ^ (4 + k))⁻¹) =
      2 * ∑' k : ℕ,
        ((5 + k - 1).choose k : ℝ) * (1 : ℝ) ^ k * ((1 + (1 : ℝ)) ^ (5 + k))⁻¹ := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hidx : 5 + k - 1 = 4 + k := by omega
    rw [hidx, show 5 + k = (4 + k) + 1 by omega, pow_succ]
    field_simp
    ring
  rw [hscale, h5]
  norm_num

end

end Papers.arxiv_2512_07870
