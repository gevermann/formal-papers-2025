module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Pant, Hem Lal Dhungana, Sudip
   Rokaya, "An Analysis of the Generalized Gaussian Integrals and Gaussian Like Integrals of
   Type I and II", arXiv:2508.07939, https://arxiv.org/abs/2508.07939, DOI:
   https://doi.org/10.3126/jnms.v7i2.73105. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_07939/README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Generalized Gaussian Integrals

This module formalizes Section 2 ("Generalized Gaussian Integral") of Prakash Pant, Hem Lal
Dhungana, and Sudip Rokaya, *An Analysis of the Generalized Gaussian Integrals and Gaussian Like
Integrals of Type I and II* (`arXiv:2508.07939v1`), under standard Lean axioms.

## Main declarations

* `gammaIntegral_eq_Gamma`, `Gamma_pos_nat_eq_factorial`, `Gamma_succ_eq_factorial`: Euler's
  integral representation $\Gamma(x) = \int_0^\infty e^{-t} t^{x - 1}\,dt$ for $x > 0$ and its
  factorial specialization at positive integers.
* `Gamma_laurent_isBigO`, `real_Gamma_laurent_isBigO`: the Laurent expansion
  $\Gamma(z) = \frac{1}{z} - \gamma + \frac{1}{2}(\gamma^2 + \frac{\pi^2}{6})z -
  \frac{1}{6}(\gamma^3 + \frac{\gamma\pi^2}{2} + 2\zeta(3))z^2 + O(z^3)$ as $z \to 0$ with
  $\Re(z) > 0$, together with its real counterpart on $(0, \infty)$.
* `Gamma_one_div_nat_isEquivalent`, `complex_Gamma_one_div_nat_isEquivalent`: the asymptotic
  equivalence $\Gamma(1/n) \sim n - \gamma$ as $n \to \infty$.
* `integrableOn_Ioi_exp_neg_rpow`, `integral_Ioi_exp_neg_rpow_eq_Gamma`,
  `one_div_mul_Gamma_one_div_isEquivalent`, `integral_Ioi_exp_neg_rpow_isEquivalent`,
  `integral_Ioi_exp_neg_nat_rpow_isEquivalent`, `integral_Ioi_exp_neg_pow_one`,
  `integral_Ioi_exp_neg_pow_two`: integrability, Gamma-function evaluation
  $\int_0^\infty e^{-x^n}\,dx = \frac{1}{n}\Gamma(\frac{1}{n})$, asymptotic equivalence
  $\int_0^\infty e^{-x^n}\,dx \sim 1 - \frac{\gamma}{n}$, and the special cases $n = 1$ and $n = 2$.

## Source correspondence

* `main.tex` (Section 2, "Generalized Gaussian Integral"):
  - Definition 1: `gammaIntegral_eq_Gamma`, `Gamma_pos_nat_eq_factorial`,
    `Gamma_succ_eq_factorial`.
  - Lemma 2.0.1: `Gamma_laurent_isBigO`, `real_Gamma_laurent_isBigO`.
  - Lemma 2.0.2: `Gamma_one_div_nat_isEquivalent`,
    `complex_Gamma_one_div_nat_isEquivalent`.
  - Theorem 2.1: `integrableOn_Ioi_exp_neg_rpow`,
    `integral_Ioi_exp_neg_rpow_eq_Gamma`, `one_div_mul_Gamma_one_div_isEquivalent`,
    `integral_Ioi_exp_neg_rpow_isEquivalent`, `integral_Ioi_exp_neg_nat_rpow_isEquivalent`,
    `integral_Ioi_exp_neg_pow_one`, `integral_Ioi_exp_neg_pow_two`.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2508_07939

/-! ### Euler's Gamma integral and factorial values -/

/-- Euler's integral representation of the real Gamma function for positive arguments:
`∫ t in (0, ∞), exp (-t) * t ^ (x - 1) = Γ(x)` for `0 < x`. -/
theorem gammaIntegral_eq_Gamma {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1) = Real.Gamma x :=
  (Real.Gamma_eq_integral hx).symm

/-- For every positive natural number `n`, `Real.Gamma n = (n - 1)!`. -/
theorem Gamma_pos_nat_eq_factorial {n : ℕ} (hn : 0 < n) :
    Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa using Real.Gamma_nat_eq_factorial m

/-- For every natural number `n`, `Real.Gamma (n + 1) = n!`. -/
theorem Gamma_succ_eq_factorial (n : ℕ) :
    Real.Gamma ((n + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
  simpa using Real.Gamma_nat_eq_factorial n

/-! ### Laurent expansion of the Gamma function at zero -/

private def shiftGamma (z : ℂ) : ℂ := Complex.Gamma (z + 1)

private theorem add_one_add_nat_ne_zero {z : ℂ} (hz : -1 < z.re) (k : ℕ) :
    z + 1 + k ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem analyticAt_shiftGamma : AnalyticAt ℂ shiftGamma 0 := by
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ z + 1) 0 := by fun_prop
  have hΓ : AnalyticAt ℂ Complex.Gamma (1 : ℂ) :=
    Complex.analyticAt_Gamma fun k hk ↦ by
      have hk0 : (0 : ℂ) + 1 + k = 0 := by linear_combination hk
      exact add_one_add_nat_ne_zero (z := (0 : ℂ)) (by norm_num) k hk0
  exact AnalyticAt.comp (g := Complex.Gamma) (f := fun z : ℂ ↦ z + 1) (x := (0 : ℂ))
    (by simpa using hΓ) hg

private theorem hasDerivAt_shiftGamma {z : ℂ} (hz : -1 < z.re) :
    HasDerivAt shiftGamma (shiftGamma z * Complex.polygamma 0 (z + 1)) z := by
  have hne : ∀ k : ℕ, z + 1 ≠ -(k : ℂ) :=
    fun k hk ↦ add_one_add_nat_ne_zero hz k (by linear_combination hk)
  have hdΓ : HasDerivAt Complex.Gamma
      (Complex.Gamma (z + 1) * Complex.digamma (z + 1)) (z + 1) := by
    have hdiff := (Complex.differentiableAt_Gamma (z + 1) hne).hasDerivAt
    have hdig : Complex.digamma (z + 1) =
        deriv Complex.Gamma (z + 1) / Complex.Gamma (z + 1) := by
      rw [Complex.digamma_def, logDeriv_apply]
    rw [hdig, mul_div_cancel₀ _ (Complex.Gamma_ne_zero hne)]
    exact hdiff
  convert hdΓ.comp z ((hasDerivAt_id z).add_const (1 : ℂ)) using 1
  · rfl
  · rw [Complex.polygamma_zero, mul_one]
    rfl

private theorem hasDerivAt_polygamma_add_one (m : ℕ) {z : ℂ} (hz : -1 < z.re) :
    HasDerivAt (fun w : ℂ ↦ Complex.polygamma m (w + 1))
      (Complex.polygamma (m + 1) (z + 1)) z := by
  have hdiff := (Complex.differentiableAt_polygamma m (add_one_add_nat_ne_zero hz)).hasDerivAt
  rw [← Complex.polygamma_succ m (z + 1)] at hdiff
  convert hdiff.comp z ((hasDerivAt_id z).add_const (1 : ℂ)) using 1
  · rfl
  · rw [mul_one]

private theorem polygamma_two_one : Complex.polygamma 2 1 = -2 * riemannZeta 3 := by
  have hs := (Complex.hasSum_polygamma (m := 2) (by decide) (z := 1) fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]).tsum_eq
  have hζ := zeta_eq_tsum_one_div_nat_add_one_cpow (s := 3) (by norm_num)
  rw [← hs, hζ, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  norm_num [Nat.factorial]
  rw [add_comm (1 : ℂ) (k : ℂ)]
  ring

private theorem iteratedDeriv_shiftGamma_zero :
    iteratedDeriv 0 shiftGamma 0 = 1 ∧
      iteratedDeriv 1 shiftGamma 0 = -(Real.eulerMascheroniConstant : ℂ) ∧
      iteratedDeriv 2 shiftGamma 0 =
        (Real.eulerMascheroniConstant : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 / 6 ∧
      iteratedDeriv 3 shiftGamma 0 =
        -((Real.eulerMascheroniConstant : ℂ) ^ 3 +
          (Real.eulerMascheroniConstant : ℂ) * (Real.pi : ℂ) ^ 2 / 2 +
          2 * riemannZeta 3) := by
  let g₁ : ℂ → ℂ := fun z ↦ shiftGamma z * Complex.polygamma 0 (z + 1)
  let g₂ : ℂ → ℂ := fun z ↦
    shiftGamma z * (Complex.polygamma 0 (z + 1) ^ 2 + Complex.polygamma 1 (z + 1))
  let g₃ : ℂ → ℂ := fun z ↦
    shiftGamma z * (Complex.polygamma 0 (z + 1) ^ 3 +
      3 * Complex.polygamma 0 (z + 1) * Complex.polygamma 1 (z + 1) +
      Complex.polygamma 2 (z + 1))
  have hopen : {z : ℂ | -1 < z.re} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have hg₁_deriv : ∀ z : ℂ, -1 < z.re → HasDerivAt g₁ (g₂ z) z := by
    intro z hz
    refine ((hasDerivAt_shiftGamma hz).mul (hasDerivAt_polygamma_add_one 0 hz)).congr_deriv ?_
    dsimp only [g₂]; ring
  have hg₂_deriv : ∀ z : ℂ, -1 < z.re → HasDerivAt g₂ (g₃ z) z := by
    intro z hz
    have hpow : HasDerivAt (fun w : ℂ ↦ Complex.polygamma 0 (w + 1) ^ 2)
        (2 * Complex.polygamma 0 (z + 1) ^ (2 - 1) * Complex.polygamma 1 (z + 1)) z :=
      (hasDerivAt_polygamma_add_one 0 hz).pow 2
    refine ((hasDerivAt_shiftGamma hz).mul
      (hpow.add (hasDerivAt_polygamma_add_one 1 hz))).congr_deriv ?_
    simp only [Pi.add_apply]
    dsimp only [g₃]
    ring
  have hev1 : deriv shiftGamma =ᶠ[𝓝 (0 : ℂ)] g₁ := by
    filter_upwards [hopen] with z hz
    exact (hasDerivAt_shiftGamma hz).deriv
  have hev2 : iteratedDeriv 2 shiftGamma =ᶠ[𝓝 (0 : ℂ)] g₂ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine hev1.deriv.trans ?_
    filter_upwards [hopen] with z hz
    exact (hg₁_deriv z hz).deriv
  have h0_mem : (-1 : ℝ) < (0 : ℂ).re := by simp
  have hsg0 : shiftGamma 0 = 1 := by simp [shiftGamma]
  have hψ0 : Complex.polygamma 0 (0 + 1) = -(Real.eulerMascheroniConstant : ℂ) := by
    simp [Complex.polygamma_zero, Complex.digamma_one]
  have hψ1 : Complex.polygamma 1 (0 + 1) = (Real.pi : ℂ) ^ 2 / 6 := by
    simp [Complex.polygamma_one_one]
  have hψ2 : Complex.polygamma 2 (0 + 1) = -2 * riemannZeta 3 := by
    simpa using polygamma_two_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_zero, hsg0]
  · rw [iteratedDeriv_one, (hasDerivAt_shiftGamma h0_mem).deriv, hsg0, hψ0, one_mul]
  · rw [hev2.eq_of_nhds]
    dsimp only [g₂]
    rw [hsg0, hψ0, hψ1]
    ring
  · rw [iteratedDeriv_succ, hev2.deriv_eq, (hg₂_deriv 0 h0_mem).deriv]
    dsimp only [g₃]
    rw [hsg0, hψ0, hψ1, hψ2]
    ring

/-- **Laurent expansion of the complex Gamma function at `0`**: for `Re(z) > 0`,
`Γ(z) = 1/z - γ + (1/2)(γ² + π²/6)z - (1/6)(γ³ + γπ²/2 + 2ζ(3))z² + O(z³)` as `z → 0`. -/
theorem Gamma_laurent_isBigO :
    (fun z : ℂ ↦ Complex.Gamma z -
      (1 / z - (Real.eulerMascheroniConstant : ℂ) +
        (1 / 2 : ℂ) * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 / 6) * z -
        (1 / 6 : ℂ) * ((Real.eulerMascheroniConstant : ℂ) ^ 3 +
          (Real.eulerMascheroniConstant : ℂ) * (Real.pi : ℂ) ^ 2 / 2 +
          2 * riemannZeta 3) * z ^ 2))
      =O[nhdsWithin (0 : ℂ) {z : ℂ | 0 < z.re}] (fun z : ℂ ↦ z ^ 3) := by
  obtain ⟨F, hFa, hF⟩ := analyticAt_shiftGamma.exists_eventuallyEq_sum_add_pow_mul 4
  obtain ⟨hd0, hd1, hd2, hd3⟩ := iteratedDeriv_shiftGamma_zero
  let γ : ℂ := Real.eulerMascheroniConstant
  let c₂ : ℂ := (1 / 2 : ℂ) * (γ ^ 2 + (Real.pi : ℂ) ^ 2 / 6)
  let c₃ : ℂ := -(1 / 6 : ℂ) * (γ ^ 3 + γ * (Real.pi : ℂ) ^ 2 / 2 + 2 * riemannZeta 3)
  have hpoly (z : ℂ) :
      (∑ i ∈ Finset.range 4, (z ^ i / i.factorial) • iteratedDeriv i shiftGamma 0) =
        1 - γ * z + c₂ * z ^ 2 + c₃ * z ^ 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one,
      div_one]
    rw [hd0, hd1, hd2, hd3]
    dsimp only [γ, c₂, c₃]
    norm_num [Nat.factorial]
    ring
  have hF_bd : F =O[𝓝 (0 : ℂ)] (fun _ : ℂ ↦ (1 : ℂ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖F 0‖ + 1, ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp hFa.continuousAt.tendsto 1 zero_lt_one] with z hz
    rw [dist_eq_norm] at hz
    have htri := norm_add_le (F z - F 0) (F 0)
    rw [sub_add_cancel] at htri
    simp only [norm_one, mul_one]
    linarith
  have hpow4 : (fun z : ℂ ↦ shiftGamma z - (1 - γ * z + c₂ * z ^ 2 + c₃ * z ^ 3))
      =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ 4) := by
    have hmul : (fun z : ℂ ↦ z ^ 4 * F z) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ 4 * (1 : ℂ)) :=
      (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ 4) (𝓝 0)).mul hF_bd
    simp only [mul_one] at hmul
    refine hmul.congr' ?_ EventuallyEq.rfl
    filter_upwards [hF] with z hz
    rw [hz, hpoly z]
    ring
  have hpow4_within : (fun z : ℂ ↦ shiftGamma z - (1 - γ * z + c₂ * z ^ 2 + c₃ * z ^ 3))
      =O[nhdsWithin (0 : ℂ) {z : ℂ | 0 < z.re}] (fun z : ℂ ↦ z ^ 4) :=
    hpow4.mono nhdsWithin_le_nhds
  have hdiv := hpow4_within.mul (Asymptotics.isBigO_refl (fun z : ℂ ↦ 1 / z) _)
  refine hdiv.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z.re)
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    dsimp only [shiftGamma]
    rw [Complex.Gamma_add_one z hz0]
    field_simp [hz0]
    dsimp only [γ, c₂, c₃]
    ring
  · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z.re)
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    field_simp [hz0]

/-- **Laurent expansion of the real Gamma function at `0⁺`**: for `x > 0`,
`Γ(x) = 1/x - γ + (1/2)(γ² + π²/6)x - (1/6)(γ³ + γπ²/2 + 2ζ(3))x² + O(x³)` as `x → 0⁺`. -/
theorem real_Gamma_laurent_isBigO :
    (fun x : ℝ ↦ Real.Gamma x -
      (1 / x - Real.eulerMascheroniConstant +
        (1 / 2) * (Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6) * x -
        (1 / 6) * (Real.eulerMascheroniConstant ^ 3 +
          Real.eulerMascheroniConstant * Real.pi ^ 2 / 2 +
          2 * (riemannZeta 3).re) * x ^ 2))
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x ^ 3) := by
  have htend : Filter.Tendsto Complex.ofReal
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhdsWithin (0 : ℂ) {z : ℂ | 0 < z.re}) := by
    refine Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin ?_
    intro x hx
    simpa using hx
  have hcomp := Gamma_laurent_isBigO.comp_tendsto htend
  have hζ3 : ((riemannZeta 3).re : ℂ) = riemannZeta 3 := by
    apply Complex.ext
    · rfl
    · exact (riemannZeta_im_eq_zero_of_one_lt (by norm_num : (1 : ℝ) < 3)).symm
  rw [Asymptotics.isBigO_iff] at hcomp ⊢
  obtain ⟨c, hc⟩ := hcomp
  refine ⟨c, ?_⟩
  filter_upwards [hc] with x hx
  simp only [Function.comp_apply] at hx
  have hlhs : ((Real.Gamma x -
      (1 / x - Real.eulerMascheroniConstant +
        (1 / 2) * (Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6) * x -
        (1 / 6) * (Real.eulerMascheroniConstant ^ 3 +
          Real.eulerMascheroniConstant * Real.pi ^ 2 / 2 +
          2 * (riemannZeta 3).re) * x ^ 2) : ℝ) : ℂ) =
      Complex.Gamma (x : ℂ) -
        (1 / (x : ℂ) - (Real.eulerMascheroniConstant : ℂ) +
          (1 / 2 : ℂ) * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 / 6) *
            (x : ℂ) -
          (1 / 6 : ℂ) * ((Real.eulerMascheroniConstant : ℂ) ^ 3 +
            (Real.eulerMascheroniConstant : ℂ) * (Real.pi : ℂ) ^ 2 / 2 +
            2 * riemannZeta 3) * (x : ℂ) ^ 2) := by
    push_cast [Complex.Gamma_ofReal, hζ3]
    ring
  have hrhs : ((x ^ 3 : ℝ) : ℂ) = (x : ℂ) ^ 3 := by push_cast; rfl
  rw [← Complex.norm_real, hlhs, ← Complex.norm_real, hrhs]
  exact hx

/-! ### Asymptotic equivalence `Γ(1/n) ~ n - γ` -/

private theorem complex_Gamma_sub_isBigO_id :
    (fun z : ℂ ↦ Complex.Gamma z - (1 / z - (Real.eulerMascheroniConstant : ℂ)))
      =O[nhdsWithin (0 : ℂ) {z : ℂ | 0 < z.re}] (fun z : ℂ ↦ z) := by
  let γ : ℂ := Real.eulerMascheroniConstant
  let c₂ : ℂ := (1 / 2 : ℂ) * (γ ^ 2 + (Real.pi : ℂ) ^ 2 / 6)
  let c₃ : ℂ := -(1 / 6 : ℂ) * (γ ^ 3 + γ * (Real.pi : ℂ) ^ 2 / 2 + 2 * riemannZeta 3)
  have h1 : (fun z : ℂ ↦ z ^ 3) =O[nhdsWithin (0 : ℂ) {z : ℂ | 0 < z.re}] (fun z : ℂ ↦ z) := by
    refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).mono nhdsWithin_le_nhds
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_pow, one_mul, show ‖z‖ ^ 3 = ‖z‖ * ‖z‖ ^ 2 by ring]
    nlinarith [norm_nonneg z]
  have h2 : (fun z : ℂ ↦ c₂ * z + c₃ * z ^ 2)
      =O[nhdsWithin (0 : ℂ) {z : ℂ | 0 < z.re}] (fun z : ℂ ↦ z) := by
    have ha : (fun z : ℂ ↦ c₂ * z) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z) :=
      Asymptotics.isBigO_const_mul_self c₂ (fun z : ℂ ↦ z) (𝓝 0)
    have hb : (fun z : ℂ ↦ c₃ * z ^ 2) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z) := by
      refine Asymptotics.isBigO_iff.mpr ⟨‖c₃‖, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_mul, norm_pow]
      have hz2 : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
      exact mul_le_mul_of_nonneg_left hz2 (norm_nonneg c₃)
    exact (ha.add hb).mono nhdsWithin_le_nhds
  have hsum := (Gamma_laurent_isBigO.trans h1).add h2
  refine hsum.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun z ↦ ?_
  dsimp only [γ, c₂, c₃]
  ring

private theorem real_Gamma_sub_isBigO_id :
    (fun x : ℝ ↦ Real.Gamma x - (1 / x - Real.eulerMascheroniConstant))
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x) := by
  let γ : ℝ := Real.eulerMascheroniConstant
  let c₂ : ℝ := (1 / 2) * (γ ^ 2 + Real.pi ^ 2 / 6)
  let c₃ : ℝ := -(1 / 6) * (γ ^ 3 + γ * Real.pi ^ 2 / 2 + 2 * (riemannZeta 3).re)
  have h1 : (fun x : ℝ ↦ x ^ 3) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x) := by
    refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).mono nhdsWithin_le_nhds
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [norm_pow, one_mul, show ‖x‖ ^ 3 = ‖x‖ * ‖x‖ ^ 2 by ring]
    nlinarith [norm_nonneg x]
  have h2 : (fun x : ℝ ↦ c₂ * x + c₃ * x ^ 2)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun x : ℝ ↦ x) := by
    have ha : (fun x : ℝ ↦ c₂ * x) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x) :=
      Asymptotics.isBigO_const_mul_self c₂ (fun x : ℝ ↦ x) (𝓝 0)
    have hb : (fun x : ℝ ↦ c₃ * x ^ 2) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x) := by
      refine Asymptotics.isBigO_iff.mpr ⟨‖c₃‖, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [norm_mul, norm_pow]
      have hx2 : ‖x‖ ^ 2 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
      exact mul_le_mul_of_nonneg_left hx2 (norm_nonneg c₃)
    exact (ha.add hb).mono nhdsWithin_le_nhds
  have hsum := (real_Gamma_laurent_isBigO.trans h1).add h2
  refine hsum.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun x ↦ ?_
  dsimp only [γ, c₂, c₃]
  ring

/-- Complex asymptotic equivalence `Complex.Gamma (1 / n) ~ n - γ` as `n → ∞`. -/
theorem complex_Gamma_one_div_nat_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ Complex.Gamma (1 / (n : ℂ)))
      (fun n : ℕ ↦ (n : ℂ) - (Real.eulerMascheroniConstant : ℂ)) := by
  have htend0 : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℂ)) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_div, norm_one, Complex.norm_natCast]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℂ))
      Filter.atTop (nhdsWithin (0 : ℂ) {z : ℂ | 0 < z.re}) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [one_div, Complex.inv_re, Complex.natCast_re, Complex.normSq_natCast]
    positivity
  have hcomp : (fun n : ℕ ↦ Complex.Gamma (1 / (n : ℂ)) -
      ((n : ℂ) - (Real.eulerMascheroniConstant : ℂ)))
      =O[Filter.atTop] (fun n : ℕ ↦ 1 / (n : ℂ)) := by
    refine (complex_Gamma_sub_isBigO_id.comp_tendsto htend).congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun n ↦ by simp only [Function.comp_apply, one_div_one_div]
  have hbd_one : (fun n : ℕ ↦ 1 / (n : ℂ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℂ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [norm_div, norm_one, Complex.norm_natCast, one_mul, div_le_one hn_pos]
    exact_mod_cast hn
  have h_one_lo : (fun _ : ℕ ↦ (1 : ℂ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℂ) - (Real.eulerMascheroniConstant : ℂ)) := by
    refine Asymptotics.isLittleO_const_left.mpr (Or.inr ?_)
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (b + |Real.eulerMascheroniConstant|)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
    have htri := norm_sub_norm_le (n : ℂ) (Real.eulerMascheroniConstant : ℂ)
    rw [Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at htri
    dsimp only [Function.comp_apply]
    linarith
  have hlo := (hcomp.trans hbd_one).trans_isLittleO h_one_lo
  exact (Asymptotics.IsEquivalent.refl.add_isLittleO hlo).congr_left
    (Eventually.of_forall fun n ↦ by simp)

/-- Asymptotic equivalence `Real.Gamma (1 / n) ~ n - γ` as `n → ∞`. -/
theorem Gamma_one_div_nat_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ Real.Gamma (1 / (n : ℝ)))
      (fun n : ℕ ↦ (n : ℝ) - Real.eulerMascheroniConstant) := by
  rw [Asymptotics.IsEquivalent]
  have hc := complex_Gamma_one_div_nat_isEquivalent.isLittleO
  rw [Asymptotics.isLittleO_iff] at hc ⊢
  intro c hc_pos
  filter_upwards [hc hc_pos] with n hn
  simp only [Pi.sub_apply] at hn ⊢
  have hlhs : (((Real.Gamma (1 / (n : ℝ)) - ((n : ℝ) - Real.eulerMascheroniConstant)) : ℝ) : ℂ) =
      Complex.Gamma (1 / (n : ℂ)) - ((n : ℂ) - (Real.eulerMascheroniConstant : ℂ)) := by
    rw [Complex.ofReal_sub, ← Complex.Gamma_ofReal]
    push_cast
    rfl
  have hrhs : ((((n : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ)) =
      (n : ℂ) - (Real.eulerMascheroniConstant : ℂ) := by
    push_cast
    rfl
  rw [← Complex.norm_real, hlhs, ← Complex.norm_real, hrhs]
  exact hn

/-! ### Generalized Gaussian integral `∫₀^∞ exp (-x^n) dx` -/

/-- For every `n > 0`, `x ↦ Real.exp (-x ^ n)` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_rpow {n : ℝ} (hn : 0 < n) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ n)) (Set.Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_rpow (p := n) (s := 0) (by norm_num) hn

/-- For every `n > 0`, `∫ x in (0, ∞), Real.exp (-x ^ n) = (1 / n) * Real.Gamma (1 / n)`. -/
theorem integral_Ioi_exp_neg_rpow_eq_Gamma {n : ℝ} (hn : 0 < n) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ n) = (1 / n) * Real.Gamma (1 / n) := by
  simpa using integral_rpow_mul_exp_neg_mul_rpow hn neg_one_lt_zero one_pos

/-- Asymptotic equivalence `(1 / n) * Real.Gamma (1 / n) ~ 1 - γ / n` as `n → ∞`. -/
theorem one_div_mul_Gamma_one_div_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℝ ↦ (1 / n) * Real.Gamma (1 / n))
      (fun n : ℝ ↦ 1 - Real.eulerMascheroniConstant / n) := by
  have htend : Filter.Tendsto (fun n : ℝ ↦ 1 / n)
      Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_id) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    simpa [one_div] using inv_pos.mpr hn
  have hcomp : (fun n : ℝ ↦ Real.Gamma (1 / n) - (n - Real.eulerMascheroniConstant))
      =O[Filter.atTop] (fun n : ℝ ↦ 1 / n) := by
    refine (real_Gamma_sub_isBigO_id.comp_tendsto htend).congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun n ↦ by simp only [Function.comp_apply, one_div_one_div]
  have hmul := (Asymptotics.isBigO_refl (fun n : ℝ ↦ 1 / n) Filter.atTop).mul hcomp
  have hmul' : (fun n : ℝ ↦ (1 / n) * Real.Gamma (1 / n) - (1 - Real.eulerMascheroniConstant / n))
      =O[Filter.atTop] (fun n : ℝ ↦ (1 / n) * (1 / n)) := by
    refine hmul.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    field_simp [hn.ne']
  have hlo_one : (fun n : ℝ ↦ (1 / n) * (1 / n)) =o[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    have h0 : Filter.Tendsto (fun n : ℝ ↦ 1 / n) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using h0.mul h0
  have hbd_one : (fun _ : ℝ ↦ (1 : ℝ)) =O[Filter.atTop]
      (fun n : ℝ ↦ 1 - Real.eulerMascheroniConstant / n) := by
    refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    have hlim : Filter.Tendsto (fun n : ℝ ↦ 1 - Real.eulerMascheroniConstant / n)
        Filter.atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hlim
    filter_upwards [Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num)] with n hn
    rw [Real.dist_eq, abs_sub_lt_iff] at hn
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ 1 - Real.eulerMascheroniConstant / n), norm_one]
    linarith
  have hlo := (hmul'.trans_isLittleO hlo_one).trans_isBigO hbd_one
  exact (Asymptotics.IsEquivalent.refl.add_isLittleO hlo).congr_left
    (Eventually.of_forall fun n ↦ by simp)

/-- Asymptotic equivalence `∫ x in (0, ∞), Real.exp (-x ^ n) ~ 1 - γ / n` as `n → ∞`. -/
theorem integral_Ioi_exp_neg_rpow_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ n))
      (fun n : ℝ ↦ 1 - Real.eulerMascheroniConstant / n) := by
  refine one_div_mul_Gamma_one_div_isEquivalent.congr_left ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  exact (integral_Ioi_exp_neg_rpow_eq_Gamma hn).symm

/-- Natural-number indexed asymptotic equivalence
`∫ x in (0, ∞), Real.exp (-x ^ (n : ℝ)) ~ 1 - γ / n` as `n → ∞`. -/
theorem integral_Ioi_exp_neg_nat_rpow_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ (n : ℝ)))
      (fun n : ℕ ↦ 1 - Real.eulerMascheroniConstant / (n : ℝ)) :=
  integral_Ioi_exp_neg_rpow_isEquivalent.comp_tendsto tendsto_natCast_atTop_atTop

/-- Special case `n = 1` of the generalized Gaussian integral:
`∫ x in (0, ∞), Real.exp (-x ^ 1) = 1`. -/
theorem integral_Ioi_exp_neg_pow_one :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 1) = 1 := by
  have heq : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 1) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ (1 : ℝ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.rpow_one, pow_one]
  rw [heq, integral_Ioi_exp_neg_rpow_eq_Gamma one_pos, div_one, one_mul, Real.Gamma_one]

/-- Special case `n = 2` of the generalized Gaussian integral (the classical half-line Gaussian
integral): `∫ x in (0, ∞), Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2`. -/
theorem integral_Ioi_exp_neg_pow_two :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
  have heq : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ (2 : ℝ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.rpow_two]
  rw [heq, integral_Ioi_exp_neg_rpow_eq_Gamma two_pos, Real.Gamma_one_half_eq]
  ring

end Papers.arxiv_2508_07939
