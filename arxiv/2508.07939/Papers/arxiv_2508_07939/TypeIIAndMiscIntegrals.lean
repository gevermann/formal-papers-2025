module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Pant, Hem Lal Dhungana, Sudip
   Rokaya, "An Analysis of the Generalized Gaussian Integrals and Gaussian Like Integrals of
   Type I and II", arXiv:2508.07939, https://arxiv.org/abs/2508.07939, DOI:
   https://doi.org/10.3126/jnms.v7i2.73105. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexErfi
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Papers.arxiv_2508_07939.ErrorFunctionLemmas
import Papers.arxiv_2508_07939.GeneralizedGaussian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Gaussian-Like Integrals of Type II and General Quadratic Gaussian Integrals

This module formalizes Section 4 ("Gaussian Like Integral of Type-II") and Section 5
("Miscellaneous Results on other Generalizations of Gaussian Integrals") of Prakash Pant, Hem Lal
Dhungana, and Sudip Rokaya, *An Analysis of the Generalized Gaussian Integrals and Gaussian Like
Integrals of Type I and II* (`arXiv:2508.07939v1`), under standard Lean axioms, together with
compiling counterexamples and repaired statements for source discrepancies.

## Main declarations

* `integrableOn_Ioi_exp_neg_sq_mul_rpow`, `integral_Ioi_exp_neg_sq_mul_rpow`,
  `integral_Ioi_exp_neg_sq_mul_pow`, `not_integrableOn_Ioi_exp_neg_sq_mul_rpow_of_le_neg_one`,
  `not_integral_Ioi_exp_neg_sq_mul_rpow_unrestricted`: integrability and Gamma-function evaluation
  of $\int_0^\infty e^{-x^2} x^n\,dx = \frac{1}{2}\Gamma(\frac{n+1}{2})$ for real $n > -1$ and
  natural numbers $n$, plus divergence for $n \le -1$ and a counterexample at $n = -2$.
* `integrableOn_Ioi_exp_neg_sq_mul_log`, `integral_Ioi_exp_neg_sq_mul_log`,
  `integral_Ioi_exp_neg_sq_mul_log_two`: integrability and evaluation of
  $\int_0^\infty e^{-x^2} \ln(x)\,dx = -\frac{\sqrt{\pi}}{4}(\gamma + \ln 4) =
  -\frac{\sqrt{\pi}}{4}(\gamma + 2\ln 2)$.
* `integrableOn_Ioi_exp_neg_sq_mul_cos`, `integral_Ioi_exp_neg_sq_mul_cos`,
  `integrableOn_Ioi_exp_neg_sq_mul_sin`, `integral_Ioi_exp_neg_sq_mul_sin`,
  `real_integral_Ioi_exp_neg_sq_mul_sin`: integrability and evaluation of trigonometric-weighted
  Gaussian integrals $\int_0^\infty e^{-x^2}\cos(x)\,dx = \frac{\sqrt{\pi}}{2} e^{-1/4}$ and
  $\int_0^\infty e^{-x^2}\sin(x)\,dx = \frac{\sqrt{\pi}}{2} e^{-1/4}\mathrm{erfi}(\frac{1}{2})$.
* `integrableOn_Ioi_exp_neg_sq_mul_cosh`, `integral_Ioi_exp_neg_sq_mul_cosh`,
  `integrableOn_Ioi_exp_neg_sq_mul_sinh`, `integral_Ioi_exp_neg_sq_mul_sinh`,
  `not_sinh_intermediate_neg_quarter_exp`: hyperbolic-weighted Gaussian integrals
  $\int_0^\infty e^{-x^2}\cosh(x)\,dx = \frac{\sqrt{\pi}}{2} e^{1/4}$ and
  $\int_0^\infty e^{-x^2}\sinh(x)\,dx = \frac{\sqrt{\pi}}{2} e^{1/4}\mathrm{erf}(\frac{1}{2})$, plus
  refutation of the intermediate sign slip $e^{-1/4}$ in the source proof.
* `integrableOn_Ioi_exp_neg_sq_mul_erf`, `integral_Ioi_exp_neg_sq_mul_erf`,
  `integrableOn_Ioi_exp_neg_sq_mul_erfc`, `integral_Ioi_exp_neg_sq_mul_erfc`: integrability and
  evaluation of error-function-weighted Gaussian integrals
  $\int_0^\infty e^{-x^2}\mathrm{erf}(x)\,dx = \frac{\sqrt{\pi}}{4}$ and
  $\int_0^\infty e^{-x^2}\mathrm{erfc}(x)\,dx = \frac{\sqrt{\pi}}{4}$.
* `not_general_gaussian_integral_formula`, `integrableOn_Ioi_exp_neg_quadratic`,
  `integral_Ioi_exp_neg_quadratic`, `integral_Ioi_exp_neg_mul_sq`: refutation of the unscaled
  formula in Eq. (38) (which omits $\frac{\sqrt{\pi}}{2}$), the repaired formula
  $\int_0^\infty e^{-(ax^2+bx+c)}\,dx = \frac{\sqrt{\pi}\,e^{(b^2-4ac)/(4a)}}{2\sqrt{a}}
  \mathrm{erfc}(\frac{b\sqrt{a}}{2a})$ for $a > 0$, and the special case $b = c = 0$.

## Source correspondence

* `main.tex` (Section 4, "Gaussian Like Integral of Type-II"):
  - Theorem 4.1: `integrableOn_Ioi_exp_neg_sq_mul_rpow`, `integral_Ioi_exp_neg_sq_mul_rpow`,
    `integral_Ioi_exp_neg_sq_mul_pow`, `not_integrableOn_Ioi_exp_neg_sq_mul_rpow_of_le_neg_one`,
    `not_integral_Ioi_exp_neg_sq_mul_rpow_unrestricted`.
  - Theorem 4.2: `integrableOn_Ioi_exp_neg_sq_mul_log`, `integral_Ioi_exp_neg_sq_mul_log`,
    `integral_Ioi_exp_neg_sq_mul_log_two`.
  - Theorem 4.3: `integrableOn_Ioi_exp_neg_sq_mul_cos`, `integral_Ioi_exp_neg_sq_mul_cos`.
  - Theorem 4.4: `integrableOn_Ioi_exp_neg_sq_mul_sin`, `integral_Ioi_exp_neg_sq_mul_sin`,
    `real_integral_Ioi_exp_neg_sq_mul_sin`.
  - Theorem 4.5: `integrableOn_Ioi_exp_neg_sq_mul_cosh`, `integral_Ioi_exp_neg_sq_mul_cosh`.
  - Theorem 4.6: `integrableOn_Ioi_exp_neg_sq_mul_sinh`, `integral_Ioi_exp_neg_sq_mul_sinh`,
    `not_sinh_intermediate_neg_quarter_exp`.
  - Theorem 4.7: `integrableOn_Ioi_exp_neg_sq_mul_erf`, `integral_Ioi_exp_neg_sq_mul_erf`.
  - Theorem 4.8: `integrableOn_Ioi_exp_neg_sq_mul_erfc`, `integral_Ioi_exp_neg_sq_mul_erfc`.
* `main.tex` (Section 5, "Miscellaneous Results on other
  Generalizations of Gaussian Integrals"):
  - Equation (38): `not_general_gaussian_integral_formula`,
    `integrableOn_Ioi_exp_neg_quadratic`, `integral_Ioi_exp_neg_quadratic`.
  - Equation (39): `integral_Ioi_exp_neg_mul_sq`.

## Formalization notes

* Theorem 4.1 (`main.tex`, lines 388–395) leaves the domain of $n$ implicit; its proof invokes
  Definition 1 (`main.tex`, line 96, defined for $x > 0$) at $(n + 1)/2$, requiring $-1 < n$.
  We formalize the sharp real case `-1 < n` (`integral_Ioi_exp_neg_sq_mul_rpow`) and the
  unrestricted `n : ℕ` case (`integral_Ioi_exp_neg_sq_mul_pow`), and prove divergence for
  `n ≤ -1` (`not_integrableOn_Ioi_exp_neg_sq_mul_rpow_of_le_neg_one`) and a counterexample at
  `n = -2` (`not_integral_Ioi_exp_neg_sq_mul_rpow_unrestricted`).
* In the proof of Theorem 4.6 (`main.tex`, lines 460–462), the
  prefactor $e^{1/4}$ from line 458 is misprinted as $e^{-1/4}$ in the final display; the theorem
  statement (line 453) is correct as stated (`not_sinh_intermediate_neg_quarter_exp`).
* In Section 5, Eq. (38) (`main.tex`, lines 491–493) omits the factor $\frac{\sqrt{\pi}}{2}$ on
  the right-hand side, which is present in the accompanying proof (lines 497–498) and in the
  specialization Eq. (39) (line 502); refuted at $(a, b, c) = (1, 0, 0)$ in
  `not_general_gaussian_integral_formula` and repaired in `integral_Ioi_exp_neg_quadratic`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2508_07939

/-! ### Power-weighted Gaussian integrals -/

/-- For every real `n > -1`, `x ↦ Real.exp (-x ^ 2) * x ^ n` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_sq_mul_rpow {n : ℝ} (hn : -1 < n) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2) * x ^ n) (Set.Ioi 0) := by
  simpa [mul_comm] using integrableOn_rpow_mul_exp_neg_mul_sq one_pos hn

/-- For every real `n > -1`,
`∫ x in (0, ∞), Real.exp (-x ^ 2) * x ^ n = (1 / 2) * Real.Gamma ((n + 1) / 2)`. -/
theorem integral_Ioi_exp_neg_sq_mul_rpow {n : ℝ} (hn : -1 < n) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * x ^ n = (1 / 2) * Real.Gamma ((n + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow two_pos hn
  simpa [Real.rpow_two, mul_comm] using h

/-- For every natural number `n`,
`∫ x in (0, ∞), Real.exp (-x ^ 2) * x ^ n = (1 / 2) * Real.Gamma ((n + 1) / 2)`. -/
theorem integral_Ioi_exp_neg_sq_mul_pow (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * x ^ n =
      (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← integral_Ioi_exp_neg_sq_mul_rpow hn]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [Real.rpow_natCast]

/-- Sharpness of the convergence threshold `-1 < n` in Theorem 4.1: for every real `n ≤ -1`,
`x ↦ Real.exp (-x ^ 2) * x ^ n` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_Ioi_exp_neg_sq_mul_rpow_of_le_neg_one {n : ℝ} (hn : n ≤ -1) :
    ¬ IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2) * x ^ n) (Set.Ioi 0) := by
  intro hint
  have hint01 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2) * x ^ n) (Set.Ioc 0 1) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc 0 1) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x⁻¹) (volume.restrict (Set.Ioc 0 1)) :=
      (continuousOn_inv₀.mono fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) ↦ hx.1.ne').aestronglyMeasurable
        measurableSet_Ioc
    refine (hint01.const_mul (Real.exp 1)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx_nonneg : 0 ≤ x := hx.1.le
    have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hexp : Real.exp (-1) ≤ Real.exp (-x ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have hrpow : x⁻¹ ≤ x ^ n := by
      rw [← Real.rpow_neg_one x]
      exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 hn
    have hmul : Real.exp (-1) * x⁻¹ ≤ Real.exp (-x ^ 2) * x ^ n :=
      mul_le_mul hexp hrpow (inv_nonneg.mpr hx_nonneg) (Real.exp_pos _).le
    have hmul' : x⁻¹ ≤ Real.exp 1 * (Real.exp (-x ^ 2) * x ^ n) := by
      have h1 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos 1).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx_nonneg)]
    exact hmul'
  set C : ℝ := ∫ x in Set.Ioc (0 : ℝ) 1, x⁻¹
  set a : ℝ := Real.exp (-(|C| + 1))
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_le : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg C])
  have hsub : Set.Ioc a 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx ↦ ⟨ha_pos.trans hx.1, hx.2⟩
  have hmono : ∫ x in Set.Ioc a 1, x⁻¹ ≤ ∫ x in Set.Ioc (0 : ℝ) 1, x⁻¹ :=
    setIntegral_mono_set hinv_int
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ inv_nonneg.mpr hx.1.le)
      (Eventually.of_forall hsub)
  have hint_eq : ∫ x in Set.Ioc a 1, x⁻¹ = |C| + 1 := by
    rw [← intervalIntegral.integral_of_le ha_le,
      integral_inv_of_pos ha_pos zero_lt_one, one_div, Real.log_inv, Real.log_exp,
      neg_neg]
  linarith [le_abs_self C]

/-- Counterexample at `n = -2` showing that the unrestricted real form of Theorem 4.1 fails
without the convergence hypothesis `-1 < n` (under Mathlib's totalized Bochner integral, the
non-integrable left-hand side evaluates to `0`, whereas `1 / 2 * Γ(-1 / 2) = -√π`). -/
theorem not_integral_Ioi_exp_neg_sq_mul_rpow_unrestricted :
    ¬ (∀ n : ℝ,
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * x ^ n =
        (1 / 2) * Real.Gamma ((n + 1) / 2)) := by
  intro h
  have h2 := h (-2)
  have hnot := not_integrableOn_Ioi_exp_neg_sq_mul_rpow_of_le_neg_one (by norm_num : (-2 : ℝ) ≤ -1)
  have hlhs : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * x ^ (-2 : ℝ) = 0 :=
    integral_undef hnot
  have hgamma_add : Real.Gamma ((-1 / 2 : ℝ) + 1) = (-1 / 2 : ℝ) * Real.Gamma (-1 / 2) :=
    Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have hgamma_half : Real.Gamma (-1 / 2 : ℝ) = -2 * Real.sqrt Real.pi := by
    have h12 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
    rw [h12, Real.Gamma_one_half_eq] at hgamma_add
    linarith
  have hrhs : (1 / 2 : ℝ) * Real.Gamma (((-2 : ℝ) + 1) / 2) = -Real.sqrt Real.pi := by
    rw [show ((-2 : ℝ) + 1) / 2 = -1 / 2 by ring, hgamma_half]
    ring
  rw [hlhs, hrhs] at h2
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  linarith

/-! ### Logarithmic Gaussian integral -/

/-- The function `x ↦ Real.exp (-x ^ 2) * Real.log x` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_sq_mul_log :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2) * Real.log x) (Set.Ioi 0) := by
  have hdom : IntegrableOn
      (fun x : ℝ ↦ 2 * (Real.exp (-x ^ 2) * x ^ (-(1 / 2 : ℝ))) +
        Real.exp (-x ^ 2) * x ^ (1 : ℝ)) (Set.Ioi 0) :=
    ((integrableOn_Ioi_exp_neg_sq_mul_rpow (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul 2).add
      (integrableOn_Ioi_exp_neg_sq_mul_rpow (by norm_num : (-1 : ℝ) < (1 : ℝ)))
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-x ^ 2) * Real.log x)
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-x ^ 2) * Real.log x) (Set.Ioi 0) := by
      refine Continuous.continuousOn (by fun_prop) |>.mul ?_
      exact Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hlow : -(x ^ (-(1 / 2 : ℝ))) / (1 / 2 : ℝ) ≤ Real.log x :=
    Real.neg_rpow_div_le_log hx.le one_half_pos
  have hhigh : Real.log x ≤ x := Real.log_le_self hx.le
  have habs : |Real.log x| ≤ 2 * x ^ (-(1 / 2 : ℝ)) + x ^ (1 : ℝ) := by
    rw [Real.rpow_one, abs_le]
    constructor
    · have hpos1 : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx.le _
      linarith
    · have hpos2 : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx.le _
      linarith
  calc
    Real.exp (-x ^ 2) * |Real.log x|
        ≤ Real.exp (-x ^ 2) * (2 * x ^ (-(1 / 2 : ℝ)) + x ^ (1 : ℝ)) :=
          mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    _ = 2 * (Real.exp (-x ^ 2) * x ^ (-(1 / 2 : ℝ))) + Real.exp (-x ^ 2) * x ^ (1 : ℝ) := by
          ring

/-- Evaluation of the logarithmic Gaussian integral in terms of `2 * Real.log 2`:
`∫ x in (0, ∞), Real.exp (-x ^ 2) * Real.log x =`
`-(Real.sqrt Real.pi / 4) * (γ + 2 * Real.log 2)`. -/
theorem integral_Ioi_exp_neg_sq_mul_log_two :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.log x =
      -(Real.sqrt Real.pi / 4) * (Real.eulerMascheroniConstant + 2 * Real.log 2) := by
  have hΓ :
      ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * (Real.log t * Real.exp (-t)) =
        -Real.sqrt Real.pi * (Real.eulerMascheroniConstant + 2 * Real.log 2) :=
    (Real.hasDerivAt_Gamma_of_pos one_half_pos).unique Real.hasDerivAt_Gamma_one_half
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * (Real.log t * Real.exp (-t))) two_pos
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ),
          ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) •
            ((x ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) - 1) *
              (Real.log (x ^ (2 : ℝ)) * Real.exp (-(x ^ (2 : ℝ))))) =
        4 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.log x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    simp only [smul_eq_mul]
    have hp1 : x ^ ((2 : ℝ) - 1) = x := by norm_num
    have hp2 : (x ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) - 1) = x⁻¹ := by
      rw [← Real.rpow_mul hx.le]
      norm_num [Real.rpow_neg_one]
    have hlog : Real.log (x ^ (2 : ℝ)) = 2 * Real.log x := by
      rw [Real.rpow_two, Real.log_pow]
      norm_num
    rw [hp1, hp2, hlog, Real.rpow_two]
    have hx0 : x ≠ 0 := hx.ne'
    field_simp [hx0]
    ring
  rw [hcongr, hΓ] at hsub
  linarith

/-- Evaluation of the logarithmic Gaussian integral:
`∫ x in (0, ∞), Real.exp (-x ^ 2) * Real.log x = -(Real.sqrt Real.pi / 4) * (γ + Real.log 4)`. -/
theorem integral_Ioi_exp_neg_sq_mul_log :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.log x =
      -(Real.sqrt Real.pi / 4) * (Real.eulerMascheroniConstant + Real.log 4) := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog4, integral_Ioi_exp_neg_sq_mul_log_two]

/-! ### Trigonometric-weighted Gaussian integrals -/

private lemma integrable_exp_neg_sq :
    Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq one_pos

/-- The function `x ↦ Real.exp (-x ^ 2) * Real.cos x` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_sq_mul_cos :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2) * Real.cos x) (Set.Ioi 0) := by
  refine integrable_exp_neg_sq.integrableOn.mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one x)

/-- The function `x ↦ Real.exp (-x ^ 2) * Real.sin x` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_sq_mul_sin :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2) * Real.sin x) (Set.Ioi 0) := by
  refine integrable_exp_neg_sq.integrableOn.mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one x)

private lemma exp_neg_quarter_mul_exp_neg_sq_add (x : ℂ) {s : ℂ} (hs : s ^ 2 = -1) :
    Complex.exp (-1 / 4) * Complex.exp (-(x + s / 2) ^ 2) =
      Complex.exp (-x ^ 2) * Complex.exp (-x * s) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  calc
    (-1 / 4 : ℂ) + -(x + s / 2) ^ 2
        = -x ^ 2 + -x * s - (1 + s ^ 2) / 4 := by ring
    _ = -x ^ 2 + -x * s := by rw [hs]; ring

private lemma exp_neg_sq_mul_cos_eq (x : ℝ) :
    Complex.ofRealCLM (Real.exp (-x ^ 2) * Real.cos x) =
      ((1 / 2 : ℂ) * Complex.exp (-1 / 4)) *
        (Complex.exp (-((x : ℂ) + (-Complex.I / 2)) ^ 2) +
          Complex.exp (-((x : ℂ) + Complex.I / 2) ^ 2)) := by
  change ((Real.exp (-x ^ 2) * Real.cos x : ℝ) : ℂ) = _
  have hcos : Complex.cos (x : ℂ) =
      (Complex.exp (-(x : ℂ) * (-Complex.I)) + Complex.exp (-(x : ℂ) * Complex.I)) / 2 := by
    rw [Complex.cos]; ring_nf
  have h1 := exp_neg_quarter_mul_exp_neg_sq_add (x : ℂ) (s := -Complex.I)
    (by rw [neg_sq, Complex.I_sq])
  have h2 := exp_neg_quarter_mul_exp_neg_sq_add (x : ℂ) Complex.I_sq
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_cos, hcos]
  calc
    Complex.exp (-(x : ℂ) ^ 2) *
        ((Complex.exp (-(x : ℂ) * (-Complex.I)) + Complex.exp (-(x : ℂ) * Complex.I)) / 2)
        = (1 / 2 : ℂ) *
            (Complex.exp (-(x : ℂ) ^ 2) * Complex.exp (-(x : ℂ) * (-Complex.I)) +
              Complex.exp (-(x : ℂ) ^ 2) * Complex.exp (-(x : ℂ) * Complex.I)) := by ring
    _ = (1 / 2 : ℂ) *
          (Complex.exp (-1 / 4) * Complex.exp (-((x : ℂ) + (-Complex.I) / 2) ^ 2) +
            Complex.exp (-1 / 4) * Complex.exp (-((x : ℂ) + Complex.I / 2) ^ 2)) := by
          rw [← h1, ← h2]
    _ = ((1 / 2 : ℂ) * Complex.exp (-1 / 4)) *
          (Complex.exp (-((x : ℂ) + (-Complex.I / 2)) ^ 2) +
            Complex.exp (-((x : ℂ) + Complex.I / 2) ^ 2)) := by ring

private lemma exp_neg_sq_mul_sin_eq (x : ℝ) :
    Complex.ofRealCLM (Real.exp (-x ^ 2) * Real.sin x) =
      (Complex.exp (-1 / 4) * Complex.I / 2) *
        (Complex.exp (-((x : ℂ) + Complex.I / 2) ^ 2) -
          Complex.exp (-((x : ℂ) + (-Complex.I / 2)) ^ 2)) := by
  change ((Real.exp (-x ^ 2) * Real.sin x : ℝ) : ℂ) = _
  have hsin : Complex.sin (x : ℂ) =
      (Complex.exp (-(x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * (-Complex.I))) *
        Complex.I / 2 := by
    rw [Complex.sin]; ring_nf
  have h1 := exp_neg_quarter_mul_exp_neg_sq_add (x : ℂ) (s := -Complex.I)
    (by rw [neg_sq, Complex.I_sq])
  have h2 := exp_neg_quarter_mul_exp_neg_sq_add (x : ℂ) Complex.I_sq
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_sin, hsin]
  calc
    Complex.exp (-(x : ℂ) ^ 2) *
        ((Complex.exp (-(x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * (-Complex.I))) *
          Complex.I / 2)
        = (Complex.I / 2) *
            (Complex.exp (-(x : ℂ) ^ 2) * Complex.exp (-(x : ℂ) * Complex.I) -
              Complex.exp (-(x : ℂ) ^ 2) * Complex.exp (-(x : ℂ) * (-Complex.I))) := by ring
    _ = (Complex.I / 2) *
          (Complex.exp (-1 / 4) * Complex.exp (-((x : ℂ) + Complex.I / 2) ^ 2) -
            Complex.exp (-1 / 4) * Complex.exp (-((x : ℂ) + (-Complex.I) / 2) ^ 2)) := by
          rw [← h1, ← h2]
    _ = (Complex.exp (-1 / 4) * Complex.I / 2) *
          (Complex.exp (-((x : ℂ) + Complex.I / 2) ^ 2) -
            Complex.exp (-((x : ℂ) + (-Complex.I / 2)) ^ 2)) := by ring

/-- Cosine-weighted Gaussian half-line integral:
`∫ x in (0, ∞), Real.exp (-x ^ 2) * Real.cos x = Real.sqrt Real.pi / 2 * Real.exp (-1 / 4)`. -/
theorem integral_Ioi_exp_neg_sq_mul_cos :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.cos x =
      Real.sqrt Real.pi / 2 * Real.exp (-1 / 4) := by
  apply Complex.ofReal_injective
  let z₁ : ℂ := -Complex.I / 2
  let z₂ : ℂ := Complex.I / 2
  have hi1 : IntegrableOn (fun x : ℝ ↦ Complex.exp (-((x : ℂ) + z₁) ^ 2)) (Set.Ioi 0) := by
    simpa [add_comm] using Complex.integrableOn_exp_neg_add_ofReal_sq z₁ 0
  have hi2 : IntegrableOn (fun x : ℝ ↦ Complex.exp (-((x : ℂ) + z₂) ^ 2)) (Set.Ioi 0) := by
    simpa [add_comm] using Complex.integrableOn_exp_neg_add_ofReal_sq z₂ 0
  change Complex.ofRealCLM (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.cos x) = _
  rw [← Complex.ofRealCLM.integral_comp_comm integrableOn_Ioi_exp_neg_sq_mul_cos]
  simp_rw [exp_neg_sq_mul_cos_eq]
  rw [integral_const_mul, integral_add hi1 hi2,
    integral_Ioi_exp_neg_sq_add_const z₁, integral_Ioi_exp_neg_sq_add_const z₂]
  have hsum : Complex.erfc z₁ + Complex.erfc z₂ = 2 := by
    rw [show z₁ = -z₂ by dsimp only [z₁, z₂]; ring, erfc_neg_eq]
    ring
  calc
    ((1 / 2 : ℂ) * Complex.exp (-1 / 4)) *
        ((Real.sqrt Real.pi / 2 : ℂ) * Complex.erfc z₁ +
          (Real.sqrt Real.pi / 2 : ℂ) * Complex.erfc z₂)
        = ((1 / 2 : ℂ) * Complex.exp (-1 / 4)) *
            ((Real.sqrt Real.pi / 2 : ℂ) * (Complex.erfc z₁ + Complex.erfc z₂)) := by ring
    _ = ((Real.sqrt Real.pi / 2 * Real.exp (-1 / 4) : ℝ) : ℂ) := by
          rw [hsum]
          push_cast
          ring

/-- Sine-weighted Gaussian half-line integral in `ℂ`:
`((∫ x in (0, ∞), Real.exp (-x ^ 2) * Real.sin x : ℝ) : ℂ) =
  (Real.sqrt Real.pi : ℂ) / 2 * Complex.exp (-1 / 4) * Complex.erfi (1 / 2)`. -/
theorem integral_Ioi_exp_neg_sq_mul_sin :
    ((∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.sin x : ℝ) : ℂ) =
      (Real.sqrt Real.pi : ℂ) / 2 * Complex.exp (-1 / 4) * Complex.erfi (1 / 2) := by
  let z₁ : ℂ := -Complex.I / 2
  let z₂ : ℂ := Complex.I / 2
  have hi1 : IntegrableOn (fun x : ℝ ↦ Complex.exp (-((x : ℂ) + z₁) ^ 2)) (Set.Ioi 0) := by
    simpa [add_comm] using Complex.integrableOn_exp_neg_add_ofReal_sq z₁ 0
  have hi2 : IntegrableOn (fun x : ℝ ↦ Complex.exp (-((x : ℂ) + z₂) ^ 2)) (Set.Ioi 0) := by
    simpa [add_comm] using Complex.integrableOn_exp_neg_add_ofReal_sq z₂ 0
  change Complex.ofRealCLM (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.sin x) = _
  rw [← Complex.ofRealCLM.integral_comp_comm integrableOn_Ioi_exp_neg_sq_mul_sin]
  simp_rw [exp_neg_sq_mul_sin_eq]
  rw [integral_const_mul, integral_sub hi2 hi1,
    integral_Ioi_exp_neg_sq_add_const z₂, integral_Ioi_exp_neg_sq_add_const z₁]
  have hdiff : Complex.erfc z₂ - Complex.erfc z₁ = -2 * Complex.I * Complex.erfi (1 / 2) := by
    have hz : z₁ = -z₂ := by dsimp only [z₁, z₂]; ring
    have hz' : z₂ = Complex.I * (1 / 2 : ℂ) := by dsimp only [z₂]; ring
    rw [hz, Complex.erfc_def (-z₂), Complex.erfc_def z₂, erf_neg_eq, hz', erf_I_mul_eq_I_mul_erfi]
    ring
  calc
    (Complex.exp (-1 / 4) * Complex.I / 2) *
        ((Real.sqrt Real.pi / 2 : ℂ) * Complex.erfc z₂ -
          (Real.sqrt Real.pi / 2 : ℂ) * Complex.erfc z₁)
        = (Complex.exp (-1 / 4) * Complex.I / 2) *
            ((Real.sqrt Real.pi / 2 : ℂ) * (Complex.erfc z₂ - Complex.erfc z₁)) := by ring
    _ = -(Complex.I * Complex.I) *
          ((Real.sqrt Real.pi : ℂ) / 2 * Complex.exp (-1 / 4) * Complex.erfi (1 / 2)) := by
          rw [hdiff]
          ring
    _ = (Real.sqrt Real.pi : ℂ) / 2 * Complex.exp (-1 / 4) * Complex.erfi (1 / 2) := by
          rw [Complex.I_mul_I]
          ring

/-- Sine-weighted Gaussian half-line integral in `ℝ`:
`∫ x in (0, ∞), Real.exp (-x ^ 2) * Real.sin x =
  Real.sqrt Real.pi / 2 * Real.exp (-1 / 4) * Real.erfi (1 / 2)`. -/
theorem real_integral_Ioi_exp_neg_sq_mul_sin :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.sin x =
      Real.sqrt Real.pi / 2 * Real.exp (-1 / 4) * Real.erfi (1 / 2) := by
  apply Complex.ofReal_injective
  rw [integral_Ioi_exp_neg_sq_mul_sin]
  have herfi : Complex.erfi (1 / 2 : ℂ) = (Real.erfi (1 / 2) : ℂ) := by
    simpa using Complex.erfi_ofReal (1 / 2 : ℝ)
  rw [herfi]
  push_cast
  ring

/-! ### Hyperbolic-weighted Gaussian integrals and intermediate sign slip -/

private lemma integrable_exp_neg_add_sq (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-(x + c) ^ 2)) := by
  simpa [add_comm] using integrable_exp_neg_sq.comp_add_left c

private lemma integral_Ioi_exp_neg_add_sq (c : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t + c) ^ 2) =
      Real.sqrt Real.pi / 2 * TauCeti.Real.erfc c := by
  apply Complex.ofReal_injective
  change Complex.ofRealCLM (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t + c) ^ 2)) = _
  rw [← Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_add_sq c).integrableOn]
  have hpt :
      (fun t : ℝ ↦ Complex.ofRealCLM (Real.exp (-(t + c) ^ 2))) =
        fun t : ℝ ↦ Complex.exp (-((t : ℂ) + (c : ℂ)) ^ 2) := by
    ext t
    change ((Real.exp (-(t + c) ^ 2) : ℝ) : ℂ) = _
    push_cast
    rfl
  rw [hpt, integral_Ioi_exp_neg_sq_add_const (c : ℂ), Complex.erfc_ofReal]
  push_cast
  rfl

private lemma exp_neg_sq_mul_cosh_eq (x : ℝ) :
    Real.exp (-x ^ 2) * Real.cosh x =
      (1 / 2) * Real.exp (1 / 4) *
        (Real.exp (-(x + (-1 / 2)) ^ 2) + Real.exp (-(x + 1 / 2) ^ 2)) := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (1 / 4) * Real.exp (-(x + (-1 / 2)) ^ 2) =
      Real.exp (-x ^ 2) * Real.exp x := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (1 / 4) * Real.exp (-(x + 1 / 2) ^ 2) =
      Real.exp (-x ^ 2) * Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-x ^ 2) * ((Real.exp x + Real.exp (-x)) / 2)
        = (1 / 2) * (Real.exp (-x ^ 2) * Real.exp x + Real.exp (-x ^ 2) * Real.exp (-x)) := by
            ring
    _ = (1 / 2) * (Real.exp (1 / 4) * Real.exp (-(x + (-1 / 2)) ^ 2) +
          Real.exp (1 / 4) * Real.exp (-(x + 1 / 2) ^ 2)) := by rw [h1, h2]
    _ = (1 / 2) * Real.exp (1 / 4) *
          (Real.exp (-(x + (-1 / 2)) ^ 2) + Real.exp (-(x + 1 / 2) ^ 2)) := by ring

private lemma exp_neg_sq_mul_sinh_eq (x : ℝ) :
    Real.exp (-x ^ 2) * Real.sinh x =
      (1 / 2) * Real.exp (1 / 4) *
        (Real.exp (-(x + (-1 / 2)) ^ 2) - Real.exp (-(x + 1 / 2) ^ 2)) := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (1 / 4) * Real.exp (-(x + (-1 / 2)) ^ 2) =
      Real.exp (-x ^ 2) * Real.exp x := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (1 / 4) * Real.exp (-(x + 1 / 2) ^ 2) =
      Real.exp (-x ^ 2) * Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-x ^ 2) * ((Real.exp x - Real.exp (-x)) / 2)
        = (1 / 2) * (Real.exp (-x ^ 2) * Real.exp x - Real.exp (-x ^ 2) * Real.exp (-x)) := by
            ring
    _ = (1 / 2) * (Real.exp (1 / 4) * Real.exp (-(x + (-1 / 2)) ^ 2) -
          Real.exp (1 / 4) * Real.exp (-(x + 1 / 2) ^ 2)) := by rw [h1, h2]
    _ = (1 / 2) * Real.exp (1 / 4) *
          (Real.exp (-(x + (-1 / 2)) ^ 2) - Real.exp (-(x + 1 / 2) ^ 2)) := by ring

/-- The function `x ↦ Real.exp (-x ^ 2) * Real.cosh x` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_sq_mul_cosh :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2) * Real.cosh x) (Set.Ioi 0) := by
  have hsum : Integrable (fun x : ℝ ↦
      (1 / 2) * Real.exp (1 / 4) *
        (Real.exp (-(x + (-1 / 2)) ^ 2) + Real.exp (-(x + 1 / 2) ^ 2))) :=
    ((integrable_exp_neg_add_sq (-1 / 2)).add (integrable_exp_neg_add_sq (1 / 2))).const_mul _
  exact hsum.integrableOn.congr_fun
    (fun x _ ↦ (exp_neg_sq_mul_cosh_eq x).symm) measurableSet_Ioi

/-- Hyperbolic cosine-weighted Gaussian half-line integral:
`∫ x in (0, ∞), Real.exp (-x ^ 2) * Real.cosh x = Real.sqrt Real.pi / 2 * Real.exp (1 / 4)`. -/
theorem integral_Ioi_exp_neg_sq_mul_cosh :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.cosh x =
      Real.sqrt Real.pi / 2 * Real.exp (1 / 4) := by
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.cosh x =
        ∫ x in Set.Ioi (0 : ℝ), (1 / 2) * Real.exp (1 / 4) *
          (Real.exp (-(x + (-1 / 2)) ^ 2) + Real.exp (-(x + 1 / 2) ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ exp_neg_sq_mul_cosh_eq x
  rw [hcongr, integral_const_mul,
    integral_add (integrable_exp_neg_add_sq (-1 / 2)).integrableOn
      (integrable_exp_neg_add_sq (1 / 2)).integrableOn,
    integral_Ioi_exp_neg_add_sq (-1 / 2), integral_Ioi_exp_neg_add_sq (1 / 2)]
  have herfc : TauCeti.Real.erfc (-1 / 2 : ℝ) + TauCeti.Real.erfc (1 / 2 : ℝ) = 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, TauCeti.Real.erfc_neg]
    ring
  calc
    (1 / 2) * Real.exp (1 / 4) *
        (Real.sqrt Real.pi / 2 * TauCeti.Real.erfc (-1 / 2) +
          Real.sqrt Real.pi / 2 * TauCeti.Real.erfc (1 / 2))
        = (1 / 2) * Real.exp (1 / 4) *
            (Real.sqrt Real.pi / 2 * (TauCeti.Real.erfc (-1 / 2) + TauCeti.Real.erfc (1 / 2))) := by
              ring
    _ = (1 / 2) * Real.exp (1 / 4) * (Real.sqrt Real.pi / 2 * 2) := by rw [herfc]
    _ = Real.sqrt Real.pi / 2 * Real.exp (1 / 4) := by ring

/-- The function `x ↦ Real.exp (-x ^ 2) * Real.sinh x` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_sq_mul_sinh :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2) * Real.sinh x) (Set.Ioi 0) := by
  have hdiff : Integrable (fun x : ℝ ↦
      (1 / 2) * Real.exp (1 / 4) *
        (Real.exp (-(x + (-1 / 2)) ^ 2) - Real.exp (-(x + 1 / 2) ^ 2))) :=
    ((integrable_exp_neg_add_sq (-1 / 2)).sub (integrable_exp_neg_add_sq (1 / 2))).const_mul _
  exact hdiff.integrableOn.congr_fun
    (fun x _ ↦ (exp_neg_sq_mul_sinh_eq x).symm) measurableSet_Ioi

/-- Hyperbolic sine-weighted Gaussian half-line integral:
`∫ x in (0, ∞), Real.exp (-x ^ 2) * Real.sinh x =
  Real.sqrt Real.pi / 2 * Real.exp (1 / 4) * TauCeti.Real.erf (1 / 2)`. -/
theorem integral_Ioi_exp_neg_sq_mul_sinh :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.sinh x =
      Real.sqrt Real.pi / 2 * Real.exp (1 / 4) * TauCeti.Real.erf (1 / 2) := by
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.sinh x =
        ∫ x in Set.Ioi (0 : ℝ), (1 / 2) * Real.exp (1 / 4) *
          (Real.exp (-(x + (-1 / 2)) ^ 2) - Real.exp (-(x + 1 / 2) ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ exp_neg_sq_mul_sinh_eq x
  rw [hcongr, integral_const_mul,
    integral_sub (integrable_exp_neg_add_sq (-1 / 2)).integrableOn
      (integrable_exp_neg_add_sq (1 / 2)).integrableOn,
    integral_Ioi_exp_neg_add_sq (-1 / 2), integral_Ioi_exp_neg_add_sq (1 / 2)]
  have herfc :
      TauCeti.Real.erfc (-1 / 2 : ℝ) - TauCeti.Real.erfc (1 / 2 : ℝ) =
        2 * TauCeti.Real.erf (1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, TauCeti.Real.erfc_neg, TauCeti.Real.erfc_def]
    ring
  calc
    (1 / 2) * Real.exp (1 / 4) *
        (Real.sqrt Real.pi / 2 * TauCeti.Real.erfc (-1 / 2) -
          Real.sqrt Real.pi / 2 * TauCeti.Real.erfc (1 / 2))
        = (1 / 2) * Real.exp (1 / 4) *
            (Real.sqrt Real.pi / 2 * (TauCeti.Real.erfc (-1 / 2) - TauCeti.Real.erfc (1 / 2))) := by
              ring
    _ = (1 / 2) * Real.exp (1 / 4) *
          (Real.sqrt Real.pi / 2 * (2 * TauCeti.Real.erf (1 / 2))) := by rw [herfc]
    _ = Real.sqrt Real.pi / 2 * Real.exp (1 / 4) * TauCeti.Real.erf (1 / 2) := by ring

/-- Counterexample refuting the intermediate sign slip in the proof of the `sinh`-weighted
Gaussian integral, where `Real.exp (-1 / 4)` was printed instead of `Real.exp (1 / 4)`. -/
theorem not_sinh_intermediate_neg_quarter_exp :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.sinh x ≠
      Real.sqrt Real.pi / 2 * Real.exp (-1 / 4) * TauCeti.Real.erf (1 / 2) := by
  rw [integral_Ioi_exp_neg_sq_mul_sinh]
  intro h
  have hpi : Real.sqrt Real.pi / 2 ≠ 0 := by positivity
  have herf : TauCeti.Real.erf (1 / 2) ≠ 0 := (TauCeti.Real.erf_pos one_half_pos).ne'
  have hexp : Real.exp (1 / 4 : ℝ) = Real.exp (-1 / 4 : ℝ) := by
    have h1 := mul_right_cancel₀ herf h
    exact mul_left_cancel₀ hpi h1
  have hlt : Real.exp (-1 / 4 : ℝ) < Real.exp (1 / 4 : ℝ) :=
    Real.exp_strictMono (by norm_num : (-1 / 4 : ℝ) < 1 / 4)
  exact hlt.ne hexp.symm

/-! ### Error-function-weighted Gaussian integrals -/

/-- The function `x ↦ Real.exp (-x ^ 2) * TauCeti.Real.erf x` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_sq_mul_erf :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2) * TauCeti.Real.erf x) (Set.Ioi 0) := by
  refine integrable_exp_neg_sq.integrableOn.mono' ?_ ?_
  · exact (Real.continuous_exp.comp (by fun_prop)).mul TauCeti.Real.continuous_erf
      |>.aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (TauCeti.Real.abs_erf_lt_one x).le

/-- The function `x ↦ Real.exp (-x ^ 2) * TauCeti.Real.erfc x` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_sq_mul_erfc :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2) * TauCeti.Real.erfc x) (Set.Ioi 0) := by
  refine (integrable_exp_neg_sq.integrableOn.sub integrableOn_Ioi_exp_neg_sq_mul_erf).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.sub_apply]; rw [TauCeti.Real.erfc_def]; ring

/-- Error-function-weighted Gaussian half-line integral:
`∫ x in (0, ∞), Real.exp (-x ^ 2) * TauCeti.Real.erf x = Real.sqrt Real.pi / 4`. -/
theorem integral_Ioi_exp_neg_sq_mul_erf :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * TauCeti.Real.erf x = Real.sqrt Real.pi / 4 := by
  let F : ℝ → ℝ := fun x ↦ (Real.sqrt Real.pi / 4) * (TauCeti.Real.erf x) ^ 2
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-x ^ 2) * TauCeti.Real.erf x) x := by
    intro x _
    have hsq : HasDerivAt (fun t : ℝ ↦ (TauCeti.Real.erf t) ^ 2)
        (2 * (TauCeti.Real.erf x) ^ (2 - 1) * (2 / Real.sqrt Real.pi * Real.exp (-x ^ 2))) x :=
      (TauCeti.Real.hasDerivAt_erf x).pow 2
    refine (hsq.const_mul (Real.sqrt Real.pi / 4)).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    field_simp [hpi_ne]
    ring
  have htop : Tendsto F atTop (𝓝 (Real.sqrt Real.pi / 4)) := by
    have h1 : Tendsto (fun x : ℝ ↦ (Real.sqrt Real.pi / 4) * (TauCeti.Real.erf x) ^ 2)
        atTop (𝓝 ((Real.sqrt Real.pi / 4) * (1 : ℝ) ^ 2)) :=
      (TauCeti.Real.tendsto_erf_atTop.pow 2).const_mul (Real.sqrt Real.pi / 4)
    simpa [F] using h1
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    integrableOn_Ioi_exp_neg_sq_mul_erf htop
  rw [heq]
  simp [F, TauCeti.Real.erf_zero]

/-- Complementary error-function-weighted Gaussian half-line integral:
`∫ x in (0, ∞), Real.exp (-x ^ 2) * TauCeti.Real.erfc x = Real.sqrt Real.pi / 4`. -/
theorem integral_Ioi_exp_neg_sq_mul_erfc :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * TauCeti.Real.erfc x = Real.sqrt Real.pi / 4 := by
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2) * TauCeti.Real.erfc x =
        ∫ x in Set.Ioi (0 : ℝ),
          (Real.exp (-x ^ 2) - Real.exp (-x ^ 2) * TauCeti.Real.erf x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [TauCeti.Real.erfc_def]
    ring
  rw [hcongr, integral_sub integrable_exp_neg_sq.integrableOn
    integrableOn_Ioi_exp_neg_sq_mul_erf, integral_Ioi_exp_neg_pow_two,
    integral_Ioi_exp_neg_sq_mul_erf]
  ring

/-! ### General quadratic Gaussian integrals -/

/-- Counterexample at `(a, b, c) = (1, 0, 0)` refuting the unscaled quadratic Gaussian integral
formula that omits the factor `Real.sqrt Real.pi / 2`. -/
theorem not_general_gaussian_integral_formula :
    ¬ (∀ a b c : ℝ, 0 < a →
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x ^ 2 + b * x + c)) =
        Real.exp ((b ^ 2 - 4 * a * c) / (4 * a)) / Real.sqrt a *
          TauCeti.Real.erfc (b * Real.sqrt a / (2 * a))) := by
  intro h
  have h1 := h 1 0 0 one_pos
  simp only [one_mul, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, mul_one, zero_div, Real.exp_zero, Real.sqrt_one, div_one,
    TauCeti.Real.erfc_zero, mul_one] at h1
  rw [integral_Ioi_exp_neg_pow_two] at h1
  have hsqrt : Real.sqrt Real.pi = 2 := by linarith
  have hsq : Real.pi = 4 := by
    calc
      Real.pi = (Real.sqrt Real.pi) ^ 2 := (Real.sq_sqrt Real.pi_nonneg).symm
      _ = 2 ^ 2 := by rw [hsqrt]
      _ = 4 := by norm_num
  linarith [Real.pi_lt_four]

/-- For every `a > 0` and `b, c : ℝ`, `x ↦ Real.exp (-(a * x ^ 2 + b * x + c))` is integrable
on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(a * x ^ 2 + b * x + c))) (Set.Ioi 0) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hcomp : Integrable (fun x : ℝ ↦
      Real.exp ((b ^ 2 - 4 * a * c) / (4 * a)) * Real.exp (-a * (x + b / (2 * a)) ^ 2)) :=
    ((integrable_exp_neg_mul_sq ha).comp_add_right (b / (2 * a))).const_mul _
  refine hcomp.integrableOn.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [← Real.exp_add]
  congr 1
  field_simp [ha0]
  ring

/-- Repaired general quadratic Gaussian integral on `(0, ∞)` for `a > 0`:
`∫ x in (0, ∞), Real.exp (-(a * x ^ 2 + b * x + c)) =
  Real.sqrt Real.pi * Real.exp ((b ^ 2 - 4 * a * c) / (4 * a)) / (2 * Real.sqrt a) *
    TauCeti.Real.erfc (b * Real.sqrt a / (2 * a))`. -/
theorem integral_Ioi_exp_neg_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x ^ 2 + b * x + c)) =
      Real.sqrt Real.pi * Real.exp ((b ^ 2 - 4 * a * c) / (4 * a)) / (2 * Real.sqrt a) *
        TauCeti.Real.erfc (b * Real.sqrt a / (2 * a)) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hint_shift : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * (x + b / (2 * a)) ^ 2)) (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq ha).comp_add_right (b / (2 * a))).integrableOn
  have hshift :
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * (x + b / (2 * a)) ^ 2) =
        Real.sqrt Real.pi / (2 * Real.sqrt a) * TauCeti.Real.erfc (b * Real.sqrt a / (2 * a)) := by
    apply Complex.ofReal_injective
    change Complex.ofRealCLM (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * (x + b / (2 * a)) ^ 2)) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint_shift]
    have hpt :
        (fun x : ℝ ↦ Complex.ofRealCLM (Real.exp (-a * (x + b / (2 * a)) ^ 2))) =
          fun x : ℝ ↦ Complex.exp (-(a : ℂ) * ((x : ℂ) + ((b / (2 * a) : ℝ) : ℂ)) ^ 2) := by
      ext x
      change ((Real.exp (-a * (x + b / (2 * a)) ^ 2) : ℝ) : ℂ) = _
      push_cast
      rfl
    have hmul :
        ((Real.sqrt a : ℂ) * ((b / (2 * a) : ℝ) : ℂ)) =
          ((b * Real.sqrt a / (2 * a) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hpt, integral_Ioi_exp_neg_mul_sq_add ha ((b / (2 * a) : ℝ) : ℂ), hmul,
      Complex.erfc_ofReal]
    push_cast
    rfl
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x ^ 2 + b * x + c)) =
        ∫ x in Set.Ioi (0 : ℝ),
          Real.exp ((b ^ 2 - 4 * a * c) / (4 * a)) * Real.exp (-a * (x + b / (2 * a)) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    field_simp [ha0]
    ring
  rw [hcongr, integral_const_mul, hshift]
  ring

/-- Special case `b = c = 0` of the quadratic Gaussian integral on `(0, ∞)` for `a > 0`:
`∫ x in (0, ∞), Real.exp (-a * x ^ 2) = 1 / 2 * Real.sqrt (Real.pi / a)`. -/
theorem integral_Ioi_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) = 1 / 2 * Real.sqrt (Real.pi / a) := by
  have h := integral_Ioi_exp_neg_quadratic ha 0 0
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, zero_div, Real.exp_zero, mul_one, TauCeti.Real.erfc_zero] at h
  simp_rw [← neg_mul] at h
  rw [h, Real.sqrt_div Real.pi_nonneg a]
  ring

end Papers.arxiv_2508_07939

end
