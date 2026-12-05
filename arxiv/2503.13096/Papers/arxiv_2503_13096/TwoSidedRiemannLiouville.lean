module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.WeylFourier
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# Two-Sided Riemann–Liouville and Weyl Representations of the Riesz Derivative

Formalizes the two-sided Riemann–Liouville and whole-line Weyl representations of the Riesz
space-fractional derivative in Section 2.4.1 (`\label{defRiesz}`, `ex_article.tex`, lines 627–649)
of Cypres Verbeeck and Nikolaos Sfakianakis, *"Beyond Classical Diffusion: Fractional Derivatives
in Transport and Stochastic Systems"* (`arXiv:2503.13096v1`):

1. **Two-sided interval Riemann–Liouville Riesz operator**: prefactor
   $c_\alpha = (2 \cos(\alpha \pi / 2))^{-1}$ (`rieszRLCoeff`), strict negativity on
   $\alpha \in (1, 2)$ (`rieszRLCoeff_neg_of_mem_Ioo`), and interval operator
   `rieszIntervalRL` built on `MeasureTheory.riemannLiouvilleDerivOrder` and
   `MeasureTheory.riemannLiouvilleDerivRightOrder`.
2. **Compact-support bridges to whole-line Weyl operators and Fourier multipliers**:
   whole-line operators `weylLeftDeriv` and `weylRightDeriv` built on
   `MeasureTheory.weylComplexDifferintegral`, equality with the finite-endpoint Riemann–Liouville
   operators under support bounds (`riemannLiouvilleDerivOrder_eq_weylLeftDeriv_of_support`,
   `riemannLiouvilleDerivRightOrder_eq_weylRightDeriv_of_support`), and whole-line angular Fourier
   multiplier $-|k|^\alpha$ (`angularFourier_rieszWeyl_of_integrable`,
   `angularFourier_rieszWeyl_schwartz`).
3. **Combined-kernel representation on $(a, b)$ for $\alpha \in (1, 2)$ and sign repair**:
   exact identity `rieszIntervalRL_eq_neg_iteratedDeriv_two_abs_integral` with prefactor
   $-c_\alpha / \Gamma(2 - \alpha)$ and counterexample
   `rieszIntervalRL_ne_pos_iteratedDeriv_two_abs_integral` refuting the unsigned prefactor
   $+c_\alpha / \Gamma(2 - \alpha)$ printed at `ex_article.tex` line 645.

## Main declarations

* `Papers.«arxiv-2503.13096».rieszRLCoeff`, `Papers.«arxiv-2503.13096».rieszRLCoeff_neg_of_mem_Ioo`,
  `Papers.«arxiv-2503.13096».rieszIntervalRL`
* `Papers.«arxiv-2503.13096».weylLeftDeriv`, `Papers.«arxiv-2503.13096».weylRightDeriv`,
  `Papers.«arxiv-2503.13096».riemannLiouvilleDerivOrder_eq_weylLeftDeriv_of_support`,
  `Papers.«arxiv-2503.13096».riemannLiouvilleDerivRightOrder_eq_weylRightDeriv_of_support`,
  `Papers.«arxiv-2503.13096».angularFourier_rieszWeyl_of_integrable`,
  `Papers.«arxiv-2503.13096».angularFourier_rieszWeyl_schwartz`
* `Papers.«arxiv-2503.13096».rieszIntervalRL_eq_neg_iteratedDeriv_two_abs_integral`,
  `Papers.«arxiv-2503.13096».rieszIntervalRL_ne_pos_iteratedDeriv_two_abs_integral`

## Source correspondence

* `\label{defRiesz}` (`ex_article.tex`, lines 629–648): `rieszRLCoeff`,
  `rieszRLCoeff_neg_of_mem_Ioo`, `rieszIntervalRL`, `weylLeftDeriv`, `weylRightDeriv`,
  `riemannLiouvilleDerivOrder_eq_weylLeftDeriv_of_support`,
  `riemannLiouvilleDerivRightOrder_eq_weylRightDeriv_of_support`,
  `angularFourier_rieszWeyl_of_integrable`, `angularFourier_rieszWeyl_schwartz`,
  `rieszIntervalRL_eq_neg_iteratedDeriv_two_abs_integral`,
  `rieszIntervalRL_ne_pos_iteratedDeriv_two_abs_integral`.

## Formalization notes

* In `ex_article.tex` line 645 (`arXiv:2503.13096v1`), combining the left and right
  Riemann–Liouville integrals in `\eqref{defRiesz}` for $1 < \alpha < 2$ ($n = 2$, $(-1)^2 = 1$)
  omits the minus sign from $-c_\alpha$: the prefactor is $-c_\alpha / \Gamma(2 - \alpha)$ rather
  than $+c_\alpha / \Gamma(2 - \alpha)$ (`rieszIntervalRL_eq_neg_iteratedDeriv_two_abs_integral`
  and `rieszIntervalRL_ne_pos_iteratedDeriv_two_abs_integral`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Complex Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

private lemma deriv_ofReal_comp' (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  simpa only [fderiv_apply_one_eq_deriv] using TauCeti.fderiv_ofReal_comp_apply f x 1

private lemma iteratedDeriv_ofReal_comp' (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun y ↦ (f y : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv n (fun y ↦ (f y : ℂ)) =
      fun y ↦ ((iteratedDeriv n f y : ℝ) : ℂ) from funext ih, deriv_ofReal_comp']

/-! ### Two-Sided Riemann–Liouville Coefficient and Interval Operator -/

/-- Riesz Riemann–Liouville normalization coefficient
$c_\alpha = (2 \cos(\alpha \pi / 2))^{-1}$ (`ex_article.tex`, line 632). -/
def rieszRLCoeff (α : ℝ) : ℝ := (2 * Real.cos (α * Real.pi / 2))⁻¹

lemma rieszRLCoeff_def (α : ℝ) :
    rieszRLCoeff α = (2 * Real.cos (α * Real.pi / 2))⁻¹ := by rfl

/-- On $\alpha \in (1, 2)$, $\alpha \pi / 2 \in (\pi / 2, \pi)$, so `rieszRLCoeff α < 0`. -/
theorem rieszRLCoeff_neg_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo 1 2) : rieszRLCoeff α < 0 := by
  rw [rieszRLCoeff_def, inv_lt_zero]
  have hcos : Real.cos (α * Real.pi / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [hα.1, Real.pi_pos])
      (by nlinarith [hα.2, Real.pi_pos])
  linarith

/-- Two-sided interval Riemann–Liouville Riesz fractional derivative
$-c_\alpha (D_{a^+}^{n, \alpha} u + D_{b^-}^{n, \alpha} u)(x)$ with $n = \lfloor \alpha \rfloor + 1$
(`\label{defRiesz}`, `ex_article.tex`, lines 630, 637–642). -/
def rieszIntervalRL (α a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -rieszRLCoeff α *
    (riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α a u x +
      riemannLiouvilleDerivRightOrder (⌊α⌋₊ + 1) α b u x)

lemma rieszIntervalRL_def (α a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    rieszIntervalRL α a b u x =
      -rieszRLCoeff α *
        (riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α a u x +
          riemannLiouvilleDerivRightOrder (⌊α⌋₊ + 1) α b u x) := by rfl

/-! ### Whole-Line Weyl Operators, Support Bridges, and Fourier Multipliers -/

/-- Whole-line left-sided Weyl–Riemann–Liouville fractional derivative $(D_+^\alpha f)(x)$ built on
`MeasureTheory.weylComplexDifferintegral`. -/
def weylLeftDeriv (α : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  weylComplexDifferintegral (α : ℂ) f x

lemma weylLeftDeriv_def (α : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    weylLeftDeriv α f x = weylComplexDifferintegral (α : ℂ) f x := by rfl

/-- Whole-line right-sided Weyl–Riemann–Liouville fractional derivative $(D_-^\alpha f)(x) =
(D_+^\alpha (f \circ \mathrm{neg}))(-x)$ built on `MeasureTheory.weylComplexDifferintegral`. -/
def weylRightDeriv (α : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x)

lemma weylRightDeriv_def (α : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    weylRightDeriv α f x = weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x) := by rfl

/-- When $u$ vanishes on $(-\infty, a]$, the left-sided interval Riemann–Liouville derivative
`riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α a u x` coincides at $x > a$ with the whole-line operator
`weylLeftDeriv α`. -/
theorem riemannLiouvilleDerivOrder_eq_weylLeftDeriv_of_support {α a x : ℝ} (hα : 0 ≤ α)
    (hax : a < x) {u : ℝ → ℝ} (hsupp : ∀ y ≤ a, u y = 0) :
    ((riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α a u x : ℝ) : ℂ) =
      weylLeftDeriv α (fun z ↦ (u z : ℂ)) x := by
  let n : ℕ := ⌊α⌋₊ + 1
  have hre : 0 ≤ (α : ℂ).re := by simpa using hα
  rw [riemannLiouvilleDerivOrder_def, ← iteratedDeriv_ofReal_comp', weylLeftDeriv_def,
    weylComplexDifferintegral_of_re_nonneg hre]
  simp only [Complex.ofReal_re]
  refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
  filter_upwards [Ioi_mem_nhds hax] with y (hy : a < y)
  rw [riemannLiouvilleIntegral_def, ← integral_complex_ofReal, weylComplexIntegral_eq_integral_Iio,
    show -((α : ℂ) - ((n : ℕ) : ℂ)) = (((n : ℝ) - α : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, ← integral_const_mul,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Iio]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ Ioo a y
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz.2]
    have hyz : 0 ≤ y - z := (sub_pos.mpr hz.2).le
    rw [show (((n : ℝ) - α : ℝ) : ℂ) - 1 = (((n : ℝ) - α - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hyz]
    dsimp only [n]
    simp only [smul_eq_mul, div_eq_mul_inv]
    push_cast; ring
  · rw [Set.indicator_of_notMem hz]
    by_cases hzy : z < y
    · have hza : z ≤ a := not_lt.mp fun haz ↦ hz ⟨haz, hzy⟩
      rw [Set.indicator_of_mem hzy, hsupp z hza]; simp
    · rw [Set.indicator_of_notMem hzy]

/-- When $u$ vanishes on $[b, \infty)$, the right-sided interval Riemann–Liouville derivative
`riemannLiouvilleDerivRightOrder (⌊α⌋₊ + 1) α b u x` coincides at $x < b$ with the whole-line
operator `weylRightDeriv α`. -/
theorem riemannLiouvilleDerivRightOrder_eq_weylRightDeriv_of_support {α b x : ℝ} (hα : 0 ≤ α)
    (hxb : x < b) {u : ℝ → ℝ} (hsupp : ∀ y ≥ b, u y = 0) :
    ((riemannLiouvilleDerivRightOrder (⌊α⌋₊ + 1) α b u x : ℝ) : ℂ) =
      weylRightDeriv α (fun z ↦ (u z : ℂ)) x := by
  rw [riemannLiouvilleDerivRightOrder_eq_left_comp_sub (⌊α⌋₊ + 1) α (-b) b u x]
  simp only [neg_add_cancel, zero_sub]
  exact riemannLiouvilleDerivOrder_eq_weylLeftDeriv_of_support hα (neg_lt_neg hxb)
    fun y hy ↦ hsupp (-y) (by linarith)

private lemma angularFourier_comp_neg (f : ℝ → ℂ) (k : ℝ) :
    angularFourier (fun x ↦ f (-x)) k = angularFourier f (-k) := by
  rw [angularFourier_def, angularFourier_def,
    ← integral_neg_eq_self
      (fun x : ℝ ↦ Complex.exp (-(Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ))) * f x) volume]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only
    congr 1; congr 1; push_cast; ring)

private lemma cpow_real_pos_mul_I {α r : ℝ} (hr : 0 < r) :
    ((r : ℂ) * Complex.I) ^ (α : ℂ) =
      ((r ^ α : ℝ) : ℂ) * Complex.exp (((α * Real.pi / 2 : ℝ) : ℂ) * Complex.I) ∧
    ((r : ℂ) * (-Complex.I)) ^ (α : ℂ) =
      ((r ^ α : ℝ) : ℂ) * Complex.exp (-(((α * Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hlog_pos : Complex.log ((r : ℂ) * Complex.I) =
      (Real.log r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re, abs_of_pos hr]
    · rw [Complex.log_im, Complex.arg_real_mul Complex.I hr, Complex.arg_I]
      simp
  have hlog_neg : Complex.log ((r : ℂ) * (-Complex.I)) =
      (Real.log r : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re, abs_of_pos hr]
    · rw [Complex.log_im, Complex.arg_real_mul (-Complex.I) hr, Complex.arg_neg_I]
      simp [sub_eq_add_neg]
  have hrpow : ((r ^ α : ℝ) : ℂ) = Complex.exp ((Real.log r : ℂ) * (α : ℂ)) := by
    rw [Real.rpow_def_of_pos hr, Complex.ofReal_exp, Complex.ofReal_mul]
  constructor
  · rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne Complex.I_ne_zero), hlog_pos,
      add_mul, Complex.exp_add, hrpow]
    congr 2; push_cast; ring
  · rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne (neg_ne_zero.mpr Complex.I_ne_zero)),
      hlog_neg, sub_mul, sub_eq_add_neg, Complex.exp_add, hrpow]
    congr 2; push_cast; ring

private lemma cpow_I_mul_add_neg_I_mul {α : ℝ} (hα : 0 < α) (k : ℝ) :
    (Complex.I * (k : ℂ)) ^ (α : ℂ) + (-Complex.I * (k : ℂ)) ^ (α : ℂ) =
      2 * (Real.cos (α * Real.pi / 2) : ℂ) * ((|k| ^ α : ℝ) : ℂ) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hnk : 0 < -k := neg_pos.mpr hk
    obtain ⟨h1, h2⟩ := cpow_real_pos_mul_I (α := α) hnk
    rw [abs_of_neg hk,
      show Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
      show -Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * Complex.I by push_cast; ring,
      h2, h1, Complex.ofReal_cos, Complex.cos, neg_mul]
    ring
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα.ne'), Real.zero_rpow hα.ne']
  · obtain ⟨h1, h2⟩ := cpow_real_pos_mul_I (α := α) hk
    rw [abs_of_pos hk, mul_comm Complex.I (k : ℂ),
      show -Complex.I * (k : ℂ) = (k : ℂ) * (-Complex.I) by ring,
      h1, h2, Complex.ofReal_cos, Complex.cos, neg_mul]
    ring

/-- Whole-line angular Fourier multiplier for the two-sided Weyl Riesz operator on integrable
signals: for $\alpha > 0$ with $\cos(\alpha \pi / 2) \ne 0$,
$\mathcal{F}[-c_\alpha (D_+^\alpha f + D_-^\alpha f)](k) = -|k|^\alpha \mathcal{F}[f](k)$. -/
theorem angularFourier_rieszWeyl_of_integrable {α : ℝ} (hα : 0 < α)
    (hcos : Real.cos (α * Real.pi / 2) ≠ 0) {f : ℝ → ℂ} (hf : Integrable f volume)
    (hcd_L : ContDiff ℝ (⌊α⌋₊ + 1) (weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) f))
    (hint_L : Integrable (weylLeftDeriv α f) volume)
    (hcd_R : ContDiff ℝ (⌊α⌋₊ + 1)
      (weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ f (-y))))
    (hint_R : Integrable (weylLeftDeriv α (fun y ↦ f (-y))) volume) (k : ℝ) :
    angularFourier (fun x ↦ -(rieszRLCoeff α : ℂ) * (weylLeftDeriv α f x + weylRightDeriv α f x))
      k = -((|k| ^ α : ℝ) : ℂ) * angularFourier f k := by
  have hre : 0 ≤ (α : ℂ).re := by simpa using hα.le
  have hcd_L' : ContDiff ℝ (⌊(α : ℂ).re⌋₊ + 1)
      (weylComplexIntegral ((α : ℂ) - ((⌊(α : ℂ).re⌋₊ + 1 : ℕ) : ℂ)) f) := by
    simpa using hcd_L
  have hcd_R' : ContDiff ℝ (⌊(α : ℂ).re⌋₊ + 1)
      (weylComplexIntegral ((α : ℂ) - ((⌊(α : ℂ).re⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ f (-y))) := by
    simpa using hcd_R
  have hint_R_neg : Integrable (weylRightDeriv α f) volume :=
    hint_R.comp_neg
  have hlin : angularFourier
      (fun x ↦ -(rieszRLCoeff α : ℂ) * (weylLeftDeriv α f x + weylRightDeriv α f x)) k =
      -(rieszRLCoeff α : ℂ) *
        (angularFourier (weylLeftDeriv α f) k + angularFourier (weylRightDeriv α f) k) := by
    rw [angularFourier_def, angularFourier_def, angularFourier_def]
    have hFL : Integrable
        (fun x : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * weylLeftDeriv α f x)
        volume :=
      hint_L.norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hint_L.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, show -(Complex.I * (k : ℂ) * (x : ℂ)) =
            ((-(k * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul])
    have hFR : Integrable
        (fun x : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * weylRightDeriv α f x)
        volume :=
      hint_R_neg.norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hint_R_neg.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, show -(Complex.I * (k : ℂ) * (x : ℂ)) =
            ((-(k * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul])
    have hrew : (fun x : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
        (-(rieszRLCoeff α : ℂ) * (weylLeftDeriv α f x + weylRightDeriv α f x))) =
        fun x : ℝ ↦ -(rieszRLCoeff α : ℂ) *
          (Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * weylLeftDeriv α f x +
            Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * weylRightDeriv α f x) := by
      ext x; ring
    rw [hrew, integral_const_mul, integral_add hFL hFR]
  have hL_eq : angularFourier (weylLeftDeriv α f) k =
      (Complex.I * (k : ℂ)) ^ (α : ℂ) * angularFourier f k := by
    rw [show weylLeftDeriv α f = weylComplexDifferintegral (α : ℂ) f from rfl]
    exact angularFourier_weyl_multiplier_of_integrable_of_re_nonneg hre hf hcd_L' hint_L k
  have hR_eq : angularFourier (weylRightDeriv α f) k =
      (-Complex.I * (k : ℂ)) ^ (α : ℂ) * angularFourier f k := by
    have h1 : weylRightDeriv α f =
        fun x ↦ weylComplexDifferintegral (α : ℂ) (fun y ↦ f (-y)) (-x) := rfl
    rw [h1, angularFourier_comp_neg,
      angularFourier_weyl_multiplier_of_integrable_of_re_nonneg hre hf.comp_neg hcd_R' hint_R (-k),
      angularFourier_comp_neg, neg_neg, Complex.ofReal_neg, mul_neg, neg_mul]
  rw [hlin, hL_eq, hR_eq, ← add_mul, cpow_I_mul_add_neg_I_mul hα k, rieszRLCoeff_def,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hcosC : (Real.cos (α * Real.pi / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  field_simp [hcosC]

/-- Schwartz-class specialization of `angularFourier_rieszWeyl_of_integrable`. -/
theorem angularFourier_rieszWeyl_schwartz {α : ℝ} (hα : 0 < α)
    (hcos : Real.cos (α * Real.pi / 2) ≠ 0) {φ : 𝓢(ℝ, ℂ)}
    (hint_L : Integrable (weylLeftDeriv α φ) volume)
    (hint_R : Integrable (weylLeftDeriv α (fun y ↦ φ (-y))) volume) (k : ℝ) :
    angularFourier (fun x ↦ -(rieszRLCoeff α : ℂ) * (weylLeftDeriv α φ x + weylRightDeriv α φ x))
      k = -((|k| ^ α : ℝ) : ℂ) * angularFourier (φ : ℝ → ℂ) k := by
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ
    ((-ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)
    (AntilipschitzWith.of_le_mul_dist (K := 1) fun x y ↦ by simp) φ
  have hψ_coe : (ψ : ℝ → ℂ) = fun y ↦ φ (-y) := by
    ext y; simp [ψ]
  have hre_lt : ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)).re < 0 := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]
    linarith [Nat.lt_floor_add_one α]
  have hcd_L : ContDiff ℝ (⌊α⌋₊ + 1)
      (weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) (φ : ℝ → ℂ)) :=
    (contDiff_weylComplexIntegral_schwartz hre_lt φ).of_le (by simp)
  have hcd_R : ContDiff ℝ (⌊α⌋₊ + 1)
      (weylComplexIntegral ((α : ℂ) - ((⌊α⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ φ (-y))) := by
    rw [← hψ_coe]
    exact (contDiff_weylComplexIntegral_schwartz hre_lt ψ).of_le (by simp)
  exact angularFourier_rieszWeyl_of_integrable hα hcos φ.integrable hcd_L hint_L hcd_R hint_R k

/-! ### Combined-Kernel Identity on $(a, b)$ for $\alpha \in (1, 2)$ and Sign Erratum -/

private lemma iteratedDerivWithin_congr_set_pt' {f : ℝ → ℝ} {s t : Set ℝ} {x : ℝ} {n : ℕ}
    (h : s =ᶠ[𝓝 x] t) : iteratedDerivWithin n f s x = iteratedDerivWithin n f t x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_congr_set h n]

private lemma contDiffAt_two_riemannLiouvilleIntegral_of_contDiffOn {α a b x : ℝ} {u : ℝ → ℝ}
    (hα : α ∈ Ioo 1 2) (hx : x ∈ Ioo a b) (hu : ContDiffOn ℝ 2 u (Icc a b)) :
    ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) a u) x := by
  have hab : a < b := hx.1.trans hx.2
  have h2α : 0 < 2 - α := sub_pos.mpr hα.2
  let g : ℝ → ℝ := iteratedDerivWithin 2 u (Icc a b)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hu.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have htaylor : ∀ t ∈ Ioo a b, u t = u a + (t - a) * derivWithin u (Icc a b) a +
      riemannLiouvilleIntegral 2 a g t := fun t ht ↦ by
    have htay := taylor_integral_remainder
      (by rw [uIcc_of_le ht.1.le]; exact hu.mono (Icc_subset_Icc_right ht.2.le) :
        ContDiffOn ℝ (1 + 1 : ℕ) u (uIcc a t))
    rw [uIcc_of_le ht.1.le, taylor_within_apply] at htay
    have hset_a : Icc a t =ᶠ[𝓝 a] Icc a b := by
      filter_upwards [Iio_mem_nhds ht.1] with s hs
      exact ⟨fun h ↦ ⟨h.1, h.2.trans ht.2.le⟩, fun h ↦ ⟨h.1, (mem_Iio.mp hs).le⟩⟩
    have hsum : (∑ k ∈ Finset.range 2,
          ((k.factorial : ℝ)⁻¹ * (t - a) ^ k) • iteratedDerivWithin k u (Icc a t) a) =
        u a + (t - a) * derivWithin u (Icc a b) a := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [iteratedDerivWithin_congr_set_pt' hset_a, iteratedDerivWithin_congr_set_pt' hset_a,
        iteratedDerivWithin_zero, iteratedDerivWithin_one]
      simp [smul_eq_mul]
    have hrem : (∫ s in a..t, ((t - s) ^ 1 / ((1 : ℕ).factorial : ℝ)) •
          iteratedDerivWithin 2 u (Icc a t) s) = riemannLiouvilleIntegral 2 a g t := by
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hset_s : Icc a t =ᶠ[𝓝 s] Icc a b := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with w hw
        exact ⟨fun h ↦ ⟨h.1, h.2.trans ht.2.le⟩, fun h ↦ ⟨h.1, hw.2.le⟩⟩
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, pow_one,
        show Real.Gamma 2 = 1 by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
            mul_one],
        Nat.factorial_one, Nat.cast_one, iteratedDerivWithin_congr_set_pt' hset_s]
    rw [hsum, hrem] at htay
    linarith
  let f₀ : ℝ → ℝ := fun t ↦ u a * (t - a) ^ (0 : ℝ)
  let f₁ : ℝ → ℝ := fun t ↦ derivWithin u (Icc a b) a * (t - a) ^ (1 : ℝ)
  let rem : ℝ → ℝ := riemannLiouvilleIntegral 2 a (riemannLiouvilleIntegral (2 - α) a g)
  have hev : riemannLiouvilleIntegral (2 - α) a u =ᶠ[𝓝 x]
      fun y ↦ (riemannLiouvilleIntegral (2 - α) a f₀ y +
        riemannLiouvilleIntegral (2 - α) a f₁ y) + rem y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hcongr : riemannLiouvilleIntegral (2 - α) a u y =
        riemannLiouvilleIntegral (2 - α) a ((f₀ + f₁) + riemannLiouvilleIntegral 2 a g) y :=
      riemannLiouvilleIntegral_congr fun t ht ↦ by
        simp only [f₀, f₁, Pi.add_apply, Real.rpow_zero, Real.rpow_one, mul_one]
        rw [htaylor t ⟨ht.1, ht.2.trans hy.2⟩]; ring
    have hf₀_int : RiemannLiouvilleIntegrable (2 - α) a f₀ y := by
      refine ContinuousOn.riemannLiouvilleIntegrable h2α ?_
      exact (continuousOn_const (s := Icc a y) (c := u a)).congr fun t _ ↦ by simp [f₀]
    have hf₁_int : RiemannLiouvilleIntegrable (2 - α) a f₁ y := by
      refine ContinuousOn.riemannLiouvilleIntegrable h2α ?_
      exact ((continuousOn_const (s := Icc a y) (c := derivWithin u (Icc a b) a)).mul
        ((continuous_id'.continuousOn (s := Icc a y)).sub
          (continuousOn_const (s := Icc a y) (c := a)))).congr
        fun t _ ↦ by simp [f₁]
    have hrem_int : RiemannLiouvilleIntegrable (2 - α) a (riemannLiouvilleIntegral 2 a g) y :=
      ContinuousOn.riemannLiouvilleIntegrable h2α
        ((continuousOn_riemannLiouvilleIntegral (by norm_num) hab.le hg_cont).mono
          (Icc_subset_Icc_right hy.2.le))
    rw [hcongr, riemannLiouvilleIntegral_add (hf₀_int.add hf₁_int) hrem_int,
      riemannLiouvilleIntegral_add hf₀_int hf₁_int,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral h2α (by norm_num) hg_cont
        (Ioo_subset_Icc_self hy),
      add_comm (2 - α) 2,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral (by norm_num) h2α hg_cont
        (Ioo_subset_Icc_self hy)]
  have hcd₀ : ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) a f₀) x := by
    rw [show riemannLiouvilleIntegral (2 - α) a f₀ =
        u a • riemannLiouvilleIntegral (2 - α) a (fun t ↦ (t - a) ^ (0 : ℝ)) from
      funext (riemannLiouvilleIntegral_const_smul (2 - α) a (u a) _)]
    exact (contDiffAt_riemannLiouvilleIntegral_sub_rpow (m := 2) (β := 0) h2α (by norm_num)
      hx.1).const_smul (u a)
  have hcd₁ : ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) a f₁) x := by
    rw [show riemannLiouvilleIntegral (2 - α) a f₁ =
        derivWithin u (Icc a b) a •
          riemannLiouvilleIntegral (2 - α) a (fun t ↦ (t - a) ^ (1 : ℝ)) from
      funext (riemannLiouvilleIntegral_const_smul (2 - α) a _ _)]
    exact (contDiffAt_riemannLiouvilleIntegral_sub_rpow (m := 2) (β := 1) h2α (by norm_num)
      hx.1).const_smul (derivWithin u (Icc a b) a)
  have hcd_rem : ContDiffAt ℝ 2 rem x :=
    ((contDiffOn_riemannLiouvilleIntegral_nat (n := 2) (by norm_num)
      (continuousOn_riemannLiouvilleIntegral h2α hab.le hg_cont)).contDiffAt
      (Ioo_mem_nhds hx.1 hx.2))
  exact ((hcd₀.add hcd₁).add hcd_rem).congr_of_eventuallyEq hev

/-- **Combined two-sided Riemann–Liouville representation on $(a, b)$** (repairing the missing
minus sign at `ex_article.tex` line 645): for $\alpha \in (1, 2)$, $x \in (a, b)$, and
$u \in C^2([a, b])$,
`rieszIntervalRL α a b u x = -(rieszRLCoeff α / Real.Gamma (2 - α)) *`
`iteratedDeriv 2 (fun y ↦ ∫ t in Ioo a b, u t / |y - t| ^ (α - 1)) x`. -/
theorem rieszIntervalRL_eq_neg_iteratedDeriv_two_abs_integral {α a b x : ℝ} (hα : α ∈ Ioo 1 2)
    (hx : x ∈ Ioo a b) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Icc a b)) :
    rieszIntervalRL α a b u x =
      -(rieszRLCoeff α / Real.Gamma (2 - α)) *
        iteratedDeriv 2 (fun y ↦ ∫ t in Ioo a b, u t / |y - t| ^ (α - 1)) x := by
  have hfloor : ⌊α⌋₊ = 1 :=
    (Nat.floor_eq_iff (by linarith [hα.1])).mpr
      ⟨by norm_num; exact hα.1.le, by norm_num; exact hα.2⟩
  have h2α : 0 < 2 - α := sub_pos.mpr hα.2
  have hG : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos h2α).ne'
  have hcd_L : ContDiffAt ℝ 2 (riemannLiouvilleIntegral (2 - α) a u) x :=
    contDiffAt_two_riemannLiouvilleIntegral_of_contDiffOn hα hx hu
  have hcd_R : ContDiffAt ℝ 2 (riemannLiouvilleIntegralRight (2 - α) b u) x := by
    have hrefl_u : ContDiffOn ℝ 2 (fun s ↦ u (a + b - s)) (Icc a b) :=
      hu.comp (contDiff_const.sub contDiff_id).contDiffOn
        fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hcd_sub := contDiffAt_two_riemannLiouvilleIntegral_of_contDiffOn (x := a + b - x) hα
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ hrefl_u
    rw [show riemannLiouvilleIntegralRight (2 - α) b u =
        fun y ↦ riemannLiouvilleIntegral (2 - α) a (fun s ↦ u (a + b - s)) (a + b - y) from
      funext (riemannLiouvilleIntegralRight_eq_left_comp_sub (2 - α) a b u)]
    exact hcd_sub.comp x ((contDiff_const.sub contDiff_id).contDiffAt)
  have hsum_eq : ∀ y ∈ Ioo a b,
      riemannLiouvilleIntegral (2 - α) a u y + riemannLiouvilleIntegralRight (2 - α) b u y =
        (Real.Gamma (2 - α))⁻¹ * ∫ t in Ioo a b, u t / |y - t| ^ (α - 1) := fun y hy ↦ by
    have hu_cont : ContinuousOn u (Icc a b) := hu.continuousOn
    have hint_L : RiemannLiouvilleIntegrable (2 - α) a u y :=
      ContinuousOn.riemannLiouvilleIntegrable h2α (hu_cont.mono (Icc_subset_Icc_right hy.2.le))
    have hint_R : RiemannLiouvilleIntegrableRight (2 - α) b u y := by
      rw [riemannLiouvilleIntegrableRight_iff_left_comp_sub (2 - α) a b u y]
      have hcomp_c : ContinuousOn (fun s ↦ u (a + b - s)) (Icc a b) :=
        hu_cont.comp (continuous_const.sub continuous_id').continuousOn
          fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact ContinuousOn.riemannLiouvilleIntegrable h2α
        (hcomp_c.mono (Icc_subset_Icc_right (by linarith [hy.1])))
    let K : ℝ → ℝ := fun t ↦ u t / |y - t| ^ (α - 1)
    have hK_L : EqOn (fun t ↦ ((y - t) ^ ((2 - α) - 1) / Real.Gamma (2 - α)) • u t)
        (fun t ↦ (Real.Gamma (2 - α))⁻¹ * K t) (Ioo a y) := fun t ht ↦ by
      have hyt : 0 < y - t := sub_pos.mpr ht.2
      dsimp only [K, smul_eq_mul]
      rw [abs_of_pos hyt, show (2 - α) - 1 = -(α - 1) by ring, Real.rpow_neg hyt.le]
      ring
    have hK_R : EqOn (fun t ↦ ((t - y) ^ ((2 - α) - 1) / Real.Gamma (2 - α)) • u t)
        (fun t ↦ (Real.Gamma (2 - α))⁻¹ * K t) (Ioo y b) := fun t ht ↦ by
      have hty : 0 < t - y := sub_pos.mpr ht.1
      dsimp only [K, smul_eq_mul]
      rw [abs_sub_comm, abs_of_pos hty, show (2 - α) - 1 = -(α - 1) by ring, Real.rpow_neg hty.le]
      ring
    have hKL_int : IntegrableOn K (Ioo a y) volume := by
      have h1 := (riemannLiouvilleIntegrable_iff.mp hint_L).congr_fun hK_L measurableSet_Ioo
      exact IntegrableOn.congr_fun (h1.const_mul (Real.Gamma (2 - α)))
        (fun t _ ↦ mul_inv_cancel_left₀ hG (K t)) measurableSet_Ioo
    have hKR_int : IntegrableOn K (Ioo y b) volume := by
      have h1 := (riemannLiouvilleIntegrableRight_iff.mp hint_R).congr_fun hK_R measurableSet_Ioo
      exact IntegrableOn.congr_fun (h1.const_mul (Real.Gamma (2 - α)))
        (fun t _ ↦ mul_inv_cancel_left₀ hG (K t)) measurableSet_Ioo
    have hdisj : Disjoint (Ioc a y) (Ioc y b) :=
      Set.disjoint_iff.mpr fun t ht ↦ lt_irrefl t (ht.1.2.trans_lt ht.2.1)
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegralRight_def,
      setIntegral_congr_fun measurableSet_Ioo hK_L, setIntegral_congr_fun measurableSet_Ioo hK_R,
      integral_const_mul, integral_const_mul, ← mul_add]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo,
      ← setIntegral_union hdisj measurableSet_Ioc
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hKL_int)
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hKR_int),
      Ioc_union_Ioc_eq_Ioc hy.1.le hy.2.le]
  rw [rieszIntervalRL_def, hfloor]
  change -rieszRLCoeff α *
      (riemannLiouvilleDerivOrder 2 α a u x + riemannLiouvilleDerivRightOrder 2 α b u x) = _
  rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivRightOrder_def,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul]
  simp only [Nat.cast_ofNat]
  rw [← iteratedDeriv_add hcd_L hcd_R]
  have hev : (riemannLiouvilleIntegral (2 - α) a u + riemannLiouvilleIntegralRight (2 - α) b u)
      =ᶠ[𝓝 x] fun y ↦ (Real.Gamma (2 - α))⁻¹ * ∫ t in Ioo a b, u t / |y - t| ^ (α - 1) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hsum_eq y hy
  rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const_mul_field]
  ring

/-- **Counterexample to the unsigned prefactor $+c_\alpha / \Gamma(2 - \alpha)$** printed at
`ex_article.tex` line 645: on $[a, b] = [-1, 1]$ with $\alpha = 3 / 2 \in (1, 2)$, constant smooth
function $u \equiv 1$, and interior point $x = 0 \in (-1, 1)$, `rieszIntervalRL` is strictly
nonzero and therefore disagrees with `+(rieszRLCoeff α / Real.Gamma (2 - α)) * iteratedDeriv 2 ...`.
-/
theorem rieszIntervalRL_ne_pos_iteratedDeriv_two_abs_integral :
    rieszIntervalRL (3 / 2) (-1) 1 (fun _ ↦ 1) 0 ≠
      (rieszRLCoeff (3 / 2) / Real.Gamma (2 - 3 / 2)) *
        iteratedDeriv 2
          (fun y ↦ ∫ t in Ioo (-1 : ℝ) 1, (1 : ℝ) / |y - t| ^ ((3 / 2 : ℝ) - 1)) 0 := by
  have hα : (3 / 2 : ℝ) ∈ Ioo 1 2 := ⟨by norm_num, by norm_num⟩
  have hx : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hneg := rieszIntervalRL_eq_neg_iteratedDeriv_two_abs_integral hα hx
    (contDiff_const.contDiffOn : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-1) 1))
  have hfloor : ⌊(3 / 2 : ℝ)⌋₊ = 1 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hL : riemannLiouvilleDerivOrder 2 (3 / 2) (-1) (fun _ : ℝ ↦ (1 : ℝ)) 0 =
      (Real.Gamma (-1 / 2))⁻¹ := by
    have hpow := riemannLiouvilleDerivOrder_sub_pow (n := 2) 0 (ν := 3 / 2) (a := -1) (x := 0)
      (by norm_num) (by norm_num) (by norm_num)
    simpa [show (1 : ℝ) - 3 / 2 = -1 / 2 by norm_num] using hpow
  have hR : riemannLiouvilleDerivRightOrder 2 (3 / 2) 1 (fun _ : ℝ ↦ (1 : ℝ)) 0 =
      (Real.Gamma (-1 / 2))⁻¹ := by
    rw [riemannLiouvilleDerivRightOrder_eq_left_comp_sub 2 (3 / 2) (-1) 1 (fun _ : ℝ ↦ (1 : ℝ)) 0]
    simpa using hL
  have hG_neg : Real.Gamma (-1 / 2) < 0 := by
    have h12 : Real.Gamma (1 / 2) = (-1 / 2) * Real.Gamma (-1 / 2) := by
      simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
        (Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0))
    have hpos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    nlinarith
  have hval : rieszIntervalRL (3 / 2) (-1) 1 (fun _ ↦ 1) 0 =
      -rieszRLCoeff (3 / 2) * (2 * (Real.Gamma (-1 / 2))⁻¹) := by
    rw [rieszIntervalRL_def, hfloor]
    change -rieszRLCoeff (3 / 2) *
      (riemannLiouvilleDerivOrder 2 (3 / 2) (-1) (fun _ ↦ 1) 0 +
        riemannLiouvilleDerivRightOrder 2 (3 / 2) 1 (fun _ ↦ 1) 0) = _
    rw [hL, hR]; ring
  have hne0 : rieszIntervalRL (3 / 2) (-1) 1 (fun _ ↦ 1) 0 ≠ 0 := by
    rw [hval]
    exact mul_ne_zero (neg_ne_zero.mpr (rieszRLCoeff_neg_of_mem_Ioo hα).ne)
      (mul_ne_zero two_ne_zero (inv_ne_zero hG_neg.ne))
  intro hpos
  exact hne0 (by linarith [hneg, hpos])

end Papers.arxiv_2503_13096
