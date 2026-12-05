module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong, "A
   Unifying Integral Representation of the Gamma Function and Its Reciprocal", arXiv:2506.12112,
   https://arxiv.org/abs/2506.12112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import PaperLib.Analysis.SpecialFunctions.ExpPolyBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Basic Properties of the Hansen–Tong Integral Representation

This module defines the vertical-line contour integrals $G_\sigma(z)$ and $\tilde{G}_\sigma(y)$
and the formal differentiated integral $G'_\sigma(z)$ along $w = \sigma + i t$ for $\sigma > 0$,
establishes branch-cut identities for $\log(w^2)$ in the open right half-plane, proves absolute
integrability on $\mathbb{R}$ for all complex parameters, establishes independence of $\sigma > 0$
by Cauchy's integral theorem on vertical strips, and proves entire complex differentiability of
$G_\sigma$ and $\tilde{G}_\sigma$ via differentiation under the integral sign.

## Main declarations

* `Papers.arxiv_2506_12112.G`, `G_def`: the integral
  $G_\sigma(z) = \int_{-\infty}^{\infty} (\sigma + i t)^{1 - 2z} e^{(\sigma + i t)^2}\,\mathrm{d}t$.
* `Papers.arxiv_2506_12112.Gtilde`, `Gtilde_def`: the shifted-parameter integral
  $\tilde{G}_\sigma(y) =
  \int_{-\infty}^{\infty} (\sigma + i t)^{-y} e^{(\sigma + i t)^2}\,\mathrm{d}t$.
* `Papers.arxiv_2506_12112.Gtilde_eq_G`, `G_eq_Gtilde`: algebraic parameter conversion between
  $\tilde{G}_\sigma$ and $G_\sigma$.
* `Papers.arxiv_2506_12112.GDeriv`, `GDeriv_def`: the differentiated integral
  $G'_\sigma(z) = -\int_{-\infty}^{\infty} (\sigma + i t)^{1 - 2z} e^{(\sigma + i t)^2}
  \log\bigl((\sigma + i t)^2\bigr)\,\mathrm{d}t$.
* `Papers.arxiv_2506_12112.log_sq_eq_two_mul_log_of_re_pos`,
  `exp_sub_half_log_sq_eq_exp_div_of_re_pos`: principal-branch identities on
  $\{\mathrm{Re}(w) > 0\}$.
* `Papers.arxiv_2506_12112.integrable_Gtilde_integrand`, `integrable_G_integrand`,
  `integrable_GDeriv_integrand`: global Lebesgue integrability on $\mathbb{R}$ for $\sigma > 0$.
* `Papers.arxiv_2506_12112.G_sigma_indep`, `Gtilde_sigma_indep`: independence of the abscissa
  $\sigma > 0$.
* `Papers.arxiv_2506_12112.hasDerivAt_G`, `differentiable_G`, `differentiable_Gtilde`: complex
  derivative formula $G'_\sigma$ and entire holomorphy of $G_\sigma$ and $\tilde{G}_\sigma$.

## Source correspondence

* `RecipGamma.tex`:
  - `\label{Theorem:NewRecipGammaIntegralExp}`: definitions `G`, `Gtilde`, well-definedness
    (`integrable_G_integrand`, `integrable_Gtilde_integrand`), $\sigma$-independence
    (`G_sigma_indep`, `Gtilde_sigma_indep`), and parameter relation (`Gtilde_eq_G`, `G_eq_Gtilde`).
  - Section 2.1 (Digamma function and the Euler–Mascheroni constant): definition `GDeriv`,
    integrability `integrable_GDeriv_integrand`, derivative identity `hasDerivAt_G`, entire
    differentiability (`differentiable_G`, `differentiable_Gtilde`), and principal-branch
    rewriting `exp_sub_half_log_sq_eq_exp_div_of_re_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_12112

open Complex Filter MeasureTheory
open scoped Real Topology

/-- Vertical-line integral representation of the reciprocal gamma function up to a factor of
$\pi$, defined along the line $\mathrm{Re}(w) = \sigma$ by
$G_\sigma(z) =
\int_{-\infty}^{\infty} (\sigma + i t)^{1 - 2z} e^{(\sigma + i t)^2}\,\mathrm{d}t$. -/
noncomputable def G (σ : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, ((σ : ℂ) + t * Complex.I) ^ (1 - 2 * z) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2)

/-- Unfolding identity for `G`. -/
theorem G_def (σ : ℝ) (z : ℂ) :
    G σ z =
      ∫ t : ℝ,
        ((σ : ℂ) + t * Complex.I) ^ (1 - 2 * z) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2) := by
  rfl

/-- Reparametrized vertical-line integral
$\tilde{G}_\sigma(y) =
\int_{-\infty}^{\infty} (\sigma + i t)^{-y} e^{(\sigma + i t)^2}\,\mathrm{d}t$
corresponding to $y = 2z - 1$. -/
noncomputable def Gtilde (σ : ℝ) (y : ℂ) : ℂ :=
  ∫ t : ℝ, ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2)

/-- Unfolding identity for `Gtilde`. -/
theorem Gtilde_def (σ : ℝ) (y : ℂ) :
    Gtilde σ y =
      ∫ t : ℝ, ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2) := by
  rfl

/-- Parameter conversion expressing $\tilde{G}_\sigma(y)$ in terms of $G_\sigma((y + 1) / 2)$. -/
theorem Gtilde_eq_G (σ : ℝ) (y : ℂ) : Gtilde σ y = G σ ((y + 1) / 2) := by
  rw [Gtilde_def, G_def]
  have hexp : 1 - 2 * ((y + 1) / 2) = -y := by ring
  simp_rw [hexp]

/-- Parameter conversion expressing $G_\sigma(z)$ in terms of $\tilde{G}_\sigma(2z - 1)$. -/
theorem G_eq_Gtilde (σ : ℝ) (z : ℂ) : G σ z = Gtilde σ (2 * z - 1) := by
  rw [G_def, Gtilde_def]
  have hexp : -(2 * z - 1) = 1 - 2 * z := by ring
  simp_rw [hexp]

/-- Formal derivative integral of $G_\sigma$ with respect to $z$, given by
$G'_\sigma(z) = -\int_{-\infty}^{\infty} (\sigma + i t)^{1 - 2z} e^{(\sigma + i t)^2}
\log\bigl((\sigma + i t)^2\bigr)\,\mathrm{d}t$. -/
noncomputable def GDeriv (σ : ℝ) (z : ℂ) : ℂ :=
  -∫ t : ℝ,
    ((σ : ℂ) + t * Complex.I) ^ (1 - 2 * z) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2) *
      Complex.log (((σ : ℂ) + t * Complex.I) ^ 2)

/-- Unfolding identity for `GDeriv`. -/
theorem GDeriv_def (σ : ℝ) (z : ℂ) :
    GDeriv σ z =
      -∫ t : ℝ,
        ((σ : ℂ) + t * Complex.I) ^ (1 - 2 * z) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2) *
          Complex.log (((σ : ℂ) + t * Complex.I) ^ 2) := by
  rfl

/-- In the open right half-plane $\mathrm{Re}(w) > 0$, the principal complex logarithm satisfies
$\log(w^2) = 2 \log w$. -/
theorem log_sq_eq_two_mul_log_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Complex.log (w ^ 2) = 2 * Complex.log w := by
  have hw_ne : w ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hw
    exact lt_irrefl 0 hw
  have harg : |w.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have harg_lt : -(π / 2) < w.arg ∧ w.arg < π / 2 := abs_lt.mp harg
  have him_gt : -π < (2 * Complex.log w).im := by
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
      Complex.log_im]
    linarith
  have him_le : (2 * Complex.log w).im ≤ π := by
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
      Complex.log_im]
    linarith
  have hexp : Complex.exp (2 * Complex.log w) = w ^ 2 := by
    rw [two_mul, Complex.exp_add, Complex.exp_log hw_ne, sq]
  rw [← hexp, Complex.log_exp him_gt him_le]

/-- In the open right half-plane $\mathrm{Re}(w) > 0$,
$\exp\bigl(w^2 - \frac{1}{2}\log(w^2)\bigr) = \frac{e^{w^2}}{w}$. -/
theorem exp_sub_half_log_sq_eq_exp_div_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Complex.exp (w ^ 2 - (1 / 2 : ℂ) * Complex.log (w ^ 2)) = Complex.exp (w ^ 2) / w := by
  have hw_ne : w ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hw
    exact lt_irrefl 0 hw
  rw [log_sq_eq_two_mul_log_of_re_pos hw]
  have hhalf : (1 / 2 : ℂ) * (2 * Complex.log w) = Complex.log w := by ring
  rw [hhalf, Complex.exp_sub, Complex.exp_log hw_ne]

private lemma add_mul_I_re {σ t : ℝ} : ((σ : ℂ) + t * Complex.I).re = σ := by
  simp

private lemma add_mul_I_im {σ t : ℝ} : ((σ : ℂ) + t * Complex.I).im = t := by
  simp

private lemma add_mul_I_mem_slitPlane {σ t : ℝ} (hσ : 0 < σ) :
    (σ : ℂ) + t * Complex.I ∈ Complex.slitPlane :=
  Or.inl (by simp [hσ])

private lemma norm_exp_sq_le {w : ℂ} {σ₂ : ℝ} (hw_nonneg : 0 ≤ w.re) (hw_le : w.re ≤ σ₂) :
    ‖Complex.exp (w ^ 2)‖ ≤ Real.exp (σ₂ ^ 2) * Real.exp (-(w.im ^ 2)) := by
  rw [Complex.norm_exp]
  have hre : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
    rw [sq, Complex.mul_re]
    ring
  have hsq : w.re ^ 2 ≤ σ₂ ^ 2 := pow_le_pow_left₀ hw_nonneg hw_le 2
  rw [hre, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma one_add_abs_rpow_mul_exp_neg_half_sq_le {K : ℝ} (hK : 0 < K) (t : ℝ) :
    (1 + |t|) ^ K * Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤
      Real.exp (1 / 2) * (K / ((1 / 2 : ℝ) * Real.exp 1)) ^ (K / 2) := by
  have hsq : -(1 / 2 : ℝ) * t ^ 2 ≤ 1 / 2 + -(1 / 4 : ℝ) * (1 + |t|) ^ 2 := by
    nlinarith [sq_abs t, sq_nonneg (1 - |t|)]
  have hexp :
      Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤
        Real.exp (1 / 2) * Real.exp (-(1 / 4 : ℝ) * (1 + |t|) ^ (2 : ℝ)) := by
    rw [Real.rpow_two, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hsq
  have hpoly :
      (1 + |t|) ^ K * Real.exp (-(1 / 4 : ℝ) * (1 + |t|) ^ (2 : ℝ)) ≤
        (K / ((1 / 4 : ℝ) * 2 * Real.exp 1)) ^ (K / 2) :=
    Real.rpow_mul_exp_neg_mul_rpow_le (by norm_num) (by norm_num) hK (by positivity)
  have hconst : (K / ((1 / 4 : ℝ) * 2 * Real.exp 1)) ^ (K / 2) =
      (K / ((1 / 2 : ℝ) * Real.exp 1)) ^ (K / 2) := by
    norm_num
  calc
    (1 + |t|) ^ K * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
        ≤ (1 + |t|) ^ K * (Real.exp (1 / 2) * Real.exp (-(1 / 4 : ℝ) * (1 + |t|) ^ (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp (1 / 2) * ((1 + |t|) ^ K * Real.exp (-(1 / 4 : ℝ) * (1 + |t|) ^ (2 : ℝ))) := by
          ring
    _ ≤ Real.exp (1 / 2) * (K / ((1 / 2 : ℝ) * Real.exp 1)) ^ (K / 2) :=
          mul_le_mul_of_nonneg_left (hconst ▸ hpoly) (Real.exp_pos _).le

private lemma norm_cpow_le_of_re_bounds {σ₁ σ₂ L K M : ℝ} (hσ₁ : 0 < σ₁) (hL : L ≤ 0)
    (hK : 0 ≤ K) {w s : ℂ} (hw₁ : σ₁ ≤ w.re) (hw₂ : w.re ≤ σ₂)
    (hsL : L ≤ s.re) (hsK : s.re ≤ K) (hsM : |s.im| ≤ M) :
    ‖w ^ s‖ ≤ ((σ₁ ^ L + max σ₂ 1 ^ K) * Real.exp (π / 2 * M)) * (1 + |w.im|) ^ K := by
  have hw_re_pos : 0 < w.re := lt_of_lt_of_le hσ₁ hw₁
  have hw_ne : w ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hw_re_pos
    exact lt_irrefl 0 hw_re_pos
  rw [Complex.norm_cpow_of_ne_zero hw_ne s, div_eq_mul_inv, ← Real.exp_neg]
  have harg : |w.arg| ≤ π / 2 := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)).le
  have hexp_arg : Real.exp (-(w.arg * s.im)) ≤ Real.exp (π / 2 * M) := by
    refine Real.exp_le_exp.mpr ?_
    calc
      -(w.arg * s.im) ≤ |-(w.arg * s.im)| := le_abs_self _
      _ = |w.arg| * |s.im| := by rw [abs_neg, abs_mul]
      _ ≤ π / 2 * M := mul_le_mul harg hsM (abs_nonneg _) (by positivity)
  have hw_ge : σ₁ ≤ ‖w‖ := hw₁.trans (Complex.re_le_norm w)
  have hw_le_norm : ‖w‖ ≤ max σ₂ 1 * (1 + |w.im|) := by
    have hsplit : ‖w‖ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := by
      simpa only [Complex.re_add_im w] using norm_add_le (w.re : ℂ) ((w.im : ℂ) * Complex.I)
    have hnorm_sum : ‖w‖ ≤ σ₂ + |w.im| := by
      have hre : ‖(w.re : ℂ)‖ = w.re := by
        rw [Complex.norm_real, Real.norm_of_nonneg hw_re_pos.le]
      have him : ‖(w.im : ℂ) * Complex.I‖ = |w.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith
    have h1 : σ₂ ≤ max σ₂ 1 := le_max_left σ₂ 1
    have h2 : 1 ≤ max σ₂ 1 := le_max_right σ₂ 1
    nlinarith [abs_nonneg w.im]
  have hnorm_pow : ‖w‖ ^ s.re ≤ (σ₁ ^ L + max σ₂ 1 ^ K) * (1 + |w.im|) ^ K := by
    have hone_le_t : 1 ≤ (1 + |w.im|) ^ K :=
      Real.one_le_rpow (by linarith [abs_nonneg w.im]) hK
    rcases le_or_gt ‖w‖ 1 with hle1 | hgt1
    · have h1 : ‖w‖ ^ s.re ≤ ‖w‖ ^ L :=
        Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le hσ₁ hw_ge) hle1 hsL
      have h2 : ‖w‖ ^ L ≤ σ₁ ^ L := Real.rpow_le_rpow_of_nonpos hσ₁ hw_ge hL
      have h3 : σ₁ ^ L ≤ σ₁ ^ L * (1 + |w.im|) ^ K :=
        le_mul_of_one_le_right (Real.rpow_nonneg hσ₁.le L) hone_le_t
      have h4 : σ₁ ^ L * (1 + |w.im|) ^ K ≤ (σ₁ ^ L + max σ₂ 1 ^ K) * (1 + |w.im|) ^ K :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) K))
          (by positivity)
      exact h1.trans (h2.trans (h3.trans h4))
    · have h1 : ‖w‖ ^ s.re ≤ ‖w‖ ^ K := Real.rpow_le_rpow_of_exponent_le hgt1.le hsK
      have h2 : ‖w‖ ^ K ≤ (max σ₂ 1 * (1 + |w.im|)) ^ K :=
        Real.rpow_le_rpow (norm_nonneg w) hw_le_norm hK
      have h3 : (max σ₂ 1 * (1 + |w.im|)) ^ K = max σ₂ 1 ^ K * (1 + |w.im|) ^ K :=
        Real.mul_rpow (by positivity) (by positivity)
      have h4 : max σ₂ 1 ^ K * (1 + |w.im|) ^ K ≤ (σ₁ ^ L + max σ₂ 1 ^ K) * (1 + |w.im|) ^ K :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.rpow_nonneg hσ₁.le L))
          (by positivity)
      exact h1.trans (h2.trans (h3.le.trans h4))
  calc
    ‖w‖ ^ s.re * Real.exp (-(w.arg * s.im))
        ≤ ((σ₁ ^ L + max σ₂ 1 ^ K) * (1 + |w.im|) ^ K) * Real.exp (π / 2 * M) :=
          mul_le_mul hnorm_pow hexp_arg (Real.exp_pos _).le (by positivity)
    _ = ((σ₁ ^ L + max σ₂ 1 ^ K) * Real.exp (π / 2 * M)) * (1 + |w.im|) ^ K := by ring

private lemma norm_log_sq_le {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ‖Complex.log (((σ : ℂ) + t * Complex.I) ^ 2)‖ ≤
      (2 * (|Real.log σ| + max σ 1 + π / 2)) * (1 + |t|) := by
  let w : ℂ := (σ : ℂ) + t * Complex.I
  have hw_re : 0 < w.re := by simp [w, hσ]
  rw [show ((σ : ℂ) + t * Complex.I) = w from rfl, log_sq_eq_two_mul_log_of_re_pos hw_re,
    norm_mul, Complex.norm_ofNat]
  have hlog_def : Complex.log w = (Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I := rfl
  have hlog_norm : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + |w.arg| := by
    rw [hlog_def]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  have harg : |w.arg| ≤ π / 2 := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)).le
  have hw_ge : σ ≤ ‖w‖ := by
    simpa [w] using Complex.re_le_norm w
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hσ hw_ge
  have hw_le : ‖w‖ ≤ max σ 1 * (1 + |t|) := by
    have hsplit : ‖w‖ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le (σ : ℂ) ((t : ℂ) * I)
    have h1 : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ.le]
    have h2 : ‖(t : ℂ) * Complex.I‖ = |t| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h3 : σ ≤ max σ 1 := le_max_left σ 1
    have h4 : 1 ≤ max σ 1 := le_max_right σ 1
    nlinarith [abs_nonneg t]
  have hreal_log : |Real.log ‖w‖| ≤ (|Real.log σ| + max σ 1) * (1 + |t|) := by
    rcases le_or_gt 1 ‖w‖ with h1 | h1
    · have hnonneg : 0 ≤ Real.log ‖w‖ := Real.log_nonneg h1
      have hsub : Real.log ‖w‖ ≤ ‖w‖ - 1 := Real.log_le_sub_one_of_pos hw_pos
      rw [abs_of_nonneg hnonneg]
      have hbound : ‖w‖ ≤ (|Real.log σ| + max σ 1) * (1 + |t|) := by
        nlinarith [abs_nonneg (Real.log σ), abs_nonneg t]
      linarith
    · have hneg : Real.log ‖w‖ < 0 := Real.log_neg hw_pos h1
      have hle_log : Real.log σ ≤ Real.log ‖w‖ := (Real.log_le_log_iff hσ hw_pos).mpr hw_ge
      rw [abs_of_neg hneg]
      have hneg_le : -Real.log ‖w‖ ≤ |Real.log σ| := by
        linarith [neg_le_abs (Real.log σ)]
      have hmul : |Real.log σ| ≤ (|Real.log σ| + max σ 1) * (1 + |t|) := by
        nlinarith [abs_nonneg (Real.log σ), le_max_right σ 1, abs_nonneg t]
      exact hneg_le.trans hmul
  have harg_mul : |w.arg| ≤ (π / 2) * (1 + |t|) := by
    nlinarith [Real.pi_pos, abs_nonneg t]
  linarith

private lemma integrable_rpow_mul_exp_neg_sq {K : ℝ} (hK : 0 < K) (C : ℝ) :
    Integrable (fun t : ℝ ↦ C * (1 + |t|) ^ K * Real.exp (-(t ^ 2))) := by
  let M : ℝ := |C| * (Real.exp (1 / 2) * (K / ((1 / 2 : ℝ) * Real.exp 1)) ^ (K / 2))
  have hdom : Integrable (fun t : ℝ ↦ M * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul M
  refine hdom.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
  · exact ((continuous_const.mul ((Real.continuous_rpow_const hK.le).comp
      (continuous_const.add continuous_abs))).mul
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + |t|) K),
      abs_of_nonneg (Real.exp_pos _).le]
    have hexp_split :
        Real.exp (-(t ^ 2)) =
          Real.exp (-(1 / 2 : ℝ) * t ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split]
    have hpoly := one_add_abs_rpow_mul_exp_neg_half_sq_le hK t
    calc
      |C| * (1 + |t|) ^ K * (Real.exp (-(1 / 2 : ℝ) * t ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
          = |C| * ((1 + |t|) ^ K * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) *
              Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by ring
      _ ≤ M * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpoly (abs_nonneg C)

private lemma norm_cpow_mul_exp_sq_le {σ : ℝ} (hσ : 0 < σ) {L K M : ℝ} (hL : L ≤ 0)
    (hK : 0 ≤ K) {s : ℂ} (hsL : L ≤ s.re) (hsK : s.re ≤ K) (hsM : |s.im| ≤ M) (t : ℝ) :
    ‖((σ : ℂ) + t * Complex.I) ^ s * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2)‖ ≤
      ((σ ^ L + max σ 1 ^ K) * Real.exp (π / 2 * M) * Real.exp (σ ^ 2)) *
        (1 + |t|) ^ K * Real.exp (-(t ^ 2)) := by
  let w : ℂ := (σ : ℂ) + t * Complex.I
  have h1 :
      ‖w ^ s‖ ≤ ((σ ^ L + max σ 1 ^ K) * Real.exp (π / 2 * M)) * (1 + |t|) ^ K := by
    simpa [w, add_mul_I_re, add_mul_I_im] using
      norm_cpow_le_of_re_bounds hσ hL hK (w := w) (s := s) (by simp [w]) (by simp [w])
        hsL hsK hsM
  have h2 : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp (σ ^ 2) * Real.exp (-(t ^ 2)) := by
    simpa [w, add_mul_I_re, add_mul_I_im] using
      norm_exp_sq_le (w := w) (by simp [w, hσ.le]) (by simp [w])
  rw [norm_mul]
  calc
    ‖w ^ s‖ * ‖Complex.exp (w ^ 2)‖
        ≤ (((σ ^ L + max σ 1 ^ K) * Real.exp (π / 2 * M)) * (1 + |t|) ^ K) *
            (Real.exp (σ ^ 2) * Real.exp (-(t ^ 2))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = ((σ ^ L + max σ 1 ^ K) * Real.exp (π / 2 * M) * Real.exp (σ ^ 2)) *
          (1 + |t|) ^ K * Real.exp (-(t ^ 2)) := by ring

private lemma continuous_integrand_cpow_exp {σ : ℝ} (hσ : 0 < σ) (s : ℂ) :
    Continuous (fun t : ℝ ↦
      ((σ : ℂ) + t * Complex.I) ^ s * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2)) := by
  have hw : Continuous (fun t : ℝ ↦ (σ : ℂ) + t * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hpow : Continuous (fun t : ℝ ↦ ((σ : ℂ) + t * Complex.I) ^ s) :=
    hw.cpow continuous_const fun t ↦ add_mul_I_mem_slitPlane hσ
  have hexp : Continuous (fun t : ℝ ↦ Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2)) :=
    (hw.pow 2).cexp
  exact hpow.mul hexp

/-- For every $\sigma > 0$ and $y \in \mathbb{C}$, the integrand defining $\tilde{G}_\sigma(y)$ is
Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_Gtilde_integrand {σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2)) := by
  let L : ℝ := min (-y).re 0
  let K : ℝ := max (-y).re 1
  let C : ℝ := (σ ^ L + max σ 1 ^ K) * Real.exp (π / 2 * |(-y).im|) * Real.exp (σ ^ 2)
  refine (integrable_rpow_mul_exp_neg_sq (by positivity : 0 < K) C).mono'
    (continuous_integrand_cpow_exp hσ (-y)).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  exact norm_cpow_mul_exp_sq_le hσ (min_le_right _ _) (by positivity) (min_le_left _ _)
    ((le_max_left _ _).trans (le_refl K)) le_rfl t

/-- For every $\sigma > 0$ and $z \in \mathbb{C}$, the integrand defining $G_\sigma(z)$ is
Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_G_integrand {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        ((σ : ℂ) + t * Complex.I) ^ (1 - 2 * z) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2)) := by
  have h := integrable_Gtilde_integrand hσ (2 * z - 1)
  have hexp : -(2 * z - 1) = 1 - 2 * z := by ring
  simpa only [hexp] using h

/-- For every $\sigma > 0$ and $z \in \mathbb{C}$, the integrand defining $G'_\sigma(z)$ is
Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_GDeriv_integrand {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        ((σ : ℂ) + t * Complex.I) ^ (1 - 2 * z) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2) *
          Complex.log (((σ : ℂ) + t * Complex.I) ^ 2)) := by
  let s : ℂ := 1 - 2 * z
  let L : ℝ := min s.re 0
  let K : ℝ := max s.re 0
  let Cpow : ℝ := (σ ^ L + max σ 1 ^ K) * Real.exp (π / 2 * |s.im|) * Real.exp (σ ^ 2)
  let Clog : ℝ := 2 * (|Real.log σ| + max σ 1 + π / 2)
  have hcont : Continuous (fun t : ℝ ↦
      ((σ : ℂ) + t * Complex.I) ^ s * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2) *
        Complex.log (((σ : ℂ) + t * Complex.I) ^ 2)) := by
    have hw : Continuous (fun t : ℝ ↦ (σ : ℂ) + t * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hlog : Continuous (fun t : ℝ ↦ Complex.log (((σ : ℂ) + t * Complex.I) ^ 2)) := by
      have hlog_eq : (fun t : ℝ ↦ Complex.log (((σ : ℂ) + t * Complex.I) ^ 2)) =
          fun t : ℝ ↦ 2 * Complex.log ((σ : ℂ) + t * Complex.I) := by
        ext t
        exact log_sq_eq_two_mul_log_of_re_pos (by simp [hσ])
      rw [hlog_eq]
      exact continuous_const.mul (hw.clog fun t ↦ add_mul_I_mem_slitPlane hσ)
    exact (continuous_integrand_cpow_exp hσ s).mul hlog
  refine (integrable_rpow_mul_exp_neg_sq (by positivity : 0 < K + 1) (Cpow * Clog)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have h1 := norm_cpow_mul_exp_sq_le hσ (s := s) (min_le_right _ _) (le_max_right _ _)
    (min_le_left _ _) (le_max_left _ _) le_rfl t
  have h2 := norm_log_sq_le hσ t
  rw [norm_mul]
  calc
    ‖((σ : ℂ) + t * Complex.I) ^ s * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2)‖ *
        ‖Complex.log (((σ : ℂ) + t * Complex.I) ^ 2)‖
        ≤ (Cpow * (1 + |t|) ^ K * Real.exp (-(t ^ 2))) * (Clog * (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = Cpow * Clog * ((1 + |t|) ^ K * (1 + |t|) ^ (1 : ℝ)) * Real.exp (-(t ^ 2)) := by
          rw [Real.rpow_one]
          ring
    _ = Cpow * Clog * (1 + |t|) ^ (K + 1) * Real.exp (-(t ^ 2)) := by
          rw [← Real.rpow_add (by positivity : 0 < 1 + |t|)]

private lemma tendsto_horiz_integral_zero {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂) (z : ℂ)
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto
      (fun T : ℝ ↦
        ∫ x : ℝ in σ₁..σ₂,
          ((x : ℂ) + (sgn * T) * Complex.I) ^ (1 - 2 * z) *
            Complex.exp (((x : ℂ) + (sgn * T) * Complex.I) ^ 2))
      atTop (𝓝 0) := by
  let s : ℂ := 1 - 2 * z
  let L : ℝ := min s.re 0
  let K : ℝ := max s.re 1
  let C₀ : ℝ := (σ₁ ^ L + max σ₂ 1 ^ K) * Real.exp (π / 2 * |s.im|) * Real.exp (σ₂ ^ 2)
  let M : ℝ := C₀ * (Real.exp (1 / 2) * (K / ((1 / 2 : ℝ) * Real.exp 1)) ^ (K / 2)) * |σ₂ - σ₁|
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hbound : ∀ T : ℝ,
      ‖∫ x : ℝ in σ₁..σ₂,
          ((x : ℂ) + (sgn * T) * Complex.I) ^ s *
            Complex.exp (((x : ℂ) + (sgn * T) * Complex.I) ^ 2)‖ ≤
        M * Real.exp (-(1 / 2 : ℝ) * T ^ 2) := by
    intro T
    have hx_bound : ∀ x ∈ Set.uIoc σ₁ σ₂,
        ‖((x : ℂ) + (sgn * T) * Complex.I) ^ s *
            Complex.exp (((x : ℂ) + (sgn * T) * Complex.I) ^ 2)‖ ≤
          C₀ * (1 + |T|) ^ K * Real.exp (-(T ^ 2)) := by
      intro x hx
      rw [Set.uIoc_of_le hle] at hx
      have hx₁ : σ₁ ≤ x := hx.1.le
      have hx₂ : x ≤ σ₂ := hx.2
      let w : ℂ := (x : ℂ) + (sgn * T) * Complex.I
      have hw_re : w.re = x := by simp [w]
      have hw_im : w.im = sgn * T := by simp [w]
      have h1 :
          ‖w ^ s‖ ≤ ((σ₁ ^ L + max σ₂ 1 ^ K) * Real.exp (π / 2 * |s.im|)) * (1 + |T|) ^ K := by
        have h := norm_cpow_le_of_re_bounds (σ₁ := σ₁) (σ₂ := σ₂) hσ₁ (min_le_right _ _)
          (by positivity) (w := w) (s := s) (hw_re.symm ▸ hx₁) (hw_re.symm ▸ hx₂)
          (min_le_left _ _) ((le_max_left _ _).trans (le_refl K)) le_rfl
        simpa only [hw_im, abs_mul, hsgn, one_mul] using h
      have h2 : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp (σ₂ ^ 2) * Real.exp (-(T ^ 2)) := by
        have h := norm_exp_sq_le (w := w) (σ₂ := σ₂)
          (hw_re.symm ▸ (hσ₁.le.trans hx₁)) (hw_re.symm ▸ hx₂)
        have him_sq : (w.im) ^ 2 = T ^ 2 := by
          rw [hw_im]
          calc
            (sgn * T) ^ 2 = sgn ^ 2 * T ^ 2 := by ring
            _ = |sgn| ^ 2 * T ^ 2 := by rw [sq_abs]
            _ = T ^ 2 := by rw [hsgn, one_pow, one_mul]
        simpa only [him_sq] using h
      rw [norm_mul]
      calc
        ‖w ^ s‖ * ‖Complex.exp (w ^ 2)‖
            ≤ (((σ₁ ^ L + max σ₂ 1 ^ K) * Real.exp (π / 2 * |s.im|)) * (1 + |T|) ^ K) *
                (Real.exp (σ₂ ^ 2) * Real.exp (-(T ^ 2))) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C₀ * (1 + |T|) ^ K * Real.exp (-(T ^ 2)) := by ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hx_bound
    have hexp_split :
        Real.exp (-(T ^ 2)) =
          Real.exp (-(1 / 2 : ℝ) * T ^ 2) * Real.exp (-(1 / 2 : ℝ) * T ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpoly := one_add_abs_rpow_mul_exp_neg_half_sq_le (by positivity : 0 < K) T
    calc
      ‖∫ x : ℝ in σ₁..σ₂,
          ((x : ℂ) + (sgn * T) * Complex.I) ^ s *
            Complex.exp (((x : ℂ) + (sgn * T) * Complex.I) ^ 2)‖
          ≤ (C₀ * (1 + |T|) ^ K * Real.exp (-(T ^ 2))) * |σ₂ - σ₁| := hint
      _ = C₀ * ((1 + |T|) ^ K * Real.exp (-(1 / 2 : ℝ) * T ^ 2)) * |σ₂ - σ₁| *
            Real.exp (-(1 / 2 : ℝ) * T ^ 2) := by
          rw [hexp_split]
          ring
      _ ≤ M * Real.exp (-(1 / 2 : ℝ) * T ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left hpoly hC₀_nonneg
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim_exp : Tendsto (fun T : ℝ ↦ M * Real.exp (-(1 / 2 : ℝ) * T ^ 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun T : ℝ ↦ -(1 / 2 : ℝ) * T ^ 2) atTop atBot := by
      have hsq : Tendsto (fun T : ℝ ↦ T ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      simpa using hsq.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_exp
    (fun T ↦ norm_nonneg _) hbound

private lemma G_sigma_indep_of_le {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂) (z : ℂ) :
    G σ₁ z = G σ₂ z := by
  let f : ℂ → ℂ := fun w ↦ w ^ (1 - 2 * z) * Complex.exp (w ^ 2)
  have hrect : ∀ T : ℝ,
      (∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + (-T) * Complex.I)) -
        (∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + T * Complex.I)) +
        Complex.I * (∫ t : ℝ in -T..T, f ((σ₂ : ℂ) + t * Complex.I)) -
        Complex.I * (∫ t : ℝ in -T..T, f ((σ₁ : ℂ) + t * Complex.I)) = 0 := by
    intro T
    let u₁ : ℂ := (σ₁ : ℂ) - T * Complex.I
    let u₂ : ℂ := (σ₂ : ℂ) + T * Complex.I
    have hu₁_re : u₁.re = σ₁ := by simp [u₁]
    have hu₂_re : u₂.re = σ₂ := by simp [u₂]
    have hu₁_im : u₁.im = -T := by simp [u₁]
    have hu₂_im : u₂.im = T := by simp [u₂]
    have hdiff : DifferentiableOn ℂ f (Set.uIcc u₁.re u₂.re ×ℂ Set.uIcc u₁.im u₂.im) := by
      intro w hw
      have hw_re : 0 < w.re := by
        have hmem : w.re ∈ Set.Icc σ₁ σ₂ := by
          simpa [hu₁_re, hu₂_re, Set.uIcc_of_le hle] using hw.1
        exact lt_of_lt_of_le hσ₁ hmem.1
      have hw_slit : w ∈ Complex.slitPlane := Or.inl hw_re
      exact ((differentiableAt_id.cpow_const hw_slit).mul
        (differentiableAt_id.pow 2).cexp).differentiableWithinAt
    have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f u₁ u₂ hdiff
    rw [hu₁_re, hu₂_re, hu₁_im, hu₂_im] at hcg
    simpa only [smul_eq_mul, Complex.ofReal_neg] using hcg
  have hhoriz :
      Tendsto
        (fun T : ℝ ↦
          (∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + T * Complex.I)) -
            ∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + (-T) * Complex.I))
        atTop (𝓝 0) := by
    have hpos :
        Tendsto (fun T : ℝ ↦ ∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + T * Complex.I)) atTop (𝓝 0) := by
      simpa only [f, Complex.ofReal_one, one_mul] using
        tendsto_horiz_integral_zero hσ₁ hle z 1 (by norm_num)
    have hneg :
        Tendsto (fun T : ℝ ↦ ∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + (-T) * Complex.I)) atTop (𝓝 0) := by
      simpa only [f, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_mul, one_mul] using
        tendsto_horiz_integral_zero hσ₁ hle z (-1) (by norm_num)
    simpa only [sub_zero] using hpos.sub hneg
  have hvert_eq :
      (fun T : ℝ ↦
        Complex.I *
          ((∫ t : ℝ in -T..T, f ((σ₂ : ℂ) + t * Complex.I)) -
            ∫ t : ℝ in -T..T, f ((σ₁ : ℂ) + t * Complex.I))) =
        fun T : ℝ ↦
          (∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + T * Complex.I)) -
            ∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + (-T) * Complex.I) := by
    ext T
    have h := hrect T
    calc
      Complex.I *
          ((∫ t : ℝ in -T..T, f ((σ₂ : ℂ) + t * Complex.I)) -
            ∫ t : ℝ in -T..T, f ((σ₁ : ℂ) + t * Complex.I))
          = ((∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + (-T) * Complex.I)) -
                (∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + T * Complex.I)) +
                Complex.I * (∫ t : ℝ in -T..T, f ((σ₂ : ℂ) + t * Complex.I)) -
                Complex.I * (∫ t : ℝ in -T..T, f ((σ₁ : ℂ) + t * Complex.I))) +
              ((∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + T * Complex.I)) -
                ∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + (-T) * Complex.I)) := by ring
      _ = (∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + T * Complex.I)) -
            ∫ x : ℝ in σ₁..σ₂, f ((x : ℂ) + (-T) * Complex.I) := by
          rw [h, zero_add]
  have hlim₁ :
      Tendsto (fun T : ℝ ↦ ∫ t : ℝ in -T..T, f ((σ₁ : ℂ) + t * Complex.I))
        atTop (𝓝 (G σ₁ z)) :=
    intervalIntegral_tendsto_integral (integrable_G_integrand hσ₁ z) tendsto_neg_atTop_atBot
      tendsto_id
  have hlim₂ :
      Tendsto (fun T : ℝ ↦ ∫ t : ℝ in -T..T, f ((σ₂ : ℂ) + t * Complex.I))
        atTop (𝓝 (G σ₂ z)) :=
    intervalIntegral_tendsto_integral (integrable_G_integrand (lt_of_lt_of_le hσ₁ hle) z)
      tendsto_neg_atTop_atBot tendsto_id
  have hvert_lim :
      Tendsto
        (fun T : ℝ ↦
          Complex.I *
            ((∫ t : ℝ in -T..T, f ((σ₂ : ℂ) + t * Complex.I)) -
              ∫ t : ℝ in -T..T, f ((σ₁ : ℂ) + t * Complex.I)))
        atTop (𝓝 (Complex.I * (G σ₂ z - G σ₁ z))) :=
    (hlim₂.sub hlim₁).const_mul Complex.I
  rw [hvert_eq] at hvert_lim
  have hzero : Complex.I * (G σ₂ z - G σ₁ z) = 0 := tendsto_nhds_unique hvert_lim hhoriz
  rcases mul_eq_zero.mp hzero with hI | hdiff
  · exact absurd hI Complex.I_ne_zero
  · exact (sub_eq_zero.mp hdiff).symm

/-- For every $z \in \mathbb{C}$, the integral $G_\sigma(z)$ is independent of the choice of
positive abscissa $\sigma > 0$. -/
theorem G_sigma_indep {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (z : ℂ) :
    G σ₁ z = G σ₂ z := by
  rcases le_total σ₁ σ₂ with hle | hle
  · exact G_sigma_indep_of_le hσ₁ hle z
  · exact (G_sigma_indep_of_le hσ₂ hle z).symm

/-- For every $y \in \mathbb{C}$, the integral $\tilde{G}_\sigma(y)$ is independent of the choice
of positive abscissa $\sigma > 0$. -/
theorem Gtilde_sigma_indep {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (y : ℂ) :
    Gtilde σ₁ y = Gtilde σ₂ y := by
  rw [Gtilde_eq_G, Gtilde_eq_G]
  exact G_sigma_indep hσ₁ hσ₂ ((y + 1) / 2)

/-- For every $\sigma > 0$ and $z \in \mathbb{C}$, $G_\sigma$ is complex differentiable at $z$ with
derivative $G'_\sigma(z)$. -/
theorem hasDerivAt_G {σ : ℝ} (hσ : 0 < σ) (z : ℂ) : HasDerivAt (G σ) (GDeriv σ z) z := by
  let F : ℂ → ℝ → ℂ := fun s t ↦
    ((σ : ℂ) + t * Complex.I) ^ (1 - 2 * s) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2)
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    -(((σ : ℂ) + t * Complex.I) ^ (1 - 2 * s) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2) *
      Complex.log (((σ : ℂ) + t * Complex.I) ^ 2))
  let L : ℝ := min (1 - 2 * z.re - 2) 0
  let K : ℝ := max (1 - 2 * z.re + 2) 0
  let M : ℝ := 2 * (|z.im| + 1)
  let Cpow : ℝ := (σ ^ L + max σ 1 ^ K) * Real.exp (π / 2 * M) * Real.exp (σ ^ 2)
  let Clog : ℝ := 2 * (|Real.log σ| + max σ 1 + π / 2)
  let bound : ℝ → ℝ := fun t ↦ Cpow * Clog * (1 + |t|) ^ (K + 1) * Real.exp (-(t ^ 2))
  have hF_meas : ∀ᶠ s in 𝓝 z, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s ↦ (continuous_integrand_cpow_exp hσ (1 - 2 * s)).aestronglyMeasurable
  have hF_int : Integrable (F z) volume := integrable_G_integrand hσ z
  have hF'_meas : AEStronglyMeasurable (F' z) volume :=
    (integrable_GDeriv_integrand hσ z).aestronglyMeasurable.neg
  have h_bound : ∀ᵐ t ∂volume, ∀ s ∈ Metric.ball z 1, ‖F' s t‖ ≤ bound t := by
    refine Eventually.of_forall fun t s hs ↦ ?_
    have hdist : ‖s - z‖ < 1 := by simpa only [Metric.mem_ball, Complex.dist_eq] using hs
    have hre_diff : |s.re - z.re| < 1 := (Complex.abs_re_le_norm (s - z)).trans_lt hdist
    have him_diff : |s.im - z.im| < 1 := (Complex.abs_im_le_norm (s - z)).trans_lt hdist
    have hsre_low : L ≤ (1 - 2 * s).re := by
      have h1 : s.re - z.re ≤ 1 := (le_abs_self _).trans hre_diff.le
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero]
      exact (min_le_left _ _).trans (by linarith)
    have hsre_high : (1 - 2 * s).re ≤ K := by
      have h1 : -(s.re - z.re) ≤ 1 := (neg_le_abs _).trans hre_diff.le
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero]
      exact (by linarith : 1 - 2 * s.re ≤ 1 - 2 * z.re + 2).trans (le_max_left _ _)
    have hsim_bound : |(1 - 2 * s).im| ≤ M := by
      have h1 : |s.im| ≤ |z.im| + 1 := by
        have hsub : |s.im| - |z.im| ≤ |s.im - z.im| := abs_sub_abs_le_abs_sub _ _
        linarith
      simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, add_zero, zero_sub, abs_neg, abs_mul, Nat.abs_ofNat]
      nlinarith
    have h1 := norm_cpow_mul_exp_sq_le hσ (s := 1 - 2 * s) (min_le_right _ _) (le_max_right _ _)
      hsre_low hsre_high hsim_bound t
    have h2 := norm_log_sq_le hσ t
    simp only [F', norm_neg]
    rw [norm_mul]
    calc
      ‖((σ : ℂ) + t * Complex.I) ^ (1 - 2 * s) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2)‖ *
          ‖Complex.log (((σ : ℂ) + t * Complex.I) ^ 2)‖
          ≤ (Cpow * (1 + |t|) ^ K * Real.exp (-(t ^ 2))) * (Clog * (1 + |t|)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = Cpow * Clog * ((1 + |t|) ^ K * (1 + |t|) ^ (1 : ℝ)) * Real.exp (-(t ^ 2)) := by
            rw [Real.rpow_one]
            ring
      _ = bound t := by
            dsimp [bound]
            rw [← Real.rpow_add (by positivity : 0 < 1 + |t|)]
  have hbound_int : Integrable bound volume :=
    integrable_rpow_mul_exp_neg_sq (by positivity : 0 < K + 1) (Cpow * Clog)
  have h_diff : ∀ᵐ t ∂volume, ∀ s ∈ Metric.ball z 1, HasDerivAt (fun x ↦ F x t) (F' s t) s := by
    refine Eventually.of_forall fun t s _ ↦ ?_
    let w : ℂ := (σ : ℂ) + t * Complex.I
    have hw_re : 0 < w.re := by simp [w, hσ]
    have hw_ne : w ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hw_re
      exact lt_irrefl 0 hw_re
    have hexp_deriv : HasDerivAt (fun x : ℂ ↦ 1 - 2 * x) (-2) s := by
      have hsub : HasDerivAt (fun x : ℂ ↦ 1 - 2 * x) (0 - 2 * 1) s :=
        (hasDerivAt_const s (1 : ℂ)).sub ((hasDerivAt_id s).const_mul (2 : ℂ))
      simpa only [zero_sub, mul_one] using hsub
    have hcpow_deriv :
        HasDerivAt (fun x : ℂ ↦ w ^ (1 - 2 * x)) (w ^ (1 - 2 * s) * Complex.log w * (-2)) s :=
      hexp_deriv.const_cpow (Or.inl hw_ne)
    have hprod_deriv :
        HasDerivAt (fun x : ℂ ↦ w ^ (1 - 2 * x) * Complex.exp (w ^ 2))
          ((w ^ (1 - 2 * s) * Complex.log w * (-2)) * Complex.exp (w ^ 2)) s :=
      hcpow_deriv.mul_const (Complex.exp (w ^ 2))
    have hval :
        (w ^ (1 - 2 * s) * Complex.log w * (-2)) * Complex.exp (w ^ 2) = F' s t := by
      dsimp [F']
      rw [show ((σ : ℂ) + t * Complex.I) = w from rfl, log_sq_eq_two_mul_log_of_re_pos hw_re]
      ring
    exact hval ▸ hprod_deriv
  have hmain :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z one_pos)
      hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hGDeriv : ∫ t : ℝ, F' z t = GDeriv σ z := by
    rw [GDeriv_def, ← integral_neg]
  have hG_eq : G σ = fun s ↦ ∫ t : ℝ, F s t := funext (G_def σ)
  rw [hG_eq]
  exact hGDeriv ▸ hmain

/-- For every $\sigma > 0$, $G_\sigma$ is entire (complex differentiable on $\mathbb{C}$). -/
theorem differentiable_G {σ : ℝ} (hσ : 0 < σ) : Differentiable ℂ (G σ) :=
  fun z ↦ (hasDerivAt_G hσ z).differentiableAt

/-- For every $\sigma > 0$, $\tilde{G}_\sigma$ is entire (complex differentiable on $\mathbb{C}$).
-/
theorem differentiable_Gtilde {σ : ℝ} (hσ : 0 < σ) : Differentiable ℂ (Gtilde σ) := by
  have hfn : Gtilde σ = fun y ↦ G σ ((y + 1) / 2) := funext (Gtilde_eq_G σ)
  rw [hfn]
  exact (differentiable_G hσ).comp ((differentiable_id.add_const (1 : ℂ)).div_const (2 : ℂ))

end Papers.arxiv_2506_12112
