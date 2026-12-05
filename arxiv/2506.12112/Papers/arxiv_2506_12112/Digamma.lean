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

public import Papers.arxiv_2506_12112.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Papers.arxiv_2506_12112.MainResults
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Integral Representations of the Digamma Function and Euler–Mascheroni Constant

This module establishes the integral representations of the digamma function $\psi(z)$ on
$\mathbb{C} \setminus \{0, -1, -2, \ldots\}$ and the resulting integral representations of the
Euler–Mascheroni constant $\gamma$ obtained by differentiating the global identity
$\Gamma(z)^{-1} = \pi^{-1} G_\sigma(z)$ with respect to $z$ along any vertical line
$\mathrm{Re}(w) = \sigma$ ($\sigma > 0$).

## Main declarations

* `Papers.arxiv_2506_12112.digamma_eq_neg_GDeriv_div_G`: logarithmic-derivative representation
  $\psi(z) = -G'_\sigma(z) / G_\sigma(z)$ for $\sigma > 0$ and $z \notin \{0, -1, -2, \ldots\}$.
* `Papers.arxiv_2506_12112.digamma_eq_integral_div_integral`: explicit ratio of vertical-line
  integrals for $\psi(z)$.
* `Papers.arxiv_2506_12112.eulerMascheroniConstant_eq_GDeriv_one_div_pi`: complex identity
  $\gamma = G'_\sigma(1) / \pi$ for every $\sigma > 0$.
* `Papers.arxiv_2506_12112.real_eulerMascheroniConstant_eq_re_GDeriv_one_div_pi`: real-part
  identity $\gamma = \mathrm{Re}(G'_\sigma(1) / \pi)$ for every $\sigma > 0$.
* `Papers.arxiv_2506_12112.eulerMascheroniConstant_eq_integral_div`: integral formula
  $\gamma = -\frac{1}{\pi}\int_{-\infty}^{\infty} \frac{e^{w^2}}{w} \log(w^2)\,\mathrm{d}t$.
* `Papers.arxiv_2506_12112.eulerMascheroniConstant_eq_integral_exp_sub_half_log_sq`:
  principal-logarithm form
  $\gamma = -\frac{1}{\pi}\int_{-\infty}^{\infty} e^{w^2 - \frac{1}{2}\log(w^2)}
  \log(w^2)\,\mathrm{d}t$.

## Source correspondence

* `RecipGamma.tex`:
  - Section 2.1 (Digamma function and the Euler-Mascheroni constant):
    `digamma_eq_neg_GDeriv_div_G`, `digamma_eq_integral_div_integral`,
    `eulerMascheroniConstant_eq_GDeriv_one_div_pi`,
    `real_eulerMascheroniConstant_eq_re_GDeriv_one_div_pi`,
    `eulerMascheroniConstant_eq_integral_div`, and
    `eulerMascheroniConstant_eq_integral_exp_sub_half_log_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_12112

/-- Integral logarithmic-derivative identity for the digamma function away from the poles at
non-positive integers: for every $\sigma > 0$ and $z \notin \{0, -1, -2, \ldots\}$,
$\psi(z) = -G'_\sigma(z) / G_\sigma(z)$. -/
theorem digamma_eq_neg_GDeriv_div_G {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.digamma z = -GDeriv σ z / G σ z := by
  have hG_fn : G σ = fun w : ℂ ↦ (Real.pi : ℂ) * (Complex.Gamma w) ^ (-1 : ℤ) := by
    ext w
    rw [G_eq_pi_mul_inv_Gamma hσ w, zpow_neg_one]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlogDeriv : logDeriv (G σ) z = -Complex.digamma z := by
    rw [hG_fn, logDeriv_const_mul z (Real.pi : ℂ) hpi_ne,
      logDeriv_fun_zpow (Complex.differentiableAt_Gamma z hz) (-1), Int.cast_neg, Int.cast_one,
      neg_one_mul, ← Complex.digamma_def]
  have hGDeriv : logDeriv (G σ) z = GDeriv σ z / G σ z := by
    rw [logDeriv_apply, (hasDerivAt_G hσ z).deriv]
  have hneg : -Complex.digamma z = GDeriv σ z / G σ z := hlogDeriv.symm.trans hGDeriv
  rw [← neg_neg (Complex.digamma z), hneg, neg_div]

/-- Quotient integral representation of the digamma function along any vertical line
$\mathrm{Re}(w) = \sigma$ with $\sigma > 0$: for $z \notin \{0, -1, -2, \ldots\}$,
$\psi(z) = \frac{\int_{-\infty}^{\infty} (\sigma + i t)^{1 - 2z} e^{(\sigma + i t)^2}
\log((\sigma + i t)^2)\,\mathrm{d}t}{\int_{-\infty}^{\infty} (\sigma + i t)^{1 - 2z}
e^{(\sigma + i t)^2}\,\mathrm{d}t}$. -/
theorem digamma_eq_integral_div_integral {σ : ℝ} (hσ : 0 < σ) {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.digamma z =
      (∫ t : ℝ,
          ((σ : ℂ) + t * Complex.I) ^ (1 - 2 * z) *
            Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2) *
            Complex.log (((σ : ℂ) + t * Complex.I) ^ 2)) /
        (∫ t : ℝ,
          ((σ : ℂ) + t * Complex.I) ^ (1 - 2 * z) *
            Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2)) := by
  rw [digamma_eq_neg_GDeriv_div_G hσ hz, GDeriv_def, G_def, neg_neg]

/-- Complex-valued formula for the Euler–Mascheroni constant in terms of the derivative of
$G_\sigma$ at $z = 1$: for every $\sigma > 0$, $\gamma = G'_\sigma(1) / \pi$. -/
theorem eulerMascheroniConstant_eq_GDeriv_one_div_pi {σ : ℝ} (hσ : 0 < σ) :
    (Real.eulerMascheroniConstant : ℂ) = GDeriv σ 1 / (Real.pi : ℂ) := by
  have hz : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congr_arg Complex.re hm
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := digamma_eq_neg_GDeriv_div_G hσ hz
  rw [Complex.digamma_one, G_eq_pi_mul_inv_Gamma hσ 1, Complex.Gamma_one, inv_one, mul_one,
    neg_div] at h
  exact neg_inj.mp h

/-- Real-valued formula for the Euler–Mascheroni constant: for every $\sigma > 0$,
$\gamma = \mathrm{Re}(G'_\sigma(1) / \pi)$. -/
theorem real_eulerMascheroniConstant_eq_re_GDeriv_one_div_pi {σ : ℝ} (hσ : 0 < σ) :
    Real.eulerMascheroniConstant = (GDeriv σ 1 / (Real.pi : ℂ)).re := by
  have h := congr_arg Complex.re (eulerMascheroniConstant_eq_GDeriv_one_div_pi hσ)
  simpa only [Complex.ofReal_re] using h

/-- First vertical-line integral representation of the Euler–Mascheroni constant: for every
$\sigma > 0$,
$\gamma = -\frac{1}{\pi}\int_{-\infty}^{\infty} \frac{e^{(\sigma + i t)^2}}{\sigma + i t}
\log((\sigma + i t)^2)\,\mathrm{d}t$. -/
theorem eulerMascheroniConstant_eq_integral_div {σ : ℝ} (hσ : 0 < σ) :
    (Real.eulerMascheroniConstant : ℂ) =
      -(1 / (Real.pi : ℂ)) *
        ∫ t : ℝ,
          (Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2) / ((σ : ℂ) + t * Complex.I)) *
            Complex.log (((σ : ℂ) + t * Complex.I) ^ 2) := by
  rw [eulerMascheroniConstant_eq_GDeriv_one_div_pi hσ, GDeriv_def]
  have hint :
      (∫ t : ℝ,
          ((σ : ℂ) + t * Complex.I) ^ (1 - 2 * (1 : ℂ)) *
            Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2) *
            Complex.log (((σ : ℂ) + t * Complex.I) ^ 2)) =
        ∫ t : ℝ,
          (Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2) / ((σ : ℂ) + t * Complex.I)) *
            Complex.log (((σ : ℂ) + t * Complex.I) ^ 2) := by
    congr 1
    ext t
    have hexp : (1 - 2 * (1 : ℂ)) = (-1 : ℂ) := by ring
    rw [hexp, Complex.cpow_neg_one, inv_mul_eq_div]
  rw [hint]
  ring

/-- Principal-logarithm integral representation of the Euler–Mascheroni constant: for every
$\sigma > 0$,
$\gamma = -\frac{1}{\pi}\int_{-\infty}^{\infty} e^{(\sigma + i t)^2 -
\frac{1}{2}\log((\sigma + i t)^2)} \log((\sigma + i t)^2)\,\mathrm{d}t$. -/
theorem eulerMascheroniConstant_eq_integral_exp_sub_half_log_sq {σ : ℝ} (hσ : 0 < σ) :
    (Real.eulerMascheroniConstant : ℂ) =
      -(1 / (Real.pi : ℂ)) *
        ∫ t : ℝ,
          Complex.exp
              (((σ : ℂ) + t * Complex.I) ^ 2 -
                (1 / 2 : ℂ) * Complex.log (((σ : ℂ) + t * Complex.I) ^ 2)) *
            Complex.log (((σ : ℂ) + t * Complex.I) ^ 2) := by
  rw [eulerMascheroniConstant_eq_integral_div hσ]
  congr 2
  ext t
  have hw : 0 < ((σ : ℂ) + t * Complex.I).re := by simp [hσ]
  rw [exp_sub_half_log_sq_eq_exp_div_of_re_pos hw]

end Papers.arxiv_2506_12112
