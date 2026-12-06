module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The modified odd Burr XII-G family of distributions: Properties and Applications",
   arXiv:2510.17567 (v1), https://arxiv.org/abs/2510.17567. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17567.MomentsAndLikelihood
public import Papers.arxiv_2510_17567.Regression

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Maximum Likelihood Log-Likelihood and Quantile Residuals

This module formalizes Section 3.4 ("Estimation", Equation 14,
lines 304–312 of `artigo_MOBXII-G.tex`) and Section 6.3 ("COVID-19 data", unlabelled display at
line 604) of Ferreira and Cordeiro (`arXiv:2510.17567v1`):

* `mobxiiSampleLogLik`, `mobxiiSampleLogLikExpanded`, `mobxiiSampleLogLikPaperPrinted`,
  `mobxiiSampleLogLik_eq_expanded`, `mobxiiSampleLogLikExpanded_sub_paperPrinted`: exact expansion
  of the i.i.d. MOBXII-G sample log-likelihood $\sum_{i=1}^n \log f(x_i)$ restoring
  $+\sum_{i=1}^n \log g(x_i)$ and $-(\lambda + 1)$ on the final logarithmic sum;
* `lmobxiiwQuantileResidual`, `stdLmobxiiwCdf_mem_Ioo`,
  `cdf_gaussianReal_lmobxiiwQuantileResidual`: quantile residuals
  $qr_i = \Phi^{-1}(F_Z(\hat{z}_i))$ for the LMOBXIIW regression model and their probability
  integral transform $\Phi(qr_i) = F_Z(\hat{z}_i)$.

## Main declarations

* `mobxiiSampleLogLik`, `mobxiiSampleLogLikExpanded`, `mobxiiSampleLogLikPaperPrinted`: true,
  repaired-expanded, and printed MOBXII-G sample log-likelihood functions.
* `mobxiiSampleLogLik_eq_expanded`, `mobxiiSampleLogLikExpanded_sub_paperPrinted`: exact
  sample log-likelihood expansion and discrepancy identity.
* `lmobxiiwQuantileResidual`, `stdLmobxiiwCdf_mem_Ioo`,
  `cdf_gaussianReal_lmobxiiwQuantileResidual`: LMOBXIIW quantile residuals and $\Phi(qr_i) =
  F_Z(\hat{z}_i)$.

## Source correspondence

* Section 3.4, Equation 14 (lines 307–308) in
  `artigo_MOBXII-G.tex`: `mobxiiSampleLogLik`,
  `mobxiiSampleLogLikExpanded`, `mobxiiSampleLogLik_eq_expanded`.
* Section 6.3 (unlabelled display, line 604) in
  `artigo_MOBXII-G.tex`: `lmobxiiwQuantileResidual`,
  `cdf_gaussianReal_lmobxiiwQuantileResidual`.

## Formalization notes

* In Equation (14) (lines 307–308 of `artigo_MOBXII-G.tex`), the printed
  display omits the baseline log-density sum $\sum_{i=1}^n \log g(x_i)$ and prints the coefficient
  of the final sum as $-1$ rather than $-(\lambda + 1)$ (see `Errata.lean` for a concrete
  counterexample on `kumaraswamyMeasure 1 1`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2510_17567

/-! ### Section 3.4: Maximum Likelihood Log-Likelihood (Equation 14) -/

/-- True i.i.d. sample log-likelihood $\ell(\bm{\theta}) = \sum_{i=1}^n \log f(x_i)$ for the
MOBXII-G family. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiSampleLogLik (G g : ℝ → ℝ) (τ lam : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Real.log (mobxiiPdf G g τ lam (x i))

/-- Expanded i.i.d. MOBXII-G sample log-likelihood restoring $+\sum_{i=1}^n \log g(x_i)$ and
$-(\lambda + 1)$ on the final logarithmic sum. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiSampleLogLikExpanded (G g : ℝ → ℝ) (τ lam : ℝ) {n : ℕ}
    (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) * (τ * Real.log 2 + Real.log τ + Real.log lam) +
    ∑ i : Fin n, Real.log (g (x i)) +
    ∑ i : Fin n, Real.log (2 + G (x i) ^ 2) +
    (τ - 1) * ∑ i : Fin n, Real.log (G (x i)) -
    (τ + 1) * ∑ i : Fin n, Real.log (2 - G (x i) * (1 + G (x i))) -
    (lam + 1) * ∑ i : Fin n, Real.log (1 + (2 * G (x i) /
      (2 - G (x i) * (1 + G (x i)))) ^ τ)

/-- The printed expression in Equation (14) (lines 307–308 of
`artigo_MOBXII-G.tex`), which omits $\sum_{i=1}^n \log g(x_i)$ and prints $-1$ in place of
$-(\lambda + 1)$ on the final logarithmic sum. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiSampleLogLikPaperPrinted (G : ℝ → ℝ) (τ lam : ℝ) {n : ℕ}
    (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) * (τ * Real.log 2 + Real.log τ + Real.log lam) +
    ∑ i : Fin n, Real.log (2 + G (x i) ^ 2) +
    (τ - 1) * ∑ i : Fin n, Real.log (G (x i)) -
    (τ + 1) * ∑ i : Fin n, Real.log (2 - G (x i) * (1 + G (x i))) -
    ∑ i : Fin n, Real.log (1 + (2 * G (x i) /
      (2 - G (x i) * (1 + G (x i)))) ^ τ)

private theorem log_mobxiiPdf_of_mem_Ioo {G g : ℝ → ℝ} {τ lam xi : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (hG₀ : 0 < G xi) (hG₁ : G xi < 1) (hg : 0 < g xi) :
    Real.log (mobxiiPdf G g τ lam xi) =
      τ * Real.log 2 + Real.log τ + Real.log lam + Real.log (g xi) +
        Real.log (2 + G xi ^ 2) +
        (τ - 1) * Real.log (G xi) -
        (τ + 1) * Real.log (2 - G xi * (1 + G xi)) -
        (lam + 1) * Real.log (1 + (2 * G xi / (2 - G xi * (1 + G xi))) ^ τ) := by
  have hden : 0 < 2 - G xi * (1 + G xi) := two_sub_mul_one_add_pos (by linarith) hG₁
  have hw : 0 < 2 * G xi / (2 - G xi * (1 + G xi)) := div_pos (by linarith) hden
  have hb : 0 < 1 + (2 * G xi / (2 - G xi * (1 + G xi))) ^ τ := by
    linarith [Real.rpow_pos_of_pos hw τ]
  have hquad : 0 < 2 + G xi ^ 2 := by positivity
  have hnum_ne : 2 ^ τ * τ * lam * g xi * (2 + G xi ^ 2) * G xi ^ (τ - 1) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two τ).ne' hτ.ne')
            hlam.ne')
          hg.ne')
        hquad.ne')
      (Real.rpow_pos_of_pos hG₀ _).ne'
  have hden_pow_ne : (2 - G xi * (1 + G xi)) ^ (τ + 1) ≠ 0 :=
    (Real.rpow_pos_of_pos hden _).ne'
  have hquot_ne : 2 ^ τ * τ * lam * g xi * (2 + G xi ^ 2) * G xi ^ (τ - 1) /
      (2 - G xi * (1 + G xi)) ^ (τ + 1) ≠ 0 :=
    div_ne_zero hnum_ne hden_pow_ne
  rw [mobxiiPdf_of_mem_Ioo hG₀ hG₁,
    Real.log_mul hquot_ne (Real.rpow_pos_of_pos hb _).ne',
    Real.log_div hnum_ne hden_pow_ne,
    Real.log_mul
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two τ).ne' hτ.ne')
            hlam.ne')
          hg.ne')
        hquad.ne')
      (Real.rpow_pos_of_pos hG₀ _).ne',
    Real.log_mul
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two τ).ne' hτ.ne')
          hlam.ne')
        hg.ne')
      hquad.ne',
    Real.log_mul
      (mul_ne_zero
        (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two τ).ne' hτ.ne')
        hlam.ne')
      hg.ne',
    Real.log_mul
      (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two τ).ne' hτ.ne')
      hlam.ne',
    Real.log_mul (Real.rpow_pos_of_pos zero_lt_two τ).ne' hτ.ne',
    Real.log_rpow zero_lt_two,
    Real.log_rpow hG₀,
    Real.log_rpow hden,
    Real.log_rpow hb]
  ring

/-- Expanded MOBXII-G sample log-likelihood identity: for $\tau, \lambda > 0$ and observations
$x_1, \ldots, x_n$ in the interior support ($0 < G(x_i) < 1$ and $g(x_i) > 0$),
`mobxiiSampleLogLik G g τ lam x` equals `mobxiiSampleLogLikExpanded G g τ lam x`. -/
theorem mobxiiSampleLogLik_eq_expanded (G g : ℝ → ℝ) {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    {n : ℕ} (x : Fin n → ℝ)
    (hG₀ : ∀ i : Fin n, 0 < G (x i))
    (hG₁ : ∀ i : Fin n, G (x i) < 1)
    (hg : ∀ i : Fin n, 0 < g (x i)) :
    mobxiiSampleLogLik G g τ lam x = mobxiiSampleLogLikExpanded G g τ lam x := by
  simp only [mobxiiSampleLogLik, mobxiiSampleLogLikExpanded,
    fun i ↦ log_mobxiiPdf_of_mem_Ioo hτ hlam (hG₀ i) (hG₁ i) (hg i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Exact discrepancy between the true sample log-likelihood `mobxiiSampleLogLikExpanded` and
`mobxiiSampleLogLikPaperPrinted`. -/
theorem mobxiiSampleLogLikExpanded_sub_paperPrinted (G g : ℝ → ℝ) (τ lam : ℝ) {n : ℕ}
    (x : Fin n → ℝ) :
    mobxiiSampleLogLikExpanded G g τ lam x - mobxiiSampleLogLikPaperPrinted G τ lam x =
      ∑ i : Fin n, Real.log (g (x i)) -
        lam * ∑ i : Fin n, Real.log (1 + (2 * G (x i) /
          (2 - G (x i) * (1 + G (x i)))) ^ τ) := by
  rw [mobxiiSampleLogLikExpanded, mobxiiSampleLogLikPaperPrinted]
  ring

/-! ### Section 6.3: Quantile Residuals for LMOBXIIW Regression (line 604) -/

/-- Quantile residual $qr_i = \Phi^{-1}(F_Z(\hat{z}_i))$ for the LMOBXIIW regression model, where
$\Phi^{-1} = \mathrm{ProbabilityTheory.stdNormalQuantile}$ and
$\hat{z}_i = (y_i - \bm{v}_i^\top \hat{\bm{\eta}})/\hat{\sigma}$. -/
@[nolint defsWithUnderscore]
noncomputable def lmobxiiwQuantileResidual {p : ℕ} (y : ℝ) (v η : Fin p → ℝ)
    (τ lam σ : ℝ) : ℝ :=
  stdNormalQuantile (stdLmobxiiwCdf τ lam (lmobxiiwResidual y v η σ))

/-- Unfolding lemma for `lmobxiiwQuantileResidual`. -/
theorem lmobxiiwQuantileResidual_def {p : ℕ} (y : ℝ) (v η : Fin p → ℝ) (τ lam σ : ℝ) :
    lmobxiiwQuantileResidual y v η τ lam σ =
      stdNormalQuantile (stdLmobxiiwCdf τ lam (lmobxiiwResidual y v η σ)) := by
  rw [lmobxiiwQuantileResidual]

/-- For $\lambda > 0$, `stdLmobxiiwCdf τ lam z` lies strictly inside $(0, 1)$ for every
$z \in \mathbb{R}$. -/
theorem stdLmobxiiwCdf_mem_Ioo (τ : ℝ) {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    stdLmobxiiwCdf τ lam z ∈ Set.Ioo 0 1 := by
  have hz₀ : 0 < 1 - Real.exp (-Real.exp z) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos z))]
  have hz₁ : 1 - Real.exp (-Real.exp z) < 1 := by
    linarith [Real.exp_pos (-Real.exp z)]
  have h := mobxiiOuterLink_mem_Ioo (τ := τ) hlam hz₀ hz₁
  rw [mobxiiOuterLink_of_mem_Ioo hz₀ hz₁] at h
  have hden : 2 - (1 - Real.exp (-Real.exp z)) * (1 + (1 - Real.exp (-Real.exp z))) =
      2 - (1 - Real.exp (-Real.exp z)) * (2 - Real.exp (-Real.exp z)) := by
    ring
  rw [stdLmobxiiwCdf_apply]
  simpa [mobxiiLink_def, hden] using h

/-- Probability integral transform for LMOBXIIW quantile residuals: for $\lambda > 0$, applying
the standard normal CDF $\Phi$ to `lmobxiiwQuantileResidual` recovers $F_Z(\hat{z}_i)$. -/
theorem cdf_gaussianReal_lmobxiiwQuantileResidual {p : ℕ} (y : ℝ) (v η : Fin p → ℝ)
    (τ : ℝ) {lam : ℝ} (hlam : 0 < lam) (σ : ℝ) :
    cdf (gaussianReal 0 1) (lmobxiiwQuantileResidual y v η τ lam σ) =
      stdLmobxiiwCdf τ lam (lmobxiiwResidual y v η σ) := by
  have hmem := stdLmobxiiwCdf_mem_Ioo τ hlam (lmobxiiwResidual y v η σ)
  rw [lmobxiiwQuantileResidual_def]
  exact cdf_gaussianReal_stdNormalQuantile hmem.1 hmem.2

end Papers.arxiv_2510_17567
