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

public import Papers.arxiv_2510_17567.SpecialModels

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Log-MOBXIIW Regression Model and Right-Censored Log-Likelihood

This module formalizes Section 4 ("Regression model", lines 313–340 of `artigo_MOBXII-G.tex`) of
Ferreira and Cordeiro (`arXiv:2510.17567v1`):

* **Log-MOBXIIW (`LMOBXIIW`) location-scale and standard distributions**: `lmobxiiwPdf`,
  `lmobxiiwCdf`, `lmobxiiwSurvival`, `stdLmobxiiwPdf`, `stdLmobxiiwCdf`, and `stdLmobxiiwSurvival`,
  arising from the log-transformation $Y = \log(X)$ with
  $X \sim \text{MOBXIIW}(\tau, \lambda, 1/\sigma, e^\mu)$ and standardization
  $Z = (Y - \mu)/\sigma$;
* **Change-of-variables, standardization, CDF, and derivative identities**:
  `exp_mul_mobxiiwPdf_exp_eq_lmobxiiwPdf`, `lmobxiiwPdf_eq_inv_sigma_mul_std`,
  `isCdf_stdLmobxiiwCdf`, `isCdf_lmobxiiwCdf`, `hasDerivAt_stdLmobxiiwCdf`, and
  `hasDerivAt_lmobxiiwCdf`;
* **Linear location-scale regression model and right-censored log-likelihood**:
  `lmobxiiwLinearPredictor`, `lmobxiiwResidual`, `lmobxiiwCensoredLogLik`,
  `lmobxiiwCensoredLogLikExpanded`, and the exact expanded log-likelihood identity
  `lmobxiiwCensoredLogLik_eq_expanded`.

## Main declarations

* `lmobxiiwPdf`, `lmobxiiwCdf`, `lmobxiiwSurvival`: location-scale $\text{LMOBXIIW}(\tau, \lambda,
  \mu, \sigma)$ density, CDF, and survival function.
* `stdLmobxiiwPdf`, `stdLmobxiiwCdf`, `stdLmobxiiwSurvival`: standard $\text{LMOBXIIW}(\tau,
  \lambda)$ density, CDF, and survival function.
* `exp_mul_mobxiiwPdf_exp_eq_lmobxiiwPdf`: Jacobian transformation identity
  $e^y f_{\text{MOBXIIW}}(e^y; \tau, \lambda, 1/\sigma, e^\mu) = f_{\text{LMOBXIIW}}(y)$.
* `lmobxiiwPdf_eq_inv_sigma_mul_std`: location-scale standardization
  $f_Y(y) = \sigma^{-1} f_Z((y - \mu)/\sigma)$.
* `isCdf_stdLmobxiiwCdf`, `isCdf_lmobxiiwCdf`: `ProbabilityTheory.IsCdf` validity of the standard
  and location-scale LMOBXIIW CDFs.
* `hasDerivAt_stdLmobxiiwCdf`, `hasDerivAt_lmobxiiwCdf`: differentiability of the LMOBXIIW CDFs
  with derivatives equal to `stdLmobxiiwPdf` and `lmobxiiwPdf`.
* `lmobxiiwLinearPredictor`, `lmobxiiwResidual`: linear predictor $\mu_i = \bm{v}_i^\top \bm{\eta}$
  and standardized residual $z_i = (y_i - \bm{v}_i^\top \bm{\eta})/\sigma$.
* `lmobxiiwCensoredLogLik`, `lmobxiiwCensoredLogLikExpanded`, `lmobxiiwCensoredLogLik_eq_expanded`:
  right-censored log-likelihood function and its expanded form.

## Source correspondence

* Section 4 (unnumbered display, line 316) in `artigo_MOBXII-G.tex`:
  `lmobxiiwPdf`, `exp_mul_mobxiiwPdf_exp_eq_lmobxiiwPdf`, `lmobxiiwPdf_eq_inv_sigma_mul_std`.
* Section 4, Equation 15 (lines 321–322) in
  `artigo_MOBXII-G.tex`: `stdLmobxiiwPdf`, `stdLmobxiiwCdf`,
  `stdLmobxiiwSurvival`, `isCdf_stdLmobxiiwCdf`, `hasDerivAt_stdLmobxiiwCdf`.
* Section 4, Equation 16 (line 327) in
  `artigo_MOBXII-G.tex`: `lmobxiiwLinearPredictor`,
  `lmobxiiwResidual`, `lmobxiiwResponse_eq_linearPredictor_add_mul_residual`.
* Section 4, Equation 17 (lines 333–337) in
  `artigo_MOBXII-G.tex`: `lmobxiiwCensoredLogLik`,
  `lmobxiiwCensoredLogLikExpanded`, `lmobxiiwCensoredLogLik_eq_expanded`.

## Formalization notes

* In Equation (17) (line 336 of `artigo_MOBXII-G.tex`), the final
  occurrence of `z` inside the sum over $i \in F$ drops the subscript $i$; it is formalized as
  $z_i = \mathrm{lmobxiiwResidual}\;(y\;i)\;(v\;i)\;\eta\;\sigma$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2510_17567

/-! ### Standard minimum extreme-value (log-Weibull) baseline helpers -/

/-- Standard minimum extreme-value (Gumbel-minimum / log-Weibull) CDF $G_0(z) = 1 - e^{-e^z}$. -/
private noncomputable def minEvCdf (z : ℝ) : ℝ :=
  1 - Real.exp (-Real.exp z)

/-- Standard minimum extreme-value PDF $g_0(z) = e^{z - e^z}$. -/
private noncomputable def minEvPdf (z : ℝ) : ℝ :=
  Real.exp (z - Real.exp z)

/-- For all $z \in \mathbb{R}$, $0 < 1 - e^{-e^z} < 1$. -/
private theorem minEvCdf_mem_Ioo (z : ℝ) :
    0 < minEvCdf z ∧ minEvCdf z < 1 := by
  have hexp_pos : 0 < Real.exp (-Real.exp z) := Real.exp_pos _
  have hexp_lt : Real.exp (-Real.exp z) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos z))
  exact ⟨by unfold minEvCdf; linarith, by unfold minEvCdf; linarith⟩

/-- Derivative of $G_0(z) = 1 - e^{-e^z}$ is $g_0(z) = e^{z - e^z}$. -/
private theorem hasDerivAt_minEvCdf (z : ℝ) :
    HasDerivAt minEvCdf (minEvPdf z) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.exp t) (-Real.exp z) z :=
    (Real.hasDerivAt_exp z).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.exp t))
      (Real.exp (-Real.exp z) * (-Real.exp z)) z :=
    h1.exp
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-Real.exp t))
      (-(Real.exp (-Real.exp z) * (-Real.exp z))) z :=
    h2.const_sub 1
  have heq : -(Real.exp (-Real.exp z) * (-Real.exp z)) = minEvPdf z := by
    rw [minEvPdf, sub_eq_add_neg, Real.exp_add]
    ring
  exact heq ▸ h3

/-- $G_0(z) = 1 - e^{-e^z}$ satisfies `ProbabilityTheory.IsCdf`. -/
private theorem isCdf_minEvCdf : IsCdf minEvCdf := by
  refine
    { monotone := fun a b hab ↦ ?_
      continuousWithinAt_Ici := fun x ↦
        (by unfold minEvCdf; fun_prop : Continuous minEvCdf).continuousAt.continuousWithinAt
      tendsto_atBot := ?_
      tendsto_atTop := ?_ }
  · unfold minEvCdf
    linarith [Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr hab))]
  · have h1 : Tendsto (fun z : ℝ ↦ -Real.exp z) atBot (nhds 0) := by
      simpa using Real.tendsto_exp_atBot.neg
    have h2 : Tendsto (fun z : ℝ ↦ Real.exp (-Real.exp z)) atBot (nhds 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp h1
    have h3 : Tendsto (fun z : ℝ ↦ 1 - Real.exp (-Real.exp z)) atBot (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    exact h3
  · have h1 : Tendsto (fun z : ℝ ↦ -Real.exp z) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop
    have h2 : Tendsto (fun z : ℝ ↦ Real.exp (-Real.exp z)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    have h3 : Tendsto (fun z : ℝ ↦ 1 - Real.exp (-Real.exp z)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    exact h3

/-! ### Standard and Location-Scale LMOBXIIW Distributions -/

/-- Standard LMOBXIIW cumulative distribution function: for shape parameters $\tau, \lambda > 0$
and $z \in \mathbb{R}$,
$F_Z(z) = 1 - \left\{1 + \left(\frac{2[1 - e^{-e^z}]}
{2 - [1 - e^{-e^z}][2 - e^{-e^z}]}\right)^\tau\right\}^{-\lambda}$. -/
@[nolint defsWithUnderscore]
noncomputable def stdLmobxiiwCdf (τ lam z : ℝ) : ℝ :=
  1 - (1 + (2 * (1 - Real.exp (-Real.exp z)) /
    (2 - (1 - Real.exp (-Real.exp z)) *
      (2 - Real.exp (-Real.exp z)))) ^ τ) ^ (-lam)

/-- Unfolding lemma for `stdLmobxiiwCdf`. -/
theorem stdLmobxiiwCdf_apply (τ lam z : ℝ) :
    stdLmobxiiwCdf τ lam z =
      1 - (1 + (2 * (1 - Real.exp (-Real.exp z)) /
        (2 - (1 - Real.exp (-Real.exp z)) *
          (2 - Real.exp (-Real.exp z)))) ^ τ) ^ (-lam) := by
  rw [stdLmobxiiwCdf]

/-- Standard LMOBXIIW survival function $S_Z(z) = 1 - F_Z(z)$. -/
@[nolint defsWithUnderscore]
noncomputable def stdLmobxiiwSurvival (τ lam z : ℝ) : ℝ :=
  1 - stdLmobxiiwCdf τ lam z

/-- Unfolding lemma for `stdLmobxiiwSurvival`. -/
theorem stdLmobxiiwSurvival_apply (τ lam z : ℝ) :
    stdLmobxiiwSurvival τ lam z = 1 - stdLmobxiiwCdf τ lam z := by
  rw [stdLmobxiiwSurvival]

/-- Closed-form expression for `stdLmobxiiwSurvival`:
$S_Z(z) = \left\{1 + \left(\frac{2[1 - e^{-e^z}]}
{2 - [1 - e^{-e^z}][2 - e^{-e^z}]}\right)^\tau\right\}^{-\lambda}$. -/
theorem stdLmobxiiwSurvival_eq (τ lam z : ℝ) :
    stdLmobxiiwSurvival τ lam z =
      (1 + (2 * (1 - Real.exp (-Real.exp z)) /
        (2 - (1 - Real.exp (-Real.exp z)) *
          (2 - Real.exp (-Real.exp z)))) ^ τ) ^ (-lam) := by
  rw [stdLmobxiiwSurvival, stdLmobxiiwCdf]
  ring

/-- Standard LMOBXIIW probability density function: for $\tau, \lambda > 0$ and $z \in \mathbb{R}$,
$f(z) = \frac{2^\tau \tau \lambda \exp(z - e^z) \{2 + [1 - e^{-e^z}]^2\}
[1 - e^{-e^z}]^{\tau - 1}}{\{2 - [1 - e^{-e^z}][2 - e^{-e^z}]\}^{\tau + 1}}
\left\{1 + \left(\frac{2[1 - e^{-e^z}]}
{2 - [1 - e^{-e^z}][2 - e^{-e^z}]}\right)^\tau\right\}^{-(\lambda + 1)}$. -/
@[nolint defsWithUnderscore]
noncomputable def stdLmobxiiwPdf (τ lam z : ℝ) : ℝ :=
  (2 ^ τ * τ * lam * Real.exp (z - Real.exp z) *
    (2 + (1 - Real.exp (-Real.exp z)) ^ 2) *
    (1 - Real.exp (-Real.exp z)) ^ (τ - 1) /
    (2 - (1 - Real.exp (-Real.exp z)) *
      (2 - Real.exp (-Real.exp z))) ^ (τ + 1)) *
    (1 + (2 * (1 - Real.exp (-Real.exp z)) /
      (2 - (1 - Real.exp (-Real.exp z)) *
        (2 - Real.exp (-Real.exp z)))) ^ τ) ^ (-(lam + 1))

/-- Unfolding lemma for `stdLmobxiiwPdf`. -/
theorem stdLmobxiiwPdf_apply (τ lam z : ℝ) :
    stdLmobxiiwPdf τ lam z =
      (2 ^ τ * τ * lam * Real.exp (z - Real.exp z) *
        (2 + (1 - Real.exp (-Real.exp z)) ^ 2) *
        (1 - Real.exp (-Real.exp z)) ^ (τ - 1) /
        (2 - (1 - Real.exp (-Real.exp z)) *
          (2 - Real.exp (-Real.exp z))) ^ (τ + 1)) *
        (1 + (2 * (1 - Real.exp (-Real.exp z)) /
          (2 - (1 - Real.exp (-Real.exp z)) *
            (2 - Real.exp (-Real.exp z)))) ^ τ) ^ (-(lam + 1)) := by
  rw [stdLmobxiiwPdf]

/-- Location-scale LMOBXIIW cumulative distribution function for $Y = \mu + \sigma Z$:
$F_Y(y) = F_Z((y - \mu)/\sigma)$. -/
@[nolint defsWithUnderscore]
noncomputable def lmobxiiwCdf (τ lam μ σ y : ℝ) : ℝ :=
  stdLmobxiiwCdf τ lam ((y - μ) / σ)

/-- Unfolding lemma for `lmobxiiwCdf`. -/
theorem lmobxiiwCdf_apply (τ lam μ σ y : ℝ) :
    lmobxiiwCdf τ lam μ σ y = stdLmobxiiwCdf τ lam ((y - μ) / σ) := by
  rw [lmobxiiwCdf]

/-- Location-scale LMOBXIIW survival function $S_Y(y) = 1 - F_Y(y)$. -/
@[nolint defsWithUnderscore]
noncomputable def lmobxiiwSurvival (τ lam μ σ y : ℝ) : ℝ :=
  1 - lmobxiiwCdf τ lam μ σ y

/-- Location-scale LMOBXIIW probability density function: for $\sigma, \tau, \lambda > 0$ and
$\mu, y \in \mathbb{R}$ with $z = (y - \mu)/\sigma$,
$f(y) = \frac{2^\tau \tau \lambda \exp(z - e^z) \{2 + [1 - e^{-e^z}]^2\}
[1 - e^{-e^z}]^{\tau - 1}}{\sigma \{2 - [1 - e^{-e^z}][2 - e^{-e^z}]\}^{\tau + 1}}
\left\{1 + \left(\frac{2[1 - e^{-e^z}]}
{2 - [1 - e^{-e^z}][2 - e^{-e^z}]}\right)^\tau\right\}^{-(\lambda + 1)}$. -/
@[nolint defsWithUnderscore]
noncomputable def lmobxiiwPdf (τ lam μ σ y : ℝ) : ℝ :=
  (2 ^ τ * τ * lam * Real.exp ((y - μ) / σ - Real.exp ((y - μ) / σ)) *
    (2 + (1 - Real.exp (-Real.exp ((y - μ) / σ))) ^ 2) *
    (1 - Real.exp (-Real.exp ((y - μ) / σ))) ^ (τ - 1) /
    (σ * (2 - (1 - Real.exp (-Real.exp ((y - μ) / σ))) *
      (2 - Real.exp (-Real.exp ((y - μ) / σ)))) ^ (τ + 1))) *
    (1 + (2 * (1 - Real.exp (-Real.exp ((y - μ) / σ))) /
      (2 - (1 - Real.exp (-Real.exp ((y - μ) / σ))) *
        (2 - Real.exp (-Real.exp ((y - μ) / σ))))) ^ τ) ^ (-(lam + 1))

/-- Unfolding lemma for `lmobxiiwPdf`. -/
theorem lmobxiiwPdf_apply (τ lam μ σ y : ℝ) :
    lmobxiiwPdf τ lam μ σ y =
      (2 ^ τ * τ * lam * Real.exp ((y - μ) / σ - Real.exp ((y - μ) / σ)) *
        (2 + (1 - Real.exp (-Real.exp ((y - μ) / σ))) ^ 2) *
        (1 - Real.exp (-Real.exp ((y - μ) / σ))) ^ (τ - 1) /
        (σ * (2 - (1 - Real.exp (-Real.exp ((y - μ) / σ))) *
          (2 - Real.exp (-Real.exp ((y - μ) / σ)))) ^ (τ + 1))) *
        (1 + (2 * (1 - Real.exp (-Real.exp ((y - μ) / σ))) /
          (2 - (1 - Real.exp (-Real.exp ((y - μ) / σ))) *
            (2 - Real.exp (-Real.exp ((y - μ) / σ))))) ^ τ) ^ (-(lam + 1)) := by
  rw [lmobxiiwPdf]

/-! ### Bridge to `mobxiiCdf`/`mobxiiPdf`, Positivity, CDF Validity, and Derivatives -/

/-- Specializing `mobxiiCdf` to the standard minimum extreme-value CDF `minEvCdf` yields
`stdLmobxiiwCdf` at every $z \in \mathbb{R}$. -/
private theorem mobxiiCdf_minEv_eq (τ lam z : ℝ) :
    mobxiiCdf minEvCdf τ lam z = stdLmobxiiwCdf τ lam z := by
  obtain ⟨h₀, h₁⟩ := minEvCdf_mem_Ioo z
  rw [mobxiiCdf_of_mem_Ioo h₀ h₁, stdLmobxiiwCdf]
  have hden : 2 - minEvCdf z * (1 + minEvCdf z) =
      2 - (1 - Real.exp (-Real.exp z)) * (2 - Real.exp (-Real.exp z)) := by
    simp only [minEvCdf]
    ring
  rw [hden]
  simp only [minEvCdf]

/-- Specializing `mobxiiPdf` to `minEvCdf` and `minEvPdf` yields `stdLmobxiiwPdf` at every
$z \in \mathbb{R}$. -/
private theorem mobxiiPdf_minEv_eq (τ lam z : ℝ) :
    mobxiiPdf minEvCdf minEvPdf τ lam z = stdLmobxiiwPdf τ lam z := by
  obtain ⟨h₀, h₁⟩ := minEvCdf_mem_Ioo z
  rw [mobxiiPdf_of_mem_Ioo h₀ h₁, stdLmobxiiwPdf]
  have hden : 2 - minEvCdf z * (1 + minEvCdf z) =
      2 - (1 - Real.exp (-Real.exp z)) * (2 - Real.exp (-Real.exp z)) := by
    simp only [minEvCdf]
    ring
  rw [hden]
  simp only [minEvCdf, minEvPdf]

/-- **Strict positivity of `stdLmobxiiwPdf`**: for $\tau, \lambda > 0$ and all $z \in \mathbb{R}$,
$f_Z(z) > 0$. -/
theorem stdLmobxiiwPdf_pos {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (z : ℝ) :
    0 < stdLmobxiiwPdf τ lam z := by
  obtain ⟨h₀, h₁⟩ := minEvCdf_mem_Ioo z
  rw [← mobxiiPdf_minEv_eq]
  exact mobxiiPdf_pos hτ hlam h₀ h₁ (Real.exp_pos _)

/-- Helper: for all $z \in \mathbb{R}$ and $\tau \in \mathbb{R}$, the denominator and base
$1 + W(1 - e^{-e^z})^\tau$ are strictly positive. -/
private lemma minEv_one_add_link_rpow_pos (τ z : ℝ) :
    0 < 1 + (2 * (1 - Real.exp (-Real.exp z)) /
      (2 - (1 - Real.exp (-Real.exp z)) * (2 - Real.exp (-Real.exp z)))) ^ τ := by
  have hu₀ : 0 < 1 - Real.exp (-Real.exp z) := (minEvCdf_mem_Ioo z).1
  have hu₁ : 1 - Real.exp (-Real.exp z) < 1 := (minEvCdf_mem_Ioo z).2
  have hden : 0 < 2 - (1 - Real.exp (-Real.exp z)) * (2 - Real.exp (-Real.exp z)) := by
    nlinarith
  have hw : 0 < 2 * (1 - Real.exp (-Real.exp z)) /
      (2 - (1 - Real.exp (-Real.exp z)) * (2 - Real.exp (-Real.exp z))) :=
    div_pos (by linarith) hden
  linarith [Real.rpow_pos_of_pos hw τ]

/-- **Strict positivity of `stdLmobxiiwSurvival`**: for all $\tau, \lambda, z \in \mathbb{R}$,
$S_Z(z) > 0$. -/
theorem stdLmobxiiwSurvival_pos (τ lam z : ℝ) :
    0 < stdLmobxiiwSurvival τ lam z := by
  rw [stdLmobxiiwSurvival_eq]
  exact Real.rpow_pos_of_pos (minEv_one_add_link_rpow_pos τ z) (-lam)

/-- **CDF validity of `stdLmobxiiwCdf`**: for $\tau, \lambda > 0$, `stdLmobxiiwCdf τ lam` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_stdLmobxiiwCdf {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    IsCdf (stdLmobxiiwCdf τ lam) := by
  have hfun : stdLmobxiiwCdf τ lam = mobxiiCdf minEvCdf τ lam :=
    funext fun z ↦ (mobxiiCdf_minEv_eq τ lam z).symm
  rw [hfun]
  exact isCdf_mobxiiCdf isCdf_minEvCdf hτ hlam

/-- Derivative of `stdLmobxiiwCdf`: for all $z \in \mathbb{R}$, `stdLmobxiiwCdf τ lam` has
derivative `stdLmobxiiwPdf τ lam z`. -/
theorem hasDerivAt_stdLmobxiiwCdf (τ lam z : ℝ) :
    HasDerivAt (stdLmobxiiwCdf τ lam) (stdLmobxiiwPdf τ lam z) z := by
  obtain ⟨h₀, h₁⟩ := minEvCdf_mem_Ioo z
  have h := hasDerivAt_mobxiiCdf (τ := τ) (lam := lam) h₀ h₁ (hasDerivAt_minEvCdf z)
  rw [mobxiiPdf_minEv_eq] at h
  have hfun : mobxiiCdf minEvCdf τ lam = stdLmobxiiwCdf τ lam :=
    funext (mobxiiCdf_minEv_eq τ lam)
  rwa [hfun] at h

/-- Change-of-variables Jacobian identity for $Y = \log(X)$: if
$X \sim \text{MOBXIIW}(\tau, \lambda, 1/\sigma, e^\mu)$ and $Y = \log(X)$, then
$e^y f_{\text{MOBXIIW}}(e^y; \tau, \lambda, 1/\sigma, e^\mu) = f_{\text{LMOBXIIW}}(y; \tau,
\lambda, \mu, \sigma)$. -/
theorem exp_mul_mobxiiwPdf_exp_eq_lmobxiiwPdf (τ lam μ σ y : ℝ) :
    Real.exp y * mobxiiwPdf τ lam (1 / σ) (Real.exp μ) (Real.exp y) =
      lmobxiiwPdf τ lam μ σ y := by
  rw [mobxiiwPdf_of_pos (Real.exp_pos y), lmobxiiwPdf]
  have hexp_arg : (Real.exp y / Real.exp μ) ^ (1 / σ) = Real.exp ((y - μ) / σ) := by
    rw [← Real.exp_sub, ← Real.exp_mul, mul_one_div]
  rw [hexp_arg, ← Real.exp_mul μ (-(1 / σ)), ← Real.exp_mul y (1 / σ - 1)]
  have hpre :
      Real.exp y * (2 ^ τ * τ * lam * (1 / σ) * Real.exp (μ * -(1 / σ)) *
        Real.exp (y * (1 / σ - 1)) * Real.exp (-Real.exp ((y - μ) / σ))) =
      (2 ^ τ * τ * lam * Real.exp ((y - μ) / σ - Real.exp ((y - μ) / σ))) * (1 / σ) := by
    have hexp_sum :
        Real.exp y * Real.exp (μ * -(1 / σ)) * Real.exp (y * (1 / σ - 1)) *
          Real.exp (-Real.exp ((y - μ) / σ)) =
        Real.exp ((y - μ) / σ - Real.exp ((y - μ) / σ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp y * (2 ^ τ * τ * lam * (1 / σ) * Real.exp (μ * -(1 / σ)) *
          Real.exp (y * (1 / σ - 1)) * Real.exp (-Real.exp ((y - μ) / σ)))
        = 2 ^ τ * τ * lam *
            (Real.exp y * Real.exp (μ * -(1 / σ)) * Real.exp (y * (1 / σ - 1)) *
              Real.exp (-Real.exp ((y - μ) / σ))) * (1 / σ) := by ring
      _ = (2 ^ τ * τ * lam * Real.exp ((y - μ) / σ - Real.exp ((y - μ) / σ))) *
            (1 / σ) := by rw [hexp_sum]
  calc
    Real.exp y *
        ((2 ^ τ * τ * lam * (1 / σ) * Real.exp (μ * -(1 / σ)) *
          Real.exp (y * (1 / σ - 1)) * Real.exp (-Real.exp ((y - μ) / σ)) *
          (2 + (1 - Real.exp (-Real.exp ((y - μ) / σ))) ^ 2) *
          (1 - Real.exp (-Real.exp ((y - μ) / σ))) ^ (τ - 1) /
          (2 - (1 - Real.exp (-Real.exp ((y - μ) / σ))) *
            (2 - Real.exp (-Real.exp ((y - μ) / σ)))) ^ (τ + 1)) *
          (1 + (2 * (1 - Real.exp (-Real.exp ((y - μ) / σ))) /
            (2 - (1 - Real.exp (-Real.exp ((y - μ) / σ))) *
              (2 - Real.exp (-Real.exp ((y - μ) / σ))))) ^ τ) ^ (-(lam + 1)))
      = ((Real.exp y * (2 ^ τ * τ * lam * (1 / σ) * Real.exp (μ * -(1 / σ)) *
            Real.exp (y * (1 / σ - 1)) * Real.exp (-Real.exp ((y - μ) / σ)))) *
          (2 + (1 - Real.exp (-Real.exp ((y - μ) / σ))) ^ 2) *
          (1 - Real.exp (-Real.exp ((y - μ) / σ))) ^ (τ - 1) /
          (2 - (1 - Real.exp (-Real.exp ((y - μ) / σ))) *
            (2 - Real.exp (-Real.exp ((y - μ) / σ)))) ^ (τ + 1)) *
          (1 + (2 * (1 - Real.exp (-Real.exp ((y - μ) / σ))) /
            (2 - (1 - Real.exp (-Real.exp ((y - μ) / σ))) *
              (2 - Real.exp (-Real.exp ((y - μ) / σ))))) ^ τ) ^ (-(lam + 1)) := by ring
    _ = ((2 ^ τ * τ * lam * Real.exp ((y - μ) / σ - Real.exp ((y - μ) / σ)) * (1 / σ)) *
          (2 + (1 - Real.exp (-Real.exp ((y - μ) / σ))) ^ 2) *
          (1 - Real.exp (-Real.exp ((y - μ) / σ))) ^ (τ - 1) /
          (2 - (1 - Real.exp (-Real.exp ((y - μ) / σ))) *
            (2 - Real.exp (-Real.exp ((y - μ) / σ)))) ^ (τ + 1)) *
          (1 + (2 * (1 - Real.exp (-Real.exp ((y - μ) / σ))) /
            (2 - (1 - Real.exp (-Real.exp ((y - μ) / σ))) *
              (2 - Real.exp (-Real.exp ((y - μ) / σ))))) ^ τ) ^ (-(lam + 1)) := by rw [hpre]
    _ = (2 ^ τ * τ * lam * Real.exp ((y - μ) / σ - Real.exp ((y - μ) / σ)) *
          (2 + (1 - Real.exp (-Real.exp ((y - μ) / σ))) ^ 2) *
          (1 - Real.exp (-Real.exp ((y - μ) / σ))) ^ (τ - 1) /
          (σ * (2 - (1 - Real.exp (-Real.exp ((y - μ) / σ))) *
            (2 - Real.exp (-Real.exp ((y - μ) / σ)))) ^ (τ + 1))) *
          (1 + (2 * (1 - Real.exp (-Real.exp ((y - μ) / σ))) /
            (2 - (1 - Real.exp (-Real.exp ((y - μ) / σ))) *
              (2 - Real.exp (-Real.exp ((y - μ) / σ))))) ^ τ) ^ (-(lam + 1)) := by ring

/-- Location-scale standardization identity:
$f_{\text{LMOBXIIW}}(y; \tau, \lambda, \mu, \sigma) = \frac{1}{\sigma}
f_Z\left(\frac{y - \mu}{\sigma}; \tau, \lambda\right)$. -/
theorem lmobxiiwPdf_eq_inv_sigma_mul_std (τ lam μ σ y : ℝ) :
    lmobxiiwPdf τ lam μ σ y = (1 / σ) * stdLmobxiiwPdf τ lam ((y - μ) / σ) := by
  rw [lmobxiiwPdf, stdLmobxiiwPdf]
  ring

/-- CDF transformation identity $F_{\text{MOBXIIW}}(e^y; \tau, \lambda, 1/\sigma, e^\mu) =
F_{\text{LMOBXIIW}}(y; \tau, \lambda, \mu, \sigma)$. -/
theorem mobxiiwCdf_exp_eq_lmobxiiwCdf (τ lam μ σ y : ℝ) :
    mobxiiwCdf τ lam (1 / σ) (Real.exp μ) (Real.exp y) = lmobxiiwCdf τ lam μ σ y := by
  rw [mobxiiwCdf_of_pos (Real.exp_pos y), lmobxiiwCdf, stdLmobxiiwCdf]
  have hexp_arg : (Real.exp y / Real.exp μ) ^ (1 / σ) = Real.exp ((y - μ) / σ) := by
    rw [← Real.exp_sub, ← Real.exp_mul, mul_one_div]
  rw [hexp_arg]

/-- CDF validity of `lmobxiiwCdf`: for $\tau, \lambda, \sigma > 0$ and $\mu \in \mathbb{R}$,
`lmobxiiwCdf τ lam μ σ` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_lmobxiiwCdf {τ lam σ : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hσ : 0 < σ) (μ : ℝ) :
    IsCdf (lmobxiiwCdf τ lam μ σ) := by
  have haff : Continuous (fun y : ℝ ↦ (y - μ) / σ) := by fun_prop
  have hmono : Monotone (fun y : ℝ ↦ (y - μ) / σ) :=
    fun a b hab ↦ div_le_div_of_nonneg_right (sub_le_sub_right hab μ) hσ.le
  refine
    { monotone := (isCdf_stdLmobxiiwCdf hτ hlam).monotone.comp hmono
      continuousWithinAt_Ici := fun y ↦ ?_
      tendsto_atBot := (isCdf_stdLmobxiiwCdf hτ hlam).tendsto_atBot.comp
        ((Filter.tendsto_atBot_add_const_right atBot (-μ) tendsto_id).atBot_div_const hσ)
      tendsto_atTop := (isCdf_stdLmobxiiwCdf hτ hlam).tendsto_atTop.comp
        ((Filter.tendsto_atTop_add_const_right atTop (-μ) tendsto_id).atTop_div_const hσ) }
  exact ContinuousWithinAt.comp (g := stdLmobxiiwCdf τ lam) (f := fun t : ℝ ↦ (t - μ) / σ)
    ((isCdf_stdLmobxiiwCdf hτ hlam).continuousWithinAt_Ici ((y - μ) / σ))
    haff.continuousAt.continuousWithinAt
    (fun t (ht : y ≤ t) ↦ hmono ht)

/-- Derivative of `lmobxiiwCdf`: for all $y \in \mathbb{R}$, `lmobxiiwCdf τ lam μ σ` has
derivative `lmobxiiwPdf τ lam μ σ y`. -/
theorem hasDerivAt_lmobxiiwCdf (τ lam μ σ y : ℝ) :
    HasDerivAt (lmobxiiwCdf τ lam μ σ) (lmobxiiwPdf τ lam μ σ y) y := by
  have hz : HasDerivAt (fun t : ℝ ↦ (t - μ) / σ) (1 / σ) y := by
    simpa [one_div] using ((hasDerivAt_id y).sub_const μ).div_const σ
  have hcomp := (hasDerivAt_stdLmobxiiwCdf τ lam ((y - μ) / σ)).comp y hz
  have hval : stdLmobxiiwPdf τ lam ((y - μ) / σ) * (1 / σ) = lmobxiiwPdf τ lam μ σ y := by
    rw [lmobxiiwPdf_eq_inv_sigma_mul_std]
    ring
  exact hval ▸ hcomp

/-! ### Linear Regression Model and Right-Censored Log-Likelihood -/

/-- Linear predictor $\mu_i = \bm{v}_i^\top \bm{\eta}$: inner product of covariate vector
$\bm{v} \in \mathbb{R}^p$ and regression coefficients $\bm{\eta} \in \mathbb{R}^p$. -/
@[nolint defsWithUnderscore]
def lmobxiiwLinearPredictor {p : ℕ} (v : Fin p → ℝ) (η : Fin p → ℝ) : ℝ :=
  ∑ j : Fin p, v j * η j

/-- Standardized regression residual $z_i = (y_i - \bm{v}_i^\top \bm{\eta}) / \sigma$:
standardized error term for log-response $y$, covariates $\bm{v}$, regression coefficients
$\bm{\eta}$, and scale $\sigma$. -/
@[nolint defsWithUnderscore]
noncomputable def lmobxiiwResidual {p : ℕ} (y : ℝ) (v η : Fin p → ℝ) (σ : ℝ) : ℝ :=
  (y - lmobxiiwLinearPredictor v η) / σ

/-- Linear location-scale regression decomposition: for $\sigma \neq 0$,
$y_i = \bm{v}_i^\top \bm{\eta} + \sigma z_i$. -/
theorem lmobxiiwResponse_eq_linearPredictor_add_mul_residual {p : ℕ} (y : ℝ)
    (v η : Fin p → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    y = lmobxiiwLinearPredictor v η + σ * lmobxiiwResidual y v η σ := by
  rw [lmobxiiwResidual, mul_div_cancel₀ _ hσ]
  ring

/-- Right-censored LMOBXIIW regression log-likelihood function: for uncensored failure index set
$F \subseteq \{1, \ldots, n\}$ and right-censored index set $C = \{1, \ldots, n\} \setminus F$,
$$\ell(\bm{\zeta}) = \sum_{i \in F} \log\left(\frac{1}{\sigma} f_Z(z_i)\right) +
\sum_{i \in C} \log S_Z(z_i),$$
where $z_i = (y_i - \bm{v}_i^\top \bm{\eta}) / \sigma$. -/
@[nolint defsWithUnderscore]
noncomputable def lmobxiiwCensoredLogLik {n p : ℕ} (F : Finset (Fin n)) (y : Fin n → ℝ)
    (v : Fin n → Fin p → ℝ) (τ lam σ : ℝ) (η : Fin p → ℝ) : ℝ :=
  ∑ i ∈ F, Real.log ((1 / σ) * stdLmobxiiwPdf τ lam (lmobxiiwResidual (y i) (v i) η σ)) +
    ∑ i ∈ Finset.univ \ F, Real.log (stdLmobxiiwSurvival τ lam (lmobxiiwResidual (y i) (v i) η σ))

/-- Expanded right-censored LMOBXIIW log-likelihood: with $d = |F|$,
$C = \{1, \ldots, n\} \setminus F$, and
$z_i = \mathrm{lmobxiiwResidual}\;(y\;i)\;(v\;i)\;\eta\;\sigma$,
$$\ell(\bm{\zeta}) = d[-\log\sigma + \tau\log 2 + \log\tau + \log\lambda]
+ \sum_{i \in F} z_i - \sum_{i \in F} e^{z_i}
+ \sum_{i \in F} \log\{2 + [1 - e^{-e^{z_i}}]^2\}$$
$$+ (\tau - 1)\sum_{i \in F} \log[1 - e^{-e^{z_i}}]
- (\tau + 1)\sum_{i \in F} \log\{2 - [1 - e^{-e^{z_i}}][2 - e^{-e^{z_i}}]\}$$
$$- (\lambda + 1)\sum_{i \in F} \log\left\{1 + \left(\frac{2[1 - e^{-e^{z_i}}]}
{2 - [1 - e^{-e^{z_i}}][2 - e^{-e^{z_i}}]}\right)^\tau\right\}
- \lambda \sum_{i \in C} \log\left\{1 + \left(\frac{2[1 - e^{-e^{z_i}}]}
{2 - [1 - e^{-e^{z_i}}][2 - e^{-e^{z_i}}]}\right)^\tau\right\}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def lmobxiiwCensoredLogLikExpanded {n p : ℕ} (F : Finset (Fin n)) (y : Fin n → ℝ)
    (v : Fin n → Fin p → ℝ) (τ lam σ : ℝ) (η : Fin p → ℝ) : ℝ :=
  let d : ℝ := (F.card : ℝ)
  let C : Finset (Fin n) := Finset.univ \ F
  let z : Fin n → ℝ := fun i ↦ lmobxiiwResidual (y i) (v i) η σ
  d * (-Real.log σ + τ * Real.log 2 + Real.log τ + Real.log lam) +
    ∑ i ∈ F, z i -
    ∑ i ∈ F, Real.exp (z i) +
    ∑ i ∈ F, Real.log (2 + (1 - Real.exp (-Real.exp (z i))) ^ 2) +
    (τ - 1) * ∑ i ∈ F, Real.log (1 - Real.exp (-Real.exp (z i))) -
    (τ + 1) * ∑ i ∈ F, Real.log (2 - (1 - Real.exp (-Real.exp (z i))) *
      (2 - Real.exp (-Real.exp (z i)))) -
    (lam + 1) * ∑ i ∈ F, Real.log (1 + (2 * (1 - Real.exp (-Real.exp (z i))) /
      (2 - (1 - Real.exp (-Real.exp (z i))) *
        (2 - Real.exp (-Real.exp (z i))))) ^ τ) -
    lam * ∑ i ∈ C, Real.log (1 + (2 * (1 - Real.exp (-Real.exp (z i))) /
      (2 - (1 - Real.exp (-Real.exp (z i))) *
        (2 - Real.exp (-Real.exp (z i))))) ^ τ)

/-- Pointwise log-density expansion for an uncensored observation $i \in F$. -/
private theorem log_inv_sigma_mul_stdLmobxiiwPdf {τ lam σ : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (hσ : 0 < σ) (z : ℝ) :
    Real.log ((1 / σ) * stdLmobxiiwPdf τ lam z) =
      -Real.log σ + τ * Real.log 2 + Real.log τ + Real.log lam +
        z - Real.exp z +
        Real.log (2 + (1 - Real.exp (-Real.exp z)) ^ 2) +
        (τ - 1) * Real.log (1 - Real.exp (-Real.exp z)) -
        (τ + 1) * Real.log (2 - (1 - Real.exp (-Real.exp z)) *
          (2 - Real.exp (-Real.exp z))) -
        (lam + 1) * Real.log (1 + (2 * (1 - Real.exp (-Real.exp z)) /
          (2 - (1 - Real.exp (-Real.exp z)) *
            (2 - Real.exp (-Real.exp z)))) ^ τ) := by
  have hu₀ : 0 < 1 - Real.exp (-Real.exp z) := (minEvCdf_mem_Ioo z).1
  have hu₁ : 1 - Real.exp (-Real.exp z) < 1 := (minEvCdf_mem_Ioo z).2
  have hden : 0 < 2 - (1 - Real.exp (-Real.exp z)) * (2 - Real.exp (-Real.exp z)) := by
    nlinarith
  have hb : 0 < 1 + (2 * (1 - Real.exp (-Real.exp z)) /
      (2 - (1 - Real.exp (-Real.exp z)) * (2 - Real.exp (-Real.exp z)))) ^ τ :=
    minEv_one_add_link_rpow_pos τ z
  have hquad : 0 < 2 + (1 - Real.exp (-Real.exp z)) ^ 2 := by positivity
  have hnum_ne : 2 ^ τ * τ * lam * Real.exp (z - Real.exp z) *
      (2 + (1 - Real.exp (-Real.exp z)) ^ 2) *
      (1 - Real.exp (-Real.exp z)) ^ (τ - 1) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two τ).ne' hτ.ne')
            hlam.ne')
          (Real.exp_pos _).ne')
        hquad.ne')
      (Real.rpow_pos_of_pos hu₀ _).ne'
  have hden_pow_ne : (2 - (1 - Real.exp (-Real.exp z)) *
      (2 - Real.exp (-Real.exp z))) ^ (τ + 1) ≠ 0 :=
    (Real.rpow_pos_of_pos hden _).ne'
  have hquot_ne : (2 ^ τ * τ * lam * Real.exp (z - Real.exp z) *
      (2 + (1 - Real.exp (-Real.exp z)) ^ 2) *
      (1 - Real.exp (-Real.exp z)) ^ (τ - 1) /
      (2 - (1 - Real.exp (-Real.exp z)) *
        (2 - Real.exp (-Real.exp z))) ^ (τ + 1)) ≠ 0 :=
    div_ne_zero hnum_ne hden_pow_ne
  rw [stdLmobxiiwPdf,
    Real.log_mul (one_div_pos.mpr hσ).ne'
      (mul_ne_zero hquot_ne (Real.rpow_pos_of_pos hb _).ne'),
    one_div, Real.log_inv,
    Real.log_mul hquot_ne (Real.rpow_pos_of_pos hb _).ne',
    Real.log_div hnum_ne hden_pow_ne,
    Real.log_mul
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two τ).ne' hτ.ne')
            hlam.ne')
          (Real.exp_pos _).ne')
        hquad.ne')
      (Real.rpow_pos_of_pos hu₀ _).ne',
    Real.log_mul
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two τ).ne' hτ.ne')
          hlam.ne')
        (Real.exp_pos _).ne')
      hquad.ne',
    Real.log_mul
      (mul_ne_zero
        (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two τ).ne' hτ.ne')
        hlam.ne')
      (Real.exp_pos _).ne',
    Real.log_mul
      (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two τ).ne' hτ.ne')
      hlam.ne',
    Real.log_mul (Real.rpow_pos_of_pos zero_lt_two τ).ne' hτ.ne',
    Real.log_rpow zero_lt_two,
    Real.log_exp,
    Real.log_rpow hu₀,
    Real.log_rpow hden,
    Real.log_rpow hb]
  ring

/-- Pointwise log-survival expansion for a right-censored observation $i \in C$. -/
private theorem log_stdLmobxiiwSurvival (τ lam z : ℝ) :
    Real.log (stdLmobxiiwSurvival τ lam z) =
      -lam * Real.log (1 + (2 * (1 - Real.exp (-Real.exp z)) /
        (2 - (1 - Real.exp (-Real.exp z)) *
          (2 - Real.exp (-Real.exp z)))) ^ τ) := by
  rw [stdLmobxiiwSurvival_eq, Real.log_rpow (minEv_one_add_link_rpow_pos τ z)]

/-- Right-censored LMOBXIIW regression log-likelihood identity: for $\tau, \lambda, \sigma > 0$,
any failure index set $F \subseteq \{1, \ldots, n\}$, responses $y \in \mathbb{R}^n$, covariate
matrix $v \in \mathbb{R}^{n \times p}$, and coefficient vector $\eta \in \mathbb{R}^p$,
`lmobxiiwCensoredLogLik` equals `lmobxiiwCensoredLogLikExpanded`. -/
theorem lmobxiiwCensoredLogLik_eq_expanded {n p : ℕ} (F : Finset (Fin n)) (y : Fin n → ℝ)
    (v : Fin n → Fin p → ℝ) {τ lam σ : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hσ : 0 < σ)
    (η : Fin p → ℝ) :
    lmobxiiwCensoredLogLik F y v τ lam σ η =
      lmobxiiwCensoredLogLikExpanded F y v τ lam σ η := by
  simp only [lmobxiiwCensoredLogLik, lmobxiiwCensoredLogLikExpanded,
    log_inv_sigma_mul_stdLmobxiiwPdf hτ hlam hσ, log_stdLmobxiiwSurvival]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- Uncensored special case ($F = \text{Finset.univ}$): when all $n$ observations are uncensored
failures, the right-censored log-likelihood reduces to the full sample log-density sum with
$d = n$. -/
theorem lmobxiiwCensoredLogLik_univ {n p : ℕ} (y : Fin n → ℝ) (v : Fin n → Fin p → ℝ)
    (τ lam σ : ℝ) (η : Fin p → ℝ) :
    lmobxiiwCensoredLogLik Finset.univ y v τ lam σ η =
      ∑ i : Fin n,
        Real.log ((1 / σ) * stdLmobxiiwPdf τ lam (lmobxiiwResidual (y i) (v i) η σ)) := by
  simp [lmobxiiwCensoredLogLik]

end Papers.arxiv_2510_17567
