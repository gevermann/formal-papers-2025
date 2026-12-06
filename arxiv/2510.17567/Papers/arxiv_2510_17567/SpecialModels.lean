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

public import Papers.arxiv_2510_17567.Family
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Kumaraswamy.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Special Members of the MOBXII-G Family

This module formalizes Section 2 ("Some MOBXII-G models") of Ferreira and Cordeiro
(`arXiv:2510.17567v1`), instantiating `mobxiiCdf` and `mobxiiPdf` on three canonical baseline
laws from `TauCeti.Probability` and `Mathlib.Probability`:

* **Section 2.1 (`MOBXIIW`)**: the modified odd Burr XII Weibull distribution with baseline
  `TauCeti.Probability.weibullMeasure α β` ($\alpha, \beta > 0$);
* **Section 2.2 (`MOBXIIK`)**: the modified odd Burr XII Kumaraswamy distribution with baseline
  `TauCeti.Probability.kumaraswamyMeasure a b` ($a, b > 0$);
* **Section 2.3 (`MOBXIIN`)**: the modified odd Burr XII normal distribution with baseline
  `ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2))` ($\mu \in \mathbb{R}$, $\sigma > 0$),
  including both the true density with the chain-rule Jacobian factor $\sigma^{-1}$ and the
  unscaled display expression `mobxiinPdfPaperUnscaled`.

## Main declarations

* `mobxiiwCdf`, `mobxiiwPdf`, `mobxiiCdf_weibull_eq`, `mobxiiPdf_weibull_eq`, `isCdf_mobxiiwCdf`,
  `hasDerivAt_mobxiiwCdf`: MOBXIIW CDF, PDF, canonical Weibull bridges, CDF validity, and
  differentiation.
* `mobxiikCdf`, `mobxiikPdf`, `mobxiiCdf_kumaraswamy_eq`, `mobxiiPdf_kumaraswamy_eq`,
  `isCdf_mobxiikCdf`, `hasDerivAt_mobxiikCdf`: MOBXIIK CDF, PDF, canonical Kumaraswamy bridges,
  CDF validity, and differentiation.
* `mobxiinCdf`, `mobxiinPdf`, `mobxiinPdfPaperUnscaled`, `mobxiiCdf_gaussian_eq`,
  `mobxiiPdf_gaussian_eq`, `isCdf_mobxiinCdf`, `hasDerivAt_mobxiinCdf`: MOBXIIN CDF, PDF,
  canonical Gaussian bridges, CDF validity, and differentiation.

## Source correspondence

* Section 2.1, Equation 5 (lines 96–106) in
  `artigo_MOBXII-G.tex`: `mobxiiwCdf`, `mobxiiwPdf`,
  `mobxiiCdf_weibull_eq`, `mobxiiPdf_weibull_eq`, `isCdf_mobxiiwCdf`, `hasDerivAt_mobxiiwCdf`.
* Section 2.2, Equation 6 and unnumbered MOBXIIK density (lines 126–136) in
  `artigo_MOBXII-G.tex`: `mobxiikCdf`, `mobxiikPdf`,
  `mobxiiCdf_kumaraswamy_eq`, `mobxiiPdf_kumaraswamy_eq`, `isCdf_mobxiikCdf`,
  `hasDerivAt_mobxiikCdf`.
* Section 2.3 (unnumbered MOBXIIN density, lines 156–162) in
  `artigo_MOBXII-G.tex`: `mobxiinCdf`, `mobxiinPdf`,
  `mobxiinPdfPaperUnscaled`, `mobxiiCdf_gaussian_eq`, `mobxiiPdf_gaussian_eq`,
  `isCdf_mobxiinCdf`, `hasDerivAt_mobxiinCdf`.

## Formalization notes

* In Section 2.3 (line 160 of `artigo_MOBXII-G.tex`), the printed MOBXIIN density display omits
  the Jacobian scale factor $\sigma^{-1}$ from $g(x) = \sigma^{-1}\phi((x - \mu)/\sigma)$; see
  `mobxiinPdf` vs. `mobxiinPdfPaperUnscaled` and `Errata.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2510_17567

/-! ### Section 2.1: Modified odd Burr XII Weibull (MOBXIIW) -/

/-- MOBXIIW cumulative distribution function: for shape parameters $\tau, \lambda, \alpha > 0$
and scale $\beta > 0$,
$F(x) = 1 - \left(1 + \left[\frac{2(1 - e^{-(x/\beta)^\alpha})}
{2 - (1 - e^{-(x/\beta)^\alpha})(2 - e^{-(x/\beta)^\alpha})}\right]^\tau\right)^{-\lambda}$
for $x > 0$, and $0$ for $x \le 0$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiwCdf (τ lam α β x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else
    1 - (1 + (2 * (1 - Real.exp (-(x / β) ^ α)) /
      (2 - (1 - Real.exp (-(x / β) ^ α)) *
        (2 - Real.exp (-(x / β) ^ α)))) ^ τ) ^ (-lam)

/-- Evaluation of `mobxiiwCdf` for $x \le 0$. -/
@[simp]
theorem mobxiiwCdf_of_nonpos {x : ℝ} (hx : x ≤ 0) (τ lam α β : ℝ) :
    mobxiiwCdf τ lam α β x = 0 := by
  simp only [mobxiiwCdf, hx, ↓reduceIte]

/-- Evaluation of `mobxiiwCdf` for $x > 0$. -/
theorem mobxiiwCdf_of_pos {x : ℝ} (hx : 0 < x) (τ lam α β : ℝ) :
    mobxiiwCdf τ lam α β x =
      1 - (1 + (2 * (1 - Real.exp (-(x / β) ^ α)) /
        (2 - (1 - Real.exp (-(x / β) ^ α)) *
          (2 - Real.exp (-(x / β) ^ α)))) ^ τ) ^ (-lam) := by
  simp only [mobxiiwCdf, not_le.mpr hx, ↓reduceIte]

/-- MOBXIIW probability density function:
$f(x) = \frac{2^\tau \tau \lambda \alpha \beta^{-\alpha} x^{\alpha - 1} e^{-(x/\beta)^\alpha}
[2 + (1 - e^{-(x/\beta)^\alpha})^2] (1 - e^{-(x/\beta)^\alpha})^{\tau - 1}}
{[2 - (1 - e^{-(x/\beta)^\alpha})(2 - e^{-(x/\beta)^\alpha})]^{\tau + 1}}
\left\{1 + \left[\frac{2(1 - e^{-(x/\beta)^\alpha})}
{2 - (1 - e^{-(x/\beta)^\alpha})(2 - e^{-(x/\beta)^\alpha})}\right]^\tau\right\}^{-(\lambda + 1)}$
for $x > 0$, and $0$ for $x \le 0$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiwPdf (τ lam α β x : ℝ) : ℝ :=
  if 0 < x then
    (2 ^ τ * τ * lam * α * β ^ (-α) * x ^ (α - 1) * Real.exp (-(x / β) ^ α) *
      (2 + (1 - Real.exp (-(x / β) ^ α)) ^ 2) *
      (1 - Real.exp (-(x / β) ^ α)) ^ (τ - 1) /
      (2 - (1 - Real.exp (-(x / β) ^ α)) *
        (2 - Real.exp (-(x / β) ^ α))) ^ (τ + 1)) *
      (1 + (2 * (1 - Real.exp (-(x / β) ^ α)) /
        (2 - (1 - Real.exp (-(x / β) ^ α)) *
          (2 - Real.exp (-(x / β) ^ α)))) ^ τ) ^ (-(lam + 1))
  else 0

/-- Evaluation of `mobxiiwPdf` for $x > 0$. -/
theorem mobxiiwPdf_of_pos {x : ℝ} (hx : 0 < x) (τ lam α β : ℝ) :
    mobxiiwPdf τ lam α β x =
      (2 ^ τ * τ * lam * α * β ^ (-α) * x ^ (α - 1) * Real.exp (-(x / β) ^ α) *
        (2 + (1 - Real.exp (-(x / β) ^ α)) ^ 2) *
        (1 - Real.exp (-(x / β) ^ α)) ^ (τ - 1) /
        (2 - (1 - Real.exp (-(x / β) ^ α)) *
          (2 - Real.exp (-(x / β) ^ α))) ^ (τ + 1)) *
        (1 + (2 * (1 - Real.exp (-(x / β) ^ α)) /
          (2 - (1 - Real.exp (-(x / β) ^ α)) *
            (2 - Real.exp (-(x / β) ^ α)))) ^ τ) ^ (-(lam + 1)) := by
  simp only [mobxiiwPdf, hx, ↓reduceIte]

/-- Evaluation of `mobxiiwPdf` for $x \le 0$. -/
@[simp]
theorem mobxiiwPdf_of_nonpos {x : ℝ} (hx : x ≤ 0) (τ lam α β : ℝ) :
    mobxiiwPdf τ lam α β x = 0 := by
  simp only [mobxiiwPdf, not_lt.mpr hx, ↓reduceIte]

/-- For $\alpha, \beta, x > 0$, the Weibull CDF lies strictly inside $(0, 1)$. -/
private theorem cdf_weibullMeasure_mem_Ioo {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    0 < cdf (TauCeti.Probability.weibullMeasure α β) x ∧
      cdf (TauCeti.Probability.weibullMeasure α β) x < 1 := by
  rw [TauCeti.Probability.cdf_weibullMeasure_eq hα hβ]
  simp only [not_le.mpr hx, ↓reduceIte]
  have hexp_pos : 0 < Real.exp (-(x / β) ^ α) := Real.exp_pos _
  have hexp_lt : Real.exp (-(x / β) ^ α) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (div_pos hx hβ) α)
  exact ⟨by linarith, by linarith⟩

/-- **MOBXIIW CDF identity**: specializing `mobxiiCdf` to `TauCeti.Probability.weibullMeasure α β`
($\alpha, \beta > 0$) yields `mobxiiwCdf τ lam α β` at every $x \in \mathbb{R}$. -/
theorem mobxiiCdf_weibull_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (τ lam x : ℝ) :
    mobxiiCdf (cdf (TauCeti.Probability.weibullMeasure α β)) τ lam x =
      mobxiiwCdf τ lam α β x := by
  by_cases hx : x ≤ 0
  · have hG : cdf (TauCeti.Probability.weibullMeasure α β) x ≤ 0 := by
      rw [TauCeti.Probability.cdf_weibullMeasure_eq hα hβ]
      simp only [hx, ↓reduceIte, le_rfl]
    rw [mobxiiCdf_of_le_zero hG, mobxiiwCdf_of_nonpos hx]
  · push Not at hx
    obtain ⟨hG₀, hG₁⟩ := cdf_weibullMeasure_mem_Ioo hα hβ hx
    rw [mobxiiCdf_of_mem_Ioo hG₀ hG₁, mobxiiwCdf_of_pos hx,
      TauCeti.Probability.cdf_weibullMeasure_eq hα hβ]
    simp only [not_le.mpr hx, ↓reduceIte]
    have hden :
        2 - (1 - Real.exp (-(x / β) ^ α)) * (1 + (1 - Real.exp (-(x / β) ^ α))) =
          2 - (1 - Real.exp (-(x / β) ^ α)) * (2 - Real.exp (-(x / β) ^ α)) := by
      ring
    rw [hden]

/-- Specializing `mobxiiPdf` to `TauCeti.Probability.weibullMeasure α β` and
`TauCeti.Probability.weibullPDFReal α β` ($\alpha, \beta > 0$) yields `mobxiiwPdf τ lam α β` at
every $x \in \mathbb{R}$. -/
theorem mobxiiPdf_weibull_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (τ lam x : ℝ) :
    mobxiiPdf (cdf (TauCeti.Probability.weibullMeasure α β))
      (TauCeti.Probability.weibullPDFReal α β) τ lam x =
      mobxiiwPdf τ lam α β x := by
  by_cases hx : 0 < x
  · obtain ⟨hG₀, hG₁⟩ := cdf_weibullMeasure_mem_Ioo hα hβ hx
    rw [mobxiiPdf_of_mem_Ioo hG₀ hG₁, mobxiiwPdf_of_pos hx,
      TauCeti.Probability.cdf_weibullMeasure_eq hα hβ,
      TauCeti.Probability.weibullPDFReal_of_pos hα hβ hx]
    simp only [not_le.mpr hx, ↓reduceIte]
    have hden :
        2 - (1 - Real.exp (-(x / β) ^ α)) * (1 + (1 - Real.exp (-(x / β) ^ α))) =
          2 - (1 - Real.exp (-(x / β) ^ α)) * (2 - Real.exp (-(x / β) ^ α)) := by
      ring
    have hscale :
        (α / β) * (x / β) ^ (α - 1) = α * β ^ (-α) * x ^ (α - 1) := by
      have hβpow : β * β ^ (α - 1) = β ^ α := by
        conv_lhs => lhs; rw [← Real.rpow_one β]
        rw [← Real.rpow_add hβ]
        ring_nf
      rw [Real.div_rpow hx.le hβ.le, Real.rpow_neg hβ.le, ← hβpow]
      have hβ_ne : β ≠ 0 := hβ.ne'
      have hβ1_ne : β ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
      field_simp [hβ_ne, hβ1_ne]
    rw [hden]
    congr 2
    calc
      2 ^ τ * τ * lam * ((α / β) * (x / β) ^ (α - 1) * Real.exp (-(x / β) ^ α)) *
          (2 + (1 - Real.exp (-(x / β) ^ α)) ^ 2) *
          (1 - Real.exp (-(x / β) ^ α)) ^ (τ - 1)
        = 2 ^ τ * τ * lam * ((α / β) * (x / β) ^ (α - 1)) * Real.exp (-(x / β) ^ α) *
            (2 + (1 - Real.exp (-(x / β) ^ α)) ^ 2) *
            (1 - Real.exp (-(x / β) ^ α)) ^ (τ - 1) := by ring
      _ = 2 ^ τ * τ * lam * (α * β ^ (-α) * x ^ (α - 1)) * Real.exp (-(x / β) ^ α) *
            (2 + (1 - Real.exp (-(x / β) ^ α)) ^ 2) *
            (1 - Real.exp (-(x / β) ^ α)) ^ (τ - 1) := by rw [hscale]
      _ = 2 ^ τ * τ * lam * α * β ^ (-α) * x ^ (α - 1) * Real.exp (-(x / β) ^ α) *
            (2 + (1 - Real.exp (-(x / β) ^ α)) ^ 2) *
            (1 - Real.exp (-(x / β) ^ α)) ^ (τ - 1) := by ring
  · have hnot : ¬ (0 < cdf (TauCeti.Probability.weibullMeasure α β) x ∧
        cdf (TauCeti.Probability.weibullMeasure α β) x < 1) := by
      rw [TauCeti.Probability.cdf_weibullMeasure_eq hα hβ]
      simp [not_lt.mp hx]
    rw [mobxiiPdf_of_not_mem_Ioo hnot, mobxiiwPdf_of_nonpos (not_lt.mp hx)]

/-- Validity of `mobxiiwCdf` as a cumulative distribution function: for
$\tau, \lambda, \alpha, \beta > 0$, `mobxiiwCdf τ lam α β` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_mobxiiwCdf {τ lam α β : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hα : 0 < α) (hβ : 0 < β) :
    IsCdf (mobxiiwCdf τ lam α β) := by
  have hfun : mobxiiwCdf τ lam α β =
      mobxiiCdf (cdf (TauCeti.Probability.weibullMeasure α β)) τ lam :=
    funext fun x ↦ (mobxiiCdf_weibull_eq hα hβ τ lam x).symm
  rw [hfun]
  exact isCdf_mobxiiCdf (isCdf_cdf (TauCeti.Probability.weibullMeasure α β)) hτ hlam

/-- Differentiability of the Weibull CDF on $(0, \infty)$ with derivative `weibullPDFReal α β`. -/
theorem hasDerivAt_cdf_weibullMeasure {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (cdf (TauCeti.Probability.weibullMeasure α β))
      (TauCeti.Probability.weibullPDFReal α β x) x := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / β) β⁻¹ x := by
    simpa using (hasDerivAt_id x).div_const β
  have hpow : HasDerivAt (fun t : ℝ ↦ (t / β) ^ α) (β⁻¹ * α * (x / β) ^ (α - 1)) x :=
    hdiv.rpow_const (Or.inl (div_pos hx hβ).ne')
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t / β) ^ α))
      (Real.exp (-(x / β) ^ α) * (-(β⁻¹ * α * (x / β) ^ (α - 1)))) x :=
    hpow.neg.exp
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(t / β) ^ α))
      (-(Real.exp (-(x / β) ^ α) * (-(β⁻¹ * α * (x / β) ^ (α - 1))))) x :=
    hexp.const_sub 1
  have hev : cdf (TauCeti.Probability.weibullMeasure α β) =ᶠ[nhds x]
      fun t : ℝ ↦ 1 - Real.exp (-(t / β) ^ α) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [TauCeti.Probability.cdf_weibullMeasure_eq hα hβ]
    simp only [not_le.mpr ht, ↓reduceIte]
  have hd : -(Real.exp (-(x / β) ^ α) * (-(β⁻¹ * α * (x / β) ^ (α - 1)))) =
      TauCeti.Probability.weibullPDFReal α β x := by
    rw [TauCeti.Probability.weibullPDFReal_of_pos hα hβ hx, div_eq_mul_inv]
    ring
  exact (hd ▸ hsub).congr_of_eventuallyEq hev

/-- Derivative of `mobxiiwCdf`: for $\alpha, \beta, x > 0$, `mobxiiwCdf τ lam α β` is
differentiable at $x$ with derivative `mobxiiwPdf τ lam α β x`. -/
theorem hasDerivAt_mobxiiwCdf {τ lam α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (mobxiiwCdf τ lam α β) (mobxiiwPdf τ lam α β x) x := by
  obtain ⟨hG₀, hG₁⟩ := cdf_weibullMeasure_mem_Ioo hα hβ hx
  have h := hasDerivAt_mobxiiCdf (τ := τ) (lam := lam) hG₀ hG₁
    (hasDerivAt_cdf_weibullMeasure hα hβ hx)
  rw [mobxiiPdf_weibull_eq hα hβ] at h
  have hfun : mobxiiCdf (cdf (TauCeti.Probability.weibullMeasure α β)) τ lam =
      mobxiiwCdf τ lam α β :=
    funext (mobxiiCdf_weibull_eq hα hβ τ lam)
  rwa [hfun] at h

/-- Nonnegativity of `mobxiiwPdf` for $\tau, \lambda, \alpha, \beta > 0$. -/
theorem mobxiiwPdf_nonneg {τ lam α β x : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hα : 0 < α) (hβ : 0 < β) :
    0 ≤ mobxiiwPdf τ lam α β x := by
  rw [← mobxiiPdf_weibull_eq hα hβ]
  exact mobxiiPdf_nonneg hτ hlam (TauCeti.Probability.weibullPDFReal_nonneg α β x)

/-! ### Section 2.2: Modified odd Burr XII Kumaraswamy (MOBXIIK) -/

/-- MOBXIIK cumulative distribution function: for shape parameters $\tau, \lambda, a, b > 0$,
$F(x) = 1 - \left(1 + \left[\frac{2[1 - (1 - x^a)^b]}
{2 - [1 - (1 - x^a)^b][2 - (1 - x^a)^b]}\right]^\tau\right)^{-\lambda}$
for $0 < x < 1$, extended by $0$ for $x \le 0$ and $1$ for $1 \le x$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiikCdf (τ lam a b x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else
    1 - (1 + (2 * (1 - (1 - x ^ a) ^ b) /
      (2 - (1 - (1 - x ^ a) ^ b) *
        (2 - (1 - x ^ a) ^ b))) ^ τ) ^ (-lam)

/-- Evaluation of `mobxiikCdf` for $x \le 0$. -/
@[simp]
theorem mobxiikCdf_of_le_zero {x : ℝ} (hx : x ≤ 0) (τ lam a b : ℝ) :
    mobxiikCdf τ lam a b x = 0 := by
  simp only [mobxiikCdf, hx, ↓reduceIte]

/-- Evaluation of `mobxiikCdf` for $1 \le x$. -/
@[simp]
theorem mobxiikCdf_of_one_le {x : ℝ} (hx : 1 ≤ x) (τ lam a b : ℝ) :
    mobxiikCdf τ lam a b x = 1 := by
  simp only [mobxiikCdf, not_le.mpr (by linarith : 0 < x), hx, ↓reduceIte]

/-- Evaluation of `mobxiikCdf` on the open unit interval $0 < x < 1$. -/
theorem mobxiikCdf_of_mem_Ioo {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) (τ lam a b : ℝ) :
    mobxiikCdf τ lam a b x =
      1 - (1 + (2 * (1 - (1 - x ^ a) ^ b) /
        (2 - (1 - (1 - x ^ a) ^ b) *
          (2 - (1 - x ^ a) ^ b))) ^ τ) ^ (-lam) := by
  simp only [mobxiikCdf, not_le.mpr hx₀, not_le.mpr hx₁, ↓reduceIte]

/-- MOBXIIK probability density function:
$f(x) = \frac{2^\tau \tau \lambda a b x^{a - 1}(1 - x^a)^{b - 1}
\{2 + [1 - (1 - x^a)^b]^2\} [1 - (1 - x^a)^b]^{\tau - 1}}
{\{2 - [1 - (1 - x^a)^b][2 - (1 - x^a)^b]\}^{\tau + 1}}
\left\{1 + \left(\frac{2[1 - (1 - x^a)^b]}
{2 - [1 - (1 - x^a)^b][2 - (1 - x^a)^b]}\right)^\tau\right\}^{-(\lambda + 1)}$
on $0 < x < 1$, and $0$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiikPdf (τ lam a b x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    (2 ^ τ * τ * lam * a * b * x ^ (a - 1) * (1 - x ^ a) ^ (b - 1) *
      (2 + (1 - (1 - x ^ a) ^ b) ^ 2) *
      (1 - (1 - x ^ a) ^ b) ^ (τ - 1) /
      (2 - (1 - (1 - x ^ a) ^ b) *
        (2 - (1 - x ^ a) ^ b)) ^ (τ + 1)) *
      (1 + (2 * (1 - (1 - x ^ a) ^ b) /
        (2 - (1 - (1 - x ^ a) ^ b) *
          (2 - (1 - x ^ a) ^ b))) ^ τ) ^ (-(lam + 1))
  else 0

/-- Evaluation of `mobxiikPdf` on $0 < x < 1$. -/
theorem mobxiikPdf_of_mem_Ioo {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) (τ lam a b : ℝ) :
    mobxiikPdf τ lam a b x =
      (2 ^ τ * τ * lam * a * b * x ^ (a - 1) * (1 - x ^ a) ^ (b - 1) *
        (2 + (1 - (1 - x ^ a) ^ b) ^ 2) *
        (1 - (1 - x ^ a) ^ b) ^ (τ - 1) /
        (2 - (1 - (1 - x ^ a) ^ b) *
          (2 - (1 - x ^ a) ^ b)) ^ (τ + 1)) *
        (1 + (2 * (1 - (1 - x ^ a) ^ b) /
          (2 - (1 - (1 - x ^ a) ^ b) *
            (2 - (1 - x ^ a) ^ b))) ^ τ) ^ (-(lam + 1)) := by
  simp only [mobxiikPdf, hx₀, hx₁, and_self, ↓reduceIte]

/-- Evaluation of `mobxiikPdf` outside $0 < x < 1$. -/
theorem mobxiikPdf_of_not_mem_Ioo {x : ℝ} (hx : ¬ (0 < x ∧ x < 1)) (τ lam a b : ℝ) :
    mobxiikPdf τ lam a b x = 0 := by
  simp only [mobxiikPdf, hx, ↓reduceIte]

/-- For $a, b > 0$ and $x \in (0, 1)$, the Kumaraswamy CDF lies strictly inside $(0, 1)$. -/
private theorem cdf_kumaraswamyMeasure_mem_Ioo {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    0 < cdf (TauCeti.Probability.kumaraswamyMeasure a b) x ∧
      cdf (TauCeti.Probability.kumaraswamyMeasure a b) x < 1 := by
  rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc ha hb ⟨hx₀.le, hx₁.le⟩]
  have hxa_pos : 0 < x ^ a := Real.rpow_pos_of_pos hx₀ a
  have hxa_lt : x ^ a < 1 := Real.rpow_lt_one hx₀.le hx₁ ha
  have h1xa_pos : 0 < 1 - x ^ a := sub_pos.mpr hxa_lt
  have h1xa_lt : 1 - x ^ a < 1 := by linarith
  have hpow_pos : 0 < (1 - x ^ a) ^ b := Real.rpow_pos_of_pos h1xa_pos b
  have hpow_lt : (1 - x ^ a) ^ b < 1 := Real.rpow_lt_one h1xa_pos.le h1xa_lt hb
  exact ⟨by linarith, by linarith⟩

/-- Specializing `mobxiiCdf` to `TauCeti.Probability.kumaraswamyMeasure a b` ($a, b > 0$) yields
`mobxiikCdf τ lam a b` at every $x \in \mathbb{R}$. -/
theorem mobxiiCdf_kumaraswamy_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (τ lam x : ℝ) :
    mobxiiCdf (cdf (TauCeti.Probability.kumaraswamyMeasure a b)) τ lam x =
      mobxiikCdf τ lam a b x := by
  by_cases hx₀ : x ≤ 0
  · have hG : cdf (TauCeti.Probability.kumaraswamyMeasure a b) x ≤ 0 := by
      rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_nonpos ha hb hx₀]
    rw [mobxiiCdf_of_le_zero hG, mobxiikCdf_of_le_zero hx₀]
  · push Not at hx₀
    by_cases hx₁ : 1 ≤ x
    · have hG : 1 ≤ cdf (TauCeti.Probability.kumaraswamyMeasure a b) x := by
        rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_one_le hx₁]
      rw [mobxiiCdf_of_one_le hG, mobxiikCdf_of_one_le hx₁]
    · push Not at hx₁
      obtain ⟨hG₀, hG₁⟩ := cdf_kumaraswamyMeasure_mem_Ioo ha hb hx₀ hx₁
      rw [mobxiiCdf_of_mem_Ioo hG₀ hG₁, mobxiikCdf_of_mem_Ioo hx₀ hx₁,
        TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc ha hb ⟨hx₀.le, hx₁.le⟩]
      have hden :
          2 - (1 - (1 - x ^ a) ^ b) * (1 + (1 - (1 - x ^ a) ^ b)) =
            2 - (1 - (1 - x ^ a) ^ b) * (2 - (1 - x ^ a) ^ b) := by
        ring
      rw [hden]

/-- Specializing `mobxiiPdf` to `TauCeti.Probability.kumaraswamyMeasure a b` and
`TauCeti.Probability.kumaraswamyPDFReal a b` ($a, b > 0$) yields `mobxiikPdf τ lam a b` at every
$x \in \mathbb{R}$. -/
theorem mobxiiPdf_kumaraswamy_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (τ lam x : ℝ) :
    mobxiiPdf (cdf (TauCeti.Probability.kumaraswamyMeasure a b))
      (TauCeti.Probability.kumaraswamyPDFReal a b) τ lam x =
      mobxiikPdf τ lam a b x := by
  by_cases hx : 0 < x ∧ x < 1
  · obtain ⟨hG₀, hG₁⟩ := cdf_kumaraswamyMeasure_mem_Ioo ha hb hx.1 hx.2
    rw [mobxiiPdf_of_mem_Ioo hG₀ hG₁, mobxiikPdf_of_mem_Ioo hx.1 hx.2,
      TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc ha hb ⟨hx.1.le, hx.2.le⟩,
      TauCeti.Probability.kumaraswamyPDFReal_of_mem_Ioo ha hb hx]
    have hden :
        2 - (1 - (1 - x ^ a) ^ b) * (1 + (1 - (1 - x ^ a) ^ b)) =
           2 - (1 - (1 - x ^ a) ^ b) * (2 - (1 - x ^ a) ^ b) := by
      ring
    rw [hden]
    congr 2
    ring
  · have hnot : ¬ (0 < cdf (TauCeti.Probability.kumaraswamyMeasure a b) x ∧
        cdf (TauCeti.Probability.kumaraswamyMeasure a b) x < 1) := by
      rw [TauCeti.Probability.cdf_kumaraswamyMeasure_eq ha hb]
      split_ifs <;> simp_all
    rw [mobxiiPdf_of_not_mem_Ioo hnot, mobxiikPdf_of_not_mem_Ioo hx]

/-- Validity of `mobxiikCdf` as a cumulative distribution function: for
$\tau, \lambda, a, b > 0$, `mobxiikCdf τ lam a b` satisfies `ProbabilityTheory.IsCdf`. -/
theorem isCdf_mobxiikCdf {τ lam a b : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (ha : 0 < a) (hb : 0 < b) :
    IsCdf (mobxiikCdf τ lam a b) := by
  have hfun : mobxiikCdf τ lam a b =
      mobxiiCdf (cdf (TauCeti.Probability.kumaraswamyMeasure a b)) τ lam :=
    funext fun x ↦ (mobxiiCdf_kumaraswamy_eq ha hb τ lam x).symm
  rw [hfun]
  exact isCdf_mobxiiCdf (isCdf_cdf (TauCeti.Probability.kumaraswamyMeasure a b)) hτ hlam

/-- Differentiability of the Kumaraswamy CDF on $(0, 1)$ with derivative
`kumaraswamyPDFReal a b`. -/
theorem hasDerivAt_cdf_kumaraswamyMeasure {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (cdf (TauCeti.Probability.kumaraswamyMeasure a b))
      (TauCeti.Probability.kumaraswamyPDFReal a b x) x := by
  have h1xa : 0 < 1 - x ^ a := sub_pos.mpr (Real.rpow_lt_one hx₀.le hx₁ ha)
  have hxa : HasDerivAt (fun t : ℝ ↦ t ^ a) (a * x ^ (a - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx₀.ne')
  have hsub1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ a) (-(a * x ^ (a - 1))) x :=
    hxa.const_sub 1
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 - t ^ a) ^ b)
      ((-(a * x ^ (a - 1))) * b * (1 - x ^ a) ^ (b - 1)) x :=
    hsub1.rpow_const (Or.inl h1xa.ne')
  have hsub2 : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t ^ a) ^ b)
      (-((-(a * x ^ (a - 1))) * b * (1 - x ^ a) ^ (b - 1))) x :=
    hpow.const_sub 1
  have hev : cdf (TauCeti.Probability.kumaraswamyMeasure a b) =ᶠ[nhds x]
      fun t : ℝ ↦ 1 - (1 - t ^ a) ^ b := by
    filter_upwards [Ioo_mem_nhds hx₀ hx₁] with t ht
    rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc ha hb ⟨ht.1.le, ht.2.le⟩]
  have hd : -((-(a * x ^ (a - 1))) * b * (1 - x ^ a) ^ (b - 1)) =
      TauCeti.Probability.kumaraswamyPDFReal a b x := by
    rw [TauCeti.Probability.kumaraswamyPDFReal_of_mem_Ioo ha hb ⟨hx₀, hx₁⟩]
    ring
  exact (hd ▸ hsub2).congr_of_eventuallyEq hev

/-- Derivative of `mobxiikCdf`: for $a, b > 0$ and $0 < x < 1$, `mobxiikCdf τ lam a b` is
differentiable at $x$ with derivative `mobxiikPdf τ lam a b x`. -/
theorem hasDerivAt_mobxiikCdf {τ lam a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (mobxiikCdf τ lam a b) (mobxiikPdf τ lam a b x) x := by
  obtain ⟨hG₀, hG₁⟩ := cdf_kumaraswamyMeasure_mem_Ioo ha hb hx₀ hx₁
  have h := hasDerivAt_mobxiiCdf (τ := τ) (lam := lam) hG₀ hG₁
    (hasDerivAt_cdf_kumaraswamyMeasure ha hb hx₀ hx₁)
  rw [mobxiiPdf_kumaraswamy_eq ha hb] at h
  have hfun : mobxiiCdf (cdf (TauCeti.Probability.kumaraswamyMeasure a b)) τ lam =
      mobxiikCdf τ lam a b :=
    funext (mobxiiCdf_kumaraswamy_eq ha hb τ lam)
  rwa [hfun] at h

/-- Nonnegativity of `mobxiikPdf` for $\tau, \lambda, a, b > 0$. -/
theorem mobxiikPdf_nonneg {τ lam a b x : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (ha : 0 < a) (hb : 0 < b) :
    0 ≤ mobxiikPdf τ lam a b x := by
  rw [← mobxiiPdf_kumaraswamy_eq ha hb]
  exact mobxiiPdf_nonneg hτ hlam (TauCeti.Probability.kumaraswamyPDFReal_nonneg a b x)

/-! ### Section 2.3: Modified odd Burr XII Normal (MOBXIIN) -/

/-- MOBXIIN cumulative distribution function: for shape parameters $\tau, \lambda > 0$, location
$\mu \in \mathbb{R}$, and scale $\sigma > 0$,
$F(x) = 1 - \left(1 + \left[\frac{2\Phi(z)}
{2 - \Phi(z)[1 + \Phi(z)]}\right]^\tau\right)^{-\lambda}$,
where $z = (x - \mu)/\sigma$ and $\Phi$ is the standard normal CDF `cdf (gaussianReal 0 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiinCdf (τ lam μ σ x : ℝ) : ℝ :=
  1 - (1 + (2 * cdf (gaussianReal 0 1) ((x - μ) / σ) /
    (2 - cdf (gaussianReal 0 1) ((x - μ) / σ) *
      (1 + cdf (gaussianReal 0 1) ((x - μ) / σ)))) ^ τ) ^ (-lam)

/-- Unfolding lemma for `mobxiinCdf`. -/
theorem mobxiinCdf_apply (τ lam μ σ x : ℝ) :
    mobxiinCdf τ lam μ σ x =
      1 - (1 + (2 * cdf (gaussianReal 0 1) ((x - μ) / σ) /
        (2 - cdf (gaussianReal 0 1) ((x - μ) / σ) *
          (1 + cdf (gaussianReal 0 1) ((x - μ) / σ)))) ^ τ) ^ (-lam) := by
  rw [mobxiinCdf]

/-- MOBXIIN probability density function:
$f(x) = \frac{2^\tau \tau \lambda \sigma^{-1} \phi(z) [2 + \Phi(z)^2] \Phi(z)^{\tau - 1}}
{\{2 - \Phi(z)[1 + \Phi(z)]\}^{\tau + 1}}
\left\{1 + \left[\frac{2\Phi(z)}{2 - \Phi(z)[1 + \Phi(z)]}\right]^\tau\right\}^{-(\lambda + 1)}$,
where $z = (x - \mu)/\sigma$, $\phi = \text{gaussianPDFReal}\;0\;1$, and
$\Phi = \text{cdf}(\text{gaussianReal}\;0\;1)$, including the chain-rule Jacobian factor
$\sigma^{-1}$ from $\frac{d}{dx}\Phi((x - \mu)/\sigma) = \sigma^{-1}\phi((x - \mu)/\sigma)$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiinPdf (τ lam μ σ x : ℝ) : ℝ :=
  (2 ^ τ * τ * lam * (σ⁻¹ * gaussianPDFReal 0 1 ((x - μ) / σ)) *
    (2 + cdf (gaussianReal 0 1) ((x - μ) / σ) ^ 2) *
    cdf (gaussianReal 0 1) ((x - μ) / σ) ^ (τ - 1) /
    (2 - cdf (gaussianReal 0 1) ((x - μ) / σ) *
      (1 + cdf (gaussianReal 0 1) ((x - μ) / σ))) ^ (τ + 1)) *
    (1 + (2 * cdf (gaussianReal 0 1) ((x - μ) / σ) /
      (2 - cdf (gaussianReal 0 1) ((x - μ) / σ) *
        (1 + cdf (gaussianReal 0 1) ((x - μ) / σ)))) ^ τ) ^ (-(lam + 1))

/-- Unfolding lemma for `mobxiinPdf`. -/
theorem mobxiinPdf_apply (τ lam μ σ x : ℝ) :
    mobxiinPdf τ lam μ σ x =
      (2 ^ τ * τ * lam * (σ⁻¹ * gaussianPDFReal 0 1 ((x - μ) / σ)) *
        (2 + cdf (gaussianReal 0 1) ((x - μ) / σ) ^ 2) *
        cdf (gaussianReal 0 1) ((x - μ) / σ) ^ (τ - 1) /
        (2 - cdf (gaussianReal 0 1) ((x - μ) / σ) *
          (1 + cdf (gaussianReal 0 1) ((x - μ) / σ))) ^ (τ + 1)) *
        (1 + (2 * cdf (gaussianReal 0 1) ((x - μ) / σ) /
          (2 - cdf (gaussianReal 0 1) ((x - μ) / σ) *
            (1 + cdf (gaussianReal 0 1) ((x - μ) / σ)))) ^ τ) ^ (-(lam + 1)) := by
  rw [mobxiinPdf]

/-- Unscaled MOBXIIN formula substituting $\phi(z)$ directly without the Jacobian factor
$\sigma^{-1}$, equal to $\sigma \cdot \text{mobxiinPdf}(\tau, \lambda, \mu, \sigma, x)$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiinPdfPaperUnscaled (τ lam μ σ x : ℝ) : ℝ :=
  (2 ^ τ * τ * lam * gaussianPDFReal 0 1 ((x - μ) / σ) *
    (2 + cdf (gaussianReal 0 1) ((x - μ) / σ) ^ 2) *
    cdf (gaussianReal 0 1) ((x - μ) / σ) ^ (τ - 1) /
    (2 - cdf (gaussianReal 0 1) ((x - μ) / σ) *
      (1 + cdf (gaussianReal 0 1) ((x - μ) / σ))) ^ (τ + 1)) *
    (1 + (2 * cdf (gaussianReal 0 1) ((x - μ) / σ) /
      (2 - cdf (gaussianReal 0 1) ((x - μ) / σ) *
        (1 + cdf (gaussianReal 0 1) ((x - μ) / σ)))) ^ τ) ^ (-(lam + 1))

/-- Relation between the true `mobxiinPdf` and the unscaled display `mobxiinPdfPaperUnscaled`. -/
theorem mobxiinPdf_eq_inv_mul_paperUnscaled (τ lam μ σ x : ℝ) :
    mobxiinPdf τ lam μ σ x = σ⁻¹ * mobxiinPdfPaperUnscaled τ lam μ σ x := by
  rw [mobxiinPdf, mobxiinPdfPaperUnscaled]
  ring

/-- For $\sigma \neq 0$, `mobxiinPdfPaperUnscaled` equals $\sigma$ times `mobxiinPdf`. -/
theorem mobxiinPdfPaperUnscaled_eq_mul_mobxiinPdf {σ : ℝ} (hσ : σ ≠ 0) (τ lam μ x : ℝ) :
    mobxiinPdfPaperUnscaled τ lam μ σ x = σ * mobxiinPdf τ lam μ σ x := by
  rw [mobxiinPdf_eq_inv_mul_paperUnscaled, ← mul_assoc, mul_inv_cancel₀ hσ, one_mul]

/-- Helper: for $\sigma > 0$, the `NNReal` variance `Real.toNNReal (σ ^ 2)` is nonzero and has
square root $\sigma$. -/
private theorem toNNReal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    Real.toNNReal (σ ^ 2) ≠ 0 := by
  intro h
  have hcoe : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal h
  rw [Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)] at hcoe
  exact (sq_pos_of_pos hσ).ne' hcoe

private theorem sqrt_coe_toNNReal_sq {σ : ℝ} (hσ : 0 < σ) :
    √((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ := by
  rw [Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ), Real.sqrt_sq hσ.le]

/-- **MOBXIIN CDF identity**: specializing `mobxiiCdf` to
`gaussianReal μ (Real.toNNReal (σ ^ 2))` ($\sigma > 0$) yields `mobxiinCdf τ lam μ σ` at every
$x \in \mathbb{R}$. -/
theorem mobxiiCdf_gaussian_eq {σ : ℝ} (hσ : 0 < σ) (τ lam μ x : ℝ) :
    mobxiiCdf (cdf (gaussianReal μ (Real.toNNReal (σ ^ 2)))) τ lam x =
      mobxiinCdf τ lam μ σ x := by
  have hv := toNNReal_sq_ne_zero hσ
  rw [mobxiiCdf_of_mem_Ioo
      (TauCeti.Probability.cdf_gaussianReal_pos μ hv x)
      (TauCeti.Probability.cdf_gaussianReal_lt_one μ hv x),
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv x,
    sqrt_coe_toNNReal_sq hσ, mobxiinCdf_apply]

/-- **MOBXIIN PDF identity**: specializing `mobxiiPdf` to
`gaussianReal μ (Real.toNNReal (σ ^ 2))` and `gaussianPDFReal μ (Real.toNNReal (σ ^ 2))`
($\sigma > 0$) yields `mobxiinPdf τ lam μ σ` at every $x \in \mathbb{R}$. -/
theorem mobxiiPdf_gaussian_eq {σ : ℝ} (hσ : 0 < σ) (τ lam μ x : ℝ) :
    mobxiiPdf (cdf (gaussianReal μ (Real.toNNReal (σ ^ 2))))
      (gaussianPDFReal μ (Real.toNNReal (σ ^ 2))) τ lam x =
      mobxiinPdf τ lam μ σ x := by
  have hv := toNNReal_sq_ne_zero hσ
  rw [mobxiiPdf_of_mem_Ioo
      (TauCeti.Probability.cdf_gaussianReal_pos μ hv x)
      (TauCeti.Probability.cdf_gaussianReal_lt_one μ hv x),
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv x,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μ _ x,
    sqrt_coe_toNNReal_sq hσ, mobxiinPdf_apply]
  ring

/-- **Validity of `mobxiinCdf` as a cumulative distribution function**: for
$\tau, \lambda, \sigma > 0$ and $\mu \in \mathbb{R}$, `mobxiinCdf τ lam μ σ` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_mobxiinCdf {τ lam μ σ : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hσ : 0 < σ) :
    IsCdf (mobxiinCdf τ lam μ σ) := by
  have hfun : mobxiinCdf τ lam μ σ =
      mobxiiCdf (cdf (gaussianReal μ (Real.toNNReal (σ ^ 2)))) τ lam :=
    funext fun x ↦ (mobxiiCdf_gaussian_eq hσ τ lam μ x).symm
  rw [hfun]
  exact isCdf_mobxiiCdf
    (isCdf_cdf (gaussianReal μ (Real.toNNReal (σ ^ 2)))) hτ hlam

/-- **Derivative of `mobxiinCdf`**: for $\sigma > 0$ and every $x \in \mathbb{R}$,
`mobxiinCdf τ lam μ σ` is differentiable at $x$ with derivative `mobxiinPdf τ lam μ σ x`. -/
theorem hasDerivAt_mobxiinCdf {τ lam μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (mobxiinCdf τ lam μ σ) (mobxiinPdf τ lam μ σ x) x := by
  have hv := toNNReal_sq_ne_zero hσ
  have h := hasDerivAt_mobxiiCdf (τ := τ) (lam := lam)
    (TauCeti.Probability.cdf_gaussianReal_pos μ hv x)
    (TauCeti.Probability.cdf_gaussianReal_lt_one μ hv x)
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal μ hv x)
  rw [mobxiiPdf_gaussian_eq hσ] at h
  have hfun : mobxiiCdf (cdf (gaussianReal μ (Real.toNNReal (σ ^ 2)))) τ lam =
      mobxiinCdf τ lam μ σ :=
    funext (mobxiiCdf_gaussian_eq hσ τ lam μ)
  rwa [hfun] at h

/-- Nonnegativity of `mobxiinPdf` for $\tau, \lambda, \sigma > 0$. -/
theorem mobxiinPdf_nonneg {τ lam μ σ : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hσ : 0 < σ) (x : ℝ) :
    0 ≤ mobxiinPdf τ lam μ σ x := by
  rw [← mobxiiPdf_gaussian_eq hσ]
  exact mobxiiPdf_nonneg hτ hlam (gaussianPDFReal_nonneg μ _ x)

end Papers.arxiv_2510_17567
