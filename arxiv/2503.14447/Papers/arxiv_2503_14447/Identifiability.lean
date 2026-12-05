module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_14447.LogLogisticIntegrals

import TauCeti.Probability.Distributions.LogLogistic.Moments

/-!
# Log-Logistic Density Identifiability, Population DPD Optimality, and Objective Gradient

This module establishes:
1. Lebesgue-a.e. identifiability of the two-parameter log-logistic density family
   (`logLogisticPDFReal_ae_eq_iff`), cross-density power and log-density integrability, and strict
   population DPD maximization at the true parameter $(\alpha_0, \beta_0)$.
2. Exact partial derivatives of the empirical DPD objective `llEmpiricalDPDObjective` with respect
   to $\alpha$ and $\beta$, connecting $\nabla H_{n,\tau} = (1 + \tau) U_{n,\tau}$.

## Main declarations

- **Identifiability & population DPD optimality**: `logLogisticPDFReal_ae_eq_iff`,
  `logLogisticPDFReal_ae_eq_Ioi_iff`, `integrable_logLogisticPDFReal_rpow_logLogisticMeasure`,
  `integrableOn_logLogisticPDFReal_rpow_mul_pdf`,
  `integrable_log_logLogisticPDFReal_logLogisticMeasure`, `integrableOn_logLogisticPDFReal_mul_log`,
  `llPopulationDPDObjective`, `llPopulationDPDObjective_eq_integral`,
  `llPopulationDPDObjective_zero_eq_integral`, `llPopulationDPDObjective_le_self`,
  `llPopulationDPDObjective_lt_self`.
- **Empirical DPD objective gradient**: `llRawScoreAlpha`, `llRawScoreBeta`, `llScoreVec`,
  `hasDerivAt_logLogisticPDFReal_rpow_alpha`, `hasDerivAt_logLogisticPDFReal_rpow_beta`,
  `hasDerivAt_logLogisticPDFReal_alpha`, `hasDerivAt_logLogisticPDFReal_beta`,
  `hasDerivAt_llEmpiricalDPDObjective_alpha`, `hasDerivAt_llEmpiricalDPDObjective_beta`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\label{sec:2}`,
  lines 153–215; Section 4.1, Propositions 3–4): identifiability, strict population DPD optimality,
  and estimating equations $\nabla H_{n,\tau} = 0$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix

/-! ### 1. Identifiability and strict population DPD maximization -/

/-- Two positive-parameter log-logistic densities agree Lebesgue-almost everywhere if and only if
their scale and shape parameters coincide. -/
theorem logLogisticPDFReal_ae_eq_iff {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    (TauCeti.Probability.logLogisticPDFReal α₁ β₁ =ᵐ[volume]
      TauCeti.Probability.logLogisticPDFReal α₂ β₂) ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨fun hae ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hmeas : TauCeti.Probability.logLogisticMeasure α₁ β₁ =
      TauCeti.Probability.logLogisticMeasure α₂ β₂ := by
    rw [TauCeti.Probability.logLogisticMeasure_eq_withDensity,
      TauCeti.Probability.logLogisticMeasure_eq_withDensity]
    exact withDensity_congr_ae (hae.mono fun _ h ↦ by
      simp only [TauCeti.Probability.logLogisticPDF_eq_ofReal, h])
  have hcdf1 := congrArg (fun μ ↦ ProbabilityTheory.cdf μ α₁) hmeas
  rw [TauCeti.Probability.cdf_logLogisticMeasure_eq hα₁ hβ₁ α₁,
    TauCeti.Probability.cdf_logLogisticMeasure_eq hα₂ hβ₂ α₁,
    ite_eq_right hα₁.not_ge, ite_eq_right hα₁.not_ge, div_self hα₁.ne', Real.one_rpow] at hcdf1
  have hpow1 : (α₁ / α₂) ^ (-β₂) = 1 := by linarith [inv_injective hcdf1]
  have hlog1 : Real.log (α₁ / α₂) = 0 := by
    have h := congrArg Real.log hpow1
    rw [Real.log_rpow (div_pos hα₁ hα₂), Real.log_one] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hβ₂.ne')
  have hα : α₁ = α₂ := (div_eq_one_iff_eq hα₂.ne').mp <| by
    rw [← Real.exp_log (div_pos hα₁ hα₂), hlog1, Real.exp_zero]
  subst hα
  have h2α : 0 < 2 * α₁ := by positivity
  have hcdf2 := congrArg (fun μ ↦ ProbabilityTheory.cdf μ (2 * α₁)) hmeas
  rw [TauCeti.Probability.cdf_logLogisticMeasure_eq hα₁ hβ₁ (2 * α₁),
    TauCeti.Probability.cdf_logLogisticMeasure_eq hα₁ hβ₂ (2 * α₁),
    ite_eq_right h2α.not_ge, ite_eq_right h2α.not_ge, mul_div_cancel_right₀ 2 hα₁.ne'] at hcdf2
  have hlog2 := congrArg Real.log (show (2 : ℝ) ^ (-β₁) = (2 : ℝ) ^ (-β₂) by
    linarith [inv_injective hcdf2])
  rw [Real.log_rpow two_pos, Real.log_rpow two_pos] at hlog2
  exact ⟨rfl, by linarith [mul_right_cancel₀ (Real.log_pos one_lt_two).ne' hlog2]⟩

/-- Two positive-parameter log-logistic densities agree almost everywhere on `(0, ∞)` if and only
if their scale and shape parameters coincide. -/
theorem logLogisticPDFReal_ae_eq_Ioi_iff {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    (TauCeti.Probability.logLogisticPDFReal α₁ β₁ =ᵐ[volume.restrict (Set.Ioi 0)]
      TauCeti.Probability.logLogisticPDFReal α₂ β₂) ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  rw [← logLogisticPDFReal_ae_eq_iff hα₁ hβ₁ hα₂ hβ₂]
  refine ⟨fun h ↦ ?_, ae_restrict_of_ae⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at h
  filter_upwards [h] with x hx
  by_cases hpos : 0 < x
  · exact hx hpos
  · rw [TauCeti.Probability.logLogisticPDFReal_of_nonpos (not_lt.mp hpos),
      TauCeti.Probability.logLogisticPDFReal_of_nonpos (not_lt.mp hpos)]

/-- Polynomial-in-`x⁻ᵋ` bound on `|log x| ^ k` for `x ∈ (0, 1]`. -/
theorem abs_log_pow_le_rpow_of_le_one {x ε : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hε : 0 < ε)
    (k : ℕ) : |Real.log x| ^ k ≤ (ε⁻¹) ^ k * x ^ (-((k : ℝ) * ε)) := by
  have h := (Real.abs_log_mul_self_rpow_lt x ε hx hx1 hε).le
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx ε
  rw [abs_mul, abs_of_pos hxe, ← le_div_iff₀ hxe, one_div, div_eq_mul_inv,
    ← Real.rpow_neg hx.le] at h
  have hpow := pow_le_pow_left₀ (abs_nonneg _) h k
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le] at hpow
  simpa [mul_comm] using hpow

/-- Integrability of `|log x| ^ k * x ^ q` under `logLogisticMeasure α₀ β₀` when `|q| < β₀`. -/
theorem integrable_abs_log_pow_mul_rpow_logLogisticMeasure {α₀ β₀ q : ℝ} (hα₀ : 0 < α₀)
    (hβ₀ : 0 < β₀) (hq : |q| < β₀) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |Real.log x| ^ k * x ^ q)
      (TauCeti.Probability.logLogisticMeasure α₀ β₀) := by
  let ε : ℝ := (β₀ - |q|) / (2 * ((k : ℝ) + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hq) (by positivity)
  have hkε : (k : ℝ) * ε < β₀ - |q| := by
    dsimp only [ε]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [sub_pos.mpr hq, Nat.cast_nonneg (α := ℝ) k]
  have hq1 : |q - (k : ℝ) * ε| < β₀ := by
    have htri : |q - (k : ℝ) * ε| ≤ |q| + |(k : ℝ) * ε| := abs_sub _ _
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hε.le)] at htri; linarith
  have hq2 : |q + (k : ℝ) * ε| < β₀ := by
    have htri : |q + (k : ℝ) * ε| ≤ |q| + |(k : ℝ) * ε| := abs_add_le _ _
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hε.le)] at htri; linarith
  have hint1 := (TauCeti.Probability.integrable_rpow_logLogisticMeasure_iff hα₀ hβ₀ _).mpr hq1
  have hint2 := (TauCeti.Probability.integrable_rpow_logLogisticMeasure_iff hα₀ hβ₀ _).mpr hq2
  refine ((hint1.add hint2).const_mul ((ε⁻¹) ^ k)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure α₀ β₀] with x hx
  have hx0 : 0 < x := hx
  have hlogk : |Real.log x| ^ k ≤ (ε⁻¹) ^ k * (x ^ (-((k : ℝ) * ε)) + x ^ ((k : ℝ) * ε)) := by
    rcases le_or_gt x 1 with hle | hgt
    · exact (abs_log_pow_le_rpow_of_le_one hx0 hle hε k).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hx0.le _))
          (by positivity))
    · have h1 := abs_log_pow_le_rpow_of_le_one (inv_pos.mpr hx0) (inv_le_one_of_one_le₀ hgt.le) hε k
      rw [Real.log_inv, abs_neg, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg hx0.le _)) (by positivity))
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) k) (Real.rpow_nonneg hx0.le q))]
  calc |Real.log x| ^ k * x ^ q
      ≤ (ε⁻¹) ^ k * (x ^ (-((k : ℝ) * ε)) + x ^ ((k : ℝ) * ε)) * x ^ q :=
        mul_le_mul_of_nonneg_right hlogk (Real.rpow_nonneg hx0.le q)
    _ = (ε⁻¹) ^ k * (x ^ (q - (k : ℝ) * ε) + x ^ (q + (k : ℝ) * ε)) := by
        rw [mul_assoc, add_mul, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
          show -((k : ℝ) * ε) + q = q - (k : ℝ) * ε by ring,
          show (k : ℝ) * ε + q = q + (k : ℝ) * ε by ring]

/-- Near-zero power-law upper bound on `logLogisticPDFReal α β x` for `x > 0`. -/
theorem logLogisticPDFReal_le_near_zero {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    TauCeti.Probability.logLogisticPDFReal α β x ≤ (β / α ^ β) * x ^ (β - 1) := by
  rw [logLogisticPDFReal_eq_paper hα hβ hx]
  have hαβ := Real.rpow_pos_of_pos hα β; have hxβ := Real.rpow_pos_of_pos hx β
  have hden : α ^ (2 * β) ≤ (x ^ β + α ^ β) ^ 2 := by
    have h2 := pow_le_pow_left₀ hαβ.le (show α ^ β ≤ x ^ β + α ^ β by linarith) 2
    rwa [← Real.rpow_natCast (α ^ β) 2, ← Real.rpow_mul hα.le, Nat.cast_ofNat, mul_comm β 2] at h2
  calc β * α ^ β * x ^ (β - 1) / (x ^ β + α ^ β) ^ 2
      ≤ β * α ^ β * x ^ (β - 1) / α ^ (2 * β) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hα _) hden
    _ = (β / α ^ β) * x ^ (β - 1) := by
        rw [show 2 * β = β + β by ring, Real.rpow_add hα]; field_simp [hαβ.ne']

/-- Large-`x` power-law upper bound on `logLogisticPDFReal α β x` for `x > 0`. -/
theorem logLogisticPDFReal_le_near_top {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    TauCeti.Probability.logLogisticPDFReal α β x ≤ (β * α ^ β) * x ^ (-β - 1) := by
  rw [logLogisticPDFReal_eq_paper hα hβ hx]
  have hαβ := Real.rpow_pos_of_pos hα β; have hxβ := Real.rpow_pos_of_pos hx β
  have hden : x ^ (2 * β) ≤ (x ^ β + α ^ β) ^ 2 := by
    have h2 := pow_le_pow_left₀ hxβ.le (show x ^ β ≤ x ^ β + α ^ β by linarith) 2
    rwa [← Real.rpow_natCast (x ^ β) 2, ← Real.rpow_mul hx.le, Nat.cast_ofNat, mul_comm β 2] at h2
  calc β * α ^ β * x ^ (β - 1) / (x ^ β + α ^ β) ^ 2
      ≤ β * α ^ β * x ^ (β - 1) / x ^ (2 * β) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hden
    _ = (β * α ^ β) * x ^ (-β - 1) := by rw [mul_div_assoc, ← Real.rpow_sub hx]; congr 2; ring

/-- Integrability of `x ↦ (logLogisticPDFReal α β x) ^ τ` with respect to
`logLogisticMeasure α₀ β₀` under the sharp cross-moment condition `0 < β₀ + τ * (β - 1)`. -/
theorem integrable_logLogisticPDFReal_rpow_logLogisticMeasure {α₀ β₀ α β τ : ℝ} (hα₀ : 0 < α₀)
    (hβ₀ : 0 < β₀) (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) (hcross : 0 < β₀ + τ * (β - 1)) :
    Integrable (fun x ↦ (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ)
      (TauCeti.Probability.logLogisticMeasure α₀ β₀) := by
  have := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hα₀ hβ₀
  let q : ℝ := min 0 (τ * (β - 1))
  have hq_abs : |q| < β₀ := by
    rw [abs_of_nonpos (min_le_left _ _)]; dsimp only [q]; rw [neg_lt, lt_min_iff]
    exact ⟨by linarith, by linarith⟩
  have hdom : Integrable (fun x : ℝ ↦ (β / α ^ β) ^ τ * x ^ q + (β * α ^ β) ^ τ)
      (TauCeti.Probability.logLogisticMeasure α₀ β₀) :=
    (((TauCeti.Probability.integrable_rpow_logLogisticMeasure_iff hα₀ hβ₀ q).mpr hq_abs).const_mul
      _).add (integrable_const _)
  refine hdom.mono'
    ((TauCeti.Probability.measurable_logLogisticPDFReal α β).pow_const τ).aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure α₀ β₀] with x hx
  have hx0 : 0 < x := hx
  have hf_nn := TauCeti.Probability.logLogisticPDFReal_nonneg α β x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hf_nn τ)]
  rcases le_or_gt x 1 with hle | hgt
  · have h1 := Real.rpow_le_rpow hf_nn (logLogisticPDFReal_le_near_zero hα hβ hx0) hτ
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le,
      mul_comm (β - 1) τ] at h1
    have h2 : x ^ (τ * (β - 1)) ≤ x ^ q :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hle (min_le_right _ _)
    linarith [mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity : 0 ≤ β / α ^ β) τ),
      Real.rpow_nonneg (by positivity : 0 ≤ β * α ^ β) τ]
  · have h1 := Real.rpow_le_rpow hf_nn (logLogisticPDFReal_le_near_top hα hβ hx0) hτ
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le] at h1
    have h2 : x ^ ((-β - 1) * τ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by nlinarith)
    have h3 : (β * α ^ β) ^ τ * x ^ ((-β - 1) * τ) ≤ (β * α ^ β) ^ τ := by
      simpa using mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity) τ)
    linarith [mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ β / α ^ β) τ)
      (Real.rpow_nonneg hx0.le q)]

/-- Cross-term integrability on `(0, ∞)` of `(logLogisticPDFReal α β x) ^ τ * f_{α₀,β₀}(x)`. -/
theorem integrableOn_logLogisticPDFReal_rpow_mul_pdf {α₀ β₀ α β τ : ℝ} (hα₀ : 0 < α₀)
    (hβ₀ : 0 < β₀) (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) (hcross : 0 < β₀ + τ * (β - 1)) :
    IntegrableOn
      (fun x ↦ (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ *
        TauCeti.Probability.logLogisticPDFReal α₀ β₀ x) (Set.Ioi 0) :=
  (integrable_logLogisticMeasure_iff _).mp
    (integrable_logLogisticPDFReal_rpow_logLogisticMeasure hα₀ hβ₀ hα hβ hτ hcross)

/-- Integrability of `x ↦ Real.log (logLogisticPDFReal α β x)` with respect to
`logLogisticMeasure α₀ β₀` for all positive parameters. -/
theorem integrable_log_logLogisticPDFReal_logLogisticMeasure {α₀ β₀ α β : ℝ} (hα₀ : 0 < α₀)
    (hβ₀ : 0 < β₀) (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x ↦ Real.log (TauCeti.Probability.logLogisticPDFReal α β x))
      (TauCeti.Probability.logLogisticMeasure α₀ β₀) := by
  have := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hα₀ hβ₀
  have hlog_int : Integrable (fun x : ℝ ↦ |Real.log x|)
      (TauCeti.Probability.logLogisticMeasure α₀ β₀) := by
    simpa [pow_one, Real.rpow_zero, mul_one] using
      integrable_abs_log_pow_mul_rpow_logLogisticMeasure hα₀ hβ₀ (q := 0) (by simpa using hβ₀) 1
  let C₁ : ℝ := |Real.log (β / α)| + (|β - 1| + 2 * β) * |Real.log α| + 2 * Real.log 2
  let C₂ : ℝ := |β - 1| + 2 * β
  refine ((integrable_const C₁).add (hlog_int.const_mul C₂)).mono'
    (TauCeti.Probability.measurable_logLogisticPDFReal α β).log.aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure α₀ β₀] with x hx
  have hx0 : 0 < x := hx; have hxa := div_pos hx0 hα
  have hu := Real.rpow_pos_of_pos hxa β; have h1u : 0 < 1 + (x / α) ^ β := by linarith
  have hlog1u : |Real.log (1 + (x / α) ^ β)| ≤ Real.log 2 + β * |Real.log (x / α)| := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    rcases le_or_gt ((x / α) ^ β) 1 with hle | hgt
    · linarith [Real.log_le_log h1u (show 1 + (x / α) ^ β ≤ 2 by linarith),
        mul_nonneg hβ.le (abs_nonneg (Real.log (x / α)))]
    · have h1 := Real.log_le_log h1u (show 1 + (x / α) ^ β ≤ 2 * (x / α) ^ β by linarith)
      rw [Real.log_mul two_ne_zero hu.ne', Real.log_rpow hxa] at h1
      linarith [mul_le_mul_of_nonneg_left (le_abs_self (Real.log (x / α))) hβ.le]
  have hlogf : Real.log (TauCeti.Probability.logLogisticPDFReal α β x) =
      Real.log (β / α) + (β - 1) * Real.log (x / α) - 2 * Real.log (1 + (x / α) ^ β) := by
    rw [TauCeti.Probability.logLogisticPDFReal_of_pos hα hβ hx0,
      Real.log_div (mul_pos (div_pos hβ hα) (Real.rpow_pos_of_pos hxa _)).ne'
        (sq_pos_of_pos h1u).ne',
      Real.log_mul (div_pos hβ hα).ne' (Real.rpow_pos_of_pos hxa _).ne', Real.log_rpow hxa,
      Real.log_pow]
    push_cast; ring
  have h1 := abs_sub (Real.log (β / α) + (β - 1) * Real.log (x / α))
    (2 * Real.log (1 + (x / α) ^ β))
  have h2 := abs_add_le (Real.log (β / α)) ((β - 1) * Real.log (x / α))
  rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1; rw [abs_mul] at h2
  have hlogxa : |Real.log (x / α)| ≤ |Real.log x| + |Real.log α| := by
    rw [Real.log_div hx0.ne' hα.ne']; exact abs_sub _ _
  simp only [Pi.add_apply]; rw [Real.norm_eq_abs, hlogf]; dsimp only [C₁, C₂]
  nlinarith [abs_nonneg (β - 1), hβ.le]

/-- Integrability on `(0, ∞)` of `f_{α₀,β₀}(x) * Real.log (f_{α,β}(x))` for positive parameters.
-/
theorem integrableOn_logLogisticPDFReal_mul_log {α₀ β₀ α β : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn
      (fun x ↦ TauCeti.Probability.logLogisticPDFReal α₀ β₀ x *
        Real.log (TauCeti.Probability.logLogisticPDFReal α β x)) (Set.Ioi 0) :=
  ((integrable_logLogisticMeasure_iff _).mp
    (integrable_log_logLogisticPDFReal_logLogisticMeasure hα₀ hβ₀ hα hβ)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- Population DPD objective functional specialized to the log-logistic parametric family with
true parameters `(α₀, β₀)` and candidate parameters `(α, β)`. -/
def llPopulationDPDObjective (τ α₀ β₀ α β : ℝ) : ℝ :=
  populationDPDObjective (volume.restrict (Set.Ioi 0))
    (TauCeti.Probability.logLogisticPDFReal α₀ β₀)
    (fun p : ℝ × ℝ ↦ TauCeti.Probability.logLogisticPDFReal p.1 p.2) τ (α, β)

/-- Definitional unfolding of `llPopulationDPDObjective`. -/
theorem llPopulationDPDObjective_def (τ α₀ β₀ α β : ℝ) :
    llPopulationDPDObjective τ α₀ β₀ α β =
      populationDPDObjective (volume.restrict (Set.Ioi 0))
        (TauCeti.Probability.logLogisticPDFReal α₀ β₀)
        (fun p : ℝ × ℝ ↦ TauCeti.Probability.logLogisticPDFReal p.1 p.2) τ (α, β) := by rfl

/-- Integral representation of `llPopulationDPDObjective` for `0 < τ` against
`logLogisticMeasure α₀ β₀` and Euler's beta function. -/
theorem llPopulationDPDObjective_eq_integral {τ α β : ℝ} (α₀ β₀ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) (hmom : dpdMomentCondition β τ) :
    llPopulationDPDObjective τ α₀ β₀ α β =
      (1 + 1 / τ) * ∫ x, (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ
          ∂(TauCeti.Probability.logLogisticMeasure α₀ β₀) -
        (β / α) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) - 1 / τ := by
  rw [llPopulationDPDObjective_def, populationDPDObjective_pos _ _ _ hτ,
    integral_logLogisticMeasure_eq_setIntegral,
    integral_logLogisticPDFReal_rpow_one_add hα hβ hτ.le hmom]

/-- At `τ = 0`, `llPopulationDPDObjective` equals the expected log-likelihood under
`logLogisticMeasure α₀ β₀`. -/
theorem llPopulationDPDObjective_zero_eq_integral (α₀ β₀ α β : ℝ) :
    llPopulationDPDObjective 0 α₀ β₀ α β =
      ∫ x, Real.log (TauCeti.Probability.logLogisticPDFReal α β x)
        ∂(TauCeti.Probability.logLogisticMeasure α₀ β₀) := by
  rw [llPopulationDPDObjective_def, populationDPDObjective_zero,
    integral_logLogisticMeasure_eq_setIntegral]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

private lemma integral_logLogisticPDFReal_Ioi_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Set.Ioi (0 : ℝ), TauCeti.Probability.logLogisticPDFReal α β x = 1 := by
  simpa [llBetaP_zero hβ.ne', llBetaQ_zero hβ.ne', beta_one_one] using
    integral_logLogisticPDFReal_rpow_one_add hα hβ le_rfl (dpdMomentCondition_zero β)

/-- Population DPD optimality for the log-logistic family: the population objective at `(α, β)`
never exceeds its value at the true parameter `(α₀, β₀)`. -/
theorem llPopulationDPDObjective_le_self {τ α₀ β₀ α β : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) (hmom₀ : dpdMomentCondition β₀ τ)
    (hmom : dpdMomentCondition β τ) (hcross : 0 < β₀ + τ * (β - 1)) :
    llPopulationDPDObjective τ α₀ β₀ α β ≤ llPopulationDPDObjective τ α₀ β₀ α₀ β₀ := by
  rw [llPopulationDPDObjective_def, llPopulationDPDObjective_def]
  rcases hτ.eq_or_lt with rfl | hτpos
  · exact populationDPDObjective_zero_le_self
      (f := fun p : ℝ × ℝ ↦ TauCeti.Probability.logLogisticPDFReal p.1 p.2)
      (θ₀ := (α₀, β₀)) (θ := (α, β))
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦
        TauCeti.Probability.logLogisticPDFReal_pos hα₀ hβ₀ hx)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦
        TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx)
      (integral_logLogisticPDFReal_Ioi_eq_one hα₀ hβ₀)
      (integral_logLogisticPDFReal_Ioi_eq_one hα hβ)
      (integrableOn_logLogisticPDFReal_mul_log hα₀ hβ₀ hα₀ hβ₀)
      (integrableOn_logLogisticPDFReal_mul_log hα₀ hβ₀ hα hβ)
  · exact populationDPDObjective_le_self
      (f := fun p : ℝ × ℝ ↦ TauCeti.Probability.logLogisticPDFReal p.1 p.2)
      (θ₀ := (α₀, β₀)) (θ := (α, β)) hτpos
      (ae_of_all _ fun _ ↦ TauCeti.Probability.logLogisticPDFReal_nonneg α₀ β₀ _)
      (ae_of_all _ fun _ ↦ TauCeti.Probability.logLogisticPDFReal_nonneg α β _)
      (integrableOn_logLogisticPDFReal_rpow_one_add hα hβ hτpos.le hmom)
      (integrableOn_logLogisticPDFReal_rpow_mul_pdf hα₀ hβ₀ hα hβ hτpos.le hcross)
      (integrableOn_logLogisticPDFReal_rpow_one_add hα₀ hβ₀ hτpos.le hmom₀)

/-- Strict population DPD optimality for the log-logistic family: whenever `(α, β) ≠ (α₀, β₀)`,
the population objective at `(α, β)` is strictly smaller than at `(α₀, β₀)`. -/
theorem llPopulationDPDObjective_lt_self {τ α₀ β₀ α β : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) (hmom₀ : dpdMomentCondition β₀ τ)
    (hmom : dpdMomentCondition β τ) (hcross : 0 < β₀ + τ * (β - 1))
    (hne : (α, β) ≠ (α₀, β₀)) :
    llPopulationDPDObjective τ α₀ β₀ α β < llPopulationDPDObjective τ α₀ β₀ α₀ β₀ := by
  have hae_ne : ¬ TauCeti.Probability.logLogisticPDFReal α β =ᵐ[volume.restrict (Set.Ioi 0)]
      TauCeti.Probability.logLogisticPDFReal α₀ β₀ := fun h ↦ by
    obtain ⟨h1, h2⟩ := (logLogisticPDFReal_ae_eq_Ioi_iff hα hβ hα₀ hβ₀).mp h
    exact hne (Prod.ext h1 h2)
  rw [llPopulationDPDObjective_def, llPopulationDPDObjective_def]
  rcases hτ.eq_or_lt with rfl | hτpos
  · exact populationDPDObjective_zero_lt_self
      (f := fun p : ℝ × ℝ ↦ TauCeti.Probability.logLogisticPDFReal p.1 p.2)
      (θ₀ := (α₀, β₀)) (θ := (α, β))
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦
        TauCeti.Probability.logLogisticPDFReal_pos hα₀ hβ₀ hx)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦
        TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx)
      (integral_logLogisticPDFReal_Ioi_eq_one hα₀ hβ₀)
      (integral_logLogisticPDFReal_Ioi_eq_one hα hβ)
      (integrableOn_logLogisticPDFReal_mul_log hα₀ hβ₀ hα₀ hβ₀)
      (integrableOn_logLogisticPDFReal_mul_log hα₀ hβ₀ hα hβ) hae_ne
  · exact populationDPDObjective_lt_self
      (f := fun p : ℝ × ℝ ↦ TauCeti.Probability.logLogisticPDFReal p.1 p.2)
      (θ₀ := (α₀, β₀)) (θ := (α, β)) hτpos
      (ae_of_all _ fun _ ↦ TauCeti.Probability.logLogisticPDFReal_nonneg α₀ β₀ _)
      (ae_of_all _ fun _ ↦ TauCeti.Probability.logLogisticPDFReal_nonneg α β _)
      (integrableOn_logLogisticPDFReal_rpow_one_add hα hβ hτpos.le hmom)
      (integrableOn_logLogisticPDFReal_rpow_mul_pdf hα₀ hβ₀ hα hβ hτpos.le hcross)
      (integrableOn_logLogisticPDFReal_rpow_one_add hα₀ hβ₀ hτpos.le hmom₀) hae_ne

/-! ### 2. Raw DPD score and exact gradient of `llEmpiricalDPDObjective` -/

/-- Raw DPD score in the scale parameter `α`: `(∂_α log f_{α,β}(x)) * f_{α,β}(x) ^ τ`. -/
def llRawScoreAlpha (τ α β x : ℝ) : ℝ :=
  logPdfDerivAlpha α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ

/-- Definitional unfolding of `llRawScoreAlpha`. -/
theorem llRawScoreAlpha_def (τ α β x : ℝ) :
    llRawScoreAlpha τ α β x =
      logPdfDerivAlpha α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ := by rfl

@[simp]
theorem llRawScoreAlpha_zero (α β x : ℝ) : llRawScoreAlpha 0 α β x = logPdfDerivAlpha α β x := by
  simp [llRawScoreAlpha_def]

/-- Raw DPD score in the shape parameter `β`: `(∂_β log f_{α,β}(x)) * f_{α,β}(x) ^ τ`. -/
def llRawScoreBeta (τ α β x : ℝ) : ℝ :=
  logPdfDerivBeta α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ

/-- Definitional unfolding of `llRawScoreBeta`. -/
theorem llRawScoreBeta_def (τ α β x : ℝ) :
    llRawScoreBeta τ α β x =
      logPdfDerivBeta α β x * (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ := by rfl

@[simp]
theorem llRawScoreBeta_zero (α β x : ℝ) : llRawScoreBeta 0 α β x = logPdfDerivBeta α β x := by
  simp [llRawScoreBeta_def]

/-- Single-observation centered DPD score vector `u_τ(θ; x) - ξ_τ(θ)` in
`EuclideanSpace ℝ (Fin 2)`. -/
def llScoreVec (τ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[llRawScoreAlpha τ (θ 0) (θ 1) x - xiAlpha τ (θ 0) (θ 1),
    llRawScoreBeta τ (θ 0) (θ 1) x - xiBeta τ (θ 0) (θ 1)]

/-- Definitional unfolding of `llScoreVec`. -/
theorem llScoreVec_def (τ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    llScoreVec τ θ x =
      !₂[llRawScoreAlpha τ (θ 0) (θ 1) x - xiAlpha τ (θ 0) (θ 1),
        llRawScoreBeta τ (θ 0) (θ 1) x - xiBeta τ (θ 0) (θ 1)] := by rfl

@[simp]
theorem llScoreVec_zero_apply (τ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    llScoreVec τ θ x 0 = llRawScoreAlpha τ (θ 0) (θ 1) x - xiAlpha τ (θ 0) (θ 1) := by rfl

@[simp]
theorem llScoreVec_one_apply (τ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    llScoreVec τ θ x 1 = llRawScoreBeta τ (θ 0) (θ 1) x - xiBeta τ (θ 0) (θ 1) := by rfl

/-- Partial derivative with respect to `α` of `(logLogisticPDFReal α β x) ^ τ` for `α, β, x > 0`.
-/
theorem hasDerivAt_logLogisticPDFReal_rpow_alpha {τ α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 < x) :
    HasDerivAt (fun a ↦ (TauCeti.Probability.logLogisticPDFReal a β x) ^ τ)
      (τ * llRawScoreAlpha τ α β x) α := by
  have hev : (fun a ↦ (TauCeti.Probability.logLogisticPDFReal a β x) ^ τ) =ᶠ[𝓝 α]
      fun a ↦ Real.exp (Real.log (TauCeti.Probability.logLogisticPDFReal a β x) * τ) := by
    filter_upwards [Ioi_mem_nhds hα] with a ha
    exact Real.rpow_def_of_pos (TauCeti.Probability.logLogisticPDFReal_pos ha hβ hx) τ
  have hd := ((hasDerivAt_log_logLogisticPDFReal_alpha hα hβ hx).mul_const τ).exp
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← Real.rpow_def_of_pos (TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx) τ,
    llRawScoreAlpha_def]; ring

/-- Partial derivative with respect to `β` of `(logLogisticPDFReal α β x) ^ τ` for `α, β, x > 0`.
-/
theorem hasDerivAt_logLogisticPDFReal_rpow_beta {τ α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : 0 < x) :
    HasDerivAt (fun b ↦ (TauCeti.Probability.logLogisticPDFReal α b x) ^ τ)
      (τ * llRawScoreBeta τ α β x) β := by
  have hev : (fun b ↦ (TauCeti.Probability.logLogisticPDFReal α b x) ^ τ) =ᶠ[𝓝 β]
      fun b ↦ Real.exp (Real.log (TauCeti.Probability.logLogisticPDFReal α b x) * τ) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    exact Real.rpow_def_of_pos (TauCeti.Probability.logLogisticPDFReal_pos hα hb hx) τ
  have hd := ((hasDerivAt_log_logLogisticPDFReal_beta hα hβ hx).mul_const τ).exp
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← Real.rpow_def_of_pos (TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx) τ,
    llRawScoreBeta_def]; ring

/-- Partial derivative with respect to `α` of `logLogisticPDFReal α β x` for `α, β, x > 0`. -/
theorem hasDerivAt_logLogisticPDFReal_alpha {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (fun a ↦ TauCeti.Probability.logLogisticPDFReal a β x)
      (logPdfDerivAlpha α β x * TauCeti.Probability.logLogisticPDFReal α β x) α := by
  simpa [Real.rpow_one, llRawScoreAlpha_def] using
    hasDerivAt_logLogisticPDFReal_rpow_alpha (τ := 1) hα hβ hx

/-- Partial derivative with respect to `β` of `logLogisticPDFReal α β x` for `α, β, x > 0`. -/
theorem hasDerivAt_logLogisticPDFReal_beta {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (fun b ↦ TauCeti.Probability.logLogisticPDFReal α b x)
      (logPdfDerivBeta α β x * TauCeti.Probability.logLogisticPDFReal α β x) β := by
  simpa [Real.rpow_one, llRawScoreBeta_def] using
    hasDerivAt_logLogisticPDFReal_rpow_beta (τ := 1) hα hβ hx

private lemma hasDerivAt_llPenalty_alpha {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) :
    HasDerivAt (fun a ↦ (β / a) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ))
      ((1 + τ) * xiAlpha τ α β) α := by
  have hd_div : HasDerivAt (fun a : ℝ ↦ β / a) (-(β / α ^ 2)) α :=
    (((hasDerivAt_inv hα.ne').const_mul β).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
  have hd_pow : HasDerivAt (fun a : ℝ ↦ (β / a) ^ τ)
      (τ * (β / α) ^ (τ - 1) * (-(β / α ^ 2))) α :=
    (hd_div.rpow_const (p := τ) (Or.inl (div_pos hβ hα).ne')).congr_deriv (by ring)
  refine (hd_pow.mul_const (ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ))).congr_deriv ?_
  rw [xiAlpha_def]
  have hba := div_pos hβ hα
  have hpow : (β / α) ^ (τ - 1) * (β / α ^ 2) = (β / α) ^ (τ + 1) / β := by
    rw [Real.rpow_sub_one hba.ne', Real.rpow_add_one hba.ne']
    have := hα.ne'; have := hβ.ne'; field_simp
  have := hβ.ne'; have : β + τ * β ≠ 0 := by nlinarith
  calc τ * (β / α) ^ (τ - 1) * -(β / α ^ 2) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ)
      = -τ * ((β / α) ^ (τ - 1) * (β / α ^ 2)) *
          ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) := by ring
    _ = -τ * ((β / α) ^ (τ + 1) / β) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) := by
          rw [hpow]
    _ = (1 + τ) * ((β / α) ^ (τ + 1) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
          (-τ / (β + τ * β))) := by field_simp

private lemma hasDerivAt_llPenalty_beta {τ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β τ) :
    HasDerivAt (fun b ↦ (b / α) ^ τ * ProbabilityTheory.beta (llBetaP b τ) (llBetaQ b τ))
      ((1 + τ) * xiBeta τ α β) β := by
  have hp := llBetaP_pos hβ hτ; have hq := llBetaQ_pos hβ hmom
  have hd_pow : HasDerivAt (fun b : ℝ ↦ (b / α) ^ τ) (τ * (β / α) ^ (τ - 1) * α⁻¹) β := by
    refine (((hasDerivAt_id β).div_const α).rpow_const (p := τ)
      (Or.inl (div_pos hβ hα).ne')).congr_deriv ?_
    simp [one_div]; ring
  let s : ℝ → ℝ := fun b ↦ τ / β - τ / b
  have hds : HasDerivAt s (τ / β ^ 2) β := by
    have hinv : HasDerivAt (fun b : ℝ ↦ τ / b) (-(τ / β ^ 2)) β :=
      (((hasDerivAt_inv hβ.ne').const_mul τ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
    simpa [s] using (hasDerivAt_const β (τ / β)).fun_sub hinv
  have hshift := hasDerivAt_beta_shift (llBetaQ β τ) (llBetaP β τ) hq hp
  rw [← show s β = 0 from sub_self _] at hshift
  have hev_beta : (fun b ↦ ProbabilityTheory.beta (llBetaP b τ) (llBetaQ b τ)) =ᶠ[𝓝 β]
      fun b ↦ ProbabilityTheory.beta (llBetaQ β τ + s b) (llBetaP β τ - s b) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    rw [ProbabilityTheory.beta_comm (llBetaP b τ), llBetaP_eq hb.ne', llBetaQ_eq hb.ne',
      llBetaP_eq hβ.ne', llBetaQ_eq hβ.ne']
    dsimp only [s]; congr 1 <;> ring
  have hd_beta := ((hshift.comp β hds).congr_of_eventuallyEq hev_beta).congr_deriv
    (by rw [ProbabilityTheory.beta_comm (llBetaQ β τ)])
  refine (hd_pow.mul hd_beta).congr_deriv ?_
  rw [xiBeta_def]
  have hαne := hα.ne'; have hβne := hβ.ne'; have h1τ : (1 : ℝ) + τ ≠ 0 := by linarith
  have hατ : α ^ τ ≠ 0 := (Real.rpow_pos_of_pos hα τ).ne'
  have hpow1 : (β / α) ^ (τ - 1) * α⁻¹ = β ^ (τ - 1) / α ^ τ := by
    rw [Real.div_rpow hβ.le hα.le, Real.rpow_sub_one hαne]; field_simp
  have hpow2 : (β / α) ^ τ * (τ / β ^ 2) = (β ^ (τ - 1) / α ^ τ) * (τ / β) := by
    rw [Real.div_rpow hβ.le hα.le, Real.rpow_sub_one hβne]; field_simp
  calc τ * (β / α) ^ (τ - 1) * α⁻¹ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) +
        (β / α) ^ τ * (ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
          (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ)) * (τ / β ^ 2))
      = τ * ((β / α) ^ (τ - 1) * α⁻¹) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) +
        ((β / α) ^ τ * (τ / β ^ 2)) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
          (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ)) := by ring
    _ = τ * (β ^ (τ - 1) / α ^ τ) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) +
        (β ^ (τ - 1) / α ^ τ) * (τ / β) * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
          (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ)) := by rw [hpow1, hpow2]
    _ = (1 + τ) * (β ^ (τ - 1) / α ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) *
          (τ / (1 + τ)) *
          (1 + (Real.digamma (llBetaQ β τ) - Real.digamma (llBetaP β τ)) / β)) := by field_simp

/-- Exact partial derivative of `llEmpiricalDPDObjective` with respect to the scale parameter `α`,
recovering `∂_α H_{n,τ}(α, β) = (1 + τ) * n⁻¹ * ∑ i, (u_{τ,α}(α, β; X_i) - ξ_τ(α))` for all
`τ ≥ 0` (including the MLE case `τ = 0`). -/
theorem hasDerivAt_llEmpiricalDPDObjective_alpha {n : ℕ} (hn : 0 < n) {τ α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) {X : Fin n → ℝ}
    (hX : ∀ i, 0 < X i) :
    HasDerivAt (fun a ↦ llEmpiricalDPDObjective τ a β X)
      ((1 + τ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (llRawScoreAlpha τ α β (X i) - xiAlpha τ α β))) α := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rcases hτ.eq_or_lt with rfl | hτpos
  · have hev : (fun a ↦ llEmpiricalDPDObjective 0 a β X) =ᶠ[𝓝 α]
        fun a ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
          Real.log (TauCeti.Probability.logLogisticPDFReal a β (X i)) := by
      filter_upwards [Ioi_mem_nhds hα] with a ha
      rw [llEmpiricalDPDObjective_zero_eq_empiricalDPDObjective ha hβ hX,
        empiricalDPDObjective_zero]
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_log_logLogisticPDFReal_alpha hα hβ (hX i)
    exact ((hsum.const_mul (1 / (n : ℝ))).congr_of_eventuallyEq hev).congr_deriv (by simp [one_div])
  · have hev : (fun a ↦ llEmpiricalDPDObjective τ a β X) =ᶠ[𝓝 α]
        fun a ↦ (1 + 1 / τ) * ((1 / (n : ℝ)) *
            ∑ i : Fin n, (TauCeti.Probability.logLogisticPDFReal a β (X i)) ^ τ) -
          (β / a) ^ τ * ProbabilityTheory.beta (llBetaP β τ) (llBetaQ β τ) - 1 / τ := by
      filter_upwards [Ioi_mem_nhds hα] with a ha
      rw [llEmpiricalDPDObjective_eq_empiricalDPDObjective hn ha hβ hτpos hmom hX,
        empiricalDPDObjective_pos _ _ hτpos,
        integral_logLogisticPDFReal_rpow_one_add ha hβ hτpos.le hmom]
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_logLogisticPDFReal_rpow_alpha (τ := τ) hα hβ (hX i)
    refine ((((hsum.const_mul (1 / (n : ℝ))).const_mul (1 + 1 / τ)).sub
      (hasDerivAt_llPenalty_alpha hα hβ hτpos.le)).sub_const (1 / τ)
        |>.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have := hτpos.ne'; field_simp; ring

/-- Exact partial derivative of `llEmpiricalDPDObjective` with respect to the shape parameter `β`,
recovering `∂_β H_{n,τ}(α, β) = (1 + τ) * n⁻¹ * ∑ i, (u_{τ,β}(α, β; X_i) - ξ_τ(β))` for all
`τ ≥ 0` (including the MLE case `τ = 0`). -/
theorem hasDerivAt_llEmpiricalDPDObjective_beta {n : ℕ} (hn : 0 < n) {τ α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β τ) {X : Fin n → ℝ}
    (hX : ∀ i, 0 < X i) :
    HasDerivAt (fun b ↦ llEmpiricalDPDObjective τ α b X)
      ((1 + τ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (llRawScoreBeta τ α β (X i) - xiBeta τ α β))) β := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rcases hτ.eq_or_lt with rfl | hτpos
  · have hev : (fun b ↦ llEmpiricalDPDObjective 0 α b X) =ᶠ[𝓝 β]
        fun b ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
          Real.log (TauCeti.Probability.logLogisticPDFReal α b (X i)) := by
      filter_upwards [Ioi_mem_nhds hβ] with b hb
      rw [llEmpiricalDPDObjective_zero_eq_empiricalDPDObjective hα hb hX,
        empiricalDPDObjective_zero]
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_log_logLogisticPDFReal_beta hα hβ (hX i)
    exact ((hsum.const_mul (1 / (n : ℝ))).congr_of_eventuallyEq hev).congr_deriv (by simp [one_div])
  · have hopen : IsOpen {b : ℝ | 0 < b ∧ dpdMomentCondition b τ} := by
      have heq : {b : ℝ | 0 < b ∧ dpdMomentCondition b τ} =
          {b : ℝ | 0 < b ∧ 0 < b + τ * (b - 1)} := by
        ext b; simp only [Set.mem_ofPred_eq, dpdMomentCondition_iff]
        refine ⟨fun ⟨hb, h⟩ ↦ ⟨hb, ?_⟩, fun ⟨hb, h⟩ ↦ ⟨hb, ?_⟩⟩
        · have : b * (1 + τ - τ / b) = b + τ * (b - 1) := by field_simp [hb.ne']; ring
          linarith [mul_pos hb h]
        · have : (b + τ * (b - 1)) / b = 1 + τ - τ / b := by field_simp [hb.ne']; ring
          linarith [div_pos h hb]
      rw [heq]
      exact (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_const
        (continuous_id.add (continuous_const.mul (continuous_id.sub continuous_const))))
    have hev : (fun b ↦ llEmpiricalDPDObjective τ α b X) =ᶠ[𝓝 β]
        fun b ↦ (1 + 1 / τ) * ((1 / (n : ℝ)) *
            ∑ i : Fin n, (TauCeti.Probability.logLogisticPDFReal α b (X i)) ^ τ) -
          (b / α) ^ τ * ProbabilityTheory.beta (llBetaP b τ) (llBetaQ b τ) - 1 / τ := by
      filter_upwards [hopen.mem_nhds ⟨hβ, hmom⟩] with b hb
      rw [llEmpiricalDPDObjective_eq_empiricalDPDObjective hn hα hb.1 hτpos hb.2 hX,
        empiricalDPDObjective_pos _ _ hτpos,
        integral_logLogisticPDFReal_rpow_one_add hα hb.1 hτpos.le hb.2]
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_logLogisticPDFReal_rpow_beta (τ := τ) hα hβ (hX i)
    refine ((((hsum.const_mul (1 / (n : ℝ))).const_mul (1 + 1 / τ)).sub
      (hasDerivAt_llPenalty_beta hα hβ hτpos.le hmom)).sub_const (1 / τ)
        |>.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have := hτpos.ne'; field_simp; ring


end Papers.arxiv_2503_14447

end
