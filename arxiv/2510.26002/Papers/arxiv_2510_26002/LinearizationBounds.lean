module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_26002.Linearization

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Necessary and Sufficient Linearization Conditions and One-Sided Moment Bounds

Explicit necessary and sufficient moment conditions for $\int g\,d\nu \le T_\alpha(\nu \Vert \mu)$,
asymptotic optimality as $\alpha \downarrow 1$ recovering $\int e^g\,d\mu \le 1$ and the
Kullback–Leibler variational characterization, and two-sided threshold estimates with one-sided
$L^\beta(\mu)$ positive-part moment bounds for $1 < \alpha \le 2$ and $\alpha \ge 2$.

## Main declarations

* `Papers.arxiv_2510_26002.erealIntegral_nonpos_of_isTsallisLinearBound`,
  `Papers.arxiv_2510_26002.integral_nonpos_of_isTsallisLinearBound`,
  `Papers.arxiv_2510_26002.integral_one_add_div_sub_one_posPart_le_one_of_isTsallisLinearBound`,
  `Papers.arxiv_2510_26002.isTsallisLinearBound_of_integral_one_add_div_posPart_le_one`,
  `Papers.arxiv_2510_26002.isTsallisLinearBound_of_lintegral_one_add_div_posPart_le_one`,
  `Papers.arxiv_2510_26002.necessary_and_sufficient_isTsallisLinearBound`: Proposition 8.1
  (`(8.1)`–`(8.3)`).
* `Papers.arxiv_2510_26002.tendsto_lintegral_one_add_div_sub_one_posPart_nhdsGT_one`,
  `Papers.arxiv_2510_26002.tendsto_lintegral_one_add_div_posPart_nhdsGT_one`,
  `Papers.arxiv_2510_26002.forall_erealIntegral_le_klDiv_iff_lintegral_exp_le_one`: Section 8
  Remark ($\alpha \downarrow 1$ limit and KL variational equivalence).
* `Papers.arxiv_2510_26002.threshold_le_neg_renyiConj`,
  `Papers.arxiv_2510_26002.neg_renyiConj_add_integral_le_threshold_of_le_two`,
  `Papers.arxiv_2510_26002.integral_posPart_rpow_le_of_threshold_of_le_two`,
  `Papers.arxiv_2510_26002.integral_posPart_rpow_le_of_isTsallisLinearBound_of_le_two`,
  `Papers.arxiv_2510_26002.renyiConj_rpow_le_four_of_two_le`,
  `Papers.arxiv_2510_26002.neg_four_add_mul_integral_le_threshold_of_two_le`,
  `Papers.arxiv_2510_26002.integral_posPart_rpow_le_of_threshold_of_two_le`,
  `Papers.arxiv_2510_26002.integral_posPart_rpow_le_of_isTsallisLinearBound_of_two_le`,
  `Papers.arxiv_2510_26002.threshold_bounds_and_posPart_moment_le`: Proposition 8.2
  (`(8.4)`–`(8.7)`).

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Section 8 (Proposition 8.1, Remark at lines `1099`–`1102`, Proposition 8.2, equations
  `(8.1)`–`(8.7)`).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002

/-! ### Necessary and sufficient conditions -/

section NecessaryAndSufficient

variable {E : Type*} [MeasurableSpace E]

/-- Under $\alpha > 1$ on a probability space, any $\mu$-measurable function satisfying
`IsTsallisLinearBound α μ g` admits a semi-bounded extended-real integral under $\mu$. -/
theorem hasERealIntegral_of_isTsallisLinearBound {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (h : IsTsallisLinearBound α μ g) : HasERealIntegral g μ := by
  have hg_pos := memLp_posPart_of_isTsallisLinearBound hα hg_meas h
  have hf1 : IsProbDensity μ (fun _ : E ↦ (1 : ℝ)) := isProbDensity_iff.mpr
    ⟨aemeasurable_const, Filter.Eventually.of_forall fun _ ↦ zero_le_one, integrable_const 1,
      by simp⟩
  simpa only [one_mul] using
    hasERealIntegral_mul_of_memLp_posPart hα hg_meas hg_pos hf1 (memLp_const 1)

/-- Necessary mean bound: if $\alpha > 1$ and `IsTsallisLinearBound α μ g` holds for a
$\mu$-measurable function $g$ on a probability space, then $\int g\,d\mu \le 0$ in `EReal`. -/
theorem erealIntegral_nonpos_of_isTsallisLinearBound {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (h : IsTsallisLinearBound α μ g) : erealIntegral g μ ≤ 0 :=
  h.erealIntegral_nonpos (zero_lt_one.trans hα).le
    (hasERealIntegral_of_isTsallisLinearBound hα hg_meas h)

/-- Necessary Bochner-integral mean bound: if $\alpha > 1$, $g \in L^1(\mu)$, and
`IsTsallisLinearBound α μ g` holds, then $\int g\,d\mu \le 0$. -/
theorem integral_nonpos_of_isTsallisLinearBound {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_int : Integrable g μ)
    (h : IsTsallisLinearBound α μ g) : ∫ x, g x ∂μ ≤ 0 := by
  have hle := erealIntegral_nonpos_of_isTsallisLinearBound hα hg_int.aemeasurable h
  rwa [erealIntegral_of_integrable hg_int, EReal.coe_nonpos] at hle

private lemma one_add_inv_renyiConj_sub_one_mul_posPart_eq {α : ℝ} (hα : 1 < α) (y : ℝ) :
    max (1 + (renyiConj α - 1)⁻¹ * y) 0 = (α - 1) * max (y - -(renyiConj α - 1)) 0 := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hlin : 1 + (renyiConj α - 1)⁻¹ * y = (α - 1) * (y - -(renyiConj α - 1)) := by
    rw [renyiConj_sub_one hα, inv_inv]; field_simp [hα1.ne']; ring
  rw [hlin, mul_max_of_nonneg _ 0 hα1.le, mul_zero]

/-- Integrability of $(1 + (\beta - 1)^{-1} g)_+^{\beta - 1}$ when $g_+ \in L^\beta(\mu)$ on a
finite measure space. -/
theorem integrable_one_add_div_sub_one_posPart_rpow_of_memLp {μ : Measure E} [IsFiniteMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    Integrable (fun x ↦ max (1 + (renyiConj α - 1)⁻¹ * g x) 0 ^ (renyiConj α - 1)) μ := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  refine ((integrable_posPart_sub_rpow_sub_one hα hg_meas hg_pos (-(renyiConj α - 1))).const_mul
    ((α - 1) ^ (renyiConj α - 1))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [one_add_inv_renyiConj_sub_one_mul_posPart_eq hα (g x),
    Real.mul_rpow hα1.le (le_max_right _ _)]

/-- Necessary exponential-like power moment condition: if $\alpha > 1$ and
`IsTsallisLinearBound α μ g` holds on a probability space, then
$\int (1 + (\beta - 1)^{-1} g)_+^{\beta - 1}\,d\mu \le 1$. -/
theorem integral_one_add_div_sub_one_posPart_le_one_of_isTsallisLinearBound
    {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {g : E → ℝ}
    (hg_meas : AEMeasurable g μ) (h : IsTsallisLinearBound α μ g) :
    ∫ x, max (1 + (renyiConj α - 1)⁻¹ * g x) 0 ^ (renyiConj α - 1) ∂μ ≤ 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  have hβ1 : 0 < renyiConj α - 1 := sub_pos.mpr (one_lt_renyiConj hα)
  have hg_pos := memLp_posPart_of_isTsallisLinearBound hα hg_meas h
  let w : E → ℝ := fun x ↦ max (1 + (renyiConj α - 1)⁻¹ * g x) 0
  let v : E → ℝ := fun x ↦ w x ^ (renyiConj α - 1)
  let A : ℝ := ∫ x, v x ∂μ
  have hv_nn : ∀ x, 0 ≤ v x := fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _
  have hA_nn : 0 ≤ A := integral_nonneg hv_nn
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · exact hA0.symm.trans_le zero_le_one
  have hv_lp : MemLp v (ENNReal.ofReal α) μ :=
    (memLp_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [v, w]
      rw [one_add_inv_renyiConj_sub_one_mul_posPart_eq hα (g x),
        Real.mul_rpow hα1.le (le_max_right _ _)])).mp
      ((memLp_posPart_sub_rpow_sub_one hα hg_meas hg_pos (-(renyiConj α - 1))).const_mul
        ((α - 1) ^ (renyiConj α - 1)))
  have hv_int := integrable_one_add_div_sub_one_posPart_rpow_of_memLp hα hg_meas hg_pos
  let f : E → ℝ := fun x ↦ A⁻¹ * v x
  have hf_lp : MemLp f (ENNReal.ofReal α) μ := hv_lp.const_mul A⁻¹
  have hf_prob : IsProbDensity μ f := isProbDensity_iff.mpr
    ⟨hf_lp.aemeasurable, Filter.Eventually.of_forall fun x ↦
      mul_nonneg (inv_nonneg.mpr hA_pos.le) (hv_nn x), hv_int.const_mul A⁻¹,
      by dsimp only [f]; rw [integral_const_mul, inv_mul_cancel₀ hA_pos.ne']⟩
  have hw_int : Integrable (fun x ↦ w x ^ renyiConj α) μ :=
    (integrable_rpow_of_ae_nonneg_memLp hα0 (Filter.Eventually.of_forall hv_nn) hv_lp).congr
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [v]
        rw [← Real.rpow_mul (le_max_right _ _), mul_comm (renyiConj α - 1) α,
          mul_renyiConj_sub_one hα])
  have hfg_pt : ∀ x, f x * (1 + (α - 1) * g x) = A⁻¹ * w x ^ renyiConj α := fun x ↦ by
    dsimp only [f, v, w]
    have hinv : (renyiConj α - 1)⁻¹ = α - 1 := by rw [renyiConj_sub_one hα, inv_inv]
    rw [hinv]
    rcases le_or_gt (1 + (α - 1) * g x) 0 with hle | hgt
    · rw [max_eq_right hle, Real.zero_rpow hβ1.ne', Real.zero_rpow hβ.ne']; ring
    · rw [max_eq_left hgt.le]
      conv_rhs => rw [show renyiConj α = (renyiConj α - 1) + 1 by ring]
      rw [Real.rpow_add hgt, Real.rpow_one]; ring
  have hfa_pt : ∀ x, f x ^ α = A ^ (-α) * w x ^ renyiConj α := fun x ↦ by
    dsimp only [f, v]
    rw [Real.mul_rpow (inv_nonneg.mpr hA_pos.le) (hv_nn x), Real.inv_rpow hA_pos.le,
      ← Real.rpow_neg hA_pos.le, ← Real.rpow_mul (le_max_right _ _), mul_comm (renyiConj α - 1) α,
      mul_renyiConj_sub_one hα]
  have hfg_int : Integrable (fun x ↦ f x * (1 + (α - 1) * g x)) μ :=
    (hw_int.const_mul A⁻¹).congr (Filter.Eventually.of_forall fun x ↦ (hfg_pt x).symm)
  have hholder := (isHolderDensityConst_def α μ (fun x ↦ 1 + (α - 1) * g x) 1).mp
    (isHolderDensityConst_one_add_mul_of_isTsallisLinearBound hα hg_meas h) f hf_prob
    (hasERealIntegral_of_integrable hfg_int)
  have hfa_int := integrable_rpow_of_ae_nonneg_memLp hα0 hf_prob.ae_nonneg hf_lp
  have hfa_nn : ∀ᵐ x ∂μ, 0 ≤ f x ^ α := hf_prob.ae_nonneg.mono fun _ hfx ↦ Real.rpow_nonneg hfx _
  rw [erealIntegral_of_integrable hfg_int, EReal.coe_one, one_mul,
    ← ofReal_integral_eq_lintegral_ofReal hfa_int hfa_nn, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae hfa_nn), EReal.coe_le_coe_iff,
    integral_congr_ae (Filter.Eventually.of_forall hfg_pt), integral_const_mul,
    integral_congr_ae (Filter.Eventually.of_forall hfa_pt), integral_const_mul] at hholder
  have hB_pos : 0 < ∫ x, w x ^ renyiConj α ∂μ := by
    have hpow := ENNReal.toReal_mono hf_lp.eLpNorm_ne_top (one_le_eLpNorm_of_probDensity hα hf_prob)
    rw [ENNReal.toReal_one] at hpow
    have hrpow := Real.one_le_rpow hpow hα0.le
    have h_abs_eq : ∫ x, |f x| ^ α ∂μ = A ^ (-α) * ∫ x, w x ^ renyiConj α ∂μ :=
      (integral_congr_ae (g := fun x ↦ A ^ (-α) * w x ^ renyiConj α)
        (hf_prob.ae_nonneg.mono fun x hfx ↦ by
          dsimp only; rw [abs_of_nonneg hfx, hfa_pt x])).trans (integral_const_mul _ _)
    rw [eLpNorm_toReal_rpow_eq_integral_abs_rpow hα0 hf_lp, h_abs_eq] at hrpow
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hrpow) (Real.rpow_nonneg hA_pos.le _)
  have hinv_le : A⁻¹ ≤ A ^ (-α) := le_of_mul_le_mul_right hholder hB_pos
  have hm := mul_le_mul_of_nonneg_left hinv_le (Real.rpow_pos_of_pos hA_pos α).le
  rw [← Real.rpow_add hA_pos, add_neg_cancel, Real.rpow_zero,
    show A ^ α * A⁻¹ = A ^ (α - 1) by
      conv_lhs => rw [show α = (α - 1) + 1 by ring]
      rw [Real.rpow_add hA_pos, Real.rpow_one, mul_assoc, mul_inv_cancel₀ hA_pos.ne', mul_one]]
    at hm
  by_contra hgt1; push Not at hgt1
  exact (Real.one_lt_rpow hgt1 hα1).not_ge hm

private lemma one_add_inv_renyiConj_mul_posPart_eq {α : ℝ} (hα : 1 < α) (y : ℝ) :
    max (y - -renyiConj α) 0 = renyiConj α * max (1 + (renyiConj α)⁻¹ * y) 0 := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  have hlin : y - -renyiConj α = renyiConj α * (1 + (renyiConj α)⁻¹ * y) := by
    field_simp [hβ.ne']; ring
  rw [hlin, mul_max_of_nonneg _ 0 hβ.le, mul_zero]

/-- Integrability of $(1 + \beta^{-1} g)_+^\beta$ when $g_+ \in L^\beta(\mu)$ on a finite measure
space. -/
theorem integrable_one_add_div_posPart_rpow_of_memLp {μ : Measure E} [IsFiniteMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    Integrable (fun x ↦ max (1 + (renyiConj α)⁻¹ * g x) 0 ^ renyiConj α) μ := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  refine ((integrable_posPart_sub_rpow hα hg_meas hg_pos (-renyiConj α)).const_mul
    (renyiConj α ^ (-renyiConj α))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [one_add_inv_renyiConj_mul_posPart_eq hα (g x), Real.mul_rpow hβ.le (le_max_right _ _),
    ← mul_assoc, ← Real.rpow_add hβ, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Sufficient power moment condition: if $\alpha > 1$, $g_+ \in L^\beta(\mu)$, and
$\int (1 + \beta^{-1} g)_+^\beta\,d\mu \le 1$, then `IsTsallisLinearBound α μ g` holds. -/
theorem isTsallisLinearBound_of_integral_one_add_div_posPart_le_one
    {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {g : E → ℝ}
    (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ)
    (hle : ∫ x, max (1 + (renyiConj α)⁻¹ * g x) 0 ^ renyiConj α ∂μ ≤ 1) :
    IsTsallisLinearBound α μ g := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  refine isTsallisLinearBound_of_exists_threshold hα hg_meas hg_pos (c₁ := -renyiConj α) ?_
  have hpt : ∀ x, max (g x - -renyiConj α) 0 ^ renyiConj α =
      renyiConj α ^ renyiConj α * max (1 + (renyiConj α)⁻¹ * g x) 0 ^ renyiConj α := fun x ↦ by
    rw [one_add_inv_renyiConj_mul_posPart_eq hα (g x), Real.mul_rpow hβ.le (le_max_right _ _)]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hβ.le (renyiConj α))]

/-- Sufficient Lebesgue-integral condition without prior $L^\beta$ assumption: if $\alpha > 1$ and
$\int^- (1 + \beta^{-1} g)_+^\beta\,d\mu \le 1$, then $g_+ \in L^\beta(\mu)$ and
`IsTsallisLinearBound α μ g` holds. -/
theorem isTsallisLinearBound_of_lintegral_one_add_div_posPart_le_one
    {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {g : E → ℝ}
    (hg_meas : AEMeasurable g μ)
    (hle : ∫⁻ x, ENNReal.ofReal (max (1 + (renyiConj α)⁻¹ * g x) 0 ^ renyiConj α) ∂μ ≤ 1) :
    IsTsallisLinearBound α μ g := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  let u : E → ℝ := fun x ↦ max (1 + (renyiConj α)⁻¹ * g x) 0
  have hu_meas : AEMeasurable u μ :=
    ((hg_meas.const_mul (renyiConj α)⁻¹).const_add 1).max aemeasurable_const
  have hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x := Filter.Eventually.of_forall fun _ ↦ le_max_right _ _
  have hu_lp : MemLp u (ENNReal.ofReal (renyiConj α)) μ := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hβ).ne' ENNReal.ofReal_ne_top hu_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hβ.le, lintegral_enorm_rpow_eq_ofReal_rpow hβ hu_nn]
    exact hle.trans_lt ENNReal.one_lt_top
  have hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ := by
    refine (hu_lp.const_mul (renyiConj α)).mono
      (hg_meas.max aemeasurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _),
      Real.norm_of_nonneg (mul_nonneg hβ.le (le_max_right _ _))]
    rcases le_or_gt (g x) 0 with hgx | hgx
    · rw [max_eq_right hgx]; exact mul_nonneg hβ.le (le_max_right _ _)
    · rw [max_eq_left hgx.le]
      have h1 : (renyiConj α)⁻¹ * g x ≤ u x :=
        (by linarith : (renyiConj α)⁻¹ * g x ≤ 1 + (renyiConj α)⁻¹ * g x).trans (le_max_left _ _)
      have hm := mul_le_mul_of_nonneg_left h1 hβ.le
      rwa [mul_inv_cancel_left₀ hβ.ne'] at hm
  have hu_int := integrable_one_add_div_posPart_rpow_of_memLp hα hg_meas hg_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hu_int
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _)] at hle
  exact isTsallisLinearBound_of_integral_one_add_div_posPart_le_one hα hg_meas hg_pos
    (ENNReal.ofReal_le_one.mp hle)

/-- Combined necessary and sufficient moment conditions for `IsTsallisLinearBound α μ g` when
$\alpha > 1$ and $g_+ \in L^\beta(\mu)$. -/
theorem necessary_and_sufficient_isTsallisLinearBound
    {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {g : E → ℝ}
    (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    (IsTsallisLinearBound α μ g →
      erealIntegral g μ ≤ 0 ∧
        ∫ x, max (1 + (renyiConj α - 1)⁻¹ * g x) 0 ^ (renyiConj α - 1) ∂μ ≤ 1) ∧
      (∫ x, max (1 + (renyiConj α)⁻¹ * g x) 0 ^ renyiConj α ∂μ ≤ 1 →
        IsTsallisLinearBound α μ g) :=
  ⟨fun h ↦ ⟨erealIntegral_nonpos_of_isTsallisLinearBound hα hg_meas h,
    integral_one_add_div_sub_one_posPart_le_one_of_isTsallisLinearBound hα hg_meas h⟩,
    isTsallisLinearBound_of_integral_one_add_div_posPart_le_one hα hg_meas hg_pos⟩

end NecessaryAndSufficient

/-! ### Asymptotic optimality as $\alpha \downarrow 1$ and KL variational characterization -/

section AsymptoticKLLimit

variable {E : Type*} [MeasurableSpace E]

private lemma one_add_inv_mul_posPart_rpow_le_exp {p : ℝ} (hp : 0 < p) (y : ℝ) :
    max (1 + p⁻¹ * y) 0 ^ p ≤ Real.exp y := by
  have hle : max (1 + p⁻¹ * y) 0 ≤ Real.exp (p⁻¹ * y) :=
    max_le (by linarith [Real.add_one_le_exp (p⁻¹ * y)]) (Real.exp_pos _).le
  exact (Real.rpow_le_rpow (le_max_right _ _) hle hp.le).trans_eq
    (by rw [← Real.exp_mul]; congr 1; field_simp [hp.ne'])

private lemma monotoneOn_one_add_inv_mul_posPart_rpow (y : ℝ) :
    MonotoneOn (fun p : ℝ ↦ max (1 + p⁻¹ * y) 0 ^ p) (Set.Ioi 0) := by
  intro p hp q hq hpq; dsimp only
  have hp0 : 0 < p := hp
  have hq0 : 0 < q := hq
  rcases le_or_gt (1 + p⁻¹ * y) 0 with hle | hgt
  · rw [max_eq_right hle, Real.zero_rpow hp0.ne']
    exact Real.rpow_nonneg (le_max_right _ _) _
  · have hgt_q : 0 < 1 + q⁻¹ * y := by
      rcases le_or_gt 0 y with hy | hy
      · linarith [mul_nonneg (inv_nonneg.mpr hq0.le) hy]
      · linarith [mul_le_mul_of_nonpos_right (inv_anti₀ hp0 hpq) hy.le]
    rw [max_eq_left hgt.le, max_eq_left hgt_q.le]
    have hamgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hp0.le hq0.le)
      (sub_nonneg.mpr ((div_le_one hq0).mpr hpq)) hgt.le zero_le_one (add_sub_cancel _ _)
    rw [Real.one_rpow, mul_one, mul_one, show p / q * (1 + p⁻¹ * y) + (1 - p / q) = 1 + q⁻¹ * y by
      field_simp [hp0.ne', hq0.ne']; ring] at hamgm
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hgt.le _) hamgm hq0.le
    rwa [← Real.rpow_mul hgt.le, div_mul_cancel₀ p hq0.ne'] at hrpow

private lemma tendsto_one_add_inv_mul_posPart_rpow_atTop (y : ℝ) :
    Tendsto (fun p : ℝ ↦ max (1 + p⁻¹ * y) 0 ^ p) atTop (𝓝 (Real.exp y)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by simp)
  have h_inv_y : Tendsto (fun p : ℝ ↦ p⁻¹ * y) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const y
  have h_inv_y_nhds : Tendsto (fun p : ℝ ↦ p⁻¹ * y) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_inv_y
      ((eventually_gt_atTop (0 : ℝ)).mono fun p hp ↦ mul_ne_zero (inv_ne_zero hp.ne') hy)
  have hderiv : HasDerivAt (fun h : ℝ ↦ Real.log (1 + h)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hslope : Tendsto (fun h : ℝ ↦ Real.log (1 + h) / h) (𝓝[≠] 0) (𝓝 1) :=
    hderiv.tendsto_slope_zero.congr'
      (eventually_nhdsWithin_of_forall fun _ _ ↦ by simp [div_eq_inv_mul])
  have hlog : Tendsto (fun p : ℝ ↦ p * Real.log (1 + p⁻¹ * y)) atTop (𝓝 y) := by
    have hcomp : Tendsto (fun p : ℝ ↦ y * (Real.log (1 + p⁻¹ * y) / (p⁻¹ * y))) atTop (𝓝 y) := by
      simpa using (hslope.comp h_inv_y_nhds).const_mul y
    exact hcomp.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun p hp ↦ by
      dsimp only; field_simp [hp.ne', hy])
  have hpos : ∀ᶠ p : ℝ in atTop, 0 < 1 + p⁻¹ * y :=
    (by simpa using h_inv_y.const_add 1 : Tendsto (fun p ↦ 1 + p⁻¹ * y) atTop (𝓝 1)).eventually
      (Ioi_mem_nhds zero_lt_one)
  refine ((Real.continuous_exp.tendsto y).comp hlog).congr' (hpos.mono fun p hp ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [max_eq_left hp.le, Real.rpow_def_of_pos hp, mul_comm]

private lemma tendsto_lintegral_one_add_inv_mul_posPart_rpow_atTop
    {μ : Measure E} {g : E → ℝ} (hg_meas : AEMeasurable g μ) :
    Tendsto (fun p : ℝ ↦ ∫⁻ x, ENNReal.ofReal (max (1 + p⁻¹ * g x) 0 ^ p) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ)) := by
  let F : ℝ → ℝ≥0∞ := fun p ↦ ∫⁻ x, ENNReal.ofReal (max (1 + p⁻¹ * g x) 0 ^ p) ∂μ
  let L : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ
  have hF_le : ∀ {p : ℝ}, 0 < p → F p ≤ L := fun hp ↦
    lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (one_add_inv_mul_posPart_rpow_le_exp hp (g x))
  have hF_mono : MonotoneOn F (Set.Ioi 0) := fun p hp q hq hpq ↦
    lintegral_mono fun x ↦
      ENNReal.ofReal_le_ofReal (monotoneOn_one_add_inv_mul_posPart_rpow (g x) hp hq hpq)
  have hseq : (⨆ n : ℕ, F ((n : ℝ) + 1)) = L := by
    have hm : ∀ n : ℕ,
        AEMeasurable (fun x ↦ ENNReal.ofReal (max (1 + ((n : ℝ) + 1)⁻¹ * g x) 0 ^ ((n : ℝ) + 1)))
          μ := fun _ ↦
      ((((hg_meas.const_mul _).const_add 1).max aemeasurable_const).pow_const _).ennreal_ofReal
    have hmono_pt : ∀ x, Monotone (fun n : ℕ ↦
        ENNReal.ofReal (max (1 + ((n : ℝ) + 1)⁻¹ * g x) 0 ^ ((n : ℝ) + 1))) := fun x m n hmn ↦
      ENNReal.ofReal_le_ofReal (monotoneOn_one_add_inv_mul_posPart_rpow (g x)
        (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hmn 1))
    rw [← lintegral_iSup' hm (Filter.Eventually.of_forall hmono_pt)]
    refine lintegral_congr fun x ↦ tendsto_nhds_unique (tendsto_atTop_iSup (hmono_pt x)) ?_
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_one_add_inv_mul_posPart_rpow_atTop (g x)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  change Tendsto F atTop (𝓝 L)
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [← hseq, lt_iSup_iff] at ha
    obtain ⟨n, hn⟩ := ha
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact (eventually_ge_atTop ((n : ℝ) + 1)).mono fun p hp ↦
      hn.trans_le (hF_mono hn_pos (hn_pos.trans_le hp) hp)
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun p hp ↦ (hF_le hp).trans_lt hb

private lemma tendsto_renyiConj_sub_one_nhdsGT_one :
    Tendsto (fun α : ℝ ↦ renyiConj α - 1) (nhdsWithin 1 (Set.Ioi 1)) atTop := by
  have hsub : Tendsto (fun α : ℝ ↦ α - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.sub continuous_const).tendsto' 1 0 (sub_self 1)).mono_left
        nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hα ↦ sub_pos.mpr hα)
  exact (tendsto_inv_nhdsGT_zero.comp hsub).congr'
    (eventually_nhdsWithin_of_forall fun _ hα ↦ (renyiConj_sub_one hα).symm)

/-- Asymptotic limit as $\alpha \downarrow 1$ ($\beta \uparrow \infty$) of the necessary condition:
$\int^- (1 + (\beta - 1)^{-1} g)_+^{\beta - 1}\,d\mu \to \int^- e^g\,d\mu$. -/
theorem tendsto_lintegral_one_add_div_sub_one_posPart_nhdsGT_one
    {μ : Measure E} {g : E → ℝ} (hg_meas : AEMeasurable g μ) :
    Tendsto (fun α : ℝ ↦
      ∫⁻ x, ENNReal.ofReal (max (1 + (renyiConj α - 1)⁻¹ * g x) 0 ^ (renyiConj α - 1)) ∂μ)
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ)) :=
  (tendsto_lintegral_one_add_inv_mul_posPart_rpow_atTop hg_meas).comp
    tendsto_renyiConj_sub_one_nhdsGT_one

/-- Asymptotic limit as $\alpha \downarrow 1$ ($\beta \uparrow \infty$) of the sufficient condition:
$\int^- (1 + \beta^{-1} g)_+^\beta\,d\mu \to \int^- e^g\,d\mu$. -/
theorem tendsto_lintegral_one_add_div_posPart_nhdsGT_one
    {μ : Measure E} {g : E → ℝ} (hg_meas : AEMeasurable g μ) :
    Tendsto (fun α : ℝ ↦
      ∫⁻ x, ENNReal.ofReal (max (1 + (renyiConj α)⁻¹ * g x) 0 ^ renyiConj α) ∂μ)
      (nhdsWithin 1 (Set.Ioi 1)) (𝓝 (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ)) := by
  have hβ_top : Tendsto renyiConj (nhdsWithin 1 (Set.Ioi 1)) atTop :=
    (tendsto_renyiConj_sub_one_nhdsGT_one.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr
      fun α ↦ sub_add_cancel (renyiConj α) 1
  exact (tendsto_lintegral_one_add_inv_mul_posPart_rpow_atTop hg_meas).comp hβ_top

private lemma mul_le_klFun_add_exp_sub_one {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    a * y ≤ klFun a + Real.exp y - 1 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_mul, klFun_zero]; linarith [Real.exp_pos y]
  · have hexp := Real.add_one_le_exp (y - Real.log a)
    rw [Real.exp_sub, Real.exp_log ha_pos] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp ha_pos.le
    rw [mul_div_cancel₀ _ ha_pos.ne'] at hmul
    rw [klFun_apply]; linarith

/-- Kullback–Leibler variational characterization: for a $\mu$-measurable function $g$ on a
probability space, $\int g\,d\nu \le D_{\mathrm{KL}}(\nu \Vert \mu)$ holds for all probability
measures $\nu \ll \mu$ admitting a semi-bounded integral of $g$ if and only if
$\int^- e^g\,d\mu \le 1$. -/
theorem forall_erealIntegral_le_klDiv_iff_lintegral_exp_le_one
    {μ : Measure E} [IsProbabilityMeasure μ] {g : E → ℝ} (hg_meas : AEMeasurable g μ) :
    (∀ ν : Measure E, IsProbabilityMeasure ν → ν ≪ μ → HasERealIntegral g ν →
      erealIntegral g ν ≤ ((klDiv ν μ : ℝ≥0∞) : EReal)) ↔
      ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ ≤ 1 := by
  refine ⟨fun hkl ↦ ?_, fun hexp ν hprob hνμ _ ↦ ?_⟩
  · refine le_of_tendsto (tendsto_lintegral_one_add_div_sub_one_posPart_nhdsGT_one hg_meas)
      (eventually_nhdsWithin_of_forall fun α hα ↦ ?_)
    have hts : IsTsallisLinearBound α μ g := (isTsallisLinearBound_def α μ g).mpr
      fun ν hprob hνμ hgν ↦ (hkl ν hprob hνμ hgν).trans
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (klDiv_le_tsallisDiv hα ν μ))
    have hg_pos := memLp_posPart_of_isTsallisLinearBound hα hg_meas hts
    have hint := integrable_one_add_div_sub_one_posPart_rpow_of_memLp hα hg_meas hg_pos
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _)]
    exact ENNReal.ofReal_le_one.mpr
      (integral_one_add_div_sub_one_posPart_le_one_of_isTsallisLinearBound hα hg_meas hts)
  · by_cases hkl_top : klDiv ν μ = ∞
    · rw [hkl_top, EReal.coe_ennreal_top]; exact le_top
    let f : E → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
    have hf : IsProbDensity μ f := isProbDensity_toReal_rnDeriv_of_ac hνμ
    have hllr_int : Integrable (llr ν μ) ν := (klDiv_ne_top_iff.mp hkl_top).2
    have hkl_int : Integrable (fun x ↦ klFun (f x)) μ :=
      (integrable_klFun_rnDeriv_iff hνμ).mpr hllr_int
    have hexp_int : Integrable (fun x ↦ Real.exp (g x)) μ := by
      refine ⟨hg_meas.exp.aestronglyMeasurable, ?_⟩
      have heq : (fun x ↦ ‖Real.exp (g x)‖ₑ) = fun x ↦ ENNReal.ofReal (Real.exp (g x)) :=
        funext fun _ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
      simp_rw [HasFiniteIntegral, heq]; exact hexp.trans_lt ENNReal.one_lt_top
    have hexp_le_one : ∫ x, Real.exp (g x) ∂μ ≤ 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hexp_int
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)] at hexp
      exact ENNReal.ofReal_le_one.mp hexp
    let rhs : E → ℝ := fun x ↦ klFun (f x) + Real.exp (g x) - 1
    have hrhs_int : Integrable rhs μ := (hkl_int.add hexp_int).sub (integrable_const 1)
    have h_le_rhs : erealIntegral g ν ≤ ((∫ x, rhs x ∂μ : ℝ) : EReal) := by
      rw [← withDensity_toReal_rnDeriv_eq hνμ, erealIntegral_withDensity hf hg_meas,
        ← erealIntegral_of_integrable hrhs_int]
      exact erealIntegral_mono_ae (hf.ae_nonneg.mono fun x hfx ↦
        mul_le_klFun_add_exp_sub_one hfx (g x))
    have hrhs_le : ∫ x, rhs x ∂μ ≤ ∫ x, klFun (f x) ∂μ := by
      have h1 := integral_sub (hkl_int.add hexp_int) (integrable_const (1 : ℝ))
      have h2 := integral_add hkl_int hexp_int
      dsimp only [rhs, Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢
      rw [h1, h2, integral_const, probReal_univ, smul_eq_mul, mul_one]; linarith
    rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hνμ, hllr_int⟩, EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]
    exact h_le_rhs.trans (EReal.coe_le_coe_iff.mpr hrhs_le)

end AsymptoticKLLimit

/-! ### Threshold bounds and one-sided moment bounds -/

section MomentBounds

variable {E : Type*} [MeasurableSpace E]

/-- Upper bound $c \le -\beta$ on any threshold $c \in \mathbb{R}$ satisfying both
$\int (g - c)_+^\beta\,d\mu \le -\beta^\beta (c + \beta - 1)$ and
$\int (g - c)_+^{\beta - 1}\,d\mu = \beta^{\beta - 1}$. -/
theorem threshold_le_neg_renyiConj {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) {c : ℝ}
    (hc_le : ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ ≤
      -(renyiConj α ^ renyiConj α * (c + renyiConj α - 1)))
    (hc_eq : posPartMoment α μ g c = renyiConj α ^ (renyiConj α - 1)) :
    c ≤ -renyiConj α := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  let u : E → ℝ := fun x ↦ max (g x - c) 0 ^ (renyiConj α - 1)
  have hu_int := integrable_posPart_sub_rpow_sub_one hα hg_meas hg_pos c
  have hpt : ∀ x, (max (g x - c) 0 ^ (renyiConj α - 1)) ^ α = max (g x - c) 0 ^ renyiConj α :=
    fun x ↦ by
      rw [← Real.rpow_mul (le_max_right _ _), mul_comm (renyiConj α - 1) α,
        mul_renyiConj_sub_one hα]
  have hu_α_eq : ((fun t : ℝ ↦ t ^ α) ∘ u) = fun x ↦ max (g x - c) 0 ^ renyiConj α := funext hpt
  have hjensen := (convexOn_rpow hα.le).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans hα).le) isClosed_Ici
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _) hu_int
    (hu_α_eq ▸ integrable_posPart_sub_rpow hα hg_meas hg_pos c)
  rw [← posPartMoment_def, hc_eq, ← Real.rpow_mul hβ.le, mul_comm (renyiConj α - 1) α,
    mul_renyiConj_sub_one hα, integral_congr_ae (Filter.Eventually.of_forall hpt)] at hjensen
  have hβ_pow : 0 < renyiConj α ^ renyiConj α := Real.rpow_pos_of_pos hβ _
  nlinarith [hjensen.trans hc_le]

private lemma convexOn_posPart_sub_rpow (c : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ max (t - c) 0 ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hmax : max (a * x + b * y - c) 0 ≤ a * max (x - c) 0 + b * max (y - c) 0 := by
    have hlin : a * x + b * y - c = a * (x - c) + b * (y - c) := by
      calc a * x + b * y - c = a * x + b * y - (a + b) * c := by rw [hab, one_mul]
        _ = a * (x - c) + b * (y - c) := by ring
    rw [hlin]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  exact (Real.rpow_le_rpow (le_max_right _ _) hmax (zero_le_one.trans hp)).trans
    ((convexOn_rpow hp).2 (le_max_right _ _) (le_max_right _ _) ha hb hab)

private lemma integral_sub_posPart_rpow_ge {μ : Measure E} [IsProbabilityMeasure μ]
    {g : E → ℝ} (hg_int : Integrable g μ) (c : ℝ) {p : ℝ} (hp : 1 ≤ p)
    (hp_int : Integrable (fun x ↦ max (g x - c) 0 ^ p) μ) :
    max ((∫ x, g x ∂μ) - c) 0 ^ p ≤ ∫ x, max (g x - c) 0 ^ p ∂μ :=
  (convexOn_posPart_sub_rpow c hp).map_integral_le
    ((((continuous_id.sub continuous_const).max continuous_const).rpow_const
      fun _ ↦ Or.inr (zero_le_one.trans hp)).continuousOn)
    isClosed_univ (Filter.Eventually.of_forall fun _ ↦ mem_univ _) hg_int hp_int

private lemma integral_posPart_rpow_le_sub_of_nonpos {μ : Measure E} [IsFiniteMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ)
    {c : ℝ} (hc : c ≤ 0) :
    ∫ x, max (g x) 0 ^ renyiConj α ∂μ ≤ ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ :=
  integral_mono (by simpa [sub_zero] using integrable_posPart_sub_rpow hα hg_meas hg_pos 0)
    (integrable_posPart_sub_rpow hα hg_meas hg_pos c) fun x ↦
      Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (by linarith))
        (renyiConj_pos hα).le

/-- Lower bound $-\beta + \int g\,d\mu \le c$ in the regime $1 < \alpha \le 2$ when $g \in L^1(\mu)$
and $c$ solves $\int (g - c)_+^{\beta - 1}\,d\mu = \beta^{\beta - 1}$. -/
theorem neg_renyiConj_add_integral_le_threshold_of_le_two {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) {g : E → ℝ} (hg_int : Integrable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) {c : ℝ}
    (hc_eq : posPartMoment α μ g c = renyiConj α ^ (renyiConj α - 1)) :
    -renyiConj α + ∫ x, g x ∂μ ≤ c := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  have hp1 : 1 ≤ renyiConj α - 1 := by linarith [(two_le_renyiConj_iff hα).mpr hα2]
  have hp0 : 0 < renyiConj α - 1 := zero_lt_one.trans_le hp1
  have hjensen := integral_sub_posPart_rpow_ge hg_int c hp1
    (integrable_posPart_sub_rpow_sub_one hα hg_int.aemeasurable hg_pos c)
  rw [← posPartMoment_def, hc_eq] at hjensen
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (le_max_right _ _) _) hjensen
    (inv_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul (le_max_right _ _), ← Real.rpow_mul hβ.le, mul_inv_cancel₀ hp0.ne',
    Real.rpow_one, Real.rpow_one] at hrpow
  linarith [le_max_left ((∫ x, g x ∂μ) - c) 0]

/-- One-sided $L^\beta(\mu)$ moment bound in the regime $1 < \alpha \le 2$ from threshold
relations: $\int g_+^\beta\,d\mu \le \beta^\beta (1 - \int g\,d\mu)$. -/
theorem integral_posPart_rpow_le_of_threshold_of_le_two {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) {g : E → ℝ} (hg_int : Integrable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) {c : ℝ}
    (hc_le : ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ ≤
      -(renyiConj α ^ renyiConj α * (c + renyiConj α - 1)))
    (hc_eq : posPartMoment α μ g c = renyiConj α ^ (renyiConj α - 1)) :
    ∫ x, max (g x) 0 ^ renyiConj α ∂μ ≤ renyiConj α ^ renyiConj α * (1 - ∫ x, g x ∂μ) := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  have hc_neg : c ≤ 0 :=
    (threshold_le_neg_renyiConj hα hg_int.aemeasurable hg_pos hc_le hc_eq).trans (by linarith)
  have hc_low := neg_renyiConj_add_integral_le_threshold_of_le_two hα hα2 hg_int hg_pos hc_eq
  have hβ_pow : 0 ≤ renyiConj α ^ renyiConj α := Real.rpow_nonneg hβ.le _
  exact (integral_posPart_rpow_le_sub_of_nonpos hα hg_int.aemeasurable hg_pos hc_neg).trans
    (hc_le.trans (by nlinarith))

/-- One-sided $L^\beta(\mu)$ moment bound in the regime $1 < \alpha \le 2$ directly from
`IsTsallisLinearBound α μ g`: $\int g_+^\beta\,d\mu \le \beta^\beta (1 - \int g\,d\mu)$. -/
theorem integral_posPart_rpow_le_of_isTsallisLinearBound_of_le_two {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) {g : E → ℝ}
    (hg_int : Integrable g μ) (h : IsTsallisLinearBound α μ g) :
    ∫ x, max (g x) 0 ^ renyiConj α ∂μ ≤ renyiConj α ^ renyiConj α * (1 - ∫ x, g x ∂μ) := by
  have hg_pos := memLp_posPart_of_isTsallisLinearBound hα hg_int.aemeasurable h
  exact integral_posPart_rpow_le_of_threshold_of_le_two hα hα2 hg_int hg_pos
    ((isTsallisLinearBound_iff_of_memLp hα hg_int.aemeasurable hg_pos).mp h)
    (tsallisLinearThreshold_spec hα hg_int.aemeasurable hg_pos)

/-- For $\alpha \ge 2$, the conjugate power satisfies $\beta^\alpha \le 4$. -/
theorem renyiConj_rpow_le_four_of_two_le {α : ℝ} (hα : 2 ≤ α) :
    renyiConj α ^ α ≤ 4 := by
  have hα1 : 1 < α := by linarith
  have hβ : 0 < renyiConj α := renyiConj_pos hα1
  let ψ : ℝ → ℝ := fun x ↦ (x + 1) * (Real.log (x + 1) - Real.log x)
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt ψ (Real.log ((x + 1) / x) - x⁻¹) x := fun x hx ↦ by
    have hx1 : 0 < x + 1 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1) - Real.log t) ((x + 1)⁻¹ - x⁻¹) x :=
      (by simpa using hd1.log hx1.ne' : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (x + 1)⁻¹ x).sub
        (Real.hasDerivAt_log hx.ne')
    refine (hd1.mul hd2).congr_deriv ?_
    rw [Real.log_div hx1.ne' hx.ne']; field_simp [hx.ne', hx1.ne']; ring
  have hanti : AntitoneOn ψ (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · refine ContinuousOn.mul (continuous_id.add continuous_const).continuousOn
        (ContinuousOn.sub (Real.continuousOn_log.comp
          (continuous_id.add continuous_const).continuousOn fun x hx ↦ ?_)
          (Real.continuousOn_log.mono fun x hx ↦ ?_)) <;>
        (simp only [Set.mem_compl_singleton_iff]; linarith [mem_Ici.mp hx])
    · intro x hx; rw [interior_Ici] at hx
      exact (hderiv x (zero_lt_one.trans hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ici] at hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [(hderiv x hx0).deriv]
      have hlog_le := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + 1) hx0)
      linarith [show (x + 1) / x - 1 = x⁻¹ by field_simp [hx0.ne']; ring]
  have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith : (1 : ℝ) ≤ α - 1)) (by linarith)
  have hψ_eval : ψ (α - 1) = α * Real.log (renyiConj α) := by
    dsimp only [ψ]; rw [sub_add_cancel, ← Real.log_div (by linarith) (by linarith), ← renyiConj_def]
  have hψ1 : ψ 1 = Real.log 4 := by
    dsimp only [ψ]; rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.log_one, sub_zero,
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  rw [hψ_eval, hψ1] at hle
  rw [Real.rpow_def_of_pos hβ, mul_comm, ← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  exact Real.exp_le_exp.mpr hle

/-- Lower bound $-4 + \alpha \int g\,d\mu \le c$ in the regime $\alpha \ge 2$ when $g \in L^1(\mu)$
and $\int (g - c)_+^\beta\,d\mu \le -\beta^\beta (c + \beta - 1)$. -/
theorem neg_four_add_mul_integral_le_threshold_of_two_le {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 2 ≤ α) {g : E → ℝ} (hg_int : Integrable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) {c : ℝ}
    (hc_le : ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ ≤
      -(renyiConj α ^ renyiConj α * (c + renyiConj α - 1))) :
    -4 + α * ∫ x, g x ∂μ ≤ c := by
  have hα1 : 1 < α := by linarith
  have hα0 : 0 < α := by linarith
  have hβ1 : 1 < renyiConj α := one_lt_renyiConj hα1
  have hβ : 0 < renyiConj α := zero_lt_one.trans hβ1
  have hβ_pow : 0 < renyiConj α ^ renyiConj α := Real.rpow_pos_of_pos hβ _
  have hc_neg : c < 0 := by
    nlinarith [(integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _).trans hc_le]
  let t : ℝ := -c
  have ht_pos : 0 < t := neg_pos.mpr hc_neg
  have h_upper : max ((∫ x, g x ∂μ) - c) 0 ^ renyiConj α ≤ renyiConj α ^ renyiConj α * t :=
    (integral_sub_posPart_rpow_ge hg_int c hβ1.le
      (integrable_posPart_sub_rpow hα1 hg_int.aemeasurable hg_pos c)).trans
      (hc_le.trans (by dsimp only [t]; nlinarith))
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (le_max_right _ _) _) h_upper
    (inv_nonneg.mpr hβ.le)
  rw [← Real.rpow_mul (le_max_right _ _), mul_inv_cancel₀ hβ.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hβ.le _) ht_pos.le, ← Real.rpow_mul hβ.le,
    mul_inv_cancel₀ hβ.ne', Real.rpow_one] at hrpow
  have hphi_le : t - renyiConj α * t ^ (renyiConj α)⁻¹ ≤ -∫ x, g x ∂μ := by
    linarith [le_max_left ((∫ x, g x ∂μ) - c) 0]
  let t₀ : ℝ := renyiConj α ^ α
  have hinv_sum : (renyiConj α)⁻¹ + α⁻¹ = 1 := by rw [add_comm]; exact inv_add_inv_renyiConj hα1
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hβ.le)
    (inv_nonneg.mpr hα0.le) ht_pos.le (Real.rpow_nonneg hβ.le α) hinv_sum
  have ht₀_inv : t₀ ^ α⁻¹ = renyiConj α := by
    dsimp only [t₀]; rw [← Real.rpow_mul hβ.le, mul_inv_cancel₀ hα0.ne', Real.rpow_one]
  rw [ht₀_inv, mul_comm (t ^ (renyiConj α)⁻¹) (renyiConj α),
    show (renyiConj α)⁻¹ * t + α⁻¹ * t₀ = t - α⁻¹ * (t - t₀) by
      calc (renyiConj α)⁻¹ * t + α⁻¹ * t₀
        _ = (1 - α⁻¹) * t + α⁻¹ * t₀ := by rw [show (renyiConj α)⁻¹ = 1 - α⁻¹ by linarith]
        _ = t - α⁻¹ * (t - t₀) := by ring] at hamgm
  have hmul := mul_le_mul_of_nonneg_left
    ((by linarith : α⁻¹ * (t - t₀) ≤ t - renyiConj α * t ^ (renyiConj α)⁻¹).trans hphi_le) hα0.le
  rw [mul_inv_cancel_left₀ hα0.ne'] at hmul
  dsimp only [t] at hmul
  linarith [renyiConj_rpow_le_four_of_two_le hα]

/-- One-sided $L^\beta(\mu)$ moment bound in the regime $\alpha \ge 2$ from threshold inequality:
$\int g_+^\beta\,d\mu \le \beta^\beta (4 - \alpha \int g\,d\mu)$. -/
theorem integral_posPart_rpow_le_of_threshold_of_two_le {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 2 ≤ α) {g : E → ℝ} (hg_int : Integrable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) {c : ℝ}
    (hc_le : ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ ≤
      -(renyiConj α ^ renyiConj α * (c + renyiConj α - 1))) :
    ∫ x, max (g x) 0 ^ renyiConj α ∂μ ≤ renyiConj α ^ renyiConj α * (4 - α * ∫ x, g x ∂μ) := by
  have hα1 : 1 < α := by linarith
  have hβ1 : 1 < renyiConj α := one_lt_renyiConj hα1
  have hβ_pow : 0 < renyiConj α ^ renyiConj α := Real.rpow_pos_of_pos (zero_lt_one.trans hβ1) _
  have hc_neg : c ≤ 0 := by
    nlinarith [(integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _).trans hc_le]
  have hc_low := neg_four_add_mul_integral_le_threshold_of_two_le hα hg_int hg_pos hc_le
  exact (integral_posPart_rpow_le_sub_of_nonpos hα1 hg_int.aemeasurable hg_pos hc_neg).trans
    (hc_le.trans (by nlinarith))

/-- One-sided $L^\beta(\mu)$ moment bound in the regime $\alpha \ge 2$ directly from
`IsTsallisLinearBound α μ g`: $\int g_+^\beta\,d\mu \le \beta^\beta (4 - \alpha \int g\,d\mu)$. -/
theorem integral_posPart_rpow_le_of_isTsallisLinearBound_of_two_le {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 2 ≤ α) {g : E → ℝ}
    (hg_int : Integrable g μ) (h : IsTsallisLinearBound α μ g) :
    ∫ x, max (g x) 0 ^ renyiConj α ∂μ ≤ renyiConj α ^ renyiConj α * (4 - α * ∫ x, g x ∂μ) := by
  have hα1 : 1 < α := by linarith
  have hg_pos := memLp_posPart_of_isTsallisLinearBound hα1 hg_int.aemeasurable h
  exact integral_posPart_rpow_le_of_threshold_of_two_le hα hg_int hg_pos
    ((isTsallisLinearBound_iff_of_memLp hα1 hg_int.aemeasurable hg_pos).mp h)

/-- Combined two-sided threshold estimates and one-sided $L^\beta(\mu)$ positive-part moment bounds
across both regimes $1 < \alpha \le 2$ and $\alpha \ge 2$. -/
theorem threshold_bounds_and_posPart_moment_le {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) {c : ℝ}
    (hc_le : ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ ≤
      -(renyiConj α ^ renyiConj α * (c + renyiConj α - 1)))
    (hc_eq : posPartMoment α μ g c = renyiConj α ^ (renyiConj α - 1)) :
    c ≤ -renyiConj α ∧
      (Integrable g μ → α ≤ 2 →
        -renyiConj α + ∫ x, g x ∂μ ≤ c ∧
          ∫ x, max (g x) 0 ^ renyiConj α ∂μ ≤ renyiConj α ^ renyiConj α * (1 - ∫ x, g x ∂μ)) ∧
      (Integrable g μ → 2 ≤ α →
        -4 + α * ∫ x, g x ∂μ ≤ c ∧
          ∫ x, max (g x) 0 ^ renyiConj α ∂μ ≤ renyiConj α ^ renyiConj α * (4 - α * ∫ x, g x ∂μ)) :=
  ⟨threshold_le_neg_renyiConj hα hg_meas hg_pos hc_le hc_eq,
    fun hg_int hα2 ↦ ⟨neg_renyiConj_add_integral_le_threshold_of_le_two hα hα2 hg_int hg_pos hc_eq,
      integral_posPart_rpow_le_of_threshold_of_le_two hα hα2 hg_int hg_pos hc_le hc_eq⟩,
    fun hg_int hα2 ↦ ⟨neg_four_add_mul_integral_le_threshold_of_two_le hα2 hg_int hg_pos hc_le,
      integral_posPart_rpow_le_of_threshold_of_two_le hα2 hg_int hg_pos hc_le⟩⟩

end MomentBounds

end Papers.arxiv_2510_26002
