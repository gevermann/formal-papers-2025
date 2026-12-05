module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Yang, "Sharp Time Estimates for
   Some Nonlocal Evolution Equations", arXiv:2512.12700, https://arxiv.org/abs/2512.12700.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Papers.arxiv_2512_12700.Sharpness

import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5 Examples, Remarks 1-2, Combined Theorem 1, and Errata Counterexamples

This module formalizes the concrete example `û₀(ξ) = exp (-|ξ|) / √|ξ|` satisfying `(H2)`,
its Fresnel-cosine integral estimates, its explicit inverse Fourier transform in `𝓢'(ℝ, ℂ)`,
Remarks 1-2, the combined Theorem 1 linking `IsNonlocalCauchySolution`, a joint non-vacuity
witness on concrete intended-domain objects, and Lean counterexamples for statement discrepancies
in the source manuscript.

## Main declarations

* `Papers.arxiv_2512_12700.exampleSpectrum`: concrete spectrum `exp (-|ξ|) / √|ξ|`.
* `Papers.arxiv_2512_12700.integrable_exampleSpectrum`: `L¹(ℝ)` integrability of
  `exampleSpectrum`.
* `Papers.arxiv_2512_12700.integral_cos_div_sqrt_eq_fresnelC`,
  `Papers.arxiv_2512_12700.fresnelC_one_gt`, `Papers.arxiv_2512_12700.fresnelC_sqrt_three_pos`,
  `Papers.arxiv_2512_12700.fresnelC_sqrt_three_sub_fresnelC_one_neg`: Fresnel cosine integral
  change of variables and strict sign bounds.
* `Papers.arxiv_2512_12700.integral_exampleSpectrum_first_quarter_gt`,
  `Papers.arxiv_2512_12700.integral_exampleSpectrum_tail_quarter_bounds`,
  `Papers.arxiv_2512_12700.integral_exampleSpectrum_three_quarters_gt`: Section 5 integral
  estimates for `exampleSpectrum` with the repaired `1 / √x` scaling.
* `Papers.arxiv_2512_12700.isSpectrumH2_div_sqrt_of_antitone`,
  `Papers.arxiv_2512_12700.isSpectrumH2_exampleSpectrum`: Remark 1 general criterion and `(H2)`
  verification for `exampleSpectrum`.
* `Papers.arxiv_2512_12700.exampleProfile`,
  `Papers.arxiv_2512_12700.fourierInv_exampleSpectrum_eq`,
  `Papers.arxiv_2512_12700.exampleInitialData`,
  `Papers.arxiv_2512_12700.fourier_exampleInitialData`,
  `Papers.arxiv_2512_12700.exampleInitialData_apply`: explicit inverse Fourier transform
  `√(2π) √((√(1 + 4π²x²) + 1) / (1 + 4π²x²))` and tempered distribution `u₀`.
* `Papers.arxiv_2512_12700.sharpness_at_point`,
  `Papers.arxiv_2512_12700.eventually_isSpectrumH2At_nhdsGT`: Remark 2 pointwise sharpness and
  small-`x` validity of `(H2)`.
* `Papers.arxiv_2512_12700.theorem_one_sharp`, `Papers.arxiv_2512_12700.theorem_one`,
  `Papers.arxiv_2512_12700.joint_nonvacuity_example`: combined Theorem 1 with
  `IsNonlocalCauchySolution` and concrete intended-domain witness.
* `Papers.arxiv_2512_12700.erratum_one_eq5_neg_counterexample`,
  `Papers.arxiv_2512_12700.erratum_two_abs_shift_counterexample`,
  `Papers.arxiv_2512_12700.erratum_three_missing_norm_counterexample`,
  `Papers.arxiv_2512_12700.erratum_four_fresnel_scale_counterexample`,
  `Papers.arxiv_2512_12700.erratum_five_polar_swap_counterexample`: Lean counterexamples for the
  five source statement discrepancies.

## Source correspondence

* `sharptime.tex`:
  - Theorem 1: `theorem_one_sharp`, `theorem_one`.
  - Section 5 Fresnel calculation and explicit `𝓕⁻¹(û₀)`: `exampleSpectrum`, `exampleProfile`,
    `integral_cos_div_sqrt_eq_fresnelC`, `integral_exampleSpectrum_first_quarter_gt`,
    `integral_exampleSpectrum_tail_quarter_bounds`, `integral_exampleSpectrum_three_quarters_gt`,
    `isSpectrumH2_exampleSpectrum`, `fourierInv_exampleSpectrum_eq`, `exampleInitialData`.
  - Remark 1: `isSpectrumH2_div_sqrt_of_antitone`.
  - Remark 2: `sharpness_at_point`, `eventually_isSpectrumH2At_nhdsGT`.

## Formalization Notes

Documents five Lean-verified counterexamples corresponding to Eq. `(5)` for negative `k`, the
reversed inequality `|ξ + 1/(2x)| < |ξ|` on `(-1/(4x), 1/(4x))`, the omitted `‖û₀‖_{L¹}` factor
and uncovered boundary `x = x₀` in `c(x)`, the omitted `1/√x` scaling factor in the intermediate
Fresnel inequality, and the swapped `sin θ`/`cos θ` expressions in Section 5.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Real
open scoped FourierTransform SchwartzMap Topology

namespace Papers.arxiv_2512_12700

/-! ### Example Spectrum `exp (-|ξ|) / √|ξ|` -/

/-- The concrete initial Fourier spectrum `û₀(ξ) = exp (-|ξ|) / √|ξ|`. -/
def exampleSpectrum (ξ : ℝ) : ℝ :=
  Real.exp (-|ξ|) / Real.sqrt |ξ|

/-- Defining formula for `exampleSpectrum`. -/
theorem exampleSpectrum_def (ξ : ℝ) :
    exampleSpectrum ξ = Real.exp (-|ξ|) / Real.sqrt |ξ| :=
  rfl

/-- `exampleSpectrum` is even. -/
@[simp]
theorem exampleSpectrum_neg (ξ : ℝ) : exampleSpectrum (-ξ) = exampleSpectrum ξ := by
  simp [exampleSpectrum_def]

/-- `exampleSpectrum` is nonnegative everywhere. -/
theorem exampleSpectrum_nonneg (ξ : ℝ) : 0 ≤ exampleSpectrum ξ := by
  rw [exampleSpectrum_def]; positivity

/-- `exampleSpectrum` is strictly positive for `ξ ≠ 0`. -/
theorem exampleSpectrum_pos_of_ne {ξ : ℝ} (hξ : ξ ≠ 0) : 0 < exampleSpectrum ξ := by
  rw [exampleSpectrum_def]
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (abs_pos.mpr hξ))

/-- `exampleSpectrum` is strictly decreasing on `(0, ∞)`. -/
theorem exampleSpectrum_strictAntiOn : StrictAntiOn exampleSpectrum (Ioi 0) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  have h1 : 0 < ξ₁ := mem_Ioi.mp hξ₁
  have h2 : 0 < ξ₂ := mem_Ioi.mp hξ₂
  rw [exampleSpectrum_def, exampleSpectrum_def, abs_of_pos h1, abs_of_pos h2, div_eq_mul_inv,
    div_eq_mul_inv]
  exact mul_lt_mul' (Real.exp_lt_exp.mpr (by linarith)).le
    (inv_strictAnti₀ (Real.sqrt_pos.mpr h1) (Real.sqrt_lt_sqrt h1.le hlt))
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _)

/-- `exampleSpectrum` belongs to `L¹(ℝ)`. -/
theorem integrable_exampleSpectrum : Integrable exampleSpectrum := by
  have hG : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ξ) * ξ ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent one_half_pos
  have hIoi : IntegrableOn exampleSpectrum (Ioi 0) volume := by
    refine hG.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
    have hξp : 0 < ξ := mem_Ioi.mp hξ
    dsimp only
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hξp.le,
      ← Real.sqrt_eq_rpow, exampleSpectrum_def, abs_of_pos hξp, div_eq_mul_inv]
  have hpos : Integrable ((Ioi 0).indicator exampleSpectrum) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
  have hneg : Integrable (fun ξ : ℝ ↦ ((Ioi 0).indicator exampleSpectrum) (-ξ)) := hpos.comp_neg
  refine (hpos.add hneg).congr ?_
  have hne : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with ξ hξ
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · simp only [Pi.add_apply, indicator_of_notMem (notMem_Ioi.mpr hlt.le), zero_add,
      indicator_of_mem (mem_Ioi.mpr (neg_pos.mpr hlt)), exampleSpectrum_neg]
  · simp only [Pi.add_apply, indicator_of_mem (mem_Ioi.mpr hgt),
      indicator_of_notMem (notMem_Ioi.mpr (neg_nonpos.mpr hgt.le)), add_zero]

/-! ### Fresnel Cosine Integral Change of Variables and Sign Bounds -/

private lemma integrable_cos_div_sqrt {x b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun ξ ↦ Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) volume 0 b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · exact IntervalIntegrable.refl
  have hrpow : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-1 / 2 : ℝ)) (Ioc 0 b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le]
  have hm : Measurable (fun ξ : ℝ ↦ Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.div
      Real.continuous_sqrt.measurable
  refine hrpow.mono' hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun ξ hξ ↦ ?_)
  have hξp : 0 < ξ := hξ.1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hξp)]
  have h1 : |Real.cos (2 * Real.pi * x * ξ)| / Real.sqrt ξ ≤ 1 / Real.sqrt ξ :=
    div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)
  refine h1.trans_eq ?_
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hξp.le]
  ring_nf

/-- Fresnel cosine change-of-variables formula: for `x > 0` and `b ≥ 0`,
`∫ ξ in 0..b, cos (2π x ξ) / √ξ = (1 / √x) * fresnelC (2 √(x b))`. -/
theorem integral_cos_div_sqrt_eq_fresnelC {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) :
    ∫ ξ in (0 : ℝ)..b, Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ =
      (1 / Real.sqrt x) * Real.fresnelC (2 * Real.sqrt (x * b)) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  let F : ℝ → ℝ := fun u ↦ (1 / Real.sqrt x) * Real.fresnelC (2 * Real.sqrt (x * u))
  have hcont : ContinuousOn F (Icc 0 b) := by
    have hc : Continuous F :=
      continuous_const.mul (Real.continuous_fresnelC.comp
        (continuous_const.mul (continuous_const.mul continuous_id).sqrt))
    exact hc.continuousOn
  have hderiv : ∀ u ∈ Ioo 0 b, HasDerivAt F (Real.cos (2 * Real.pi * x * u) / Real.sqrt u) u := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    have hxu : 0 < x * u := mul_pos hx hu_pos
    have hlin : HasDerivAt (fun t : ℝ ↦ x * t) x u := by
      simpa using (hasDerivAt_id u).const_mul x
    have hsqrt : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (x * t))
        (2 * (x / (2 * Real.sqrt (x * u)))) u :=
      (hlin.sqrt hxu.ne').const_mul 2
    have hcomp := ((Real.hasDerivAt_fresnelC (2 * Real.sqrt (x * u))).comp u hsqrt).const_mul
      (1 / Real.sqrt x)
    refine hcomp.congr_deriv ?_
    have hsq_arg : Real.pi / 2 * (2 * Real.sqrt (x * u)) ^ 2 = 2 * Real.pi * x * u := by
      rw [mul_pow, Real.sq_sqrt hxu.le]; ring
    have hsqrt_u : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    rw [hsq_arg, Real.sqrt_mul hx.le u]
    have hfrac : (1 / Real.sqrt x) * (2 * (x / (2 * (Real.sqrt x * Real.sqrt u)))) =
        1 / Real.sqrt u := by
      rw [show (1 / Real.sqrt x) * (2 * (x / (2 * (Real.sqrt x * Real.sqrt u)))) =
          x / ((Real.sqrt x * Real.sqrt x) * Real.sqrt u) by ring,
        Real.mul_self_sqrt hx.le]
      field_simp [hx.ne', hsqrt_u]
    calc (1 / Real.sqrt x) * (Real.cos (2 * Real.pi * x * u) *
          (2 * (x / (2 * (Real.sqrt x * Real.sqrt u)))))
        = Real.cos (2 * Real.pi * x * u) *
            ((1 / Real.sqrt x) * (2 * (x / (2 * (Real.sqrt x * Real.sqrt u))))) := by ring
      _ = Real.cos (2 * Real.pi * x * u) * (1 / Real.sqrt u) := by rw [hfrac]
      _ = Real.cos (2 * Real.pi * x * u) / Real.sqrt u := by ring
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb_pos.le hcont hderiv
    (integrable_cos_div_sqrt hb)
  have hF0 : F 0 = 0 := by simp [F]
  rw [heval, hF0, sub_zero]

/-- Strict numerical lower bound `3 / 4 < Real.fresnelC 1`. -/
theorem fresnelC_one_gt : (3 / 4 : ℝ) < Real.fresnelC 1 := by
  rw [Real.fresnelC_def]
  have hlow : ∫ t in (0 : ℝ)..1, (1 - (Real.pi ^ 2 / 8) * t ^ 4) = 1 - Real.pi ^ 2 / 40 := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (Real.pi ^ 2 / 8) * t ^ 4) volume 0 1 :=
      (continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num; ring
  have hle : ∫ t in (0 : ℝ)..1, (1 - (Real.pi ^ 2 / 8) * t ^ 4) ≤
      ∫ t in (0 : ℝ)..1, Real.cos (Real.pi / 2 * t ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.sub (continuous_const.mul (continuous_pow 4))).intervalIntegrable 0 1)
      ((Real.continuous_cos.comp (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1)
      fun t _ ↦ ?_
    have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 2 * t ^ 2)
    have hid : 1 - (Real.pi / 2 * t ^ 2) ^ 2 / 2 = 1 - (Real.pi ^ 2 / 8) * t ^ 4 := by ring
    linarith
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  linarith

private lemma cos_nonpos_of_pi_div_two_le_of_le_three_pi_div_two {θ : ℝ}
    (h1 : Real.pi / 2 ≤ θ) (h2 : θ ≤ 3 * Real.pi / 2) : Real.cos θ ≤ 0 := by
  have hsin_eq : Real.sin (θ - Real.pi / 2) = -Real.cos θ := by
    rw [Real.sin_sub_pi_div_two]
  have hsin_nn : 0 ≤ Real.sin (θ - Real.pi / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  linarith

/-- Strict negativity `Real.fresnelC (√3) - Real.fresnelC 1 < 0`. -/
theorem fresnelC_sqrt_three_sub_fresnelC_one_neg :
    Real.fresnelC (Real.sqrt 3) - Real.fresnelC 1 < 0 := by
  have h1_lt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hcont : Continuous (fun t : ℝ ↦ Real.cos (Real.pi / 2 * t ^ 2)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_pow 2))
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 1)
    (hcont.intervalIntegrable (μ := volume) 1 (Real.sqrt 3))
  rw [← Real.fresnelC_def, ← Real.fresnelC_def] at hadd
  have hsub : Real.fresnelC (Real.sqrt 3) - Real.fresnelC 1 =
      ∫ t in (1 : ℝ)..(Real.sqrt 3), Real.cos (Real.pi / 2 * t ^ 2) := by linarith
  rw [hsub, ← neg_pos, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos h1_lt hcont.neg.continuousOn (fun t ht ↦ ?_) ?_
  · have ht1 : 1 ≤ t := ht.1.le
    have ht2 : t ≤ Real.sqrt 3 := ht.2
    have hsq1 : 1 ≤ t ^ 2 := by nlinarith
    have hsq2 : t ^ 2 ≤ 3 := by
      have := mul_self_le_mul_self (by positivity : 0 ≤ t) ht2
      rwa [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), ← sq] at this
    have hcos := cos_nonpos_of_pi_div_two_le_of_le_three_pi_div_two
      (by nlinarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi / 2 * t ^ 2)
      (by nlinarith [Real.pi_pos] : Real.pi / 2 * t ^ 2 ≤ 3 * Real.pi / 2)
    exact neg_nonneg.mpr hcos
  · refine ⟨Real.sqrt 2, ⟨?_, ?_⟩, ?_⟩
    · rw [← Real.sqrt_one]; exact (Real.sqrt_lt_sqrt zero_le_one one_lt_two).le
    · exact (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 3)).le
    · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have harg : Real.pi / 2 * 2 = Real.pi := by ring
      rw [harg, Real.cos_pi]; norm_num

/-- Strict positivity `0 < Real.fresnelC (√3)` (established via `3 / 4 < C(1)` and
`√3 < 1.74`). -/
theorem fresnelC_sqrt_three_pos : 0 < Real.fresnelC (Real.sqrt 3) := by
  have h1_lt : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hcont : Continuous (fun t : ℝ ↦ Real.cos (Real.pi / 2 * t ^ 2)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_pow 2))
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 1)
    (hcont.intervalIntegrable (μ := volume) 1 (Real.sqrt 3))
  rw [← Real.fresnelC_def, ← Real.fresnelC_def] at hadd
  have htail : -(Real.sqrt 3 - 1) ≤
      ∫ t in (1 : ℝ)..(Real.sqrt 3), Real.cos (Real.pi / 2 * t ^ 2) := by
    have hle : ∫ t in (1 : ℝ)..(Real.sqrt 3), (-1 : ℝ) ≤
        ∫ t in (1 : ℝ)..(Real.sqrt 3), Real.cos (Real.pi / 2 * t ^ 2) :=
      intervalIntegral.integral_mono_on h1_lt intervalIntegrable_const
        (hcont.intervalIntegrable 1 (Real.sqrt 3)) fun t _ ↦ Real.neg_one_le_cos _
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hsqrt3 : Real.sqrt 3 < (1.74 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith [fresnelC_one_gt]

private lemma integrable_exampleSpectrum_mul_cos (x : ℝ) :
    Integrable (fun ξ ↦ exampleSpectrum ξ * Real.cos (2 * Real.pi * x * ξ)) := by
  refine integrable_exampleSpectrum.norm.mono'
    (integrable_exampleSpectrum.aestronglyMeasurable.mul (by fun_prop))
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- First quarter-period lower bound on `[0, 1/(4x)]` for `exampleSpectrum` (`x > 0`):
`exp (-1/(4x)) / √x * fresnelC 1 < ∫_0^{1/(4x)} exampleSpectrum ξ * cos(2π x ξ) dξ`. -/
theorem integral_exampleSpectrum_first_quarter_gt {x : ℝ} (hx : 0 < x) :
    (Real.exp (-(1 / (4 * x))) / Real.sqrt x) * Real.fresnelC 1 <
      ∫ ξ in (0 : ℝ)..(1 / (4 * x)), exampleSpectrum ξ * Real.cos (2 * Real.pi * x * ξ) := by
  set b : ℝ := 1 / (4 * x) with hb_def
  have hb : 0 < b := by positivity
  have hfres : (Real.exp (-b) / Real.sqrt x) * Real.fresnelC 1 =
      ∫ ξ in (0 : ℝ)..b, Real.exp (-b) * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) := by
    have hsub := integral_cos_div_sqrt_eq_fresnelC hx hb.le
    have harg : 2 * Real.sqrt (x * b) = 1 := by
      rw [hb_def, show x * (1 / (4 * x)) = (1 / 2) ^ 2 by field_simp [hx.ne']; norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    rw [harg] at hsub
    rw [intervalIntegral.integral_const_mul, hsub]
    ring
  rw [hfres, ← sub_pos, ← intervalIntegral.integral_sub
    ((integrable_exampleSpectrum_mul_cos x).intervalIntegrable)
    ((integrable_cos_div_sqrt hb.le).const_mul _)]
  rw [intervalIntegral.integral_of_le hb.le]
  have hint_diff : IntegrableOn (fun ξ : ℝ ↦ exampleSpectrum ξ * Real.cos (2 * Real.pi * x * ξ) -
      Real.exp (-b) * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ)) (Ioc 0 b) volume :=
    ((integrable_exampleSpectrum_mul_cos x).integrableOn.sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
        ((integrable_cos_div_sqrt hb.le).const_mul (Real.exp (-b)))))
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_diff).mpr ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun ξ hξ ↦ ?_)
    dsimp only
    have hξp : 0 < ξ := hξ.1
    have hcos_nn : 0 ≤ Real.cos (2 * Real.pi * x * ξ) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, show (0 : ℝ) < 2 * Real.pi * x * ξ by positivity], by
          calc 2 * Real.pi * x * ξ ≤ 2 * Real.pi * x * b := by gcongr; exact hξ.2
            _ = Real.pi / 2 := by dsimp only [b]; field_simp [hx.ne']; norm_num⟩
    have hexp_le : Real.exp (-b) ≤ Real.exp (-ξ) := Real.exp_le_exp.mpr (by linarith [hξ.2])
    rw [exampleSpectrum_def, abs_of_pos hξp]
    have hrew : Real.exp (-ξ) / Real.sqrt ξ * Real.cos (2 * Real.pi * x * ξ) -
        Real.exp (-b) * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) =
        (Real.exp (-ξ) - Real.exp (-b)) * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) := by
      ring
    rw [hrew]
    exact mul_nonneg (sub_nonneg.mpr hexp_le) (div_nonneg hcos_nn (Real.sqrt_nonneg _))
  · have hsub : Ioo 0 b ⊆ Function.support (fun ξ : ℝ ↦
        exampleSpectrum ξ * Real.cos (2 * Real.pi * x * ξ) -
          Real.exp (-b) * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ)) ∩ Ioc 0 b := by
      intro ξ hξ
      have hξp : 0 < ξ := hξ.1
      refine ⟨?_, ⟨hξp, hξ.2.le⟩⟩
      rw [Function.mem_support, exampleSpectrum_def, abs_of_pos hξp]
      have hcos_pos : 0 < Real.cos (2 * Real.pi * x * ξ) :=
        Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos, show (0 : ℝ) < 2 * Real.pi * x * ξ by positivity], by
            calc 2 * Real.pi * x * ξ < 2 * Real.pi * x * b :=
                  mul_lt_mul_of_pos_left hξ.2 (by positivity)
              _ = Real.pi / 2 := by dsimp only [b]; field_simp [hx.ne']; norm_num⟩
      have hexp_lt : Real.exp (-b) < Real.exp (-ξ) := Real.exp_lt_exp.mpr (by linarith [hξ.2])
      have hrew : Real.exp (-ξ) / Real.sqrt ξ * Real.cos (2 * Real.pi * x * ξ) -
          Real.exp (-b) * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) =
          (Real.exp (-ξ) - Real.exp (-b)) * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) := by
        ring
      rw [hrew]
      exact (mul_pos (sub_pos.mpr hexp_lt) (div_pos hcos_pos (Real.sqrt_pos.mpr hξ.1))).ne'
    have hm : 0 < volume (Ioo 0 b) := by
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]; exact hb
    exact lt_of_lt_of_le hm (measure_mono hsub)

/-- Second-and-third quarter-period bounds on `[1/(4x), 3/(4x)]` (`x > 0`):
`exp (-1/(4x)) / √x * (fresnelC (√3) - fresnelC 1) < ∫_{1/(4x)}^{3/(4x)} exampleSpectrum ξ *
cos(2π x ξ) dξ < 0`. -/
theorem integral_exampleSpectrum_tail_quarter_bounds {x : ℝ} (hx : 0 < x) :
    (Real.exp (-(1 / (4 * x))) / Real.sqrt x) * (Real.fresnelC (Real.sqrt 3) - Real.fresnelC 1) <
      ∫ ξ in (1 / (4 * x))..(3 / (4 * x)), exampleSpectrum ξ * Real.cos (2 * Real.pi * x * ξ) ∧
    ∫ ξ in (1 / (4 * x))..(3 / (4 * x)),
        exampleSpectrum ξ * Real.cos (2 * Real.pi * x * ξ) < 0 := by
  set a : ℝ := 1 / (4 * x) with ha_def
  set c : ℝ := 3 / (4 * x) with hc_def
  have ha : 0 < a := by positivity
  have hac : a < c := by
    dsimp only [a, c]; exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hcos_int : IntervalIntegrable (fun ξ ↦ Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ)
      volume a c :=
    (integrable_cos_div_sqrt (by positivity : 0 ≤ c)).mono_set
      (uIcc_subset_uIcc (mem_uIcc_of_le ha.le hac.le) (right_mem_uIcc))
  have hfres : (Real.exp (-a) / Real.sqrt x) * (Real.fresnelC (Real.sqrt 3) - Real.fresnelC 1) =
      ∫ ξ in a..c, Real.exp (-a) * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) := by
    have h0a := integral_cos_div_sqrt_eq_fresnelC hx ha.le
    have h0c := integral_cos_div_sqrt_eq_fresnelC hx (by positivity : 0 ≤ c)
    have harg_a : 2 * Real.sqrt (x * a) = 1 := by
      rw [ha_def, show x * (1 / (4 * x)) = (1 / 2) ^ 2 by field_simp [hx.ne']; norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    have harg_c : 2 * Real.sqrt (x * c) = Real.sqrt 3 := by
      rw [hc_def, show x * (3 / (4 * x)) = 3 / 4 by field_simp [hx.ne'],
        Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      ring
    rw [harg_a] at h0a; rw [harg_c] at h0c
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (integrable_cos_div_sqrt ha.le) hcos_int
    have hsub : ∫ ξ in a..c, Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ =
        (1 / Real.sqrt x) * (Real.fresnelC (Real.sqrt 3) - Real.fresnelC 1) := by linarith
    rw [intervalIntegral.integral_const_mul, hsub]; ring
  have hcont_ex : ContinuousOn (fun ξ ↦ exampleSpectrum ξ * Real.cos (2 * Real.pi * x * ξ))
      (Icc a c) := by
    intro ξ hξ
    have hξp : 0 < ξ := ha.trans_le hξ.1
    have h_ex : ContinuousAt (fun t ↦ Real.exp (-|t|) / Real.sqrt |t|) ξ := by
      refine ContinuousAt.div (by fun_prop) ?_ (Real.sqrt_pos.mpr (abs_pos.mpr hξp.ne')).ne'
      exact Continuous.continuousAt (by fun_prop)
    exact (h_ex.mul (by fun_prop)).continuousWithinAt
  have hcont_c : ContinuousOn (fun ξ ↦ Real.exp (-a) *
      (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ)) (Icc a c) := by
    intro ξ hξ
    have hξp : 0 < ξ := ha.trans_le hξ.1
    exact ((ContinuousAt.div (by fun_prop) Real.continuous_sqrt.continuousAt
      (Real.sqrt_pos.mpr hξp).ne').const_mul _).continuousWithinAt
  have hcos_neg : ∀ ξ ∈ Ioo a c, Real.cos (2 * Real.pi * x * ξ) < 0 := by
    intro ξ hξ
    have h1 : Real.pi / 2 < 2 * Real.pi * x * ξ := by
      calc Real.pi / 2 = 2 * Real.pi * x * a := by dsimp only [a]; field_simp [hx.ne']; norm_num
        _ < 2 * Real.pi * x * ξ := mul_lt_mul_of_pos_left hξ.1 (by positivity)
    have h2 : 2 * Real.pi * x * ξ < 3 * Real.pi / 2 := by
      calc 2 * Real.pi * x * ξ < 2 * Real.pi * x * c := mul_lt_mul_of_pos_left hξ.2 (by positivity)
        _ = 3 * Real.pi / 2 := by dsimp only [c]; field_simp [hx.ne']; ring
    have hsin : 0 < Real.sin (2 * Real.pi * x * ξ - Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi_div_two] at hsin
    linarith
  have hcos_nonpos : ∀ ξ ∈ Ioc a c, Real.cos (2 * Real.pi * x * ξ) ≤ 0 := fun ξ hξ ↦ by
    have h1 : Real.pi / 2 ≤ 2 * Real.pi * x * ξ := by
      calc Real.pi / 2 = 2 * Real.pi * x * a := by dsimp only [a]; field_simp [hx.ne']; norm_num
        _ ≤ 2 * Real.pi * x * ξ := mul_le_mul_of_nonneg_left hξ.1.le (by positivity)
    have h2 : 2 * Real.pi * x * ξ ≤ 3 * Real.pi / 2 := by
      calc 2 * Real.pi * x * ξ ≤ 2 * Real.pi * x * c :=
            mul_le_mul_of_nonneg_left hξ.2 (by positivity)
        _ = 3 * Real.pi / 2 := by dsimp only [c]; field_simp [hx.ne']; ring
    exact cos_nonpos_of_pi_div_two_le_of_le_three_pi_div_two h1 h2
  refine ⟨?_, ?_⟩
  · rw [hfres, ← sub_pos, ← intervalIntegral.integral_sub
      ((integrable_exampleSpectrum_mul_cos x).intervalIntegrable) (hcos_int.const_mul _)]
    refine intervalIntegral.integral_pos hac (hcont_ex.sub hcont_c) (fun ξ hξ ↦ ?_) ?_
    · have hξp : 0 < ξ := ha.trans hξ.1
      rw [exampleSpectrum_def, abs_of_pos hξp]
      have hrew : Real.exp (-ξ) / Real.sqrt ξ * Real.cos (2 * Real.pi * x * ξ) -
          Real.exp (-a) * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) =
          (Real.exp (-a) - Real.exp (-ξ)) * (-Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) := by
        ring
      rw [hrew]
      exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hξ.1])))
        (div_nonneg (neg_nonneg.mpr (hcos_nonpos ξ hξ)) (Real.sqrt_nonneg _))
    · refine ⟨2 / (4 * x), ⟨?_, ?_⟩, ?_⟩
      · dsimp only [a]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      · dsimp only [c]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      · have hm : 2 / (4 * x) ∈ Ioo a c := ⟨by dsimp only [a]; gcongr; norm_num,
          by dsimp only [c]; gcongr; norm_num⟩
        have hmp : 0 < 2 / (4 * x) := ha.trans hm.1
        rw [exampleSpectrum_def, abs_of_pos hmp]
        have hrew : Real.exp (-(2 / (4 * x))) / Real.sqrt (2 / (4 * x)) *
            Real.cos (2 * Real.pi * x * (2 / (4 * x))) -
            Real.exp (-a) * (Real.cos (2 * Real.pi * x * (2 / (4 * x))) /
              Real.sqrt (2 / (4 * x))) =
            (Real.exp (-a) - Real.exp (-(2 / (4 * x)))) *
              (-Real.cos (2 * Real.pi * x * (2 / (4 * x))) / Real.sqrt (2 / (4 * x))) := by ring
        rw [hrew]
        exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [hm.1])))
          (div_pos (neg_pos.mpr (hcos_neg _ hm)) (Real.sqrt_pos.mpr hmp))
  · rw [← neg_pos, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_pos hac hcont_ex.fun_neg ?_ ?_
    · refine fun ξ hξ ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (exampleSpectrum_nonneg _) (hcos_nonpos ξ hξ))
    · have hm : 2 / (4 * x) ∈ Ioo a c := ⟨by dsimp only [a]; gcongr; norm_num,
        by dsimp only [c]; gcongr; norm_num⟩
      refine ⟨2 / (4 * x), ⟨hm.1.le, hm.2.le⟩, ?_⟩
      exact neg_pos.mpr (mul_neg_of_pos_of_neg
        (exampleSpectrum_pos_of_ne (ha.trans hm.1).ne') (hcos_neg _ hm))

/-- Combined three-quarter-period lower bound on `[0, 3/(4x)]` for `exampleSpectrum` (`x > 0`):
`exp (-1/(4x)) / √x * fresnelC (√3) < ∫_0^{3/(4x)} exampleSpectrum ξ * cos(2π x ξ) dξ`. -/
theorem integral_exampleSpectrum_three_quarters_gt {x : ℝ} (hx : 0 < x) :
    (Real.exp (-(1 / (4 * x))) / Real.sqrt x) * Real.fresnelC (Real.sqrt 3) <
      ∫ ξ in (0 : ℝ)..(3 / (4 * x)), exampleSpectrum ξ * Real.cos (2 * Real.pi * x * ξ) := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((integrable_exampleSpectrum_mul_cos x).intervalIntegrable (a := 0) (b := 1 / (4 * x)))
    ((integrable_exampleSpectrum_mul_cos x).intervalIntegrable
      (a := 1 / (4 * x)) (b := 3 / (4 * x)))
  have h1 := integral_exampleSpectrum_first_quarter_gt hx
  have h2 := (integral_exampleSpectrum_tail_quarter_bounds hx).1
  linarith

/-! ### Remark 1 and Verification of `(H2)` for `exampleSpectrum` -/

/-- Whenever `f ∈ L¹(ℝ)` is strictly positive, even, and antitone on `[0, ∞)`, the spectrum
`ξ ↦ f(ξ) / √|ξ|` satisfies `IsSpectrumH2`. -/
theorem isSpectrumH2_div_sqrt_of_antitone {f : ℝ → ℝ} (hf_pos : ∀ ξ, 0 < f ξ)
    (hf_even : ∀ ξ, f (-ξ) = f ξ) (hf_anti : AntitoneOn f (Ici 0)) (hf_int : Integrable f) :
    IsSpectrumH2 (fun ξ ↦ f ξ / Real.sqrt |ξ|) := by
  have hint_main : Integrable (fun ξ : ℝ ↦ f ξ / Real.sqrt |ξ|) := by
    have hmaj : Integrable (fun ξ : ℝ ↦ (f 0 * Real.exp 1) * exampleSpectrum ξ + f ξ) :=
      (integrable_exampleSpectrum.const_mul _).add hf_int
    have hm : AEStronglyMeasurable (fun ξ : ℝ ↦ f ξ / Real.sqrt |ξ|) volume := by
      have heq : (fun ξ : ℝ ↦ f ξ / Real.sqrt |ξ|) = fun ξ ↦ f ξ * (Real.sqrt |ξ|)⁻¹ :=
        funext fun ξ ↦ div_eq_mul_inv _ _
      rw [heq]
      exact hf_int.aestronglyMeasurable.mul
        (Real.continuous_sqrt.comp continuous_abs).measurable.inv.aestronglyMeasurable
    refine hmaj.mono' hm (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (hf_pos ξ).le (Real.sqrt_nonneg _))]
    by_cases hξ1 : |ξ| ≤ 1
    · have hle0 : f ξ ≤ f 0 := by
        have habs : f ξ = f |ξ| := by
          rcases le_or_gt 0 ξ with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, hf_even]
        rw [habs]
        exact hf_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg _)) (abs_nonneg _)
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-|ξ|) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
      have hbd : f ξ / Real.sqrt |ξ| ≤ (f 0 * Real.exp 1) * exampleSpectrum ξ := by
        rw [exampleSpectrum_def]
        calc f ξ / Real.sqrt |ξ|
            ≤ f 0 / Real.sqrt |ξ| := div_le_div_of_nonneg_right hle0 (Real.sqrt_nonneg _)
          _ = (f 0 * 1) / Real.sqrt |ξ| := by ring
          _ ≤ (f 0 * (Real.exp 1 * Real.exp (-|ξ|))) / Real.sqrt |ξ| := by
              gcongr; exact (hf_pos 0).le
          _ = (f 0 * Real.exp 1) * (Real.exp (-|ξ|) / Real.sqrt |ξ|) := by ring
      linarith [hf_pos ξ]
    · push Not at hξ1
      have hsq : 1 ≤ Real.sqrt |ξ| := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hξ1.le
      have hbd : f ξ / Real.sqrt |ξ| ≤ f ξ := div_le_self (hf_pos ξ).le hsq
      have he : 0 ≤ (f 0 * Real.exp 1) * exampleSpectrum ξ :=
        mul_nonneg (mul_nonneg (hf_pos 0).le (Real.exp_pos _).le) (exampleSpectrum_nonneg _)
      linarith
  refine ⟨fun ξ ↦ div_nonneg (hf_pos ξ).le (Real.sqrt_nonneg _), fun ξ ↦ by simp [hf_even ξ],
    ?_, hint_main, ?_⟩
  · intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
    have h1 : 0 < ξ₁ := mem_Ioi.mp hξ₁
    have h2 : 0 < ξ₂ := mem_Ioi.mp hξ₂
    dsimp only
    rw [abs_of_pos h1, abs_of_pos h2, div_eq_mul_inv, div_eq_mul_inv]
    calc f ξ₂ * (Real.sqrt ξ₂)⁻¹
        ≤ f ξ₁ * (Real.sqrt ξ₂)⁻¹ :=
          mul_le_mul_of_nonneg_right (hf_anti h1.le h2.le hlt.le)
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ < f ξ₁ * (Real.sqrt ξ₁)⁻¹ :=
          mul_lt_mul_of_pos_left (inv_strictAnti₀ (Real.sqrt_pos.mpr h1)
            (Real.sqrt_lt_sqrt h1.le hlt)) (hf_pos ξ₁)
  · intro x hx
    set a : ℝ := 1 / (4 * x) with ha_def
    set c : ℝ := 3 / (4 * x) with hc_def
    have ha : 0 < a := by positivity
    have hc : 0 ≤ c := by positivity
    have hf_int_cos :
        Integrable (fun ξ ↦ (f ξ / Real.sqrt |ξ|) * Real.cos (2 * Real.pi * x * ξ)) := by
      refine hint_main.norm.mono' (hint_main.aestronglyMeasurable.mul (by fun_prop))
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hadd_f := intervalIntegral.integral_add_adjacent_intervals
      (hf_int_cos.intervalIntegrable (a := 0) (b := a))
      (hf_int_cos.intervalIntegrable (a := a) (b := c))
    have hadd_c := intervalIntegral.integral_add_adjacent_intervals
      ((integrable_cos_div_sqrt (x := x) ha.le).const_mul (f a))
      (((integrable_cos_div_sqrt (x := x) hc).mono_set
        (uIcc_subset_uIcc (mem_uIcc_of_le ha.le (by dsimp only [a, c]; gcongr; norm_num))
          right_mem_uIcc)).const_mul (f a))
    have h1 : ∫ ξ in (0 : ℝ)..a, f a * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) ≤
        ∫ ξ in (0 : ℝ)..a, (f ξ / Real.sqrt |ξ|) * Real.cos (2 * Real.pi * x * ξ) := by
      refine intervalIntegral.integral_mono_on ha.le
        ((integrable_cos_div_sqrt (x := x) ha.le).const_mul (f a))
        (hf_int_cos.intervalIntegrable) fun ξ hξ ↦ ?_
      rcases eq_or_lt_of_le hξ.1 with rfl | hξp
      · simp
      · have hcos_nn : 0 ≤ Real.cos (2 * Real.pi * x * ξ) :=
          Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [Real.pi_pos, show (0 : ℝ) < 2 * Real.pi * x * ξ by positivity], by
              calc 2 * Real.pi * x * ξ ≤ 2 * Real.pi * x * a :=
                    mul_le_mul_of_nonneg_left hξ.2 (by positivity)
                _ = Real.pi / 2 := by dsimp only [a]; field_simp [hx.ne']; norm_num⟩
        rw [abs_of_pos hξp]
        have hf_ge : f a ≤ f ξ := hf_anti hξp.le (mem_Ici.mpr ha.le) hξ.2
        have hrew2 : f ξ / Real.sqrt ξ * Real.cos (2 * Real.pi * x * ξ) =
            f ξ * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) := by ring
        rw [hrew2]
        exact mul_le_mul_of_nonneg_right hf_ge (div_nonneg hcos_nn (Real.sqrt_nonneg _))
    have h2 : ∫ ξ in a..c, f a * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) ≤
        ∫ ξ in a..c, (f ξ / Real.sqrt |ξ|) * Real.cos (2 * Real.pi * x * ξ) := by
      refine intervalIntegral.integral_mono_on (by dsimp only [a, c]; gcongr; norm_num)
        (((integrable_cos_div_sqrt (x := x) hc).mono_set
          (uIcc_subset_uIcc (mem_uIcc_of_le ha.le (by dsimp only [a, c]; gcongr; norm_num))
            right_mem_uIcc)).const_mul (f a))
        (hf_int_cos.intervalIntegrable) fun ξ hξ ↦ ?_
      have hξp : 0 < ξ := ha.trans_le hξ.1
      have hcos_np : Real.cos (2 * Real.pi * x * ξ) ≤ 0 :=
        cos_nonpos_of_pi_div_two_le_of_le_three_pi_div_two
          (by calc Real.pi / 2 = 2 * Real.pi * x * a := by
                    dsimp only [a]; field_simp [hx.ne']; norm_num
                _ ≤ 2 * Real.pi * x * ξ := mul_le_mul_of_nonneg_left hξ.1 (by positivity))
          (by calc 2 * Real.pi * x * ξ ≤ 2 * Real.pi * x * c :=
                    mul_le_mul_of_nonneg_left hξ.2 (by positivity)
                _ = 3 * Real.pi / 2 := by dsimp only [c]; field_simp [hx.ne']; ring)
      rw [abs_of_pos hξp]
      have hf_le : f ξ ≤ f a := hf_anti (mem_Ici.mpr ha.le) (mem_Ici.mpr hξp.le) hξ.1
      have hrew2 : f ξ / Real.sqrt ξ * Real.cos (2 * Real.pi * x * ξ) =
          f ξ * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) := by ring
      rw [hrew2]
      exact mul_le_mul_of_nonpos_right hf_le
        (div_nonpos_of_nonpos_of_nonneg hcos_np (Real.sqrt_nonneg _))
    have htot_c : ∫ ξ in (0 : ℝ)..c, f a * (Real.cos (2 * Real.pi * x * ξ) / Real.sqrt ξ) =
        f a * ((1 / Real.sqrt x) * Real.fresnelC (Real.sqrt 3)) := by
      rw [intervalIntegral.integral_const_mul, integral_cos_div_sqrt_eq_fresnelC hx hc]
      have harg : 2 * Real.sqrt (x * c) = Real.sqrt 3 := by
        rw [hc_def, show x * (3 / (4 * x)) = 3 / 4 by field_simp [hx.ne'],
          Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        ring
      rw [harg]
    have hpos_lhs : 0 < f a * ((1 / Real.sqrt x) * Real.fresnelC (Real.sqrt 3)) :=
      mul_pos (hf_pos a) (mul_pos (div_pos one_pos (Real.sqrt_pos.mpr hx)) fresnelC_sqrt_three_pos)
    linarith

private lemma integrable_exp_neg_abs : Integrable (fun ξ : ℝ ↦ Real.exp (-|ξ|)) := by
  have hG : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ξ) * ξ ^ ((1 : ℝ) - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent one_pos
  have hIoi : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-|ξ|)) (Ioi 0) volume := by
    refine hG.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
    have hξp : 0 < ξ := mem_Ioi.mp hξ
    dsimp only
    rw [abs_of_pos hξp, sub_self, Real.rpow_zero, mul_one]
  have hpos : Integrable ((Ioi (0 : ℝ)).indicator (fun ξ : ℝ ↦ Real.exp (-|ξ|))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
  have hneg :
      Integrable (fun ξ : ℝ ↦ ((Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-|t|))) (-ξ)) :=
    hpos.comp_neg
  refine (hpos.add hneg).congr ?_
  have hne : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with ξ hξ
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · simp [hlt.le, neg_pos.mpr hlt]
  · simp [hgt, hgt.le]

/-- The concrete spectrum `exampleSpectrum` satisfies `IsSpectrumH2`. -/
theorem isSpectrumH2_exampleSpectrum : IsSpectrumH2 exampleSpectrum := by
  have h := isSpectrumH2_div_sqrt_of_antitone (f := fun ξ : ℝ ↦ Real.exp (-|ξ|))
    (fun ξ ↦ Real.exp_pos _) (fun ξ ↦ by simp)
    (fun ξ₁ hξ₁ ξ₂ hξ₂ hle ↦ Real.exp_le_exp.mpr (by
      rw [abs_of_nonneg (mem_Ici.mp hξ₁), abs_of_nonneg (mem_Ici.mp hξ₂)]; linarith))
    integrable_exp_neg_abs
  rw [show exampleSpectrum = fun ξ ↦ Real.exp (-|ξ|) / Real.sqrt |ξ| from
    funext exampleSpectrum_def]
  exact h

/-! ### Explicit Inverse Fourier Transform and Tempered Distribution `u₀` -/

/-- The explicit spatial profile `√(2π) * √((√(1 + 4π²x²) + 1) / (1 + 4π²x²))`. -/
def exampleProfile (x : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) *
    Real.sqrt ((Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) + 1) / (1 + 4 * Real.pi ^ 2 * x ^ 2))

/-- Defining formula for `exampleProfile`. -/
theorem exampleProfile_def (x : ℝ) :
    exampleProfile x = Real.sqrt (2 * Real.pi) *
      Real.sqrt ((Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) + 1) / (1 + 4 * Real.pi ^ 2 * x ^ 2)) :=
  rfl

/-- `exampleProfile` is strictly positive everywhere. -/
theorem exampleProfile_pos (x : ℝ) : 0 < exampleProfile x := by
  rw [exampleProfile_def]
  have hden : 0 < 1 + 4 * Real.pi ^ 2 * x ^ 2 := by positivity
  have hnum : 0 < Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) + 1 := by positivity
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (div_pos hnum hden))

/-- `exampleProfile` is continuous and uniformly bounded by `√(4π)`. -/
theorem continuous_and_bounded_exampleProfile :
    Continuous exampleProfile ∧ ∀ x : ℝ, exampleProfile x ≤ Real.sqrt (4 * Real.pi) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [show exampleProfile = fun x ↦ Real.sqrt (2 * Real.pi) *
        Real.sqrt ((Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) + 1) /
          (1 + 4 * Real.pi ^ 2 * x ^ 2)) from funext exampleProfile_def]
    fun_prop (disch := intro y; positivity)
  · rw [exampleProfile_def]
    have h1 : 1 ≤ 1 + 4 * Real.pi ^ 2 * x ^ 2 := by nlinarith [sq_nonneg (Real.pi * x)]
    have hsqrt_le : Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) ≤ 1 + 4 * Real.pi ^ 2 * x ^ 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hfrac : (Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) + 1) /
        (1 + 4 * Real.pi ^ 2 * x ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc Real.sqrt (2 * Real.pi) *
          Real.sqrt ((Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) + 1) /
            (1 + 4 * Real.pi ^ 2 * x ^ 2))
        ≤ Real.sqrt (2 * Real.pi) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrac) (Real.sqrt_nonneg _)
      _ = Real.sqrt (4 * Real.pi) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; ring

private lemma re_one_add_mul_I_cpow_neg_half (x : ℝ) :
    ((1 + (2 * Real.pi * x : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))).re =
      Real.sqrt ((Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) + 1) /
        (2 * (1 + 4 * Real.pi ^ 2 * x ^ 2))) := by
  let c : ℂ := 1 + (2 * Real.pi * x : ℂ) * Complex.I
  let r : ℝ := Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2)
  have hc_re : c.re = 1 := by simp [c]
  have hc_im : c.im = 2 * Real.pi * x := by simp [c]
  have hc_ne : c ≠ 0 := by intro h; have := congrArg Complex.re h; simp [c] at this
  have hnsq : Complex.normSq c = 1 + 4 * Real.pi ^ 2 * x ^ 2 := by
    rw [Complex.normSq_apply, hc_re, hc_im]; ring
  have hnorm : ‖c‖ = r := by
    rw [Complex.norm_def, hnsq]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + 4 * Real.pi ^ 2 * x ^ 2 := Real.sq_sqrt (by positivity)
  let w : ℂ := c ^ (-(1 / 2 : ℂ))
  have hw2 : w ^ 2 = c⁻¹ := by
    dsimp only [w]
    rw [sq, ← Complex.cpow_add _ _ hc_ne, show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by norm_num,
      Complex.cpow_neg_one]
  have hw_re_pos : 0 < w.re := by
    dsimp only [w]
    rw [Complex.cpow_def_of_ne_zero hc_ne, Complex.exp_re]
    have him : (Complex.log c * -(1 / 2 : ℂ)).im = -(Complex.arg c / 2) := by
      rw [Complex.mul_im, Complex.log_im, show (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) by norm_num,
        show (-(1 / 2 : ℂ)).im = 0 by norm_num]
      ring
    rw [him]
    have harg : |Complex.arg c| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith [hc_re]))
    have hcos : 0 < Real.cos (-(Complex.arg c / 2)) :=
      Real.cos_pos_of_mem_Ioo
        (abs_lt.mp (by rw [abs_neg, abs_div, abs_two]; linarith [Real.pi_pos]))
    exact mul_pos (Real.exp_pos _) hcos
  have hdiff_sq : w.re ^ 2 - w.im ^ 2 = 1 / r ^ 2 := by
    have h1 : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    have h2 : (c⁻¹).re = 1 / r ^ 2 := by
      rw [Complex.inv_re, hc_re, hnsq, hr_sq]
    rw [← h1, hw2, h2]
  have hsum_sq : w.re ^ 2 + w.im ^ 2 = 1 / r := by
    have h1 : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.normSq_apply]; ring
    have h2 : Complex.normSq w = ‖w ^ 2‖ := by
      rw [Complex.normSq_eq_norm_sq, norm_pow]
    rw [← h1, h2, hw2, norm_inv, hnorm, one_div]
  have hre_sq : w.re ^ 2 = (r + 1) / (2 * r ^ 2) := by
    have h2sq : 2 * w.re ^ 2 = 1 / r + 1 / r ^ 2 := by linarith
    have hid : 1 / r + 1 / r ^ 2 = (r + 1) / r ^ 2 := by field_simp [hr_pos.ne']
    calc w.re ^ 2 = (2 * w.re ^ 2) / 2 := by ring
      _ = ((r + 1) / r ^ 2) / 2 := by rw [h2sq, hid]
      _ = (r + 1) / (2 * r ^ 2) := by ring
  rw [show ((1 + (2 * Real.pi * x : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))).re = w.re from rfl,
    ← Real.sqrt_sq hw_re_pos.le, hre_sq, hr_sq]

/-- Explicit evaluation of the inverse Fourier transform of `exampleSpectrum`:
`𝓕⁻ (exampleSpectrum ∘ ℝ→ℂ) x = √(2π) √((√(1 + 4π²x²) + 1) / (1 + 4π²x²))`. -/
theorem fourierInv_exampleSpectrum_eq (x : ℝ) :
    𝓕⁻ (fun ξ ↦ (exampleSpectrum ξ : ℂ)) x = (exampleProfile x : ℂ) := by
  rw [Real.fourierInv_eq]
  have hint_c : Integrable (fun ξ : ℝ ↦ 𝐞 (inner ℝ ξ x) • (exampleSpectrum ξ : ℂ)) := by
    have hc : Continuous fun ξ : ℝ ↦ 𝐞 (inner ℝ ξ x) :=
      Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
    refine integrable_exampleSpectrum.norm.mono'
      (hc.aestronglyMeasurable.smul integrable_exampleSpectrum.ofReal.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Circle.norm_smul, Complex.norm_real]
  have hsplit : ∫ ξ : ℝ, 𝐞 (inner ℝ ξ x) • (exampleSpectrum ξ : ℂ) =
      (∫ ξ in Iic (0 : ℝ), 𝐞 (inner ℝ ξ x) • (exampleSpectrum ξ : ℂ)) +
      ∫ ξ in Ioi (0 : ℝ), 𝐞 (inner ℝ ξ x) • (exampleSpectrum ξ : ℂ) := by
    rw [← compl_Ioi, add_comm, integral_add_compl measurableSet_Ioi hint_c]
  have hrefl : ∫ ξ in Iic (0 : ℝ), 𝐞 (inner ℝ ξ x) • (exampleSpectrum ξ : ℂ) =
      ∫ ξ in Ioi (0 : ℝ), 𝐞 (inner ℝ (-ξ) x) • (exampleSpectrum (-ξ) : ℂ) := by
    simpa using (integral_comp_neg_Ioi (0 : ℝ)
      (fun ξ ↦ 𝐞 (inner ℝ ξ x) • (exampleSpectrum ξ : ℂ))).symm
  have hIoi_int : IntegrableOn (fun ξ : ℝ ↦ 𝐞 (inner ℝ ξ x) • (exampleSpectrum ξ : ℂ))
      (Ioi 0) volume := hint_c.integrableOn
  have hIoi_neg_int : IntegrableOn (fun ξ : ℝ ↦ 𝐞 (inner ℝ (-ξ) x) • (exampleSpectrum (-ξ) : ℂ))
      (Ioi 0) volume := by
    refine integrable_exampleSpectrum.integrableOn.norm.mono' ?_ ?_
    · have hc : Continuous fun ξ : ℝ ↦ 𝐞 (inner ℝ (-ξ) x) :=
        Real.continuous_fourierChar.comp (continuous_neg.inner continuous_const)
      exact (hc.aestronglyMeasurable.smul
        integrable_exampleSpectrum.comp_neg.ofReal.aestronglyMeasurable).restrict
    · filter_upwards with ξ
      rw [Circle.norm_smul, Complex.norm_real, exampleSpectrum_neg]
  rw [hsplit, hrefl, ← integral_add hIoi_neg_int hIoi_int]
  let c : ℂ := 1 + (2 * Real.pi * x : ℂ) * Complex.I
  have hc_re : 0 < c.re := by simp [c]
  have hlap : ∫ ξ : ℝ in Ioi 0, (ξ : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-c * (ξ : ℂ)) =
      c ^ (-(1 / 2 : ℂ)) * Complex.Gamma (1 / 2) :=
    Complex.integral_Ioi_cpow_mul_exp_neg_mul (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) hc_re
  have hlap_int : IntegrableOn
      (fun ξ : ℝ ↦ (ξ : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-c * (ξ : ℂ))) (Ioi 0) volume := by
    have hcont_on : ContinuousOn
        (fun ξ : ℝ ↦ (ξ : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-c * (ξ : ℂ))) (Ioi 0) := by
      intro ξ hξ
      have hcp : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ ((1 / 2 : ℂ) - 1)) ξ :=
        Complex.continuousAt_ofReal_cpow_const ξ ((1 / 2 : ℂ) - 1) (Or.inr (ne_of_gt hξ))
      exact (hcp.mul (by fun_prop)).continuousWithinAt
    refine integrable_exampleSpectrum.integrableOn.norm.mono'
      (hcont_on.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ hξ ↦ ?_)
    have hξp : 0 < ξ := hξ
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξp, Complex.norm_exp,
      show ((1 / 2 : ℂ) - 1).re = -(1 / 2 : ℝ) by norm_num,
      show (-c * (ξ : ℂ)).re = -ξ by simp [c],
      Real.norm_of_nonneg (exampleSpectrum_nonneg _), exampleSpectrum_def, abs_of_pos hξp,
      Real.sqrt_eq_rpow, Real.rpow_neg hξp.le, mul_comm _ (Real.exp (-ξ)), ← div_eq_mul_inv]
  have hpair_eq : ∀ ξ ∈ Ioi (0 : ℝ),
      𝐞 (inner ℝ (-ξ) x) • (exampleSpectrum (-ξ) : ℂ) +
        𝐞 (inner ℝ ξ x) • (exampleSpectrum ξ : ℂ) =
      ((2 * ((ξ : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-c * (ξ : ℂ))).re : ℝ) : ℂ) := by
    intro ξ hξ
    have hξp : 0 < ξ := mem_Ioi.mp hξ
    have hcp_eq : (ξ : ℂ) ^ ((1 / 2 : ℂ) - 1) = ((1 / Real.sqrt ξ : ℝ) : ℂ) := by
      rw [show ((1 / 2 : ℂ) - 1 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hξp.le, Real.rpow_neg hξp.le, ← Real.sqrt_eq_rpow, one_div]
    have hexp_eq : Complex.exp (-c * (ξ : ℂ)) =
        ((Real.exp (-ξ) * Real.cos (2 * Real.pi * x * ξ) : ℝ) : ℂ) -
        ((Real.exp (-ξ) * Real.sin (2 * Real.pi * x * ξ) : ℝ) : ℂ) * Complex.I := by
      have harg : -c * (ξ : ℂ) =
          ((-ξ : ℝ) : ℂ) + ((-(2 * Real.pi * x * ξ) : ℝ) : ℂ) * Complex.I := by
        dsimp only [c]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hre_lap : ((ξ : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-c * (ξ : ℂ))).re =
        Real.exp (-ξ) / Real.sqrt ξ * Real.cos (2 * Real.pi * x * ξ) := by
      rw [hcp_eq, hexp_eq]
      simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
      ring
    rw [hre_lap, exampleSpectrum_neg, exampleSpectrum_def, abs_of_pos hξp,
      Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, Real.fourierChar_apply,
      Real.fourierChar_apply]
    have hi1 : (↑(2 * Real.pi * inner ℝ (-ξ) x) : ℂ) * Complex.I =
        ((-(2 * Real.pi * x * ξ) : ℝ) : ℂ) * Complex.I := by
      rw [RCLike.inner_apply, conj_trivial]; push_cast; ring
    have hi2 : (↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I =
        ((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I := by
      rw [RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [hi1, hi2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hre_comm : (∫ ξ : ℝ in Ioi 0,
      ((ξ : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-c * (ξ : ℂ))).re) =
      (c ^ (-(1 / 2 : ℂ)) * Complex.Gamma (1 / 2)).re := by
    rw [← hlap, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hlap_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
    rw [Complex.reCLM_apply]
  have hGamma : (c ^ (-(1 / 2 : ℂ)) * Complex.Gamma (1 / 2)).re =
      Real.sqrt Real.pi * (c ^ (-(1 / 2 : ℂ))).re := by
    rw [Complex.Gamma_one_half_eq,
      show (Real.pi : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) by
        rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
          ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]]
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    ring
  calc ∫ ξ : ℝ in Ioi 0,
        (𝐞 (inner ℝ (-ξ) x) • (exampleSpectrum (-ξ) : ℂ) +
          𝐞 (inner ℝ ξ x) • (exampleSpectrum ξ : ℂ))
      = ∫ ξ : ℝ in Ioi 0,
          ((2 * ((ξ : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-c * (ξ : ℂ))).re : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi hpair_eq
    _ = ((∫ ξ : ℝ in Ioi 0,
          2 * ((ξ : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-c * (ξ : ℂ))).re : ℝ) : ℂ) := by
        have hint_re : IntegrableOn (fun ξ : ℝ ↦
            2 * ((ξ : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-c * (ξ : ℂ))).re) (Ioi 0) volume :=
          (Complex.reCLM.integrable_comp hlap_int).const_mul 2
        rw [show (fun ξ : ℝ ↦
            ((2 * ((ξ : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-c * (ξ : ℂ))).re : ℝ) : ℂ)) =
            fun ξ : ℝ ↦ Complex.ofRealCLM
              (2 * ((ξ : ℂ) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-c * (ξ : ℂ))).re) from rfl,
          Complex.ofRealCLM.integral_comp_comm hint_re, Complex.ofRealCLM_apply]
    _ = ((2 * (Real.sqrt Real.pi * (c ^ (-(1 / 2 : ℂ))).re) : ℝ) : ℂ) := by
        rw [integral_const_mul, hre_comm, hGamma]
    _ = (exampleProfile x : ℂ) := by
        congr 1
        dsimp only [c]
        rw [re_one_add_mul_I_cpow_neg_half, exampleProfile_def]
        have hden : 0 < 1 + 4 * Real.pi ^ 2 * x ^ 2 := by positivity
        have hnum : 0 < Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) + 1 := by positivity
        rw [show (2 : ℝ) * (Real.sqrt Real.pi *
              Real.sqrt ((Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) + 1) /
                (2 * (1 + 4 * Real.pi ^ 2 * x ^ 2)))) =
            Real.sqrt 2 * Real.sqrt 2 * Real.sqrt Real.pi *
              (Real.sqrt ((Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) + 1) /
                (1 + 4 * Real.pi ^ 2 * x ^ 2)) / Real.sqrt 2) by
            rw [Real.mul_self_sqrt two_pos.le,
              show (Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) + 1) /
                  (2 * (1 + 4 * Real.pi ^ 2 * x ^ 2)) =
                ((Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2) + 1) /
                  (1 + 4 * Real.pi ^ 2 * x ^ 2)) / 2 by field_simp [hden.ne'],
              Real.sqrt_div (div_nonneg hnum.le hden.le)]; ring]
        rw [Real.sqrt_mul two_pos.le Real.pi]
        field_simp [(Real.sqrt_pos.mpr two_pos).ne']

/-- The tempered distribution `u₀ ∈ 𝓢'(ℝ, ℂ)` defined as `𝓕⁻ (exampleSpectrum)`. -/
def exampleInitialData : 𝓢'(ℝ, ℂ) :=
  𝓕⁻ ((memLp_one_iff_integrable.mpr integrable_exampleSpectrum.ofReal).toLp
    (fun ξ : ℝ ↦ (exampleSpectrum ξ : ℂ)) : 𝓢'(ℝ, ℂ))

/-- The distributional Fourier transform of `exampleInitialData` is `exampleSpectrum` in `L¹(ℝ)`. -/
theorem fourier_exampleInitialData :
    𝓕 exampleInitialData =
      ((memLp_one_iff_integrable.mpr integrable_exampleSpectrum.ofReal).toLp
        (fun ξ : ℝ ↦ (exampleSpectrum ξ : ℂ)) : 𝓢'(ℝ, ℂ)) :=
  FourierTransform.fourier_fourierInv_eq _

/-- Pairing formula for `exampleInitialData` against every Schwartz function `φ : 𝓢(ℝ, ℂ)`. -/
theorem exampleInitialData_apply (φ : 𝓢(ℝ, ℂ)) :
    exampleInitialData φ = ∫ x : ℝ, φ x * (exampleProfile x : ℂ) := by
  have hmem : MemLp (fun ξ : ℝ ↦ (exampleSpectrum ξ : ℂ)) 1 volume :=
    memLp_one_iff_integrable.mpr integrable_exampleSpectrum.ofReal
  have hint_c : Integrable (fun ξ : ℝ ↦ (exampleSpectrum ξ : ℂ)) :=
    integrable_exampleSpectrum.ofReal
  rw [exampleInitialData, MeasureTheory.Lp.fourierInv_toTemperedDistribution_apply
    (hmem.toLp _) hint_c hmem.coeFn_toLp φ]
  congr 1; funext x
  rw [smul_eq_mul, fourierInv_exampleSpectrum_eq]

/-! ### Remark 2: Pointwise Sharpness and Small-`x` Validity of `(H2)` -/

/-- Pointwise sharpness at a single `x₀ > 0`: if `u0hat` satisfies `IsSpectrumH2At u0hat x₀`,
then there exist constants `g₀, h₀ > 0` (depending only on `u0hat` and `x₀`) such that for any
`d > 0` and `ε > 0`, there exists `σ > 0` with `IsKernelH1 (centeredNormal σ)` satisfying
`g₀ * exp ((d - 1 - ε) * t) < ‖u(t, x₀)‖ < h₀ * exp ((d - 1) * t)` for all `t > 0`. -/
theorem sharpness_at_point {x₀ : ℝ} (hx₀ : 0 < x₀)
    {u0hat : ℝ → ℝ} (hu : IsSpectrumH2At u0hat x₀) :
    ∃ g₀ h₀ : ℝ, 0 < g₀ ∧ 0 < h₀ ∧
      ∀ {d ε : ℝ}, 0 < d → 0 < ε →
        ∃ σ > 0, IsKernelH1 (centeredNormal σ) ∧
          ∀ t > 0,
            g₀ * Real.exp ((d - 1 - ε) * t) <
              ‖nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x₀‖ ∧
            ‖nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x₀‖ <
              h₀ * Real.exp ((d - 1) * t) := by
  have hg₀_pos : 0 < blockA u0hat x₀ 0 + 2 * blockA u0hat x₀ 1 :=
    blockA_zero_add_two_mul_one_pos hu
  have hh₀_pos : 0 < blockA u0hat x₀ 0 := by
    simpa using blockA_alternating_sign_pos hu hx₀ 0
  refine ⟨blockA u0hat x₀ 0 + 2 * blockA u0hat x₀ 1, blockA u0hat x₀ 0, hg₀_pos, hh₀_pos,
    fun {d ε} hd hε ↦ ?_⟩
  set ξ₀ : ℝ := 1 / (4 * x₀)
  have hξ₀_ne : ξ₀ ≠ 0 := by positivity
  obtain ⟨σ, hσ_pos, hσ_gt⟩ : ∃ σ > 0,
      1 - ε / d < (kernelFourier (centeredNormal σ) ξ₀).re := by
    by_cases hεd : 1 ≤ ε / d
    · refine ⟨1, one_pos, ?_⟩
      rw [kernelFourier_centeredNormal one_pos, ofReal_re]
      exact lt_of_le_of_lt (sub_nonpos.mpr hεd) (Real.exp_pos _)
    · push Not at hεd
      have h1εd : 0 < 1 - ε / d := sub_pos.mpr hεd
      have hlog : Real.log (1 - ε / d) < 0 := Real.log_neg h1εd (by linarith [div_pos hε hd])
      set c : ℝ := -Real.log (1 - ε / d) / (4 * Real.pi ^ 2 * ξ₀ ^ 2)
      have hc_p : 0 < c := div_pos (neg_pos.mpr hlog) (by positivity)
      set σ : ℝ := Real.sqrt c
      refine ⟨σ, Real.sqrt_pos.mpr hc_p, ?_⟩
      rw [kernelFourier_centeredNormal (Real.sqrt_pos.mpr hc_p), ofReal_re, Real.sq_sqrt hc_p.le]
      have hexp : -2 * Real.pi ^ 2 * c * ξ₀ ^ 2 = Real.log (1 - ε / d) / 2 := by
        dsimp only [c]; field_simp [Real.pi_ne_zero, hξ₀_ne]; ring
      rw [hexp]
      have hl := Real.exp_lt_exp.mpr
        (by linarith : Real.log (1 - ε / d) < Real.log (1 - ε / d) / 2)
      rwa [Real.exp_log h1εd] at hl
  refine ⟨σ, hσ_pos, isKernelH1_centeredNormal hσ_pos, fun t ht ↦ ?_⟩
  have h7 := leibniz_two_sided_estimate hd hσ_pos ht hx₀ hu
  have hev_re : ‖nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x₀‖ =
      |(nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x₀).re| := by
    rw [nonlocalEvolutionSol_centeredNormal_eq_cos_integral d hσ_pos hu.2.2.2.1 hu.2.1 t x₀,
      Complex.norm_real, Real.norm_eq_abs, ofReal_re]
  have hexp_pos : 0 < Real.exp
      (t * (d * (kernelFourier (centeredNormal σ) (1 / (4 * x₀))).re - 1)) := Real.exp_pos _
  have h_re_pos : 0 < (nonlocalEvolutionSol d (centeredNormal σ)
      (fun ξ ↦ (u0hat ξ : ℂ)) t x₀).re := by linarith [mul_pos hg₀_pos hexp_pos, h7.1, h7.2.1]
  have hmul : Real.exp ((d - 1 - ε) * t) <
      Real.exp (t * (d * (kernelFourier (centeredNormal σ) ξ₀).re - 1)) := by
    rw [Real.exp_lt_exp]
    have hd_lt : d - ε < d * (kernelFourier (centeredNormal σ) ξ₀).re := by
      have := mul_lt_mul_of_pos_left hσ_gt hd
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hd.ne'] at this
      exact this
    nlinarith
  rw [hev_re, abs_of_pos h_re_pos]
  refine ⟨?_, h7.2.2.1.trans h7.2.2.2⟩
  calc (blockA u0hat x₀ 0 + 2 * blockA u0hat x₀ 1) * Real.exp ((d - 1 - ε) * t)
      < (blockA u0hat x₀ 0 + 2 * blockA u0hat x₀ 1) *
          Real.exp (t * (d * (kernelFourier (centeredNormal σ) (1 / (4 * x₀))).re - 1)) :=
        mul_lt_mul_of_pos_left hmul hg₀_pos
    _ < blockC d σ u0hat t x₀ 0 + blockC d σ u0hat t x₀ 1 := h7.1
    _ < (nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) t x₀).re := h7.2.1

/-- Small-`x` validity of `IsSpectrumH2At`: for any nonnegative, even, integrable function
`u0hat : ℝ → ℝ` strictly decreasing on `(0, ∞)`, there exists `δ > 0` such that
`IsSpectrumH2At u0hat x` holds for every `x ∈ (0, δ)`. -/
theorem eventually_isSpectrumH2At_nhdsGT {u0hat : ℝ → ℝ} (hnn : ∀ ξ, 0 ≤ u0hat ξ)
    (heven : ∀ ξ, u0hat (-ξ) = u0hat ξ) (hanti : StrictAntiOn u0hat (Ioi 0))
    (hu0 : Integrable u0hat) :
    ∃ δ > 0, ∀ x ∈ Ioo 0 δ, IsSpectrumH2At u0hat x := by
  have hu_pos : ∀ ξ : ℝ, 0 < ξ → 0 < u0hat ξ := fun ξ hξ ↦
    lt_of_le_of_lt (hnn (ξ + 1)) (hanti hξ (mem_Ioi.mpr (by linarith)) (by linarith))
  have hpos_Ioi : 0 < ∫ ξ in Ioi (0 : ℝ), u0hat ξ := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall hnn) hu0.integrableOn).mpr ?_
    have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support u0hat ∩ Ioi 0 := fun ξ hξ ↦
      ⟨Function.mem_support.mpr (hu_pos ξ hξ.1).ne', hξ.1⟩
    have hm : 0 < volume (Ioo (0 : ℝ) 1) := by
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]; exact zero_lt_one
    exact lt_of_lt_of_le hm (measure_mono hsub)
  let F : ℝ → ℝ → ℝ := fun x ξ ↦
    if ξ ≤ 3 / (4 * x) then u0hat ξ * Real.cos (2 * Real.pi * x * ξ) else 0
  have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) := fun x ↦ by
    have heq : F x = (Iic (3 / (4 * x))).indicator
        (fun ξ ↦ u0hat ξ * Real.cos (2 * Real.pi * x * ξ)) := by
      funext ξ
      simp [F, Set.indicator_apply]
    rw [heq]
    have hcos : Continuous fun ξ : ℝ ↦ Real.cos (2 * Real.pi * x * ξ) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    exact ((hu0.aestronglyMeasurable.mul hcos.aestronglyMeasurable).indicator
      measurableSet_Iic).restrict
  have hF_bound : ∀ x : ℝ, ∀ᵐ ξ ∂(volume.restrict (Ioi 0)), ‖F x ξ‖ ≤ u0hat ξ := fun x ↦
    Eventually.of_forall fun ξ ↦ by
      dsimp only [F]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn ξ)]
        exact mul_le_of_le_one_right (hnn ξ) (Real.abs_cos_le_one _)
      · rw [norm_zero]; exact hnn ξ
  have hF_lim : ∀ᵐ ξ ∂(volume.restrict (Ioi 0)),
      Tendsto (fun x ↦ F x ξ) (𝓝[>] 0) (𝓝 (u0hat ξ)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ hξ ↦ ?_)
    have hξp : 0 < ξ := mem_Ioi.mp hξ
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), F x ξ = u0hat ξ * Real.cos (2 * Real.pi * x * ξ) := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 3 / (4 * ξ))] with x hx
      have hx4 : 0 < 4 * x := mul_pos (by norm_num) hx.1
      have hξ4 : 0 < 4 * ξ := mul_pos (by norm_num) hξp
      have hle : ξ ≤ 3 / (4 * x) := by
        rw [le_div_iff₀ hx4]
        have hlt := mul_lt_mul_of_pos_right hx.2 hξ4
        rw [div_mul_cancel₀ _ hξ4.ne'] at hlt
        linarith
      dsimp only [F]
      split_ifs
      rfl
    have hcos_lim : Tendsto (fun x : ℝ ↦ u0hat ξ * Real.cos (2 * Real.pi * x * ξ))
        (𝓝[>] 0) (𝓝 (u0hat ξ)) := by
      have ht : Tendsto (fun x : ℝ ↦ u0hat ξ * Real.cos (2 * Real.pi * x * ξ)) (𝓝 0)
          (𝓝 (u0hat ξ * Real.cos (2 * Real.pi * 0 * ξ))) :=
        (continuous_const.mul (Real.continuous_cos.comp
          ((continuous_const.mul continuous_id).mul continuous_const))).tendsto 0
      simpa using ht.mono_left nhdsWithin_le_nhds
    exact hcos_lim.congr' (hev.mono fun x hx ↦ hx.symm)
  have htend := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi 0)) (l := 𝓝[>] (0 : ℝ)) u0hat
    (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) hu0.integrableOn hF_lim
  have hev_pos := htend.eventually (lt_mem_nhds hpos_Ioi)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_pos
  refine ⟨δ, hδ_pos, fun x hx ↦ ⟨hnn, heven, hanti, hu0, ?_⟩⟩
  have hFx_pos : 0 < ∫ ξ in Ioi (0 : ℝ), F x ξ := by
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2
    exact hδ hdist hx.1
  have hFx_eq : ∫ ξ in Ioi (0 : ℝ), F x ξ =
      ∫ ξ in (0 : ℝ)..(3 / (4 * x)), u0hat ξ * Real.cos (2 * Real.pi * x * ξ) := by
    have hpos_b : (0 : ℝ) ≤ 3 / (4 * x) :=
      div_nonneg (by norm_num) (mul_pos (by norm_num) hx.1).le
    rw [intervalIntegral.integral_of_le hpos_b]
    have hIoc : (Ioi (0 : ℝ)) ∩ Iic (3 / (4 * x)) = Ioc 0 (3 / (4 * x)) := rfl
    rw [← hIoc, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
    dsimp only [F]
    rw [Set.indicator_apply]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1 h2
    · exact absurd h3 h1
    · rfl
  rwa [← hFx_eq]

/-! ### Combined Theorem 1 and Joint Non-Vacuity Witness -/

/-- Exponential sharpness stated directly in terms of genuine Cauchy problem solutions
`IsNonlocalCauchySolution`: there exist a fixed tempered distribution `u₀ ∈ 𝓢'(ℝ, ℂ)` with
`û₀ ∈ L¹(ℝ)` and fixed strictly positive functions `g, h : ℝ → ℝ` (determined only by `u₀`)
such that for any `d > 0` and `ε > 0`, there exist a kernel `J` satisfying `IsKernelH1` and a
Cauchy solution `u` satisfying `IsNonlocalCauchySolution d J u₀ u` with
`g(x) * exp ((d - 1 - ε) * t) < ‖u(t, x)‖ < h(x) * exp ((d - 1) * t)` for all `t > 0, x : ℝ`. -/
theorem theorem_one_sharp :
    ∃ (u0 : 𝓢'(ℝ, ℂ)) (u0hat : ℝ → ℂ) (hu0 : Integrable u0hat),
      𝓕 u0 = ((memLp_one_iff_integrable.mpr hu0).toLp u0hat : 𝓢'(ℝ, ℂ)) ∧
      ∃ (g h : ℝ → ℝ), (∀ x, 0 < g x) ∧ (∀ x, 0 < h x) ∧
        ∀ {d ε : ℝ}, 0 < d → 0 < ε →
          ∃ (J : ℝ → ℝ), IsKernelH1 J ∧
            ∃ u : ℝ → ℝ → ℂ, IsNonlocalCauchySolution d J u0 u ∧
              ∀ t > 0, ∀ x : ℝ,
                g x * Real.exp ((d - 1 - ε) * t) < ‖u t x‖ ∧
                ‖u t x‖ < h x * Real.exp ((d - 1) * t) := by
  obtain ⟨g, h, hg_pos, hh_pos, hsharp⟩ := sharpness_from_H2 isSpectrumH2_exampleSpectrum
  refine ⟨exampleInitialData, fun ξ ↦ (exampleSpectrum ξ : ℂ),
    integrable_exampleSpectrum.ofReal, fourier_exampleInitialData, g, h, hg_pos, hh_pos, ?_⟩
  intro d ε hd hε
  obtain ⟨σ, _, hJ, hbound⟩ := hsharp hd hε
  exact ⟨centeredNormal σ, hJ,
    nonlocalEvolutionSol d (centeredNormal σ) (fun ξ ↦ (exampleSpectrum ξ : ℂ)),
    nonlocalEvolutionSol_isNonlocalCauchySolution d hJ integrable_exampleSpectrum.ofReal
      fourier_exampleInitialData,
    hbound⟩

/-- Complete exponential time estimate for the nonlocal evolution Cauchy problem: under
`IsKernelH1 J`, `0 ≤ d`, and `0 ≤ t`, every locally bounded continuous solution with
`u₀ ∈ 𝓢'(ℝ, ℂ)` and `û₀ ∈ L¹(ℝ)` obeys `‖u(t, x)‖ ≤ ‖û₀‖_{L¹} * exp ((d - 1) * t)`; moreover, the
growth rate `d - 1` is sharp in the sense of `theorem_one_sharp`. -/
theorem theorem_one :
    (∀ {d : ℝ}, 0 ≤ d → ∀ {J : ℝ → ℝ}, IsKernelH1 J →
      ∀ {u0hat : ℝ → ℂ} (hu0 : Integrable u0hat) {u0 : 𝓢'(ℝ, ℂ)},
        𝓕 u0 = ((memLp_one_iff_integrable.mpr hu0).toLp u0hat : 𝓢'(ℝ, ℂ)) →
      ∀ {u : ℝ → ℝ → ℂ}, IsNonlocalCauchySolution d J u0 u →
        ∀ {t : ℝ}, 0 ≤ t → ∀ x : ℝ,
          ‖u t x‖ ≤ (∫ ξ, ‖u0hat ξ‖) * Real.exp ((d - 1) * t)) ∧
    (∃ (u0 : 𝓢'(ℝ, ℂ)) (u0hat : ℝ → ℂ) (hu0 : Integrable u0hat),
      𝓕 u0 = ((memLp_one_iff_integrable.mpr hu0).toLp u0hat : 𝓢'(ℝ, ℂ)) ∧
      ∃ (g h : ℝ → ℝ), (∀ x, 0 < g x) ∧ (∀ x, 0 < h x) ∧
        ∀ {d ε : ℝ}, 0 < d → 0 < ε →
          ∃ (J : ℝ → ℝ), IsKernelH1 J ∧
            ∃ u : ℝ → ℝ → ℂ, IsNonlocalCauchySolution d J u0 u ∧
              ∀ t > 0, ∀ x : ℝ,
                g x * Real.exp ((d - 1 - ε) * t) < ‖u t x‖ ∧
                ‖u t x‖ < h x * Real.exp ((d - 1) * t)) :=
  ⟨fun hd _hJ hJ _u0hat hu0 _u0 hu0_eq _u hu _t ht x ↦
      theorem_one_upper hd hJ hu0 hu0_eq hu ht x,
    theorem_one_sharp⟩

/-- Concrete intended-domain joint non-vacuity witness: for `d = 2` (acceleration type) and
`J = centeredNormal 1`, `exampleInitialData` and `nonlocalEvolutionSol` simultaneously inhabit
`IsKernelH1`, `IsSpectrumH2`, `IsNonlocalCauchySolution`, the upper bound `theorem_one_upper`, and
the two-sided Leibniz estimate `leibniz_two_sided_estimate`. -/
theorem joint_nonvacuity_example (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : 0 < x) :
    IsKernelH1 (centeredNormal 1) ∧
    IsSpectrumH2 exampleSpectrum ∧
    IsNonlocalCauchySolution 2 (centeredNormal 1) exampleInitialData
      (nonlocalEvolutionSol 2 (centeredNormal 1) (fun ξ ↦ (exampleSpectrum ξ : ℂ))) ∧
    ‖nonlocalEvolutionSol 2 (centeredNormal 1) (fun ξ ↦ (exampleSpectrum ξ : ℂ)) t x‖ ≤
      (∫ ξ, ‖(exampleSpectrum ξ : ℂ)‖) * Real.exp ((2 - 1) * t) ∧
    (blockA exampleSpectrum x 0 + 2 * blockA exampleSpectrum x 1) *
        Real.exp (t * (2 * (kernelFourier (centeredNormal 1) (1 / (4 * x))).re - 1)) <
      (nonlocalEvolutionSol 2 (centeredNormal 1) (fun ξ ↦ (exampleSpectrum ξ : ℂ)) t x).re ∧
    (nonlocalEvolutionSol 2 (centeredNormal 1) (fun ξ ↦ (exampleSpectrum ξ : ℂ)) t x).re <
      blockA exampleSpectrum x 0 * Real.exp ((2 - 1) * t) := by
  have hJ : IsKernelH1 (centeredNormal 1) := isKernelH1_centeredNormal one_pos
  have hu : IsSpectrumH2 exampleSpectrum := isSpectrumH2_exampleSpectrum
  have hsol := nonlocalEvolutionSol_isNonlocalCauchySolution 2 hJ
    integrable_exampleSpectrum.ofReal fourier_exampleInitialData
  have hup := theorem_one_upper (by norm_num : (0 : ℝ) ≤ 2) hJ
    integrable_exampleSpectrum.ofReal fourier_exampleInitialData hsol ht.le x
  have h7 := leibniz_two_sided_estimate (by norm_num : (0 : ℝ) < 2) one_pos ht hx (hu.at hx)
  exact ⟨hJ, hu, hsol, hup, h7.1.trans h7.2.1, h7.2.2.1.trans h7.2.2.2⟩

/-! ### Compiled-Source Discrepancy Counterexamples -/

/-- Counterexample at `d = 1, σ = 1, t = 1, x = 1, k = -1` on `exampleSpectrum` (satisfying
`IsSpectrumH2`): without absolute values around negative `k`, the endpoint formula with
`(2k + 1) / (4x)` on the lower bound and `(2k - 1) / (4x)` on the upper bound reverses and fails
on both sides. -/
theorem erratum_one_eq5_neg_counterexample :
    ¬ (|blockA exampleSpectrum 1 (-1)| *
        Real.exp (1 * (1 * (kernelFourier (centeredNormal 1)
          ((2 * ((-1 : ℤ) : ℝ) + 1) / (4 * 1))).re - 1)) <
        |blockB 1 1 exampleSpectrum 1 1 (-1)| ∧
      |blockB 1 1 exampleSpectrum 1 1 (-1)| <
        |blockA exampleSpectrum 1 (-1)| *
          Real.exp (1 * (1 * (kernelFourier (centeredNormal 1)
            ((2 * ((-1 : ℤ) : ℝ) - 1) / (4 * 1))).re - 1))) := by
  have h5 := blockB_two_sided (d := 1) (σ := 1) (t := 1) (x := 1) one_pos one_pos one_pos one_pos
    (isSpectrumH2_exampleSpectrum.at one_pos) (k := -1) (by decide)
  have hev : ∀ ξ : ℝ,
      (kernelFourier (centeredNormal 1) (-ξ)).re = (kernelFourier (centeredNormal 1) ξ).re := by
    intro ξ; rw [kernelFourier_centeredNormal one_pos, kernelFourier_centeredNormal one_pos]
    simp
  have hk_neg : (2 * ((-1 : ℤ) : ℝ) + 1) / (4 * 1) = -((2 * (|(-1 : ℤ)| : ℝ) - 1) / (4 * 1)) := by
    norm_num
  have hk_neg2 : (2 * ((-1 : ℤ) : ℝ) - 1) / (4 * 1) = -((2 * (|(-1 : ℤ)| : ℝ) + 1) / (4 * 1)) := by
    norm_num
  rw [hk_neg, hk_neg2, hev, hev]
  intro ⟨hlo, hhi⟩
  linarith [h5.1, h5.2]

/-- Counterexample at `x = 1` and `ξ = 0 ∈ (-1/4, 1/4)`: the shifted-modulus inequality
`|ξ + 1/(2x)| < |ξ|` fails on `(-1/(4x), 1/(4x))`. -/
theorem erratum_two_abs_shift_counterexample :
    ¬ (∀ ξ ∈ Ioo (-(1 / (4 * (1 : ℝ)))) (1 / (4 * (1 : ℝ))),
      |ξ + 1 / (2 * (1 : ℝ))| < |ξ|) := by
  intro h
  have h0 := h 0 (by norm_num)
  norm_num at h0

/-- Counterexample showing necessity of the `‖û₀‖_{L¹}` factor in the near-origin constant: for
`u0hat = (1 / 100) • exampleSpectrum` (satisfying `IsSpectrumH2`) at `d = 1, t = 1, x = 0`,
`‖u(1, 0)‖` is strictly less than `((3√2 - 2)/8) * exp (Ĵ_σ(1/(4x₀)) - 1)` for every `x₀ > 0`
and every `σ > 0`. -/
theorem erratum_three_missing_norm_counterexample :
    ∃ u0hat : ℝ → ℝ, IsSpectrumH2 u0hat ∧
      ∀ (x₀ σ : ℝ), 0 < x₀ → 0 < σ →
        ‖nonlocalEvolutionSol 1 (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) 1 0‖ <
          ((3 * Real.sqrt 2 - 2) / 8) *
            Real.exp (1 * (1 * (kernelFourier (centeredNormal σ) (1 / (4 * x₀))).re - 1)) := by
  let u0hat : ℝ → ℝ := fun ξ ↦ (1 / 100 : ℝ) * exampleSpectrum ξ
  have hu_pos : ∀ ξ : ℝ, 0 < (1 / 100 : ℝ) * Real.exp (-|ξ|) := fun ξ ↦ by positivity
  have hu_even : ∀ ξ : ℝ, (1 / 100 : ℝ) * Real.exp (-|-ξ|) = (1 / 100 : ℝ) * Real.exp (-|ξ|) :=
    fun ξ ↦ by simp
  have hu_anti : AntitoneOn (fun ξ : ℝ ↦ (1 / 100 : ℝ) * Real.exp (-|ξ|)) (Ici 0) :=
    fun ξ₁ h₁ ξ₂ h₂ hle ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      rw [abs_of_nonneg (mem_Ici.mp h₁), abs_of_nonneg (mem_Ici.mp h₂)]; linarith))
      (by norm_num)
  have hu_int : Integrable (fun ξ : ℝ ↦ (1 / 100 : ℝ) * Real.exp (-|ξ|)) :=
    integrable_exp_neg_abs.const_mul _
  have hH2 : IsSpectrumH2 u0hat := by
    have h := isSpectrumH2_div_sqrt_of_antitone hu_pos hu_even hu_anti hu_int
    simpa only [u0hat, exampleSpectrum_def, mul_div_assoc] using h
  refine ⟨u0hat, hH2, fun x₀ σ _hx₀ hσ ↦ ?_⟩
  have hJ := isKernelH1_centeredNormal hσ
  have hu0_c : Integrable (fun ξ : ℝ ↦ (u0hat ξ : ℂ)) := hH2.2.2.2.1.ofReal
  have hup := nonlocalEvolutionSol_norm_le (d := 1) (t := 1) zero_le_one zero_le_one hJ hu0_c 0
  have hnorm_u0 : (∫ ξ : ℝ, ‖(u0hat ξ : ℂ)‖) = (1 / 100 : ℝ) * ∫ ξ : ℝ, exampleSpectrum ξ := by
    have heq : (fun ξ : ℝ ↦ ‖(u0hat ξ : ℂ)‖) = fun ξ : ℝ ↦ (1 / 100 : ℝ) * exampleSpectrum ξ := by
      funext ξ
      rw [Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by norm_num) (exampleSpectrum_nonneg _))]
    rw [heq, integral_const_mul]
  have hint_ex : ∫ ξ : ℝ, exampleSpectrum ξ = 2 * Real.sqrt Real.pi := by
    have hIoi : ∫ ξ in Ioi (0 : ℝ), exampleSpectrum ξ = Real.sqrt Real.pi := by
      have hG : ∫ ξ in Ioi (0 : ℝ), Real.exp (-ξ) * ξ ^ ((1 / 2 : ℝ) - 1) =
          Real.Gamma (1 / 2) := (Real.Gamma_eq_integral one_half_pos).symm
      rw [Real.Gamma_one_half_eq] at hG
      rw [← hG]
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
      have hξp : 0 < ξ := mem_Ioi.mp hξ
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hξp.le,
        ← Real.sqrt_eq_rpow, exampleSpectrum_def, abs_of_pos hξp, div_eq_mul_inv]
    have hsplit := integral_add_compl (s := Ioi (0 : ℝ))
      measurableSet_Ioi integrable_exampleSpectrum
    have hrefl : ∫ ξ in (Ioi (0 : ℝ))ᶜ, exampleSpectrum ξ =
        ∫ ξ in Ioi (0 : ℝ), exampleSpectrum ξ := by
      rw [compl_Ioi]
      simpa [exampleSpectrum_neg] using (integral_comp_neg_Ioi (0 : ℝ) exampleSpectrum).symm
    linarith
  have hsqrt_pi : Real.sqrt Real.pi < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have h_lhs_lt : ‖nonlocalEvolutionSol 1 (centeredNormal σ) (fun ξ ↦ (u0hat ξ : ℂ)) 1 0‖ <
      (1 / 25 : ℝ) := by
    have h1 : (1 / 100 : ℝ) * (2 * Real.sqrt Real.pi) < 1 / 25 := by linarith
    have hexp0 : Real.exp ((1 - 1 : ℝ) * 1) = 1 := by simp
    rw [hnorm_u0, hint_ex, hexp0, mul_one] at hup
    exact hup.trans_lt h1
  have hsqrt2 : (1.4 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hexp_ge : Real.exp (-1) ≤
      Real.exp (1 * (1 * (kernelFourier (centeredNormal σ) (1 / (4 * x₀))).re - 1)) := by
    rw [Real.exp_le_exp, kernelFourier_centeredNormal hσ, ofReal_re]
    have hp : 0 ≤ Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (1 / (4 * x₀)) ^ 2) := (Real.exp_pos _).le
    linarith
  have hexp_1 : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hc_ge : (0.275 : ℝ) < (3 * Real.sqrt 2 - 2) / 8 := by linarith
  have h_rhs_gt : (1 / 25 : ℝ) < ((3 * Real.sqrt 2 - 2) / 8) *
      Real.exp (1 * (1 * (kernelFourier (centeredNormal σ) (1 / (4 * x₀))).re - 1)) := by
    have hm : (0.275 : ℝ) * (1 / 3) < ((3 * Real.sqrt 2 - 2) / 8) * Real.exp (-1) :=
      mul_lt_mul' hc_ge.le hexp_1 (by norm_num) (by linarith [hc_ge])
    have hr : ((3 * Real.sqrt 2 - 2) / 8) * Real.exp (-1) ≤
        ((3 * Real.sqrt 2 - 2) / 8) *
          Real.exp (1 * (1 * (kernelFourier (centeredNormal σ) (1 / (4 * x₀))).re - 1)) :=
      mul_le_mul_of_nonneg_left hexp_ge (by linarith)
    linarith
  exact h_lhs_lt.trans h_rhs_gt

/-- Counterexample at `x = 4`: omitting the scaling factor `1 / √x` in the first-quarter
Fresnel lower bound fails because `1 / √4 = 1 / 2 < exp (-1/16)`. -/
theorem erratum_four_fresnel_scale_counterexample :
    ¬ (Real.exp (-(1 / (4 * (4 : ℝ)))) * Real.fresnelC 1 <
      ∫ ξ in (0 : ℝ)..(1 / (4 * (4 : ℝ))), exampleSpectrum ξ * Real.cos (2 * Real.pi * 4 * ξ)) := by
  have hx4 : (0 : ℝ) < 4 := by norm_num
  have hb : (0 : ℝ) < 1 / (4 * (4 : ℝ)) := by norm_num
  have hcos_nn : ∀ ξ ∈ Icc (0 : ℝ) (1 / (4 * (4 : ℝ))), 0 ≤ Real.cos (2 * Real.pi * 4 * ξ) := by
    intro ξ hξ
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hξ.1], by
      calc 2 * Real.pi * 4 * ξ ≤ 2 * Real.pi * 4 * (1 / (4 * 4)) := by gcongr; exact hξ.2
        _ = Real.pi / 2 := by ring⟩
  have h_le : ∫ ξ in (0 : ℝ)..(1 / (4 * (4 : ℝ))),
      exampleSpectrum ξ * Real.cos (2 * Real.pi * 4 * ξ) ≤
      ∫ ξ in (0 : ℝ)..(1 / (4 * (4 : ℝ))), Real.cos (2 * Real.pi * 4 * ξ) / Real.sqrt ξ := by
    refine intervalIntegral.integral_mono_on hb.le
      ((integrable_exampleSpectrum_mul_cos 4).intervalIntegrable)
      (integrable_cos_div_sqrt hb.le) fun ξ hξ ↦ ?_
    rcases eq_or_lt_of_le hξ.1 with rfl | hξp
    · simp [exampleSpectrum_def]
    · rw [exampleSpectrum_def, abs_of_pos hξp]
      have hexp : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hrew : Real.exp (-ξ) / Real.sqrt ξ * Real.cos (2 * Real.pi * 4 * ξ) =
          Real.exp (-ξ) * (Real.cos (2 * Real.pi * 4 * ξ) / Real.sqrt ξ) := by ring
      rw [hrew]
      exact mul_le_of_le_one_left (div_nonneg (hcos_nn ξ hξ) (Real.sqrt_nonneg _)) hexp
  have hfres : ∫ ξ in (0 : ℝ)..(1 / (4 * (4 : ℝ))), Real.cos (2 * Real.pi * 4 * ξ) / Real.sqrt ξ =
      (1 / 2 : ℝ) * Real.fresnelC 1 := by
    have hsub := integral_cos_div_sqrt_eq_fresnelC hx4 hb.le
    have harg : 2 * Real.sqrt (4 * (1 / (4 * (4 : ℝ)))) = 1 := by
      rw [show (4 : ℝ) * (1 / (4 * 4)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [harg, hsqrt4] at hsub
    exact hsub
  have hexp_gt : (1 / 2 : ℝ) < Real.exp (-(1 / (4 * (4 : ℝ)))) := by
    have h1 := Real.add_one_lt_exp (show -(1 / (4 * (4 : ℝ))) ≠ 0 by norm_num)
    linarith
  have hprod : (1 / 2 : ℝ) * Real.fresnelC 1 <
      Real.exp (-(1 / (4 * (4 : ℝ)))) * Real.fresnelC 1 :=
    mul_lt_mul_of_pos_right hexp_gt (by linarith [fresnelC_one_gt])
  linarith

/-- Counterexample at `x = 0`: exchanging `sin θ` and `cos θ` in
`1 + 2π x i = √(1 + 4π²x²) (cos θ + i sin θ)` produces `i` instead of `1`. -/
theorem erratum_five_polar_swap_counterexample :
    let x : ℝ := 0
    let r : ℝ := Real.sqrt (1 + 4 * Real.pi ^ 2 * x ^ 2)
    let swappedCos : ℝ := 2 * Real.pi * x / r
    let swappedSin : ℝ := 1 / r
    1 + (2 * Real.pi * x : ℂ) * Complex.I ≠
      (r : ℂ) * ((swappedCos : ℂ) + (swappedSin : ℂ) * Complex.I) := by
  intro x r swappedCos swappedSin h
  have hre := congrArg Complex.re h
  simp [x, r, swappedCos, swappedSin] at hre

end Papers.arxiv_2512_12700
