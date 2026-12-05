module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The generalized Marshall-Olkin Lomax distribution with applications to AIDS and COVID-19
   data", arXiv:2510.13605v1, https://arxiv.org/abs/2510.13605. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PowerIntegral
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2510_13605.LinearRepresentation
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Moments, Incomplete Moments, Inequality Curves, and Generating Function of the GMOL Model

This module formalizes Section 3.3 (`Moments and generating function`) of Ferreira and Cordeiro
(`arXiv:2510.13605v1`) for the generalized Marshall–Olkin Lomax (GMOL) distribution in Lean with
standard axioms:

1. **Raw moments (`-1 < p < τ`)**: sharp half-line integrability and closed-form Gamma formula for
   the baseline Lomax distribution (`integrableOn_rpow_mul_lomaxPdf_Ioi`,
   `integral_Ioi_rpow_mul_lomaxPdf`, `integral_rpow_lomaxMeasure`), together with the
   dominated-convergence mixture expansion for GMOL raw moments
   (`integrableOn_rpow_mul_gmolPdf_Ioi`, `integral_Ioi_rpow_mul_gmolPdf`,
   `integral_rpow_gmolMeasure`, `integral_id_gmolMeasure`, and `gmolPhiSeries` specializations for
   `1 / 2 < α ∨ lam = α`).
2. **Incomplete moments, Lorenz curve, and Bonferroni curve**: the upper incomplete beta function
   `upperIncompleteBeta` (`upperIncompleteBeta_eq_beta_mul_one_sub` via
   `TauCeti.regularizedIncompleteBeta`), antitone-substitution Lomax incomplete moments
   `lomaxIncompleteMoment` (`-1 < p`, `s > 0`), GMOL density and measure-level incomplete-moment
   mixture expansions (`gmolIncompleteMoment`, `integral_Ioc_rpow_gmolMeasure`), and the Lorenz and
   Bonferroni curves `gmolLorenzCurve` and `gmolBonferroniCurve` with strict `(0, 1)` bounds
   (`gmolLorenzCurve_pos`, `gmolLorenzCurve_lt_one`, `gmolBonferroniCurve_pos`,
   `gmolBonferroniCurve_mul`) for `1 < τ` and `ν ∈ (0, 1)`.
3. **Moment generating function (`t ≤ 0` and `t < 0`), Tricomi, upper incomplete Gamma, and Kummer
   `₁F₁` representations**: `ProbabilityTheory.mgf id` existence, strict positivity, unit upper
   bound (`t < 0`), and `gmolPhi`/`gmolPhiSeries` mixture expansions (`mgf_gmolMeasure_eq_add_tsum`,
   `mgf_gmolMeasure_eq_add_tsum_series`); exact Lomax MGF representations in terms of Tricomi's
   confluent function `tricomiPsi` (via `Complex.kummerU` and `tricomiPsi_eq_integral`,
   `mgf_lomaxMeasure_eq_mul_tricomiPsi`), the upper incomplete Gamma function
   `Real.upperIncompleteGamma` (`mgf_lomaxMeasure_eq_upperIncompleteGamma`) and its non-pole
   Euler-reflection form (`mgf_lomaxMeasure_eq_reflection_upperIncompleteGamma`), and the repaired
   `Real.kummerM` confluent hypergeometric formulas (`tricomiPsi_one_sub_eq_kummerM`,
   `mgf_lomaxMeasure_eq_kummerM`, `mgf_gmolMeasure_eq_kummerM_tsum`), together with concrete
   counterexamples to the printed confluent and reflection displays and a joint intended-domain
   non-vacuity witness.

## Main declarations

* Raw moments: `integrableOn_rpow_mul_lomaxPdf_Ioi`, `integral_Ioi_rpow_mul_lomaxPdf`,
  `integral_rpow_lomaxMeasure`, `integrableOn_rpow_mul_gmolPdf_Ioi`,
  `integral_Ioi_rpow_mul_gmolPdf`, `integral_rpow_gmolMeasure`, `integral_id_gmolMeasure`.
* Incomplete moments & inequality curves: `upperIncompleteBeta`,
  `upperIncompleteBeta_eq_beta_mul_one_sub`, `lomaxIncompleteMoment`, `gmolIncompleteMoment`,
  `integral_Ioc_rpow_gmolMeasure`, `gmolLorenzCurve`, `gmolBonferroniCurve`.
* MGF & special-function bridges: `mgf_lomaxMeasure_eq_scaled_integral`,
  `mgf_gmolMeasure_eq_add_tsum`, `tricomiPsi`, `tricomiPsi_eq_integral`,
  `mgf_lomaxMeasure_eq_mul_tricomiPsi`, `mgf_lomaxMeasure_eq_upperIncompleteGamma`,
  `mgf_lomaxMeasure_eq_reflection_upperIncompleteGamma`,
  `upperIncompleteGamma_eq_gamma_sub_tricomi`, `tricomiPsi_one_sub_eq_kummerM`,
  `mgf_lomaxMeasure_eq_kummerM`, `mgf_gmolMeasure_eq_kummerM_tsum`.
* Counterexamples & non-vacuity: `tricomiPsi_printed_gt_two`, `lomax_kummer_printed_gt_one`,
  `gmol_mgf_kummer_printed_gt_one`, `lomax_reflection_printed_neg`, `lomax_tricomi_printed_ne_mgf`,
  `gmol_moments_nonvacuity`.

## Source correspondence

Cited from `GMOL.tex` (`arXiv:2510.13605v1`, Section 3.3):
* `\label{Lomaxmoment}` and GMOL moment display (lines 206–215):
  `integrableOn_rpow_mul_lomaxPdf_Ioi`, `integral_Ioi_rpow_mul_lomaxPdf`,
  `integral_rpow_lomaxMeasure`, `integrableOn_rpow_mul_gmolPdf_Ioi`,
  `integral_Ioi_rpow_mul_gmolPdf`, `integral_rpow_gmolMeasure`,
  `integral_Ioi_rpow_mul_gmolPdf_series`, `integral_rpow_gmolMeasure_series`,
  `integral_id_gmolMeasure`.
* Incomplete moments, Bonferroni and Lorenz curves (lines 217–244):
  `upperIncompleteBeta`, `upperIncompleteBeta_eq_beta_mul_one_sub`,
  `intervalIntegrable_rpow_mul_lomaxPdf`, `lomaxIncompleteMoment`, `lomaxIncompleteMoment_eq_beta`,
  `intervalIntegrable_rpow_mul_gmolPdf`, `gmolIncompleteMoment`, `gmolIncompleteMoment_series`,
  `integral_Ioc_rpow_gmolMeasure`, `gmolLorenzCurve`, `gmolBonferroniCurve`, `gmolLorenzCurve_pos`,
  `gmolLorenzCurve_lt_one`, `gmolBonferroniCurve_pos`, `gmolBonferroniCurve_mul`,
  `gmolLorenzCurve_eq_incompleteMoment`.
* `\label{GMOLgf}`, `\label{Lomaxgfkummer}`, and `\label{lemontesecondgf}` (lines 246–289):
  `integrable_exp_mul_lomaxMeasure`, `mgf_lomaxMeasure_eq_integral_Ioi`,
  `mgf_lomaxMeasure_eq_scaled_integral`, `mgf_lomaxMeasure_pos`, `mgf_lomaxMeasure_lt_one`,
  `integrable_exp_mul_gmolMeasure`, `mgf_gmolMeasure_eq_add_tsum`,
  `mgf_gmolMeasure_eq_add_tsum_series`, `mgf_gmolMeasure_pos`, `mgf_gmolMeasure_lt_one`,
  `tricomiPsi`, `tricomiPsi_eq_integral`, `mgf_lomaxMeasure_eq_mul_tricomiPsi`,
  `mgf_lomaxMeasure_eq_upperIncompleteGamma`,
  `mgf_lomaxMeasure_eq_reflection_upperIncompleteGamma`,
  `upperIncompleteGamma_eq_gamma_sub_tricomi`, `tricomiPsi_one_sub_eq_kummerM`,
  `mgf_lomaxMeasure_eq_kummerM`, `mgf_gmolMeasure_eq_kummerM_tsum`,
  `mgf_gmolMeasure_eq_kummerM_tsum_series`, `mgf_gmolMeasure_eq_upperIncompleteGamma_tsum`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval Nat Topology

namespace Papers.arxiv_2510_13605

/-! ### Private integration and scaling helpers -/

private lemma indicator_Ioi_mul_eq_self {f : ℝ → ℝ} (hf : ∀ x ≤ 0, f x = 0) (h : ℝ → ℝ) :
    (Set.Ioi (0 : ℝ)).indicator (fun x ↦ f x * h x) = fun x ↦ f x * h x := by
  ext x
  by_cases hx : 0 < x
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, hf x (not_lt.mp hx), zero_mul]

private lemma indicator_Ioi_mul_eq_self' {f : ℝ → ℝ} (hf : ∀ x ≤ 0, f x = 0) (h : ℝ → ℝ) :
    (Set.Ioi (0 : ℝ)).indicator (fun x ↦ h x * f x) = fun x ↦ h x * f x := by
  simpa only [mul_comm] using indicator_Ioi_mul_eq_self hf h

private lemma integral_Ioi_mul_eq_integral {f : ℝ → ℝ} (hf : ∀ x ≤ 0, f x = 0) (h : ℝ → ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), h x * f x = ∫ x : ℝ, f x * h x := by
  simp_rw [mul_comm (f _)]
  rw [← integral_indicator measurableSet_Ioi, indicator_Ioi_mul_eq_self' hf h]

private lemma integrableOn_comp_mul_left_Ioi {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y ↦ f (b * y)) (Set.Ioi 0) ↔ IntegrableOn f (Set.Ioi 0) := by
  have hind : (Set.Ioi (0 : ℝ)).indicator (fun y ↦ f (b * y)) =
      fun y ↦ (Set.Ioi (0 : ℝ)).indicator f (b * y) := by
    ext y; simp only [Set.indicator_apply, Set.mem_Ioi, mul_pos_iff_of_pos_left hb]
  rw [← integrable_indicator_iff measurableSet_Ioi, hind,
    integrable_comp_mul_left_iff _ hb.ne', integrable_indicator_iff measurableSet_Ioi]

private lemma integral_Ioi_zero_comp_add_one (g : ℝ → ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), g (y + 1) = ∫ w in Set.Ioi (1 : ℝ), g w := by
  have hind : (Set.Ioi (0 : ℝ)).indicator (fun y ↦ g (y + 1)) =
      fun y ↦ (Set.Ioi (1 : ℝ)).indicator g (y + 1) := by
    ext y
    by_cases hy : (0 : ℝ) < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy),
        Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : (1 : ℝ) < y + 1))]
    · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi (0 : ℝ) from hy),
        Set.indicator_of_notMem (show y + 1 ∉ Set.Ioi (1 : ℝ) by simp; linarith)]
  rw [← integral_indicator measurableSet_Ioi, hind, integral_add_right_eq_self,
    integral_indicator measurableSet_Ioi]

private lemma rpow_mul_lomaxPdf_comp_mul {τ β p y : ℝ} (hβ : 0 < β) (hy : 0 < y) :
    (β * y) ^ p * lomaxPdf τ β (β * y) =
      (τ * β ^ (p - 1)) * (y ^ p * (1 + y) ^ (-(τ + 1))) := by
  have h1y : 0 < 1 + y := by linarith
  rw [lomaxPdf_of_pos (mul_pos hβ hy), Real.mul_rpow hβ.le hy.le,
    show β + β * y = β * (1 + y) by ring, Real.mul_rpow hβ.le h1y.le,
    Real.rpow_add_one hβ.ne' τ, Real.rpow_sub_one hβ.ne' p, Real.rpow_neg h1y.le]
  field_simp [hβ.ne', (Real.rpow_pos_of_pos hβ τ).ne', (Real.rpow_pos_of_pos h1y (τ + 1)).ne']

/-! ### 1. Raw moments of the Lomax and GMOL distributions -/

section RawMoments

/-- On `(0, ∞)`, `x ↦ x ^ p * lomaxPdf τ β x` is Lebesgue integrable whenever `β > 0`, `-1 < p`,
and `p < τ`. -/
theorem integrableOn_rpow_mul_lomaxPdf_Ioi {τ β p : ℝ} (hβ : 0 < β) (hp_neg : -1 < p)
    (hp_lt : p < τ) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * lomaxPdf τ β x) (Set.Ioi 0) := by
  have hbeta : IntegrableOn (fun y : ℝ ↦ y ^ p * (1 + y) ^ (-(τ + 1))) (Set.Ioi 0) := by
    simpa only [add_sub_cancel_right, show p + 1 + (τ - p) = τ + 1 by ring] using
      TauCeti.integrableOn_rpow_mul_one_add_rpow (a := p + 1) (b := τ - p)
        (by linarith) (by linarith)
  refine (integrableOn_comp_mul_left_Ioi hβ).mp ?_
  exact IntegrableOn.congr_fun (hbeta.const_mul (τ * β ^ (p - 1)))
    (fun y hy ↦ (rpow_mul_lomaxPdf_comp_mul hβ hy).symm) measurableSet_Ioi

/-- Global Lebesgue integrability of `x ↦ x ^ p * lomaxPdf τ β x` over `ℝ` for `β > 0`, `-1 < p`,
and `p < τ`. -/
theorem integrable_rpow_mul_lomaxPdf {τ β p : ℝ} (hβ : 0 < β) (hp_neg : -1 < p) (hp_lt : p < τ) :
    Integrable (fun x : ℝ ↦ x ^ p * lomaxPdf τ β x) := by
  rw [← indicator_Ioi_mul_eq_self' (fun _ hx ↦ lomaxPdf_of_nonpos hx) (fun x ↦ x ^ p),
    integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_rpow_mul_lomaxPdf_Ioi hβ hp_neg hp_lt

/-- Exact `p`-th raw moment of the baseline Lomax density for `τ > 0`, `β > 0`, `-1 < p`, and
`p < τ`:
`∫ x in Set.Ioi 0, x ^ p * lomaxPdf τ β x = β ^ p * Real.Gamma (τ - p) * Real.Gamma (p + 1) /`
`Real.Gamma τ`. -/
theorem integral_Ioi_rpow_mul_lomaxPdf {τ β p : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    (hp_neg : -1 < p) (hp_lt : p < τ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ p * lomaxPdf τ β x =
      β ^ p * Real.Gamma (τ - p) * Real.Gamma (p + 1) / Real.Gamma τ := by
  have hcomp := integral_comp_mul_left_Ioi' (fun x : ℝ ↦ x ^ p * lomaxPdf τ β x) 0 hβ
  rw [mul_zero, smul_eq_mul] at hcomp
  have hscaled : ∫ y in Set.Ioi (0 : ℝ), (β * y) ^ p * lomaxPdf τ β (β * y) =
      τ * β ^ (p - 1) * ProbabilityTheory.beta (p + 1) (τ - p) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ rpow_mul_lomaxPdf_comp_mul hβ hy),
      integral_const_mul]
    have hval := TauCeti.integral_rpow_mul_one_add_rpow (a := p + 1) (b := τ - p)
      (by linarith) (by linarith)
    simp only [add_sub_cancel_right, show p + 1 + (τ - p) = τ + 1 by ring] at hval
    rw [hval]
  rw [← hcomp, hscaled, ProbabilityTheory.beta, show p + 1 + (τ - p) = τ + 1 by ring,
    Real.Gamma_add_one hτ.ne', Real.rpow_sub_one hβ.ne' p]
  field_simp [(Real.Gamma_pos_of_pos hτ).ne', hτ.ne', hβ.ne']

/-- Measure-level `lomaxMeasure` integrability of `x ↦ x ^ p` for `-1 < p` and `p < τ`. -/
theorem integrable_rpow_lomaxMeasure_of_neg_one_lt {τ β p : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    (hp_neg : -1 < p) (hp_lt : p < τ) :
    Integrable (fun x : ℝ ↦ x ^ p) (lomaxMeasure τ β) := by
  rw [integrable_lomaxMeasure_iff hτ hβ]
  simpa only [smul_eq_mul, mul_comm] using integrable_rpow_mul_lomaxPdf hβ hp_neg hp_lt

/-- Measure-level `lomaxMeasure` integrability of `x ↦ x ^ p` for `0 ≤ p` and `p < τ`. -/
theorem integrable_rpow_lomaxMeasure {τ β p : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    (hp : 0 ≤ p) (hp_lt : p < τ) :
    Integrable (fun x : ℝ ↦ x ^ p) (lomaxMeasure τ β) :=
  integrable_rpow_lomaxMeasure_of_neg_one_lt hτ hβ (by linarith) hp_lt

/-- Measure-level `p`-th raw moment of `lomaxMeasure τ β` for `-1 < p` and `p < τ`. -/
theorem integral_rpow_lomaxMeasure_of_neg_one_lt {τ β p : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    (hp_neg : -1 < p) (hp_lt : p < τ) :
    ∫ x, x ^ p ∂lomaxMeasure τ β =
      β ^ p * Real.Gamma (τ - p) * Real.Gamma (p + 1) / Real.Gamma τ := by
  rw [integral_lomaxMeasure_eq hτ hβ]
  simp only [smul_eq_mul]
  rw [← integral_Ioi_mul_eq_integral (fun _ hx ↦ lomaxPdf_of_nonpos hx) (fun x ↦ x ^ p)]
  exact integral_Ioi_rpow_mul_lomaxPdf hτ hβ hp_neg hp_lt

/-- Measure-level `p`-th raw moment of `lomaxMeasure τ β` for `0 ≤ p` and `p < τ`. -/
theorem integral_rpow_lomaxMeasure {τ β p : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    (hp : 0 ≤ p) (hp_lt : p < τ) :
    ∫ x, x ^ p ∂lomaxMeasure τ β =
      β ^ p * Real.Gamma (τ - p) * Real.Gamma (p + 1) / Real.Gamma τ :=
  integral_rpow_lomaxMeasure_of_neg_one_lt hτ hβ (by linarith) hp_lt

/-- Global Lebesgue integrability of `x ↦ x ^ p * gmolPdf α lam τ β x` over `ℝ` for `α ∈ (0, 1]`,
real `lam`, `τ > 0`, `β > 0`, `-1 < p`, and `p < τ`. -/
theorem integrable_rpow_mul_gmolPdf {α lam τ β p : ℝ} (hα : α ∈ Set.Ioc 0 1) (hτ : 0 < τ)
    (hβ : 0 < β) (hp_neg : -1 < p) (hp_lt : p < τ) :
    Integrable (fun x : ℝ ↦ x ^ p * gmolPdf α lam τ β x) := by
  have hint : Integrable (fun x : ℝ ↦ lomaxPdf τ β x * x ^ p) := by
    simpa only [mul_comm] using integrable_rpow_mul_lomaxPdf hβ hp_neg hp_lt
  simpa only [mul_comm] using (hasSum_gmolPhi_integral_lomaxPdf_mul hα lam hτ hβ hint).1

/-- On `(0, ∞)`, `x ↦ x ^ p * gmolPdf α lam τ β x` is Lebesgue integrable whenever `α ∈ (0, 1]`,
real `lam`, `τ > 0`, `β > 0`, `-1 < p`, and `p < τ`. -/
theorem integrableOn_rpow_mul_gmolPdf_Ioi {α lam τ β p : ℝ} (hα : α ∈ Set.Ioc 0 1) (hτ : 0 < τ)
    (hβ : 0 < β) (hp_neg : -1 < p) (hp_lt : p < τ) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * gmolPdf α lam τ β x) (Set.Ioi 0) :=
  (integrable_rpow_mul_gmolPdf hα hτ hβ hp_neg hp_lt).integrableOn

/-- Exact `p`-th raw moment mixture expansion of `gmolPdf α lam τ β` on `(0, ∞)` for
`α ∈ (0, 1]`, real `lam`, `τ > 0`, `β > 0`, `-1 < p`, and `p < τ`. -/
theorem integral_Ioi_rpow_mul_gmolPdf {α lam τ β p : ℝ} (hα : α ∈ Set.Ioc 0 1) (hτ : 0 < τ)
    (hβ : 0 < β) (hp_neg : -1 < p) (hp_lt : p < τ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ p * gmolPdf α lam τ β x =
      β ^ p * Real.Gamma (τ - p) * Real.Gamma (p + 1) / Real.Gamma τ +
        ∑' k : ℕ,
          gmolPhi α lam k *
            (β ^ p * Real.Gamma (((k : ℝ) + 1) * τ - p) * Real.Gamma (p + 1) /
              Real.Gamma (((k : ℝ) + 1) * τ)) := by
  have hint : Integrable (fun x : ℝ ↦ lomaxPdf τ β x * x ^ p) := by
    simpa only [mul_comm] using integrable_rpow_mul_lomaxPdf hβ hp_neg hp_lt
  have hexp := integral_gmolPdf_mul_eq_add_tsum_gmolPhi hα lam hτ hβ hint
  have hgmol_eq : ∫ x in Set.Ioi (0 : ℝ), x ^ p * gmolPdf α lam τ β x =
      ∫ x : ℝ, gmolPdf α lam τ β x * x ^ p :=
    integral_Ioi_mul_eq_integral (fun _ hx ↦ gmolPdf_of_nonpos hx) (fun x ↦ x ^ p)
  have hlom_eq : ∀ {σ : ℝ}, 0 < σ → p < σ →
      ∫ x : ℝ, lomaxPdf σ β x * x ^ p =
        β ^ p * Real.Gamma (σ - p) * Real.Gamma (p + 1) / Real.Gamma σ := by
    intro σ hσ hpσ
    rw [← integral_Ioi_mul_eq_integral (fun _ hx ↦ lomaxPdf_of_nonpos hx) (fun x ↦ x ^ p)]
    exact integral_Ioi_rpow_mul_lomaxPdf hσ hβ hp_neg hpσ
  rw [hgmol_eq, hexp, hlom_eq hτ hp_lt]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hτk : 0 < ((k : ℝ) + 1) * τ := mul_pos (by positivity) hτ
  have hpk : p < ((k : ℝ) + 1) * τ := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hlom_eq hτk hpk]

/-- `gmolPhiSeries` form of `integral_Ioi_rpow_mul_gmolPdf` on `1 / 2 < α ∨ lam = α`. -/
theorem integral_Ioi_rpow_mul_gmolPdf_series {α lam τ β p : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (h : 1 / 2 < α ∨ lam = α) (hτ : 0 < τ) (hβ : 0 < β) (hp_neg : -1 < p) (hp_lt : p < τ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ p * gmolPdf α lam τ β x =
      β ^ p * Real.Gamma (τ - p) * Real.Gamma (p + 1) / Real.Gamma τ +
        ∑' k : ℕ,
          gmolPhiSeries α lam k *
            (β ^ p * Real.Gamma (((k : ℝ) + 1) * τ - p) * Real.Gamma (p + 1) /
              Real.Gamma (((k : ℝ) + 1) * τ)) := by
  rw [integral_Ioi_rpow_mul_gmolPdf hα hτ hβ hp_neg hp_lt]
  exact congrArg (_ + ·) (tsum_congr fun k ↦ by rw [gmolPhiSeries_eq_gmolPhi hα h k])

/-- Measure-level `gmolMeasure` integrability of `x ↦ x ^ p` for `-1 < p` and `p < τ`. -/
theorem integrable_rpow_gmolMeasure_of_neg_one_lt {α lam τ β p : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hp_neg : -1 < p) (hp_lt : p < τ) :
    Integrable (fun x : ℝ ↦ x ^ p) (gmolMeasure α lam τ β) := by
  rw [integrable_gmolMeasure_iff hα hlam hτ hβ]
  simpa only [smul_eq_mul, mul_comm] using integrable_rpow_mul_gmolPdf hα hτ hβ hp_neg hp_lt

/-- Measure-level `gmolMeasure` integrability of `x ↦ x ^ p` for `0 ≤ p` and `p < τ`. -/
theorem integrable_rpow_gmolMeasure {α lam τ β p : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hp : 0 ≤ p) (hp_lt : p < τ) :
    Integrable (fun x : ℝ ↦ x ^ p) (gmolMeasure α lam τ β) :=
  integrable_rpow_gmolMeasure_of_neg_one_lt hα hlam hτ hβ (by linarith) hp_lt

/-- Measure-level `p`-th raw moment of `gmolMeasure α lam τ β` for `-1 < p` and `p < τ`. -/
theorem integral_rpow_gmolMeasure_of_neg_one_lt {α lam τ β p : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hp_neg : -1 < p) (hp_lt : p < τ) :
    ∫ x, x ^ p ∂gmolMeasure α lam τ β =
      β ^ p * Real.Gamma (τ - p) * Real.Gamma (p + 1) / Real.Gamma τ +
        ∑' k : ℕ,
          gmolPhi α lam k *
            (β ^ p * Real.Gamma (((k : ℝ) + 1) * τ - p) * Real.Gamma (p + 1) /
              Real.Gamma (((k : ℝ) + 1) * τ)) := by
  rw [integral_gmolMeasure_eq hα hlam hτ hβ]
  simp only [smul_eq_mul]
  rw [← integral_Ioi_mul_eq_integral (fun _ hx ↦ gmolPdf_of_nonpos hx) (fun x ↦ x ^ p)]
  exact integral_Ioi_rpow_mul_gmolPdf hα hτ hβ hp_neg hp_lt

/-- Measure-level `p`-th raw moment of `gmolMeasure α lam τ β` for `0 ≤ p` and `p < τ`. -/
theorem integral_rpow_gmolMeasure {α lam τ β p : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hp : 0 ≤ p) (hp_lt : p < τ) :
    ∫ x, x ^ p ∂gmolMeasure α lam τ β =
      β ^ p * Real.Gamma (τ - p) * Real.Gamma (p + 1) / Real.Gamma τ +
        ∑' k : ℕ,
          gmolPhi α lam k *
            (β ^ p * Real.Gamma (((k : ℝ) + 1) * τ - p) * Real.Gamma (p + 1) /
              Real.Gamma (((k : ℝ) + 1) * τ)) :=
  integral_rpow_gmolMeasure_of_neg_one_lt hα hlam hτ hβ (by linarith) hp_lt

/-- `gmolPhiSeries` form of `integral_rpow_gmolMeasure` on `1 / 2 < α ∨ lam = α`. -/
theorem integral_rpow_gmolMeasure_series {α lam τ β p : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (h : 1 / 2 < α ∨ lam = α) (hτ : 0 < τ) (hβ : 0 < β)
    (hp : 0 ≤ p) (hp_lt : p < τ) :
    ∫ x, x ^ p ∂gmolMeasure α lam τ β =
      β ^ p * Real.Gamma (τ - p) * Real.Gamma (p + 1) / Real.Gamma τ +
        ∑' k : ℕ,
          gmolPhiSeries α lam k *
            (β ^ p * Real.Gamma (((k : ℝ) + 1) * τ - p) * Real.Gamma (p + 1) /
              Real.Gamma (((k : ℝ) + 1) * τ)) := by
  rw [integral_rpow_gmolMeasure hα hlam hτ hβ hp hp_lt]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [gmolPhiSeries_eq_gmolPhi hα h k]

/-- Integrability of the identity (`p = 1`) under `gmolMeasure α lam τ β` for `1 < τ`. -/
theorem integrable_id_gmolMeasure {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 1 < τ) (hβ : 0 < β) :
    Integrable id (gmolMeasure α lam τ β) := by
  change Integrable (fun x : ℝ ↦ x) (gmolMeasure α lam τ β)
  simpa only [Real.rpow_one] using
    integrable_rpow_gmolMeasure hα hlam (zero_lt_one.trans hτ) hβ zero_le_one hτ

/-- Mean (`p = 1`) of `gmolMeasure α lam τ β` for `1 < τ`, in simplified ratio form. -/
theorem integral_id_gmolMeasure {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 1 < τ) (hβ : 0 < β) :
    ∫ x, x ∂gmolMeasure α lam τ β =
      β / (τ - 1) + ∑' k : ℕ, gmolPhi α lam k * (β / (((k : ℝ) + 1) * τ - 1)) := by
  have h1 : (∫ x, x ∂gmolMeasure α lam τ β) = ∫ x, x ^ (1 : ℝ) ∂gmolMeasure α lam τ β := by
    simp_rw [Real.rpow_one]
  have hraw := integral_rpow_gmolMeasure hα hlam (zero_lt_one.trans hτ) hβ zero_le_one hτ
  have hterm : ∀ {σ : ℝ}, 1 < σ →
      β ^ (1 : ℝ) * Real.Gamma (σ - 1) * Real.Gamma ((1 : ℝ) + 1) / Real.Gamma σ = β / (σ - 1) := by
    intro σ hσ
    have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
    have hΓσ1 : Real.Gamma (σ - 1) ≠ 0 := (Real.Gamma_pos_of_pos hσ1).ne'
    have hσ1_ne : σ - 1 ≠ 0 := hσ1.ne'
    rw [Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, mul_one,
      show σ = (σ - 1) + 1 by ring, Real.Gamma_add_one hσ1_ne, sub_add_cancel]
    field_simp
  rw [h1, hraw, hterm hτ]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hτk : 1 < ((k : ℝ) + 1) * τ := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hterm hτk]

end RawMoments

/-! ### 2. Incomplete moments, Lorenz curve, and Bonferroni curve -/

section IncompleteMomentsAndInequality

/-- Upper incomplete beta function `B_z(a, b) = ∫ t in z..1, t ^ (a - 1) * (1 - t) ^ (b - 1)`. -/
def upperIncompleteBeta (a b z : ℝ) : ℝ :=
  ∫ t in z..1, t ^ (a - 1) * (1 - t) ^ (b - 1)

/-- Definitional unfolding of `upperIncompleteBeta`. -/
theorem upperIncompleteBeta_def (a b z : ℝ) :
    upperIncompleteBeta a b z = ∫ t in z..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by rfl

/-- Complement relation expressing `upperIncompleteBeta a b z` via `ProbabilityTheory.beta` and
`TauCeti.regularizedIncompleteBeta` for `0 < a`, `0 < b`, and `z ∈ [0, 1]`. -/
theorem upperIncompleteBeta_eq_beta_mul_one_sub {a b z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : z ∈ Set.Icc 0 1) :
    upperIncompleteBeta a b z =
      ProbabilityTheory.beta a b * (1 - TauCeti.regularizedIncompleteBeta a b z) := by
  rw [upperIncompleteBeta_def, intervalIntegral.integral_of_le hz.2,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact TauCeti.integral_Ioo_rpow_one_sub_rpow_tail_eq ha hb hz.1

/-- Interval integrability of `x ↦ x ^ p * lomaxPdf τ β x` on `[0, s]` for `β > 0`, `s ≥ 0`, and
`-1 < p`. -/
theorem intervalIntegrable_rpow_mul_lomaxPdf {τ β p s : ℝ} (hβ : 0 < β) (hs : 0 ≤ s)
    (hp : -1 < p) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ p * lomaxPdf τ β x) volume 0 s := by
  have hcont : ContinuousOn (fun x : ℝ ↦ τ * β ^ τ / (β + x) ^ (τ + 1)) (Set.uIcc 0 s) := by
    rw [Set.uIcc_of_le hs]
    refine continuousOn_const.div ?_ fun x hx ↦
      (Real.rpow_pos_of_pos (by linarith [hx.1] : 0 < β + x) (τ + 1)).ne'
    exact (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
      Or.inl (by linarith [hx.1] : β + x ≠ 0)
  refine ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s) hp).mul_continuousOn
    hcont).congr fun x hx ↦ ?_
  rw [Set.uIoc_of_le hs] at hx
  rw [lomaxPdf_of_pos hx.1]

/-- Exact incomplete moment and interval integrability of the baseline Lomax density for `β > 0`,
`s > 0`, and `-1 < p` (including `p ≥ τ`): `∫ x in 0..s, x ^ p * lomaxPdf τ β x =`
`τ * β ^ p * upperIncompleteBeta (τ - p) (p + 1) (β / (β + s))`. -/
theorem lomaxIncompleteMoment {τ β p s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hp : -1 < p) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ p * lomaxPdf τ β x) volume 0 s ∧
      ∫ x in (0 : ℝ)..s, x ^ p * lomaxPdf τ β x =
        τ * β ^ p * upperIncompleteBeta (τ - p) (p + 1) (β / (β + s)) := by
  refine ⟨intervalIntegrable_rpow_mul_lomaxPdf hβ hs.le hp, ?_⟩
  let f : ℝ → ℝ := fun x ↦ β / (β + x)
  let f' : ℝ → ℝ := fun x ↦ -β / (β + x) ^ 2
  let g : ℝ → ℝ := fun t ↦ -(t ^ (τ - p - 1) * (1 - t) ^ p * (τ * β ^ p))
  have hf_cont : ContinuousOn f (Set.uIcc 0 s) := by
    rw [Set.uIcc_of_le hs.le]
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun x hx ↦ (by linarith [hx.1] : β + x ≠ 0)
  have hf_deriv : ∀ x ∈ Set.Ioo (min 0 s) (max 0 s), HasDerivAt f (f' x) x := fun x hx ↦ by
    rw [min_eq_left hs.le, max_eq_right hs.le] at hx
    exact ((hasDerivAt_const x β).div ((hasDerivAt_id x).const_add β)
      (add_pos hβ hx.1).ne').congr_deriv (by dsimp only [id_eq]; ring)
  have hf'_nonpos : ∀ x ∈ Set.Ioo (min 0 s) (max 0 s), f' x ≤ 0 := fun x _ ↦
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (sq_nonneg _)
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := g)
    hf_cont hf_deriv hf'_nonpos
  have hf0 : f 0 = 1 := by dsimp [f]; rw [add_zero, div_self hβ.ne']
  rw [hf0, show f s = β / (β + s) from rfl,
    intervalIntegral.integral_symm (β / (β + s)) 1] at hcov
  have hrhs : -∫ u in (β / (β + s))..1, g u =
      τ * β ^ p * upperIncompleteBeta (τ - p) (p + 1) (β / (β + s)) := by
    dsimp only [g]
    rw [intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_mul_const,
      mul_comm _ (τ * β ^ p), upperIncompleteBeta_def]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [show p + 1 - 1 = p by ring]
  have hcongr : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) s → x ^ p * lomaxPdf τ β x = (g ∘ f) x * f' x := by
    rw [Set.uIoc_of_le hs.le]
    filter_upwards with x hx
    have hbx : 0 < β + x := add_pos hβ hx.1
    have h1mf : 1 - f x = x / (β + x) := by dsimp [f]; field_simp [hbx.ne']; ring
    rw [lomaxPdf_of_pos hx.1]
    dsimp only [Function.comp_apply, g, f']
    rw [h1mf, show f x = β / (β + x) from rfl,
      Real.div_rpow hβ.le hbx.le, Real.div_rpow hx.1.le hbx.le]
    have hβ_pow : β ^ (τ - p - 1) * β ^ p * β = β ^ τ := by
      rw [← Real.rpow_add hβ, ← Real.rpow_add_one hβ.ne']; congr 1; ring
    have hbx_pow : (β + x) ^ (τ - p - 1) * (β + x) ^ p * (β + x) ^ 2 = (β + x) ^ (τ + 1) := by
      rw [← Real.rpow_add hbx, ← Real.rpow_natCast (β + x) 2, ← Real.rpow_add hbx]
      congr 1; push_cast; ring
    rw [← hβ_pow, ← hbx_pow]
    field_simp [(Real.rpow_pos_of_pos hbx (τ - p - 1)).ne',
      (Real.rpow_pos_of_pos hbx p).ne', hbx.ne']
  rw [intervalIntegral.integral_congr_ae hcongr, hcov, hrhs]

/-- Regularized-incomplete-beta form of `lomaxIncompleteMoment` on the moment domain `p < τ`. -/
theorem lomaxIncompleteMoment_eq_beta {τ β p s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (hp_neg : -1 < p) (hp_lt : p < τ) :
    ∫ x in (0 : ℝ)..s, x ^ p * lomaxPdf τ β x =
      τ * β ^ p * ProbabilityTheory.beta (τ - p) (p + 1) *
        (1 - TauCeti.regularizedIncompleteBeta (τ - p) (p + 1) (β / (β + s))) := by
  have hz : β / (β + s) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg hβ.le (add_pos hβ hs).le, (div_le_one (add_pos hβ hs)).mpr (by linarith)⟩
  rw [(lomaxIncompleteMoment hβ hs hp_neg).2,
    upperIncompleteBeta_eq_beta_mul_one_sub (by linarith) (by linarith) hz]
  ring

private lemma integrable_lomaxPdf_mul_rpow_Ioc {τ β p s : ℝ} (hβ : 0 < β) (hs : 0 ≤ s)
    (hp : -1 < p) :
    Integrable (fun x : ℝ ↦ lomaxPdf τ β x * x ^ p) (volume.restrict (Set.Ioc 0 s)) := by
  have hI := (intervalIntegrable_rpow_mul_lomaxPdf (τ := τ) hβ hs hp).1
  change Integrable (fun x : ℝ ↦ x ^ p * lomaxPdf τ β x) (volume.restrict (Set.Ioc 0 s)) at hI
  simpa only [mul_comm] using hI

/-- Interval integrability of `x ↦ x ^ p * gmolPdf α lam τ β x` on `[0, s]` for `α ∈ (0, 1]`,
real `lam`, `τ > 0`, `β > 0`, `s ≥ 0`, and `-1 < p`. -/
theorem intervalIntegrable_rpow_mul_gmolPdf {α lam τ β p s : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hτ : 0 < τ) (hβ : 0 < β) (hs : 0 ≤ s) (hp : -1 < p) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ p * gmolPdf α lam τ β x) volume 0 s := by
  have hgmol :=
    (hasSum_gmolPhi_integral_lomaxPdf_mul hα lam hτ hβ
      (integrable_lomaxPdf_mul_rpow_Ioc hβ hs hp)).1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs, IntegrableOn]
  simpa only [mul_comm] using hgmol

/-- Exact `p`-th incomplete moment mixture expansion for `gmolPdf α lam τ β` when `α ∈ (0, 1]`,
real `lam`, `τ > 0`, `β > 0`, `s > 0`, and `-1 < p`. -/
theorem gmolIncompleteMoment {α lam τ β p s : ℝ} (hα : α ∈ Set.Ioc 0 1) (hτ : 0 < τ)
    (hβ : 0 < β) (hs : 0 < s) (hp : -1 < p) :
    ∫ x in (0 : ℝ)..s, x ^ p * gmolPdf α lam τ β x =
      τ * β ^ p * upperIncompleteBeta (τ - p) (p + 1) (β / (β + s)) +
        ∑' k : ℕ,
          gmolPhi α lam k *
            ((((k : ℝ) + 1) * τ) * β ^ p *
              upperIncompleteBeta (((k : ℝ) + 1) * τ - p) (p + 1) (β / (β + s))) := by
  have htsum :=
    (hasSum_gmolPhi_integral_lomaxPdf_mul hα lam hτ hβ
      (integrable_lomaxPdf_mul_rpow_Ioc hβ hs.le hp)).2.tsum_eq
  have hlom_eq : ∀ σ : ℝ,
      ∫ x in Set.Ioc 0 s, lomaxPdf σ β x * x ^ p =
        σ * β ^ p * upperIncompleteBeta (σ - p) (p + 1) (β / (β + s)) := fun σ ↦ by
    simp_rw [mul_comm (lomaxPdf σ β _)]
    rw [← intervalIntegral.integral_of_le hs.le]
    exact (lomaxIncompleteMoment hβ hs hp).2
  have hgmol_eq : ∫ x in (0 : ℝ)..s, x ^ p * gmolPdf α lam τ β x =
      ∫ x in Set.Ioc 0 s, gmolPdf α lam τ β x * x ^ p := by
    simp_rw [mul_comm _ (gmolPdf α lam τ β _)]
    exact intervalIntegral.integral_of_le hs.le
  rw [hgmol_eq, show ∫ x in Set.Ioc 0 s, gmolPdf α lam τ β x * x ^ p =
      (∫ x in Set.Ioc 0 s, lomaxPdf τ β x * x ^ p) +
        ∑' k : ℕ, gmolPhi α lam k * ∫ x in Set.Ioc 0 s, lomaxPdf (((k : ℝ) + 1) * τ) β x * x ^ p
    from by linarith [htsum], hlom_eq τ]
  exact congrArg (_ + ·) (tsum_congr fun k ↦ by rw [hlom_eq (((k : ℝ) + 1) * τ)])

/-- `gmolPhiSeries` form of `gmolIncompleteMoment` on `1 / 2 < α ∨ lam = α`. -/
theorem gmolIncompleteMoment_series {α lam τ β p s : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (h : 1 / 2 < α ∨ lam = α) (hτ : 0 < τ) (hβ : 0 < β) (hs : 0 < s) (hp : -1 < p) :
    ∫ x in (0 : ℝ)..s, x ^ p * gmolPdf α lam τ β x =
      τ * β ^ p * upperIncompleteBeta (τ - p) (p + 1) (β / (β + s)) +
        ∑' k : ℕ,
          gmolPhiSeries α lam k *
            ((((k : ℝ) + 1) * τ) * β ^ p *
              upperIncompleteBeta (((k : ℝ) + 1) * τ - p) (p + 1) (β / (β + s))) := by
  rw [gmolIncompleteMoment hα hτ hβ hs hp]
  exact congrArg (_ + ·) (tsum_congr fun k ↦ by rw [gmolPhiSeries_eq_gmolPhi hα h k])

/-- Measure-level `p`-th incomplete moment of `gmolMeasure α lam τ β` on `(0, s]` for
`α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, `β > 0`, `s > 0`, and `-1 < p`. -/
theorem integral_Ioc_rpow_gmolMeasure {α lam τ β p s : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hs : 0 < s) (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦ x ^ p) (Set.Ioc 0 s) (gmolMeasure α lam τ β) ∧
      ∫ x in Set.Ioc 0 s, x ^ p ∂gmolMeasure α lam τ β =
        τ * β ^ p * upperIncompleteBeta (τ - p) (p + 1) (β / (β + s)) +
          ∑' k : ℕ,
            gmolPhi α lam k *
              ((((k : ℝ) + 1) * τ) * β ^ p *
                upperIncompleteBeta (((k : ℝ) + 1) * τ - p) (p + 1) (β / (β + s))) := by
  have hind : (fun x : ℝ ↦ gmolPdf α lam τ β x • (Set.Ioc 0 s).indicator (fun y ↦ y ^ p) x) =
      (Set.Ioc 0 s).indicator (fun x : ℝ ↦ x ^ p * gmolPdf α lam τ β x) := by
    ext x; by_cases hx : x ∈ Set.Ioc 0 s <;> simp [hx, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff measurableSet_Ioc,
      integrable_gmolMeasure_iff hα hlam hτ hβ, hind, integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mp
      (intervalIntegrable_rpow_mul_gmolPdf hα hτ hβ hs.le hp)
  · rw [← integral_indicator measurableSet_Ioc, integral_gmolMeasure_eq hα hlam hτ hβ, hind,
      integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hs.le]
    exact gmolIncompleteMoment hα hτ hβ hs hp

/-- Lorenz curve of the GMOL distribution at probability level `ν ∈ (0, 1)`. -/
def gmolLorenzCurve (α lam τ β ν : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(gmolMeasure α lam τ β).quantile ν, x * gmolPdf α lam τ β x) /
    (∫ x, x ∂gmolMeasure α lam τ β)

/-- Definitional unfolding of `gmolLorenzCurve`. -/
theorem gmolLorenzCurve_def (α lam τ β ν : ℝ) :
    gmolLorenzCurve α lam τ β ν =
      (∫ x in (0 : ℝ)..(gmolMeasure α lam τ β).quantile ν, x * gmolPdf α lam τ β x) /
        (∫ x, x ∂gmolMeasure α lam τ β) := by rfl

/-- Bonferroni curve `B(ν) = L(ν) / ν` of the GMOL distribution at probability level `ν`. -/
def gmolBonferroniCurve (α lam τ β ν : ℝ) : ℝ :=
  gmolLorenzCurve α lam τ β ν / ν

/-- Definitional unfolding of `gmolBonferroniCurve`. -/
theorem gmolBonferroniCurve_def (α lam τ β ν : ℝ) :
    gmolBonferroniCurve α lam τ β ν = gmolLorenzCurve α lam τ β ν / ν := by rfl

private lemma quantile_gmolMeasure_pos {α lam τ β ν : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hν : ν ∈ Set.Ioo 0 1) :
    0 < (gmolMeasure α lam τ β).quantile ν := by
  have : IsProbabilityMeasure (gmolMeasure α lam τ β) :=
    isProbabilityMeasure_gmolMeasure hα hlam hτ hβ
  rw [Measure.lt_quantile_iff (gmolMeasure α lam τ β) hν.1 hν.2,
    cdf_gmolMeasure_apply hα hlam hτ hβ, gmolCdf_zero hα.1.ne']
  exact hν.1

private lemma integral_id_gmolMeasure_eq_Ioi {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    ∫ x, x ∂gmolMeasure α lam τ β = ∫ x in Set.Ioi (0 : ℝ), x * gmolPdf α lam τ β x := by
  rw [integral_gmolMeasure_eq hα hlam hτ hβ]
  simp only [smul_eq_mul]
  exact (integral_Ioi_mul_eq_integral (fun _ hx ↦ gmolPdf_of_nonpos hx) id).symm

private lemma integral_pos_on_Ioc_id_gmolPdf {α lam τ β a b : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (ha : 0 ≤ a) (hab : a < b) :
    0 < ∫ x in Set.Ioc a b, x * gmolPdf α lam τ β x := by
  have hint : IntegrableOn (fun x : ℝ ↦ x * gmolPdf α lam τ β x) (Set.Ioc a b) := by
    have hI := intervalIntegrable_rpow_mul_gmolPdf (lam := lam) hα hτ hβ (by linarith : 0 ≤ b)
      (by norm_num : (-1 : ℝ) < 1)
    simp only [Real.rpow_one] at hI
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab.le)).1 hI).mono_set
      (Set.Ioc_subset_Ioc_left ha)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx_pos : 0 < x := ha.trans_lt hx.1
    exact mul_nonneg hx_pos.le (gmolPdf_nonneg hα hlam hτ hβ x)
  · have hsub : Set.Ioc a b ⊆
        Function.support (fun x : ℝ ↦ x * gmolPdf α lam τ β x) ∩ Set.Ioc a b := by
      intro x hx
      have hx_pos : 0 < x := ha.trans_lt hx.1
      exact ⟨(mul_pos hx_pos (gmolPdf_pos hα hlam hτ hβ hx_pos)).ne', hx⟩
    have hpos : 0 < volume (Set.Ioc a b) := by simp [hab]
    exact hpos.trans_le (measure_mono hsub)

/-- Strict positivity of `gmolLorenzCurve α lam τ β ν` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`,
`1 < τ`, `β > 0`, and `ν ∈ (0, 1)`. -/
theorem gmolLorenzCurve_pos {α lam τ β ν : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 1 < τ) (hβ : 0 < β) (hν : ν ∈ Set.Ioo 0 1) :
    0 < gmolLorenzCurve α lam τ β ν := by
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hq : 0 < (gmolMeasure α lam τ β).quantile ν :=
    quantile_gmolMeasure_pos hα hlam hτ_pos hβ hν
  have hnum :
      0 < ∫ x in (0 : ℝ)..(gmolMeasure α lam τ β).quantile ν, x * gmolPdf α lam τ β x := by
    rw [intervalIntegral.integral_of_le hq.le]
    exact integral_pos_on_Ioc_id_gmolPdf hα hlam hτ_pos hβ le_rfl hq
  have hden : 0 < ∫ x, x ∂gmolMeasure α lam τ β := by
    rw [integral_id_gmolMeasure_eq_Ioi hα hlam hτ_pos hβ]
    have hint : IntegrableOn (fun x : ℝ ↦ x * gmolPdf α lam τ β x) (Set.Ioi 0) := by
      simpa only [Real.rpow_one] using
        integrableOn_rpow_mul_gmolPdf_Ioi hα hτ_pos hβ (by norm_num) hτ
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (le_of_lt hx) (gmolPdf_nonneg hα hlam hτ_pos hβ x)
    · have hsub : Set.Ioi (0 : ℝ) ⊆
          Function.support (fun x : ℝ ↦ x * gmolPdf α lam τ β x) ∩ Set.Ioi 0 := fun x hx ↦
        ⟨(mul_pos hx (gmolPdf_pos hα hlam hτ_pos hβ hx)).ne', hx⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  rw [gmolLorenzCurve_def]
  exact div_pos hnum hden

/-- Strict upper bound `gmolLorenzCurve α lam τ β ν < 1` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`,
`1 < τ`, `β > 0`, and `ν ∈ (0, 1)`. -/
theorem gmolLorenzCurve_lt_one {α lam τ β ν : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 1 < τ) (hβ : 0 < β) (hν : ν ∈ Set.Ioo 0 1) :
    gmolLorenzCurve α lam τ β ν < 1 := by
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  set q : ℝ := (gmolMeasure α lam τ β).quantile ν
  have hq : 0 < q := quantile_gmolMeasure_pos hα hlam hτ_pos hβ hν
  have hint : IntegrableOn (fun x : ℝ ↦ x * gmolPdf α lam τ β x) (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_gmolPdf_Ioi hα hτ_pos hβ (by norm_num) hτ
  have hsplit : ∫ x in Set.Ioi (0 : ℝ), x * gmolPdf α lam τ β x =
      (∫ x in Set.Ioc 0 q, x * gmolPdf α lam τ β x) +
        ∫ x in Set.Ioi q, x * gmolPdf α lam τ β x := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hq.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hq.le))]
  have htail : 0 < ∫ x in Set.Ioi q, x * gmolPdf α lam τ β x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (hint.mono_set (Set.Ioi_subset_Ioi hq.le))).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := hq.trans hx
      exact mul_nonneg hx_pos.le (gmolPdf_nonneg hα hlam hτ_pos hβ x)
    · have hsub : Set.Ioi q ⊆
          Function.support (fun x : ℝ ↦ x * gmolPdf α lam τ β x) ∩ Set.Ioi q := by
        intro x hx
        have hx_pos : 0 < x := hq.trans hx
        exact ⟨(mul_pos hx_pos (gmolPdf_pos hα hlam hτ_pos hβ hx_pos)).ne', hx⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have hnum_lt : ∫ x in (0 : ℝ)..q, x * gmolPdf α lam τ β x < ∫ x, x ∂gmolMeasure α lam τ β := by
    rw [intervalIntegral.integral_of_le hq.le, integral_id_gmolMeasure_eq_Ioi hα hlam hτ_pos hβ,
      hsplit]
    linarith
  have hden_pos : 0 < ∫ x, x ∂gmolMeasure α lam τ β := by
    rw [integral_id_gmolMeasure_eq_Ioi hα hlam hτ_pos hβ, hsplit]
    linarith [integral_pos_on_Ioc_id_gmolPdf hα hlam hτ_pos hβ le_rfl hq, htail]
  rw [gmolLorenzCurve_def]
  exact (div_lt_one hden_pos).mpr hnum_lt

/-- Strict positivity of `gmolBonferroniCurve α lam τ β ν` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`,
`1 < τ`, `β > 0`, and `ν ∈ (0, 1)`. -/
theorem gmolBonferroniCurve_pos {α lam τ β ν : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 1 < τ) (hβ : 0 < β) (hν : ν ∈ Set.Ioo 0 1) :
    0 < gmolBonferroniCurve α lam τ β ν := by
  rw [gmolBonferroniCurve_def]
  exact div_pos (gmolLorenzCurve_pos hα hlam hτ hβ hν) hν.1

/-- Recovery relation `gmolBonferroniCurve α lam τ β ν * ν = gmolLorenzCurve α lam τ β ν`
for `ν ∈ (0, 1)`. -/
theorem gmolBonferroniCurve_mul {α lam τ β ν : ℝ} (hν : ν ∈ Set.Ioo 0 1) :
    gmolBonferroniCurve α lam τ β ν * ν = gmolLorenzCurve α lam τ β ν := by
  rw [gmolBonferroniCurve_def, div_mul_cancel₀ _ hν.1.ne']

/-- Incomplete-beta mixture expansion of `gmolLorenzCurve α lam τ β ν` for `α ∈ (0, 1]`,
`lam ∈ [0, 1]`, `1 < τ`, `β > 0`, and `ν ∈ (0, 1)`. -/
theorem gmolLorenzCurve_eq_incompleteMoment {α lam τ β ν : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 1 < τ) (hβ : 0 < β) (hν : ν ∈ Set.Ioo 0 1) :
    let q := (gmolMeasure α lam τ β).quantile ν
    gmolLorenzCurve α lam τ β ν =
      (τ * β * upperIncompleteBeta (τ - 1) 2 (β / (β + q)) +
        ∑' k : ℕ,
          gmolPhi α lam k *
            ((((k : ℝ) + 1) * τ) * β *
              upperIncompleteBeta (((k : ℝ) + 1) * τ - 1) 2 (β / (β + q)))) /
        (β / (τ - 1) + ∑' k : ℕ, gmolPhi α lam k * (β / (((k : ℝ) + 1) * τ - 1))) := by
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hq : 0 < (gmolMeasure α lam τ β).quantile ν :=
    quantile_gmolMeasure_pos hα hlam hτ_pos hβ hν
  have him := gmolIncompleteMoment (lam := lam) hα hτ_pos hβ hq (p := 1) (by norm_num)
  simp only [Real.rpow_one, one_add_one_eq_two] at him
  rw [gmolLorenzCurve_def, him, integral_id_gmolMeasure hα hlam hτ hβ]

end IncompleteMomentsAndInequality

/-! ### 3. Moment generating function, special-function bridges, and counterexamples -/

section MomentGeneratingFunction

/-- Integrability of `x ↦ Real.exp (t * x)` under `lomaxMeasure τ β` for `τ > 0`, `β > 0`, and
`t ≤ 0`. -/
theorem integrable_exp_mul_lomaxMeasure {τ β t : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (ht : t ≤ 0) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (lomaxMeasure τ β) := by
  rw [integrable_lomaxMeasure_iff hτ hβ]
  refine (integrable_lomaxPdf hτ hβ).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((measurable_lomaxPdf τ β).mul
      (measurable_const.mul measurable_id).exp).aestronglyMeasurable
  · rcases le_or_gt x 0 with hx | hx
    · simp [lomaxPdf_of_nonpos hx]
    · have hexp : Real.exp (t * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht hx.le)
      rw [smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg (lomaxPdf_nonneg hτ hβ x) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (lomaxPdf_nonneg hτ hβ x) hexp

/-- Half-line density integral representation and integrability of
`ProbabilityTheory.mgf id (lomaxMeasure τ β) t` for `τ > 0`, `β > 0`, and `t ≤ 0`. -/
theorem mgf_lomaxMeasure_eq_integral_Ioi {τ β t : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (ht : t ≤ 0) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (lomaxMeasure τ β) ∧
      ProbabilityTheory.mgf id (lomaxMeasure τ β) t =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (t * x) * lomaxPdf τ β x := by
  refine ⟨integrable_exp_mul_lomaxMeasure hτ hβ ht, ?_⟩
  change ∫ x, Real.exp (t * id x) ∂lomaxMeasure τ β = _
  rw [integral_lomaxMeasure_eq hτ hβ]
  simp only [id_eq, smul_eq_mul]
  exact (integral_Ioi_mul_eq_integral (fun _ hx ↦ lomaxPdf_of_nonpos hx)
    (fun x ↦ Real.exp (t * x))).symm

/-- Rescaled integral representation and integrability of
`ProbabilityTheory.mgf id (lomaxMeasure τ β) t` for `τ > 0`, `β > 0`, and `t ≤ 0`: `mgf =`
`τ * ∫ y in Set.Ioi 0, Real.exp (t * β * y) * (1 + y) ^ (-(τ + 1))`. -/
theorem mgf_lomaxMeasure_eq_scaled_integral {τ β t : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (ht : t ≤ 0) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (lomaxMeasure τ β) ∧
      ProbabilityTheory.mgf id (lomaxMeasure τ β) t =
        τ * ∫ y in Set.Ioi (0 : ℝ), Real.exp (t * β * y) * (1 + y) ^ (-(τ + 1)) := by
  refine ⟨integrable_exp_mul_lomaxMeasure hτ hβ ht, ?_⟩
  rw [(mgf_lomaxMeasure_eq_integral_Ioi hτ hβ ht).2]
  have hcomp := integral_comp_mul_left_Ioi' (fun x : ℝ ↦ Real.exp (t * x) * lomaxPdf τ β x) 0 hβ
  rw [mul_zero, smul_eq_mul] at hcomp
  rw [← hcomp, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  have h1y_pos : 0 < 1 + y := by linarith
  rw [lomaxPdf_of_pos (mul_pos hβ hy), show β + β * y = β * (1 + y) by ring,
    Real.mul_rpow hβ.le h1y_pos.le, Real.rpow_add_one hβ.ne' τ, Real.rpow_neg h1y_pos.le,
    show t * (β * y) = t * β * y by ring]
  field_simp [hβ.ne', (Real.rpow_pos_of_pos hβ τ).ne', (Real.rpow_pos_of_pos h1y_pos (τ + 1)).ne']

/-- Strict positivity of `ProbabilityTheory.mgf id (lomaxMeasure τ β) t` for `τ > 0`, `β > 0`, and
`t ≤ 0`. -/
theorem mgf_lomaxMeasure_pos {τ β t : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (ht : t ≤ 0) :
    0 < ProbabilityTheory.mgf id (lomaxMeasure τ β) t := by
  have : IsProbabilityMeasure (lomaxMeasure τ β) := isProbabilityMeasure_lomaxMeasure hτ hβ
  exact ProbabilityTheory.mgf_pos (integrable_exp_mul_lomaxMeasure hτ hβ ht)

private lemma mgf_lt_one_of_Ioi_pdf {f : ℝ → ℝ} {t : ℝ} (hnn : ∀ x, 0 ≤ f x)
    (hpos : ∀ x, 0 < x → 0 < f x) (hpdf_int : IntegrableOn f (Set.Ioi 0))
    (hpdf_one : ∫ x in Set.Ioi (0 : ℝ), f x = 1)
    (hexp_int : IntegrableOn (fun x : ℝ ↦ Real.exp (t * x) * f x) (Set.Ioi 0)) (ht : t < 0) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (t * x) * f x) < 1 := by
  have hdiff_int : IntegrableOn (fun x : ℝ ↦ (1 - Real.exp (t * x)) * f x) (Set.Ioi 0) := by
    have hsub := hpdf_int.sub hexp_int
    change IntegrableOn (fun x : ℝ ↦ f x - Real.exp (t * x) * f x) (Set.Ioi 0) at hsub
    simpa only [sub_mul, one_mul] using hsub
  have hdiff_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (t * x)) * f x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hdiff_int).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have htx : t * x < 0 := mul_neg_of_neg_of_pos ht hx
      exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr htx.le)) (hnn x)
    · have hsub : Set.Ioi (0 : ℝ) ⊆
          Function.support (fun x : ℝ ↦ (1 - Real.exp (t * x)) * f x) ∩ Set.Ioi 0 := fun x hx ↦
        ⟨(mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ht hx)))
          (hpos x hx)).ne', hx⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have heq : ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (t * x)) * f x =
      (∫ x in Set.Ioi (0 : ℝ), f x) - ∫ x in Set.Ioi (0 : ℝ), Real.exp (t * x) * f x := by
    simp_rw [sub_mul, one_mul]; exact integral_sub hpdf_int hexp_int
  linarith

/-- Strict upper bound `ProbabilityTheory.mgf id (lomaxMeasure τ β) t < 1` for `τ > 0`, `β > 0`,
and `t < 0`. -/
theorem mgf_lomaxMeasure_lt_one {τ β t : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (ht : t < 0) :
    ProbabilityTheory.mgf id (lomaxMeasure τ β) t < 1 := by
  have hint_exp : IntegrableOn (fun x : ℝ ↦ Real.exp (t * x) * lomaxPdf τ β x) (Set.Ioi 0) := by
    have hI := (integrable_lomaxMeasure_iff hτ hβ).mp (integrable_exp_mul_lomaxMeasure hτ hβ ht.le)
    change Integrable (fun x : ℝ ↦ lomaxPdf τ β x * Real.exp (t * x)) volume at hI
    simpa only [mul_comm] using hI.integrableOn
  have hone : ∫ x in Set.Ioi (0 : ℝ), lomaxPdf τ β x = 1 := by
    have hind : (Set.Ioi (0 : ℝ)).indicator (lomaxPdf τ β) = lomaxPdf τ β := by
      ext x
      by_cases hx : 0 < x
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx, lomaxPdf_of_nonpos (not_lt.mp hx)]
    rw [← integral_indicator measurableSet_Ioi, hind, integral_lomaxPdf_eq_one hτ hβ]
  rw [(mgf_lomaxMeasure_eq_integral_Ioi hτ hβ ht.le).2]
  exact mgf_lt_one_of_Ioi_pdf (lomaxPdf_nonneg hτ hβ) (fun _ hx ↦ lomaxPdf_pos hτ hβ hx)
    (integrable_lomaxPdf hτ hβ).integrableOn hone hint_exp ht

/-- Integrability of `x ↦ Real.exp (t * x)` under `gmolMeasure α lam τ β` for `α ∈ (0, 1]`,
`lam ∈ [0, 1]`, `τ > 0`, `β > 0`, and `t ≤ 0`. -/
theorem integrable_exp_mul_gmolMeasure {α lam τ β t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (ht : t ≤ 0) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (gmolMeasure α lam τ β) :=
  (integral_gmolMeasure_eq_add_tsum_gmolPhi hα hlam hτ hβ
    (integrable_exp_mul_lomaxMeasure hτ hβ ht)).1

/-- Exact mixture expansion of `ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t` in terms of
Lomax MGFs for `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, `β > 0`, and `t ≤ 0`. -/
theorem mgf_gmolMeasure_eq_add_tsum {α lam τ β t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (ht : t ≤ 0) :
    ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t =
      ProbabilityTheory.mgf id (lomaxMeasure τ β) t +
        ∑' k : ℕ,
          gmolPhi α lam k * ProbabilityTheory.mgf id (lomaxMeasure (((k : ℝ) + 1) * τ) β) t :=
  (integral_gmolMeasure_eq_add_tsum_gmolPhi hα hlam hτ hβ
    (integrable_exp_mul_lomaxMeasure hτ hβ ht)).2

/-- `gmolPhiSeries` form of `mgf_gmolMeasure_eq_add_tsum` on `1 / 2 < α ∨ lam = α`. -/
theorem mgf_gmolMeasure_eq_add_tsum_series {α lam τ β t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (h : 1 / 2 < α ∨ lam = α) (hτ : 0 < τ) (hβ : 0 < β)
    (ht : t ≤ 0) :
    ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t =
      ProbabilityTheory.mgf id (lomaxMeasure τ β) t +
        ∑' k : ℕ,
          gmolPhiSeries α lam k *
            ProbabilityTheory.mgf id (lomaxMeasure (((k : ℝ) + 1) * τ) β) t := by
  rw [mgf_gmolMeasure_eq_add_tsum hα hlam hτ hβ ht]
  exact congrArg (_ + ·) (tsum_congr fun k ↦ by rw [gmolPhiSeries_eq_gmolPhi hα h k])

/-- Strict positivity of `ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t` for `α ∈ (0, 1]`,
`lam ∈ [0, 1]`, `τ > 0`, `β > 0`, and `t ≤ 0`. -/
theorem mgf_gmolMeasure_pos {α lam τ β t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (ht : t ≤ 0) :
    0 < ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t := by
  have : IsProbabilityMeasure (gmolMeasure α lam τ β) :=
    isProbabilityMeasure_gmolMeasure hα hlam hτ hβ
  exact ProbabilityTheory.mgf_pos (integrable_exp_mul_gmolMeasure hα hlam hτ hβ ht)

/-- Strict upper bound `ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t < 1` for `α ∈ (0, 1]`,
`lam ∈ [0, 1]`, `τ > 0`, `β > 0`, and `t < 0`. -/
theorem mgf_gmolMeasure_lt_one {α lam τ β t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (ht : t < 0) :
    ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t < 1 := by
  have hint_exp :
      IntegrableOn (fun x : ℝ ↦ Real.exp (t * x) * gmolPdf α lam τ β x) (Set.Ioi 0) := by
    have hI := (integrable_gmolMeasure_iff hα hlam hτ hβ).mp
      (integrable_exp_mul_gmolMeasure hα hlam hτ hβ ht.le)
    change Integrable (fun x : ℝ ↦ gmolPdf α lam τ β x * Real.exp (t * x)) volume at hI
    simpa only [mul_comm] using hI.integrableOn
  have hmgf_eq : ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (t * x) * gmolPdf α lam τ β x := by
    change ∫ x, Real.exp (t * id x) ∂gmolMeasure α lam τ β = _
    rw [integral_gmolMeasure_eq hα hlam hτ hβ]
    simp only [id_eq, smul_eq_mul]
    exact (integral_Ioi_mul_eq_integral (fun _ hx ↦ gmolPdf_of_nonpos hx)
      (fun x ↦ Real.exp (t * x))).symm
  rw [hmgf_eq]
  exact mgf_lt_one_of_Ioi_pdf (gmolPdf_nonneg hα hlam hτ hβ)
    (fun _ hx ↦ gmolPdf_pos hα hlam hτ hβ hx) (integrableOn_gmolPdf_Ioi hα hlam hτ hβ)
    (integral_gmolPdf_Ioi_eq_one hα hlam hτ hβ) hint_exp ht

/-- Tricomi's confluent hypergeometric function `Ψ(a, γ; z)` on `ℝ`, defined via `Complex.kummerU`
as `(Complex.kummerU (a : ℂ) (γ : ℂ) (z : ℂ)).re`. -/
def tricomiPsi (a γ z : ℝ) : ℝ :=
  (Complex.kummerU (a : ℂ) (γ : ℂ) (z : ℂ)).re

/-- Definitional unfolding of `tricomiPsi`. -/
theorem tricomiPsi_def (a γ z : ℝ) :
    tricomiPsi a γ z = (Complex.kummerU (a : ℂ) (γ : ℂ) (z : ℂ)).re := by
  rfl

/-- Laplace-integral representation of `tricomiPsi`:
`tricomiPsi a γ z = (Real.Gamma a)⁻¹ *`
`∫ y in Set.Ioi 0, Real.exp (-z * y) * y ^ (a - 1) * (1 + y) ^ (γ - (a + 1))`. -/
theorem tricomiPsi_eq_integral (a γ z : ℝ) :
    tricomiPsi a γ z =
      (Real.Gamma a)⁻¹ *
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-z * y) * y ^ (a - 1) * (1 + y) ^ (γ - (a + 1)) := by
  let f : ℝ → ℝ := fun y ↦ Real.exp (-z * y) * y ^ (a - 1) * (1 + y) ^ (γ - (a + 1))
  have hcongr : EqOn
      (fun y : ℝ ↦
        Complex.exp (-(z : ℂ) * y) * (y : ℂ) ^ ((a : ℂ) - 1) *
          (1 + (y : ℂ)) ^ ((γ : ℂ) - (a : ℂ) - 1))
      (fun y : ℝ ↦ (f y : ℂ)) (Set.Ioi 0) := fun y (hy : 0 < y) ↦ by
    dsimp only [f]
    have h1 : Complex.exp (-(z : ℂ) * y) = ((Real.exp (-z * y) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp]
    have h2 : (y : ℂ) ^ ((a : ℂ) - 1) = ((y ^ (a - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hy.le]
    have h3 : (1 + (y : ℂ)) ^ ((γ : ℂ) - (a : ℂ) - 1) =
        (((1 + y) ^ (γ - (a + 1)) : ℝ) : ℂ) := by
      rw [show (1 : ℂ) + (y : ℂ) = ((1 + y : ℝ) : ℂ) by push_cast; rfl,
        show (γ : ℂ) - (a : ℂ) - 1 = ((γ - (a + 1) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow (by linarith : 0 ≤ 1 + y)]
    rw [h1, h2, h3, Complex.ofReal_mul, Complex.ofReal_mul]
  have hint : ∫ y in Set.Ioi (0 : ℝ), (f y : ℂ) = ↑(∫ y in Set.Ioi (0 : ℝ), f y) :=
    integral_ofReal
  rw [tricomiPsi_def, Complex.kummerU_def, setIntegral_congr_fun measurableSet_Ioi hcongr,
    hint, Complex.Gamma_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Repaired Tricomi confluent-integral representation and integrability of
`ProbabilityTheory.mgf id (lomaxMeasure τ β) t` for `τ > 0`, `β > 0`, and `t ≤ 0`, including the
factor `τ` omitted in the preprint. -/
theorem mgf_lomaxMeasure_eq_mul_tricomiPsi {τ β t : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (ht : t ≤ 0) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (lomaxMeasure τ β) ∧
      ProbabilityTheory.mgf id (lomaxMeasure τ β) t = τ * tricomiPsi 1 (1 - τ) (-β * t) := by
  refine ⟨integrable_exp_mul_lomaxMeasure hτ hβ ht, ?_⟩
  rw [(mgf_lomaxMeasure_eq_scaled_integral hτ hβ ht).2, tricomiPsi_eq_integral, Real.Gamma_one,
    inv_one, one_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [sub_self, Real.rpow_zero, mul_one, show 1 - τ - (1 + 1) = -(τ + 1) by ring,
    show -(-β * t) * y = t * β * y by ring]

/-- Upper incomplete Gamma representation of `ProbabilityTheory.mgf id (lomaxMeasure τ β) t` for
`τ > 0`, `β > 0`, and `t < 0`: `mgf id (lomaxMeasure τ β) t =`
`τ * exp (-β * t) * (-β * t) ^ τ * upperIncompleteGamma (-τ) (-β * t)`. -/
theorem mgf_lomaxMeasure_eq_upperIncompleteGamma {τ β t : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    (ht : t < 0) :
    ProbabilityTheory.mgf id (lomaxMeasure τ β) t =
      τ * Real.exp (-β * t) * (-β * t) ^ τ * Real.upperIncompleteGamma (-τ) (-β * t) := by
  set z : ℝ := -β * t
  have hz : 0 < z := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hβ) ht
  let g : ℝ → ℝ := fun w ↦ Real.exp (-z * (w - 1)) * w ^ (-(τ + 1))
  have hshift : ∫ y in Set.Ioi (0 : ℝ), Real.exp (t * β * y) * (1 + y) ^ (-(τ + 1)) =
      ∫ w in Set.Ioi (1 : ℝ), g w := by
    rw [← integral_Ioi_zero_comp_add_one g]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    dsimp [g, z]
    rw [add_sub_cancel_right, add_comm y 1, show t * β * y = -(-β * t) * y by ring]
  have hscaled : ∫ w in Set.Ioi (1 : ℝ), g w = Real.exp z * Real.scaledUpperGamma (-τ) z := by
    have heq : ∀ w ∈ Set.Ioi (1 : ℝ),
        g w = Real.exp z * (w ^ (-τ - 1) * Real.exp (-(z * w))) := fun w _ ↦ by
      dsimp [g]
      rw [show -z * (w - 1) = z + -(z * w) by ring, Real.exp_add, show -(τ + 1) = -τ - 1 by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      Real.integral_Ioi_one_rpow_mul_exp_neg_mul (-τ) hz]
  rw [(mgf_lomaxMeasure_eq_scaled_integral hτ hβ ht.le).2, hshift, hscaled,
    Real.scaledUpperGamma_def, neg_neg]
  change τ * (Real.exp z * (z ^ τ * Real.upperIncompleteGamma (-τ) z)) =
    τ * Real.exp z * z ^ τ * Real.upperIncompleteGamma (-τ) z
  ring

/-- Repaired Euler-reflection form of the Lomax MGF and non-vanishing denominator certificate
`Real.sin (Real.pi * τ) ≠ 0` for non-integer `τ > 0`, `β > 0`, and `t < 0`. -/
theorem mgf_lomaxMeasure_eq_reflection_upperIncompleteGamma {τ β t : ℝ} (hτ : 0 < τ)
    (hτ_nat : ∀ n : ℕ, τ ≠ (n : ℝ)) (hβ : 0 < β) (ht : t < 0) :
    Real.sin (Real.pi * τ) ≠ 0 ∧
      ProbabilityTheory.mgf id (lomaxMeasure τ β) t =
        -τ * Real.exp (-β * t) * (-β * t) ^ τ *
          (Real.pi / (Real.sin (Real.pi * τ) * Real.Gamma (τ + 1)) +
            Real.Gamma (-τ) - Real.upperIncompleteGamma (-τ) (-β * t)) := by
  have hsin_ne : Real.sin (Real.pi * τ) ≠ 0 := by
    intro h
    rcases Real.sin_eq_zero_iff.mp h with ⟨k, hk⟩
    have hτ_eq : τ = (k : ℝ) := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    lift k to ℕ using (by exact_mod_cast (hτ_eq ▸ hτ.le))
    exact hτ_nat k (by simpa using hτ_eq)
  refine ⟨hsin_ne, ?_⟩
  have href := Real.Gamma_mul_Gamma_one_sub (-τ)
  rw [show 1 - -τ = τ + 1 by ring, mul_neg (Real.pi), Real.sin_neg, div_neg] at href
  have hprod : Real.Gamma (-τ) * Real.Gamma (τ + 1) * Real.sin (Real.pi * τ) = -Real.pi := by
    rw [href, neg_mul, div_mul_cancel₀ _ hsin_ne]
  have hΓ_ne : Real.Gamma (τ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsum : Real.pi / (Real.sin (Real.pi * τ) * Real.Gamma (τ + 1)) + Real.Gamma (-τ) = 0 := by
    field_simp [hsin_ne, hΓ_ne]; linarith
  rw [hsum, zero_sub, mgf_lomaxMeasure_eq_upperIncompleteGamma hτ hβ ht]
  ring

/-- Exact real bridge between `Real.upperIncompleteGamma s z` and
`Complex.tricomiIncompleteGamma (s : ℂ) (z : ℂ)` for all non-pole `s : ℝ` (`s ∉ -ℕ`) and
`z > 0`: `Real.upperIncompleteGamma s z =`
`Real.Gamma s - Real.Gamma s * z ^ s * (tricomiIncompleteGamma s z).re`. -/
theorem upperIncompleteGamma_eq_gamma_sub_tricomi {s z : ℝ} (hs : ∀ n : ℕ, s ≠ -(n : ℝ))
    (hz : 0 < z) :
    Real.upperIncompleteGamma s z =
      Real.Gamma s -
        Real.Gamma s * z ^ s * (Complex.tricomiIncompleteGamma (s : ℂ) (z : ℂ)).re := by
  have hbase : ∀ {a : ℝ}, 0 < a →
      Real.upperIncompleteGamma a z =
        Real.Gamma a -
          Real.Gamma a * z ^ a * (Complex.tricomiIncompleteGamma (a : ℂ) (z : ℂ)).re := by
    intro a ha
    have htric := Complex.tricomiIncompleteGamma_eq_integral (by simpa using ha : 0 < (a : ℂ).re) z
    have hcongr : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
        (t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-((z : ℂ) * (t : ℂ))) =
          ((t ^ (a - 1) * Real.exp (-(z * t)) : ℝ) : ℂ) := by
      rw [Set.uIoc_of_le zero_le_one]
      filter_upwards with t ht
      rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow ht.1.le,
        ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_mul]
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_ofReal,
      Complex.Gamma_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at htric
    have hre : (Complex.tricomiIncompleteGamma (a : ℂ) (z : ℂ)).re =
        (Real.Gamma a)⁻¹ * ∫ t in (0 : ℝ)..1, t ^ (a - 1) * Real.exp (-(z * t)) := by
      rw [htric, Complex.ofReal_re]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u)) (a := 0) (b := 1) hz.ne'
    rw [mul_zero, mul_one, ← TauCeti.lowerIncompleteGamma_eq_integral hz.le] at hcomp
    have hcongr_real : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
        (z * t) ^ (a - 1) * Real.exp (-(z * t)) =
          z ^ (a - 1) * (t ^ (a - 1) * Real.exp (-(z * t))) := by
      rw [Set.uIoc_of_le zero_le_one]
      filter_upwards with t ht; rw [Real.mul_rpow hz.le ht.1.le]; ring
    rw [intervalIntegral.integral_congr_ae hcongr_real,
      intervalIntegral.integral_const_mul] at hcomp
    have hlower : z ^ a * ∫ t in (0 : ℝ)..1, t ^ (a - 1) * Real.exp (-(z * t)) =
        TauCeti.lowerIncompleteGamma a z := by
      have hz_pow : z ^ a = z * z ^ (a - 1) := by
        rw [← Real.rpow_one_add' hz.le (by linarith : (1 : ℝ) + (a - 1) ≠ 0),
          show (1 : ℝ) + (a - 1) = a by ring]
      rw [hz_pow, mul_assoc, hcomp, smul_eq_mul, mul_inv_cancel_left₀ hz.ne']
    rw [hre, mul_assoc, ← mul_assoc (z ^ a), mul_comm (z ^ a) (Real.Gamma a)⁻¹, mul_assoc,
      hlower, mul_inv_cancel_left₀ (Real.Gamma_pos_of_pos ha).ne',
      Real.upperIncompleteGamma_eq_gamma_sub ha z]
  obtain ⟨m, hm⟩ := exists_nat_gt (-s)
  induction m generalizing s with
  | zero => exact hbase (by rw [Nat.cast_zero] at hm; linarith)
  | succ m ih =>
    have hs1 : ∀ n : ℕ, s + 1 ≠ -(n : ℝ) := fun n h ↦ hs (n + 1) (by push_cast; linarith)
    have ihs := ih hs1 (by push_cast at hm; linarith)
    have hs_ne : s ≠ 0 := by simpa using hs 0
    have htric := Complex.tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one
      (s : ℂ) (z : ℂ)
    have htric_re : (Complex.tricomiIncompleteGamma (s : ℂ) (z : ℂ)).re =
        z * (Complex.tricomiIncompleteGamma ((s + 1 : ℝ) : ℂ) (z : ℂ)).re +
          Real.exp (-z) / Real.Gamma (s + 1) := by
      have hcast : Complex.tricomiIncompleteGamma (s : ℂ) (z : ℂ) =
          (z : ℂ) * Complex.tricomiIncompleteGamma ((s + 1 : ℝ) : ℂ) (z : ℂ) +
            ((Real.exp (-z) / Real.Gamma (s + 1) : ℝ) : ℂ) := by
        rw [htric, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
        push_cast [← Complex.Gamma_ofReal]; rfl
      rw [hcast, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    have hΓs_ne : Real.Gamma s ≠ 0 := Real.Gamma_ne_zero hs
    have hΓ1_ne : Real.Gamma (s + 1) ≠ 0 := Real.Gamma_ne_zero hs1
    rw [htric_re]
    have hcalc : Real.Gamma s -
        Real.Gamma s * z ^ s *
          (z * (Complex.tricomiIncompleteGamma ((s + 1 : ℝ) : ℂ) (z : ℂ)).re +
            Real.exp (-z) / Real.Gamma (s + 1)) =
        s⁻¹ * (Real.Gamma (s + 1) - Real.Gamma (s + 1) * z ^ (s + 1) *
            (Complex.tricomiIncompleteGamma ((s + 1 : ℝ) : ℂ) (z : ℂ)).re -
          z ^ s * Real.exp (-z)) := by
      rw [Real.rpow_add_one hz.ne' s, Real.Gamma_add_one hs_ne]; field_simp; ring
    rw [hcalc, ← ihs, Real.upperIncompleteGamma_add_one_of_pos_right s hz,
      add_sub_cancel_right, inv_mul_cancel_left₀ hs_ne]

/-- Repaired `Real.kummerM` confluent hypergeometric representation of the Lomax MGF for
non-integer `τ > 0`, `β > 0`, and `t < 0`:
`mgf id (lomaxMeasure τ β) t = Real.kummerM 1 (1 - τ) (-β * t) +`
`τ * Real.Gamma (-τ) * (-β * t) ^ τ * Real.exp (-β * t)`. -/
theorem mgf_lomaxMeasure_eq_kummerM {τ β t : ℝ} (hτ : 0 < τ) (hτ_nat : ∀ n : ℕ, τ ≠ (n : ℝ))
    (hβ : 0 < β) (ht : t < 0) :
    ProbabilityTheory.mgf id (lomaxMeasure τ β) t =
      Real.kummerM 1 (1 - τ) (-β * t) + τ * Real.Gamma (-τ) * (-β * t) ^ τ * Real.exp (-β * t) := by
  set z : ℝ := -β * t
  have hz : 0 < z := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hβ) ht
  have hbridge :=
    upperIncompleteGamma_eq_gamma_sub_tricomi (s := -τ) (fun n h ↦ hτ_nat n (by linarith)) hz
  have htric_re : (Complex.tricomiIncompleteGamma ((-τ : ℝ) : ℂ) (z : ℂ)).re =
      Real.exp (-z) * (Complex.regularizedHGFun {1} {1 - (τ : ℂ)} (z : ℂ)).re := by
    rw [Complex.tricomiIncompleteGamma_def, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.ofReal_neg, show -(τ : ℂ) + 1 = 1 - (τ : ℂ) by ring, Complex.re_ofReal_mul]
  have hbC : ∀ n : ℕ, (1 - (τ : ℂ)) + n ≠ 0 := fun n h ↦ by
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.natCast_re, Complex.zero_re] at hre
    exact hτ_nat (n + 1) (by push_cast; linarith)
  have hkummer : Real.kummerM 1 (1 - τ) z =
      Real.Gamma (1 - τ) * (Complex.regularizedHGFun {1} {1 - (τ : ℂ)} (z : ℂ)).re := by
    rw [Real.kummerM_def, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.kummerM_eq_Gamma_mul_regularizedHGFun 1 hbC (z : ℂ),
      show Complex.Gamma (1 - (τ : ℂ)) = ((Real.Gamma (1 - τ) : ℝ) : ℂ) from by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.Gamma_ofReal],
      Complex.re_ofReal_mul]
  have hΓ_rec : Real.Gamma (1 - τ) = -τ * Real.Gamma (-τ) := by
    simpa only [show -τ + 1 = 1 - τ by ring] using Real.Gamma_add_one (neg_ne_zero.mpr hτ.ne')
  have hzpow_cancel : z ^ τ * z ^ (-τ) = 1 := by
    rw [← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero]
  have hexp_cancel : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [mgf_lomaxMeasure_eq_upperIncompleteGamma hτ hβ ht]
  change τ * Real.exp z * z ^ τ * Real.upperIncompleteGamma (-τ) z =
    Real.kummerM 1 (1 - τ) z + τ * Real.Gamma (-τ) * z ^ τ * Real.exp z
  rw [hbridge, htric_re]
  calc
    τ * Real.exp z * z ^ τ *
        (Real.Gamma (-τ) -
          Real.Gamma (-τ) * z ^ (-τ) *
            (Real.exp (-z) * (Complex.regularizedHGFun {1} {1 - (τ : ℂ)} (z : ℂ)).re))
      = (-τ * Real.Gamma (-τ)) * (z ^ τ * z ^ (-τ)) * (Real.exp z * Real.exp (-z)) *
            (Complex.regularizedHGFun {1} {1 - (τ : ℂ)} (z : ℂ)).re +
          τ * Real.Gamma (-τ) * z ^ τ * Real.exp z := by ring
    _ = Real.kummerM 1 (1 - τ) z + τ * Real.Gamma (-τ) * z ^ τ * Real.exp z := by
        rw [hzpow_cancel, hexp_cancel, ← hΓ_rec, mul_one, mul_one, ← hkummer]

/-- Repaired upper incomplete Gamma mixture expansion of
`ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`,
`β > 0`, and `t < 0`. -/
theorem mgf_gmolMeasure_eq_upperIncompleteGamma_tsum {α lam τ β t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (ht : t < 0) :
    ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t =
      τ * Real.exp (-β * t) * (-β * t) ^ τ * Real.upperIncompleteGamma (-τ) (-β * t) +
        ∑' k : ℕ,
          gmolPhi α lam k *
            ((((k : ℝ) + 1) * τ) * Real.exp (-β * t) * (-β * t) ^ (((k : ℝ) + 1) * τ) *
              Real.upperIncompleteGamma (-(((k : ℝ) + 1) * τ)) (-β * t)) := by
  rw [mgf_gmolMeasure_eq_add_tsum hα hlam hτ hβ ht.le,
    mgf_lomaxMeasure_eq_upperIncompleteGamma hτ hβ ht]
  exact congrArg (_ + ·) (tsum_congr fun k ↦ by
    rw [mgf_lomaxMeasure_eq_upperIncompleteGamma (mul_pos (by positivity) hτ) hβ ht])

/-- Repaired `Real.kummerM` mixture expansion of
`ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`
with `∀ k n : ℕ, (k + 1) * τ ≠ n`, `β > 0`, and `t < 0`. -/
theorem mgf_gmolMeasure_eq_kummerM_tsum {α lam τ β t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ)
    (hτ_irr : ∀ k n : ℕ, ((k : ℝ) + 1) * τ ≠ (n : ℝ)) (hβ : 0 < β) (ht : t < 0) :
    ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t =
      (Real.kummerM 1 (1 - τ) (-β * t) +
          τ * Real.Gamma (-τ) * (-β * t) ^ τ * Real.exp (-β * t)) +
        ∑' k : ℕ,
          gmolPhi α lam k *
            (Real.kummerM 1 (1 - ((k : ℝ) + 1) * τ) (-β * t) +
              (((k : ℝ) + 1) * τ) * Real.Gamma (-(((k : ℝ) + 1) * τ)) *
                (-β * t) ^ (((k : ℝ) + 1) * τ) * Real.exp (-β * t)) := by
  have hτ_nat : ∀ n : ℕ, τ ≠ (n : ℝ) := fun n ↦ by simpa using hτ_irr 0 n
  rw [mgf_gmolMeasure_eq_add_tsum hα hlam hτ hβ ht.le,
    mgf_lomaxMeasure_eq_kummerM hτ hτ_nat hβ ht]
  exact congrArg (_ + ·) (tsum_congr fun k ↦ by
    rw [mgf_lomaxMeasure_eq_kummerM (mul_pos (by positivity) hτ) (hτ_irr k) hβ ht])

/-- `gmolPhiSeries` form of `mgf_gmolMeasure_eq_kummerM_tsum` on `1 / 2 < α ∨ lam = α`. -/
theorem mgf_gmolMeasure_eq_kummerM_tsum_series {α lam τ β t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (h : 1 / 2 < α ∨ lam = α) (hτ : 0 < τ)
    (hτ_irr : ∀ k n : ℕ, ((k : ℝ) + 1) * τ ≠ (n : ℝ)) (hβ : 0 < β) (ht : t < 0) :
    ProbabilityTheory.mgf id (gmolMeasure α lam τ β) t =
      (Real.kummerM 1 (1 - τ) (-β * t) +
          τ * Real.Gamma (-τ) * (-β * t) ^ τ * Real.exp (-β * t)) +
        ∑' k : ℕ,
          gmolPhiSeries α lam k *
            (Real.kummerM 1 (1 - ((k : ℝ) + 1) * τ) (-β * t) +
              (((k : ℝ) + 1) * τ) * Real.Gamma (-(((k : ℝ) + 1) * τ)) *
                (-β * t) ^ (((k : ℝ) + 1) * τ) * Real.exp (-β * t)) := by
  rw [mgf_gmolMeasure_eq_kummerM_tsum hα hlam hτ hτ_irr hβ ht]
  exact congrArg (_ + ·) (tsum_congr fun k ↦ by rw [gmolPhiSeries_eq_gmolPhi hα h k])

/-- Repaired `Real.kummerM` formula for Tricomi's `Ψ(1, 1 - τ; z)` with non-integer `τ > 0` and
`z > 0`:
`tricomiPsi 1 (1 - τ) z = τ⁻¹ * Real.kummerM 1 (1 - τ) z + Γ(-τ) * z ^ τ * exp z`. -/
theorem tricomiPsi_one_sub_eq_kummerM {τ z : ℝ} (hτ : 0 < τ) (hτ_nat : ∀ n : ℕ, τ ≠ (n : ℝ))
    (hz : 0 < z) :
    tricomiPsi 1 (1 - τ) z =
      τ⁻¹ * Real.kummerM 1 (1 - τ) z + Real.Gamma (-τ) * z ^ τ * Real.exp z := by
  have h1 := (mgf_lomaxMeasure_eq_mul_tricomiPsi hτ zero_lt_one (neg_nonpos.mpr hz.le)).2
  have h2 := mgf_lomaxMeasure_eq_kummerM hτ hτ_nat zero_lt_one (neg_lt_zero.mpr hz)
  rw [show -(1 : ℝ) * (-z) = z by ring] at h1 h2
  have heq : τ * tricomiPsi 1 (1 - τ) z =
      Real.kummerM 1 (1 - τ) z + τ * Real.Gamma (-τ) * z ^ τ * Real.exp z :=
    h1.symm.trans h2
  calc
    tricomiPsi 1 (1 - τ) z = τ⁻¹ * (τ * tricomiPsi 1 (1 - τ) z) := by
      rw [inv_mul_cancel_left₀ hτ.ne']
    _ = τ⁻¹ * Real.kummerM 1 (1 - τ) z + Real.Gamma (-τ) * z ^ τ * Real.exp z := by
      rw [heq]; field_simp [hτ.ne']

/-! ### Source-discrepancy counterexamples and intended-domain non-vacuity witness -/

private lemma one_le_kummerM {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 ≤ Real.kummerM a b 1 := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast (by positivity : b + n ≠ 0)
  have hev : ∀ (m : ℕ) (x : ℝ), (((ascPochhammer ℝ m).eval x : ℝ) : ℂ) =
      (ascPochhammer ℂ m).eval (x : ℂ) := fun m x ↦ by
    induction m with | zero => simp | succ k ih => simp [ascPochhammer_succ_eval, ih]
  have hre : HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval b * (n ! : ℝ))) (Real.kummerM a b 1) := by
    rw [Real.kummerM_def, Complex.ofReal_one]
    refine (Complex.hasSum_re (Complex.hasSum_kummerM (a : ℂ) hbC 1)).congr_fun fun n ↦ ?_
    simp [← hev, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  have hnn : ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 0 ≤ (ascPochhammer ℝ n).eval x := fun x hx n ↦ by
    induction n with
    | zero => simp
    | succ k ih => simpa [ascPochhammer_succ_eval] using mul_nonneg ih (by positivity)
  simpa [← hre.tsum_eq] using hre.summable.le_tsum 0 fun k _ ↦
    div_nonneg (hnn a ha.le k) (mul_nonneg (hnn b hb.le k) (Nat.cast_nonneg _))

/-- Literal printed Tricomi confluent expansion from the source display, using `Γ(1 - γ)` in place
of `Γ(γ - 1)` in the second numerator and omitting the `z ^ (1 - γ)` factor. -/
def tricomiPsiPrinted (a γ z : ℝ) : ℝ :=
  Real.Gamma (1 - γ) / Real.Gamma (1 + a - γ) * Real.kummerM a γ z +
    Real.Gamma (1 - γ) / Real.Gamma a * Real.kummerM (1 + a - γ) (2 - γ) z

/-- Definitional unfolding of `tricomiPsiPrinted`. -/
theorem tricomiPsiPrinted_def (a γ z : ℝ) :
    tricomiPsiPrinted a γ z =
      Real.Gamma (1 - γ) / Real.Gamma (1 + a - γ) * Real.kummerM a γ z +
        Real.Gamma (1 - γ) / Real.Gamma a * Real.kummerM (1 + a - γ) (2 - γ) z := by rfl

/-- Concrete counterexample at `(a, γ, z) = (1, 1 / 2, 1)`: `tricomiPsiPrinted` strictly exceeds
`2`, whereas `tricomiPsi 1 (1 / 2) 1 = 2 * mgf id (lomaxMeasure (1 / 2) 1) (-1) < 2`. -/
theorem tricomiPsi_printed_gt_two :
    2 < tricomiPsiPrinted 1 (1 / 2) 1 ∧ tricomiPsi 1 (1 / 2) 1 < 2 ∧
      tricomiPsiPrinted 1 (1 / 2) 1 ≠ tricomiPsi 1 (1 / 2) 1 := by
  have hk1 := one_le_kummerM one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hk2 := one_le_kummerM (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 3 / 2)
  have hΓ_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hΓ_32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hpr_gt : 2 < tricomiPsiPrinted 1 (1 / 2) 1 := by
    rw [tricomiPsiPrinted_def]
    norm_num [Real.Gamma_one, Real.Gamma_one_half_eq, hΓ_32]
    rw [div_mul_cancel_right₀ hΓ_pos.ne']
    nlinarith
  have htric := (mgf_lomaxMeasure_eq_mul_tricomiPsi (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
    (by norm_num : (-1 : ℝ) ≤ 0)).2
  have hlt := mgf_lomaxMeasure_lt_one (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
    (by norm_num : (-1 : ℝ) < 0)
  norm_num at htric
  have htric_lt : tricomiPsi 1 (1 / 2) 1 < 2 := by linarith
  exact ⟨hpr_gt, htric_lt, ne_of_gt (htric_lt.trans hpr_gt)⟩

/-- Literal printed Lomax Kummer MGF expression from the source display, omitting the power and
Gamma coefficients on `exp (-β * t)` and inserting a spurious `τ⁻¹` factor in front of `₁F₁`. -/
def lomaxMgfKummerPrinted (τ β t : ℝ) : ℝ :=
  τ⁻¹ * Real.kummerM 1 (1 - τ) (-β * t) + Real.exp (-β * t)

/-- Definitional unfolding of `lomaxMgfKummerPrinted`. -/
theorem lomaxMgfKummerPrinted_def (τ β t : ℝ) :
    lomaxMgfKummerPrinted τ β t =
      τ⁻¹ * Real.kummerM 1 (1 - τ) (-β * t) + Real.exp (-β * t) := by rfl

/-- Concrete counterexample at `(τ, β, t) = (1 / 2, 1, -1)`: `lomaxMgfKummerPrinted` strictly
exceeds `1` (while `ProbabilityTheory.mgf id (lomaxMeasure (1 / 2) 1) (-1) < 1`), showing the
printed Kummer formula disagrees with the Lomax MGF. -/
theorem lomax_kummer_printed_gt_one :
    1 < lomaxMgfKummerPrinted (1 / 2) 1 (-1) ∧
      ProbabilityTheory.mgf id (lomaxMeasure (1 / 2) 1) (-1) < 1 ∧
      lomaxMgfKummerPrinted (1 / 2) 1 (-1) ≠
        ProbabilityTheory.mgf id (lomaxMeasure (1 / 2) 1) (-1) := by
  have hk := one_le_kummerM one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hexp_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hpr_gt : 1 < lomaxMgfKummerPrinted (1 / 2) 1 (-1) := by
    rw [lomaxMgfKummerPrinted_def]
    norm_num at hk ⊢
    linarith
  have hmgf_lt := mgf_lomaxMeasure_lt_one (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
    (by norm_num : (-1 : ℝ) < 0)
  exact ⟨hpr_gt, hmgf_lt, ne_of_gt (hmgf_lt.trans hpr_gt)⟩

/-- Literal printed GMOL Kummer MGF expression from the source display, inheriting
`lomaxMgfKummerPrinted` and leaving the second `+ exp (-β * t)` ungrouped outside `∑' k`. -/
def gmolMgfKummerPrinted (α lam τ β t : ℝ) : ℝ :=
  lomaxMgfKummerPrinted τ β t +
    (∑' k : ℕ, gmolPhi α lam k * (((k : ℝ) + 1) * τ)⁻¹ *
      Real.kummerM 1 (1 - ((k : ℝ) + 1) * τ) (-β * t)) +
    Real.exp (-β * t)

/-- Definitional unfolding of `gmolMgfKummerPrinted`. -/
theorem gmolMgfKummerPrinted_def (α lam τ β t : ℝ) :
    gmolMgfKummerPrinted α lam τ β t =
      lomaxMgfKummerPrinted τ β t +
        (∑' k : ℕ, gmolPhi α lam k * (((k : ℝ) + 1) * τ)⁻¹ *
          Real.kummerM 1 (1 - ((k : ℝ) + 1) * τ) (-β * t)) +
        Real.exp (-β * t) := by rfl

/-- Concrete counterexample at `(α, lam, τ, β, t) = (1, 1, 1 / 2, 1, -1)`:
`1 < gmolMgfKummerPrinted` while `ProbabilityTheory.mgf id (gmolMeasure 1 1 (1 / 2) 1) (-1) < 1`. -/
theorem gmol_mgf_kummer_printed_gt_one :
    1 < gmolMgfKummerPrinted 1 1 (1 / 2) 1 (-1) ∧
      ProbabilityTheory.mgf id (gmolMeasure 1 1 (1 / 2) 1) (-1) < 1 ∧
      gmolMgfKummerPrinted 1 1 (1 / 2) 1 (-1) ≠
        ProbabilityTheory.mgf id (gmolMeasure 1 1 (1 / 2) 1) (-1) := by
  have hpr_gt : 1 < gmolMgfKummerPrinted 1 1 (1 / 2) 1 (-1) := by
    rw [gmolMgfKummerPrinted_def]
    simp only [gmolPhi_self, zero_mul, tsum_zero, add_zero]
    exact lt_add_of_lt_of_pos lomax_kummer_printed_gt_one.1 (Real.exp_pos _)
  have hmgf_lt := mgf_gmolMeasure_lt_one ⟨zero_lt_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one (by norm_num : (-1 : ℝ) < 0)
  exact ⟨hpr_gt, hmgf_lt, ne_of_gt (hmgf_lt.trans hpr_gt)⟩

/-- Literal printed Lomax upper-incomplete-Gamma reflection formula from the source display,
printing `π * (π * τ) / Γ(τ + 1)` in place of `π / (sin (π * τ) * Γ(τ + 1))`. -/
def lomaxMgfReflectionPrinted (τ β t : ℝ) : ℝ :=
  -τ * Real.exp (-β * t) * (-β * t) ^ τ *
    (Real.pi * (Real.pi * τ) / Real.Gamma (τ + 1) +
      Real.Gamma (-τ) - Real.upperIncompleteGamma (-τ) (-β * t))

/-- Definitional unfolding of `lomaxMgfReflectionPrinted`. -/
theorem lomaxMgfReflectionPrinted_def (τ β t : ℝ) :
    lomaxMgfReflectionPrinted τ β t =
      -τ * Real.exp (-β * t) * (-β * t) ^ τ *
        (Real.pi * (Real.pi * τ) / Real.Gamma (τ + 1) +
          Real.Gamma (-τ) - Real.upperIncompleteGamma (-τ) (-β * t)) := by rfl

/-- Concrete counterexample at `(τ, β, t) = (1 / 2, 1, -1)`: `lomaxMgfReflectionPrinted` is
strictly negative while `ProbabilityTheory.mgf id (lomaxMeasure (1 / 2) 1) (-1)` is strictly
positive. -/
theorem lomax_reflection_printed_neg :
    lomaxMgfReflectionPrinted (1 / 2) 1 (-1) < 0 ∧
      0 < ProbabilityTheory.mgf id (lomaxMeasure (1 / 2) 1) (-1) ∧
      lomaxMgfReflectionPrinted (1 / 2) 1 (-1) ≠
        ProbabilityTheory.mgf id (lomaxMeasure (1 / 2) 1) (-1) := by
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  have hmgf_pos := mgf_lomaxMeasure_pos hτ zero_lt_one (by norm_num : (-1 : ℝ) ≤ 0)
  have hmgf_eq :=
    mgf_lomaxMeasure_eq_upperIncompleteGamma hτ zero_lt_one (by norm_num : (-1 : ℝ) < 0)
  simp only [neg_mul, one_mul, neg_neg, Real.one_rpow, mul_one] at hmgf_eq
  have hΓ32 : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hΓneg : Real.Gamma (-(1 / 2 : ℝ)) = -2 * √Real.pi := by
    have h := Real.Gamma_add_one (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
    rw [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
    linarith
  have hsqrt_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_sq :
      Real.pi * (Real.pi * (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * √Real.pi) = Real.pi * √Real.pi := by
    have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    calc
      Real.pi * (Real.pi * (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * √Real.pi)
        = (Real.pi * (√Real.pi * √Real.pi) * (1 / 2)) / ((1 / 2) * √Real.pi) := by rw [hsq]; ring
      _ = Real.pi * √Real.pi := by field_simp [hsqrt_pos.ne']
  have hrew : lomaxMgfReflectionPrinted (1 / 2) 1 (-1) =
      Real.exp 1 * √Real.pi * (1 - Real.pi / 2) +
        ProbabilityTheory.mgf id (lomaxMeasure (1 / 2) 1) (-1) := by
    rw [lomaxMgfReflectionPrinted_def]
    simp only [neg_mul, one_mul, neg_neg, Real.one_rpow, mul_one]
    rw [hΓ32, hΓneg, hpi_sq, hmgf_eq]; ring
  have hsqrt_gt : (3 / 2 : ℝ) < √Real.pi :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have hpi_neg : 1 - Real.pi / 2 < -(1 / 2 : ℝ) := by linarith [Real.pi_gt_three]
  have hprod_pos : (3 : ℝ) < Real.exp 1 * √Real.pi := by nlinarith
  have hprod_lt : Real.exp 1 * √Real.pi * (1 - Real.pi / 2) < -3 / 2 := by nlinarith
  have hmgf_lt := mgf_lomaxMeasure_lt_one hτ zero_lt_one (by norm_num : (-1 : ℝ) < 0)
  have hneg : lomaxMgfReflectionPrinted (1 / 2) 1 (-1) < 0 := by linarith
  exact ⟨hneg, hmgf_pos, ne_of_lt (hneg.trans hmgf_pos)⟩

/-- Concrete witness at `(τ, β, t) = (1 / 2, 1, -1)` showing the `tricomiPsi` formula printed
without the prefactor `τ` equals `2 * mgf ≠ mgf`. -/
theorem lomax_tricomi_printed_ne_mgf :
    tricomiPsi 1 (1 - 1 / 2) (-1 * (-1)) =
        2 * ProbabilityTheory.mgf id (lomaxMeasure (1 / 2) 1) (-1) ∧
      tricomiPsi 1 (1 - 1 / 2) (-1 * (-1)) ≠
        ProbabilityTheory.mgf id (lomaxMeasure (1 / 2) 1) (-1) := by
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  have hmgf_pos := mgf_lomaxMeasure_pos hτ zero_lt_one (by norm_num : (-1 : ℝ) ≤ 0)
  have htric :=
    (mgf_lomaxMeasure_eq_mul_tricomiPsi hτ zero_lt_one (by norm_num : (-1 : ℝ) ≤ 0)).2
  have heq : tricomiPsi 1 (1 - 1 / 2) (-1 * (-1)) =
      2 * ProbabilityTheory.mgf id (lomaxMeasure (1 / 2) 1) (-1) := by linarith
  exact ⟨heq, by linarith⟩

/-- Joint intended-domain non-vacuity witness at the non-degenerate irrational-shape parameter
vector `(α, lam, τ, β) = (3 / 5, 1 / 5, √2, 4 / 5)` (`p = 1`, `s = 1`, `ν = 1 / 2`, `t = -1`):
simultaneously witnesses finite GMOL mean (`1 < √2`), raw moment expansion via both `gmolPhi` and
`gmolPhiSeries`, Lomax incomplete moment at `s = 1`, strict `(0, 1)` bounds for `gmolLorenzCurve`
and positivity of `gmolBonferroniCurve`, GMOL MGF expansion and `(0, 1)` bounds, and both the Lomax
and GMOL `Real.kummerM` MGF representations across all shifted shapes `(k + 1) * √2 ∉ ℕ`. -/
theorem gmol_moments_nonvacuity :
    (3 / 5 : ℝ) ∈ Set.Ioc (1 / 2) 1 ∧
      (1 / 5 : ℝ) ∈ Set.Icc 0 1 ∧
      1 < √2 ∧
      (∀ k n : ℕ, ((k : ℝ) + 1) * √2 ≠ (n : ℝ)) ∧
      (∫ x, x ∂gmolMeasure (3 / 5) (1 / 5) (√2) (4 / 5) =
        (4 / 5) / (√2 - 1) +
          ∑' k : ℕ, gmolPhi (3 / 5) (1 / 5) k * ((4 / 5) / (((k : ℝ) + 1) * √2 - 1))) ∧
      (∫ x in (0 : ℝ)..1, x ^ (1 : ℝ) * lomaxPdf (√2) (4 / 5) x =
        √2 * (4 / 5) ^ (1 : ℝ) * upperIncompleteBeta (√2 - 1) 2 ((4 / 5) / (4 / 5 + 1))) ∧
      0 < gmolLorenzCurve (3 / 5) (1 / 5) (√2) (4 / 5) (1 / 2) ∧
      gmolLorenzCurve (3 / 5) (1 / 5) (√2) (4 / 5) (1 / 2) < 1 ∧
      0 < gmolBonferroniCurve (3 / 5) (1 / 5) (√2) (4 / 5) (1 / 2) ∧
      0 < ProbabilityTheory.mgf id (gmolMeasure (3 / 5) (1 / 5) (√2) (4 / 5)) (-1) ∧
      ProbabilityTheory.mgf id (gmolMeasure (3 / 5) (1 / 5) (√2) (4 / 5)) (-1) < 1 ∧
      ProbabilityTheory.mgf id (gmolMeasure (3 / 5) (1 / 5) (√2) (4 / 5)) (-1) =
        (Real.kummerM 1 (1 - √2) (-(4 / 5 : ℝ) * (-1)) +
            √2 * Real.Gamma (-√2) * (-(4 / 5 : ℝ) * (-1)) ^ √2 *
              Real.exp (-(4 / 5 : ℝ) * (-1))) +
          ∑' k : ℕ,
            gmolPhi (3 / 5) (1 / 5) k *
              (Real.kummerM 1 (1 - ((k : ℝ) + 1) * √2) (-(4 / 5 : ℝ) * (-1)) +
                (((k : ℝ) + 1) * √2) * Real.Gamma (-(((k : ℝ) + 1) * √2)) *
                  (-(4 / 5 : ℝ) * (-1)) ^ (((k : ℝ) + 1) * √2) *
                  Real.exp (-(4 / 5 : ℝ) * (-1))) := by
  have hα_half : (3 / 5 : ℝ) ∈ Set.Ioc (1 / 2) 1 := ⟨by norm_num, by norm_num⟩
  have hα : (3 / 5 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hlam : (1 / 5 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hτ_gt : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hτ : (0 : ℝ) < √2 := zero_lt_one.trans hτ_gt
  have hβ : (0 : ℝ) < 4 / 5 := by norm_num
  have hν : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have ht : (-1 : ℝ) < 0 := by norm_num
  have hτ_irr : ∀ k n : ℕ, ((k : ℝ) + 1) * √2 ≠ (n : ℝ) := by
    intro k n h
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hq : (((n : ℚ) / ((k : ℚ) + 1) : ℚ) : ℝ) = √2 := by
      push_cast; exact (div_eq_iff hk_ne).mpr (by linarith)
    exact irrational_sqrt_two ⟨(n : ℚ) / ((k : ℚ) + 1), hq⟩
  refine ⟨hα_half, hlam, hτ_gt, hτ_irr,
    integral_id_gmolMeasure hα hlam hτ_gt hβ, ?_,
    gmolLorenzCurve_pos hα hlam hτ_gt hβ hν,
    gmolLorenzCurve_lt_one hα hlam hτ_gt hβ hν,
    gmolBonferroniCurve_pos hα hlam hτ_gt hβ hν,
    mgf_gmolMeasure_pos hα hlam hτ hβ ht.le,
    mgf_gmolMeasure_lt_one hα hlam hτ hβ ht,
    mgf_gmolMeasure_eq_kummerM_tsum hα hlam hτ hτ_irr hβ ht⟩
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
    (lomaxIncompleteMoment (τ := √2) hβ zero_lt_one (p := 1) (by norm_num)).2

end MomentGeneratingFunction

end Papers.arxiv_2510_13605
