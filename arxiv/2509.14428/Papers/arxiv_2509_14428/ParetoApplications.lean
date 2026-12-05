module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haolin Zou, Heyuan Yao, Victor H. de la Peña,
   "A Scalable Formula for the Moments of a Family of Self-Normalized Statistics",
   arXiv:2509.14428 (v1), https://arxiv.org/abs/2509.14428v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2509_14428.GiniMoments

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.PDF

/-!
# Sample Gini Moments and Debiasing Estimators for Pareto Distributions

This file formalizes the Pareto distribution application and finite-sample Gini debiasing
methodology from Section 3.1.2 and Section 3.1.3 of Haolin Zou, Heyuan Yao, and Victor H. de la
Peña, *A Scalable Formula for the Moments of a Family of Self-Normalized Statistics*
(`arXiv:2509.14428v1`), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2509_14428.paretoMeasure_map_const_mul`,
  `Papers.arxiv_2509_14428.gmd_paretoMeasure_one`, `Papers.arxiv_2509_14428.gmd_paretoMeasure`,
  `Papers.arxiv_2509_14428.popGini_paretoMeasure`: scale covariance and population GMD/Gini.
* `Papers.arxiv_2509_14428.laplaceTransform_paretoMeasure_one_eq_scaledUpperGamma`,
  `Papers.arxiv_2509_14428.laplaceTransform_paretoMeasure_one`,
  `Papers.arxiv_2509_14428.paretoTiltedPDFReal`,
  `Papers.arxiv_2509_14428.expTilt_paretoMeasure_one_eq_withDensity`: Laplace transform and
  tilted density.
* `Papers.arxiv_2509_14428.expectation_sampleGini_paretoMeasure_one`,
  `Papers.arxiv_2509_14428.expectation_sampleGini_div_popGini_paretoMeasure_one`,
  `Papers.arxiv_2509_14428.expectation_sampleGini_paretoMeasure_one_printed_lt`,
  `Papers.arxiv_2509_14428.integral_sampleGini_pi_paretoMeasure_one_printed_lt`,
  `Papers.arxiv_2509_14428.integral_sampleGini_pi_paretoMeasure_one_printed_lt_two`:
  triple-integral formula for $\mathbb{E}[\widehat{G}]$ and $R$, and printed-exponent erratum
  witnesses.
* `Papers.arxiv_2509_14428.paretoAlphaMLE`, `Papers.arxiv_2509_14428.paretoAlphaMoM`,
  `Papers.arxiv_2509_14428.paretoGiniBias`, `Papers.arxiv_2509_14428.paretoGiniBias_eq`,
  `Papers.arxiv_2509_14428.sampleGiniDebiased`, `Papers.arxiv_2509_14428.sampleGiniMLEDebiased`,
  `Papers.arxiv_2509_14428.sampleGiniMoMDebiased`,
  `Papers.arxiv_2509_14428.paretoGiniMLEPlugin`, `Papers.arxiv_2509_14428.paretoGiniMoMPlugin`,
  `Papers.arxiv_2509_14428.expectation_sampleGiniDebiased_true_alpha_eq_popGini`,
  `Papers.arxiv_2509_14428.expectation_sampleGiniDebiased_true_alpha`,
  `Papers.arxiv_2509_14428.expectation_sampleGiniDebiased_true_alpha_of_pos`,
  `Papers.arxiv_2509_14428.integral_sampleGiniDebiased_pi_paretoMeasure`: Section 3.1.3
  estimators and exact unbiasedness.

## Source correspondence

* `\label{equ: Pareto pdf}` (Section 3.1.2): `paretoMeasure_map_const_mul`,
  `gmd_paretoMeasure_one`, `gmd_paretoMeasure`, `popGini_paretoMeasure`.
* `\label{equ: Laplace of Pareto}`, `\label{equ: pdf tilting Pareto}` (Section 3.1.2):
  `laplaceTransform_paretoMeasure_one`, `paretoTiltedPDFReal`,
  `expTilt_paretoMeasure_one_eq_withDensity`.
* `\label{equ: expectation Gini Pareto}` (Section 3.1.2):
  `expectation_sampleGini_paretoMeasure_one`,
  `expectation_sampleGini_div_popGini_paretoMeasure_one`,
  `expectation_sampleGini_paretoMeasure_one_printed_lt`,
  `integral_sampleGini_pi_paretoMeasure_one_printed_lt`,
  `integral_sampleGini_pi_paretoMeasure_one_printed_lt_two`.
* Section 3.1.3: `paretoAlphaMLE`, `paretoAlphaMoM`,
  `paretoGiniBias`, `paretoGiniBias_eq`, `sampleGiniDebiased`, `sampleGiniMLEDebiased`,
  `sampleGiniMoMDebiased`, `paretoGiniMLEPlugin`, `paretoGiniMoMPlugin`,
  `expectation_sampleGiniDebiased_true_alpha_eq_popGini`,
  `expectation_sampleGiniDebiased_true_alpha`, `expectation_sampleGiniDebiased_true_alpha_of_pos`,
  `integral_sampleGiniDebiased_pi_paretoMeasure`.

## Formalization Notes

* In Section 3.1.2 (`DraftMar27.tex`, line 668), the
  triple-integral integrand prints $e^{-2\lambda(x+y)}$ instead of $e^{-\lambda(x+y)}$ (along with
  a stray closing parenthesis). Because $e^{-2\lambda(x+y)} < e^{-\lambda(x+y)}$ for all
  $\lambda > 0$ and $x, y > 1$, the printed integral is strictly smaller than
  $\mathbb{E}[\widehat{G}(\mathbf{X})]$ for every $n \ge 2$ and $\alpha > 1$
  (`expectation_sampleGini_paretoMeasure_one_printed_lt`,
  `integral_sampleGini_pi_paretoMeasure_one_printed_lt`, and
  `integral_sampleGini_pi_paretoMeasure_one_printed_lt_two`).
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_14428

/-! ### Private Helpers for Pareto Density, Power Integrals, and Product Laws -/

private lemma paretoPDFReal_eq (t r x : ℝ) :
    ProbabilityTheory.paretoPDFReal t r x =
      if t ≤ x then r * t ^ r * x ^ (-(r + 1)) else 0 := by
  rw [ProbabilityTheory.paretoPDFReal]

private lemma rpow_sub_one_mul_self {y : ℝ} (hy : 0 < y) (a : ℝ) :
    y ^ (a - 1) * y = y ^ a := by
  calc y ^ (a - 1) * y = y ^ (a - 1) * y ^ (1 : ℝ) := by rw [rpow_one]
    _ = y ^ (a - 1 + 1) := (rpow_add hy _ _).symm
    _ = y ^ a := by ring_nf

private lemma self_mul_rpow_neg {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x * x ^ (-a) = x ^ (1 - a) := by
  calc x * x ^ (-a) = x ^ (1 : ℝ) * x ^ (-a) := by rw [rpow_one]
    _ = x ^ (1 + -a) := (rpow_add hx _ _).symm
    _ = x ^ (1 - a) := by ring_nf

private lemma setIntegral_Ioc_one_rpow {a x : ℝ} (ha : a < -1) (hx : 1 ≤ x) :
    ∫ t in Ioc (1 : ℝ) x, t ^ a = (x ^ (a + 1) - 1) / (a + 1) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ a) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt ha zero_lt_one
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx))
  rw [Ioc_union_Ioi_eq_Ioi hx, integral_Ioi_rpow_of_lt ha zero_lt_one,
    integral_Ioi_rpow_of_lt ha (zero_lt_one.trans_le hx), one_rpow] at hu
  have hdiv : (x ^ (a + 1) - 1) / (a + 1) = -1 / (a + 1) - -x ^ (a + 1) / (a + 1) := by ring
  linarith

private lemma setIntegral_lt_setIntegral_of_le_of_pos_support
    {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) (hle : ∀ x ∈ s, f x ≤ g x)
    (hsupp : 0 < volume (Function.support (fun x ↦ g x - f x) ∩ s)) :
    ∫ x in s, f x < ∫ x in s, g x := by
  rw [← sub_pos, ← integral_sub hg hf]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hg.sub hf)).mpr hsupp
  filter_upwards [ae_restrict_mem hs] with x hx
  exact sub_nonneg.mpr (hle x hx)

private lemma integral_withDensity_ofReal_eq {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (g : ℝ → ℝ) :
    ∫ x, g x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = ∫ x, f x * g x := by
  have hnn : (fun x : ℝ ↦ ENNReal.ofReal (f x)) =
      fun x ↦ ((Real.toNNReal (f x) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hnn, integral_withDensity_eq_integral_smul hf_meas.real_toNNReal]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hf_nonneg x), smul_eq_mul]

private lemma hasLaw_pi_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {μ : Fin n → Measure ℝ}
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (μ i) ℙ) :
    ProbabilityTheory.HasLaw (fun ω i ↦ X i ω) (Measure.pi μ) ℙ where
  aemeasurable := AEMeasurable.of_eval fun i ↦ (hLaw i).aemeasurable
  map_eq := by
    rw [hIndep.map_fun_eq_pi_map fun i ↦ (hLaw i).aemeasurable]
    congr 1; funext i; exact (hLaw i).map_eq

private lemma paretoPDFReal_one_mul (α : ℝ) (g : ℝ → ℝ) :
    (fun y : ℝ ↦ ProbabilityTheory.paretoPDFReal 1 α y * g y) =
      (Ici (1 : ℝ)).indicator (fun y : ℝ ↦ α * y ^ (-α - 1) * g y) := by
  ext y; rw [paretoPDFReal_eq, indicator_apply]; by_cases hy : (1 : ℝ) ≤ y
  · simp only [hy, mem_Ici.mpr hy, ↓reduceIte, one_rpow, mul_one]; congr 2; ring
  · have hy' : y ∉ Ici (1 : ℝ) := fun h ↦ hy (mem_Ici.mp h); simp [hy, hy']

private lemma ae_one_le_of_hasLaw_pareto_one {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {Y : Ω → ℝ} {α : ℝ}
    (hLaw : ProbabilityTheory.HasLaw Y (ProbabilityTheory.paretoMeasure 1 α) ℙ) :
    ∀ᵐ ω ∂ℙ, 1 ≤ Y ω :=
  (hLaw.ae_iff (p := fun x : ℝ ↦ 1 ≤ x) (measurableSet_setOfPred.mp measurableSet_Ici)).mpr
    (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α)

private lemma ae_nonneg_of_hasLaw_pareto_one {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {Y : Ω → ℝ} {α : ℝ}
    (hLaw : ProbabilityTheory.HasLaw Y (ProbabilityTheory.paretoMeasure 1 α) ℙ) :
    ∀ᵐ ω ∂ℙ, 0 ≤ Y ω := by
  filter_upwards [ae_one_le_of_hasLaw_pareto_one hLaw] with ω hω; exact zero_le_one.trans hω

/-! ### Scale Property, Population GMD, and Population Gini of Pareto Laws -/

/-- Positive scalar multiplication by $k > 0$ maps $\mathrm{Pareto}(x_m, \alpha)$ to
$\mathrm{Pareto}(k x_m, \alpha)$. -/
theorem paretoMeasure_map_const_mul {x_m α k : ℝ} (hx_m : 0 < x_m) (hα : 0 < α) (hk : 0 < k) :
    (ProbabilityTheory.paretoMeasure x_m α).map (k * ·) =
      ProbabilityTheory.paretoMeasure (k * x_m) α := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure x_m α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hx_m hα
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure (k * x_m) α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure (mul_pos hk hx_m) hα
  have hm : Measurable (k * · : ℝ → ℝ) := measurable_const_mul k
  have hlaw : ProbabilityTheory.HasLaw (k * ·) ((ProbabilityTheory.paretoMeasure x_m α).map (k * ·))
      (ProbabilityTheory.paretoMeasure x_m α) := ⟨hm.aemeasurable, rfl⟩
  let _ : IsProbabilityMeasure ((ProbabilityTheory.paretoMeasure x_m α).map (k * ·)) :=
    hlaw.isProbabilityMeasure_iff.mp ‹_›
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hpre : (k * · : ℝ → ℝ) ⁻¹' Iic x = Iic (x / k) := by
    ext y; simp only [mem_preimage, mem_Iic]; exact (le_div_iff₀' hk).symm
  rw [Measure.map_apply hm measurableSet_Iic, hpre,
    ← ProbabilityTheory.ofReal_cdf (ProbabilityTheory.paretoMeasure x_m α) (x / k),
    ← ProbabilityTheory.ofReal_cdf (ProbabilityTheory.paretoMeasure (k * x_m) α) x,
    TauCeti.Probability.cdf_paretoMeasure_eq hx_m hα (x / k),
    TauCeti.Probability.cdf_paretoMeasure_eq (mul_pos hk hx_m) hα x]
  have hlt : x / k < x_m ↔ x < k * x_m := by rw [div_lt_iff₀ hk, mul_comm x_m k]
  by_cases hx : x < k * x_m
  · simp [hx, hlt.mpr hx]
  · have hx' : ¬ x / k < x_m := fun h ↦ hx (hlt.mp h)
    simp only [hx, hx', ↓reduceIte, div_div_eq_mul_div, mul_comm x_m k]

private lemma inner_abs_sub_paretoMeasure_one {α x : ℝ} (hα : 1 < α) (hx : 1 < x) :
    ∫ y, |x - y| ∂ProbabilityTheory.paretoMeasure 1 α =
      x - α / (α - 1) + 2 * x ^ (1 - α) / (α - 1) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have ha1 : -α - 1 < -1 := by linarith
  have ha0 : -α < -1 := by linarith
  rw [TauCeti.Probability.integral_paretoMeasure_eq zero_le_one hα_pos.le]
  simp only [smul_eq_mul]
  rw [paretoPDFReal_one_mul, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hint_m1 := integrableOn_Ioi_rpow_of_lt ha1 zero_lt_one
  have hint_0 := integrableOn_Ioi_rpow_of_lt ha0 zero_lt_one
  have hint_all : IntegrableOn (fun y : ℝ ↦ α * y ^ (-α - 1) * |x - y|) (Ioi (1 : ℝ)) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ α * y ^ (-α - 1) * |x - y|) (Ioi (1 : ℝ)) :=
      ((continuousOn_id.rpow_const fun y hy ↦ Or.inl (zero_lt_one.trans hy).ne').const_mul α).mul
        (continuous_abs.comp (continuous_const.sub continuous_id)).continuousOn
    refine ((hint_m1.const_mul (α * x)).add (hint_0.const_mul α)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : (1 : ℝ) < y)
    have hy_pos : 0 < y := zero_lt_one.trans hy
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg hα_pos.le (rpow_nonneg hy_pos.le _)) (abs_nonneg _))]
    have habs : |x - y| ≤ x + y :=
      (abs_sub x y).trans_eq (by rw [abs_of_pos hx_pos, abs_of_pos hy_pos])
    calc α * y ^ (-α - 1) * |x - y| ≤ α * y ^ (-α - 1) * (x + y) :=
          mul_le_mul_of_nonneg_left habs (mul_nonneg hα_pos.le (rpow_nonneg hy_pos.le _))
      _ = α * x * y ^ (-α - 1) + α * (y ^ (-α - 1) * y) := by ring
      _ = α * x * y ^ (-α - 1) + α * y ^ (-α) := by rw [rpow_sub_one_mul_self hy_pos]
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hx.le))
  rw [Ioc_union_Ioi_eq_Ioi hx.le] at hsplit
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hα1_ne : α - 1 ≠ 0 := by linarith
  have hIoc : ∫ y in Ioc (1 : ℝ) x, α * y ^ (-α - 1) * |x - y| =
      x - x ^ (1 - α) + α * (x ^ (1 - α) - 1) / (α - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun y ↦ (α * x) * y ^ (-α - 1) - α * y ^ (-α))
        (fun y hy ↦ by
          rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
          calc α * y ^ (-α - 1) * (x - y)
              = (α * x) * y ^ (-α - 1) - α * (y ^ (-α - 1) * y) := by ring
            _ = (α * x) * y ^ (-α - 1) - α * y ^ (-α) := by
                rw [rpow_sub_one_mul_self (zero_lt_one.trans hy.1)]),
      integral_sub ((hint_m1.mono_set Ioc_subset_Ioi_self).const_mul (α * x))
        ((hint_0.mono_set Ioc_subset_Ioi_self).const_mul α), integral_const_mul,
      integral_const_mul, setIntegral_Ioc_one_rpow ha1 hx.le,
      setIntegral_Ioc_one_rpow ha0 hx.le, (by ring : -α - 1 + 1 = -α),
      (by ring : -α + 1 = 1 - α), (by ring : 1 - α = -(α - 1))]
    have hmul : α * x * ((x ^ (-α) - 1) / (-α)) = (α * (x * x ^ (-α)) - α * x) / (-α) := by ring
    rw [hmul, self_mul_rpow_neg hx_pos, (by ring : 1 - α = -(α - 1))]
    field_simp [hα_ne, hα1_ne]; ring
  have hIoi : ∫ y in Ioi x, α * y ^ (-α - 1) * |x - y| =
      α * x ^ (1 - α) / (α - 1) - x ^ (1 - α) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun y ↦ α * y ^ (-α) - (α * x) * y ^ (-α - 1))
        (fun y (hy : x < y) ↦ by
          rw [abs_of_neg (sub_neg.mpr hy), neg_sub]
          calc α * y ^ (-α - 1) * (y - x)
              = α * (y ^ (-α - 1) * y) - (α * x) * y ^ (-α - 1) := by ring
            _ = α * y ^ (-α) - (α * x) * y ^ (-α - 1) := by
                rw [rpow_sub_one_mul_self (hx_pos.trans hy)]),
      integral_sub ((hint_0.mono_set (Ioi_subset_Ioi hx.le)).const_mul α)
        ((hint_m1.mono_set (Ioi_subset_Ioi hx.le)).const_mul (α * x)), integral_const_mul,
      integral_const_mul, integral_Ioi_rpow_of_lt ha0 hx_pos,
      integral_Ioi_rpow_of_lt ha1 hx_pos, (by ring : -α - 1 + 1 = -α),
      (by ring : -α + 1 = 1 - α), (by ring : 1 - α = -(α - 1))]
    have hmul : α * x * (-x ^ (-α) / -α) = α * (x * x ^ (-α)) / α := by ring
    rw [hmul, self_mul_rpow_neg hx_pos, (by ring : 1 - α = -(α - 1))]
    field_simp [hα_ne, hα1_ne]
  rw [hsplit, hIoc, hIoi]; field_simp [hα1_ne]; ring

/-- Population Gini mean difference of $\mathrm{Pareto}(1, \alpha)$ for $\alpha > 1$:
$\mathrm{GMD}(\mathrm{Pareto}(1, \alpha)) = \frac{2\alpha}{(\alpha - 1)(2\alpha - 1)}$. -/
theorem gmd_paretoMeasure_one {α : ℝ} (hα : 1 < α) :
    gmd (ProbabilityTheory.paretoMeasure 1 α) = 2 * α / ((α - 1) * (2 * α - 1)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hα_pos
  have hInt_id : Integrable id (ProbabilityTheory.paretoMeasure 1 α) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one hα_pos).mpr hα
  rw [gmd_eq_integral_abs_sub_prod, integral_prod _ (integrable_abs_sub_prod hInt_id),
    TauCeti.Probability.integral_paretoMeasure_eq zero_le_one hα_pos.le]
  simp only [smul_eq_mul]
  rw [paretoPDFReal_one_mul, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hcongr :
      ∫ x in Ioi (1 : ℝ), α * x ^ (-α - 1) *
          ∫ y, |x - y| ∂ProbabilityTheory.paretoMeasure 1 α =
        ∫ x in Ioi (1 : ℝ), ((α * x ^ (-α) - (α ^ 2 / (α - 1)) * x ^ (-α - 1)) +
          (2 * α / (α - 1)) * x ^ (-2 * α)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : (1 : ℝ) < x) ↦ ?_
    have hx_pos : 0 < x := zero_lt_one.trans hx
    rw [inner_abs_sub_paretoMeasure_one hα hx]
    have hp2 : x ^ (-α - 1) * x ^ (1 - α) = x ^ (-2 * α) := by rw [← rpow_add hx_pos]; congr 1; ring
    calc α * x ^ (-α - 1) * (x - α / (α - 1) + 2 * x ^ (1 - α) / (α - 1))
        = α * (x ^ (-α - 1) * x) - (α ^ 2 / (α - 1)) * x ^ (-α - 1) +
            (2 * α / (α - 1)) * (x ^ (-α - 1) * x ^ (1 - α)) := by ring
      _ = (α * x ^ (-α) - (α ^ 2 / (α - 1)) * x ^ (-α - 1)) +
            (2 * α / (α - 1)) * x ^ (-2 * α) := by rw [rpow_sub_one_mul_self hx_pos, hp2]
  have h0 := integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one
  have h1 := integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one
  have h2 := integrableOn_Ioi_rpow_of_lt (by linarith : -2 * α < -1) zero_lt_one
  rw [hcongr,
    integral_add (f := fun x : ℝ ↦ α * x ^ (-α) - (α ^ 2 / (α - 1)) * x ^ (-α - 1))
      (g := fun x : ℝ ↦ (2 * α / (α - 1)) * x ^ (-2 * α))
      ((h0.const_mul _).sub (h1.const_mul _)) (h2.const_mul _),
    integral_sub (h0.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
    integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
    integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, one_rpow, one_rpow, one_rpow]
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hα1_ne : α - 1 ≠ 0 := by linarith
  have h2α1_ne : 2 * α - 1 ≠ 0 := by linarith
  have he0 : -α + 1 = -(α - 1) := by ring
  have he1 : -α - 1 + 1 = -α := by ring
  have he2 : -2 * α + 1 = -(2 * α - 1) := by ring
  rw [he0, he1, he2]; field_simp [hα_ne, hα1_ne, h2α1_ne]; ring

/-- Population Gini mean difference of $\mathrm{Pareto}(x_m, \alpha)$ for $x_m > 0$ and
$\alpha > 1$:
$\mathrm{GMD}(\mathrm{Pareto}(x_m, \alpha)) = \frac{2\alpha x_m}{(\alpha - 1)(2\alpha - 1)}$. -/
theorem gmd_paretoMeasure {x_m α : ℝ} (hx_m : 0 < x_m) (hα : 1 < α) :
    gmd (ProbabilityTheory.paretoMeasure x_m α) =
      2 * α * x_m / ((α - 1) * (2 * α - 1)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hα_pos
  have hmap : ProbabilityTheory.paretoMeasure x_m α =
      (ProbabilityTheory.paretoMeasure 1 α).map (x_m * ·) := by
    rw [paretoMeasure_map_const_mul zero_lt_one hα_pos hx_m, mul_one]
  rw [hmap, gmd_map_const_mul hx_m.le, gmd_paretoMeasure_one hα]; ring

/-- Population Gini coefficient of $\mathrm{Pareto}(x_m, \alpha)$ for $x_m > 0$ and $\alpha > 1$:
$G(\mathrm{Pareto}(x_m, \alpha)) = \frac{1}{2\alpha - 1}$. -/
theorem popGini_paretoMeasure {x_m α : ℝ} (hx_m : 0 < x_m) (hα : 1 < α) :
    popGini (ProbabilityTheory.paretoMeasure x_m α) = 1 / (2 * α - 1) := by
  rw [popGini_def, gmd_paretoMeasure hx_m hα,
    TauCeti.Probability.integral_id_paretoMeasure hx_m hα]
  have hα_ne : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα1_ne : α - 1 ≠ 0 := by linarith
  have h2α1_ne : 2 * α - 1 ≠ 0 := by linarith
  field_simp [hx_m.ne', hα_ne, hα1_ne, h2α1_ne]

/-! ### Laplace Transform and Exponentially Tilted Density of $\mathrm{Pareto}(1, \alpha)$ -/

/-- Laplace transform of $\mathrm{Pareto}(1, \alpha)$ written via `Real.scaledUpperGamma`:
$L(\lambda) = \alpha\,\Psi(-\alpha, \lambda)$ for $\alpha > 0$ and $\lambda > 0$. -/
theorem laplaceTransform_paretoMeasure_one_eq_scaledUpperGamma {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    laplaceTransform (ProbabilityTheory.paretoMeasure 1 α) lam =
      α * Real.scaledUpperGamma (-α) lam := by
  rw [laplaceTransform_def, TauCeti.Probability.integral_paretoMeasure_eq zero_le_one hα.le]
  simp only [smul_eq_mul]
  rw [paretoPDFReal_one_mul, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ x in Ioi (1 : ℝ), α * x ^ (-α - 1) * Real.exp (-lam * x) =
      ∫ x in Ioi (1 : ℝ), α * (x ^ (-α - 1) * Real.exp (-(lam * x))) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hcongr, integral_const_mul, Real.integral_Ioi_one_rpow_mul_exp_neg_mul (-α) hlam]

/-- Laplace transform of $\mathrm{Pareto}(1, \alpha)$:
$L(\lambda) = \alpha \lambda^\alpha \Gamma(-\alpha, \lambda)$ for $\alpha > 0$ and $\lambda > 0$. -/
theorem laplaceTransform_paretoMeasure_one {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    laplaceTransform (ProbabilityTheory.paretoMeasure 1 α) lam =
      α * lam ^ α * Real.upperIncompleteGamma (-α) lam := by
  rw [laplaceTransform_paretoMeasure_one_eq_scaledUpperGamma hα hlam,
    Real.scaledUpperGamma_def, neg_neg, mul_assoc]

/-- Exponentially tilted probability density
$f^{(\lambda)}(x) = \lambda^{-\alpha} x^{-\alpha - 1} \Gamma(-\alpha, \lambda)^{-1}
e^{-\lambda x} \mathbf{1}_{[1, \infty)}(x)$ of $\mathrm{Pareto}(1, \alpha)$ for $\lambda > 0$. -/
noncomputable def paretoTiltedPDFReal (α lam x : ℝ) : ℝ :=
  if 1 ≤ x then
    lam ^ (-α) * x ^ (-α - 1) / Real.upperIncompleteGamma (-α) lam * Real.exp (-lam * x)
  else 0

/-- Definitional unfolding equation for `paretoTiltedPDFReal`. -/
theorem paretoTiltedPDFReal_def (α lam x : ℝ) :
    paretoTiltedPDFReal α lam x =
      if 1 ≤ x then
        lam ^ (-α) * x ^ (-α - 1) / Real.upperIncompleteGamma (-α) lam * Real.exp (-lam * x)
      else 0 := by rfl

/-- Outside $[1, \infty)$, `paretoTiltedPDFReal` vanishes. -/
@[simp, grind =]
theorem paretoTiltedPDFReal_of_lt {α lam x : ℝ} (hx : x < 1) :
    paretoTiltedPDFReal α lam x = 0 := by
  rw [paretoTiltedPDFReal_def, ite_eq_right_iff]
  exact fun hle ↦ absurd hle (not_le.mpr hx)

/-- On $[1, \infty)$, `paretoTiltedPDFReal` evaluates to the closed-form tilted Pareto density. -/
theorem paretoTiltedPDFReal_of_le {α lam x : ℝ} (hx : 1 ≤ x) :
    paretoTiltedPDFReal α lam x =
      lam ^ (-α) * x ^ (-α - 1) / Real.upperIncompleteGamma (-α) lam * Real.exp (-lam * x) := by
  rw [paretoTiltedPDFReal_def, ite_eq_left_iff]
  exact fun hnot ↦ absurd hx hnot

/-- `paretoTiltedPDFReal` is non-negative for $\lambda > 0$. -/
theorem paretoTiltedPDFReal_nonneg {α lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    0 ≤ paretoTiltedPDFReal α lam x := by
  rw [paretoTiltedPDFReal_def]; split_ifs with hx
  · exact mul_nonneg (div_nonneg (mul_nonneg (rpow_nonneg hlam.le _)
      (rpow_nonneg (zero_le_one.trans hx) _)) (Real.upperIncompleteGamma_nonneg _ _)) (exp_nonneg _)
  · exact le_rfl

/-- `paretoTiltedPDFReal α lam` is measurable on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_paretoTiltedPDFReal (α lam : ℝ) : Measurable (paretoTiltedPDFReal α lam) := by
  unfold paretoTiltedPDFReal
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact ((measurable_const.mul (measurable_id.pow_const (-α - 1))).div_const _).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))

/-- Exponential tilting of $\mathrm{Pareto}(1, \alpha)$ at rate $\lambda > 0$ has Lebesgue density
`paretoTiltedPDFReal α lam`. -/
theorem expTilt_paretoMeasure_one_eq_withDensity {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    expTilt (ProbabilityTheory.paretoMeasure 1 α) lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (paretoTiltedPDFReal α lam x) := by
  have hm_pdf : Measurable (ProbabilityTheory.paretoPDFReal 1 α) := by
    unfold ProbabilityTheory.paretoPDFReal
    exact Measurable.ite measurableSet_Ici
      (measurable_const.mul (measurable_id.pow_const (-(α + 1)))) measurable_const
  have hnn_pdf : ∀ x : ℝ, 0 ≤ ProbabilityTheory.paretoPDFReal 1 α x := by
    intro x; unfold ProbabilityTheory.paretoPDFReal; split_ifs with hx
    · exact mul_nonneg (mul_nonneg hα.le (rpow_nonneg zero_le_one _))
        (rpow_nonneg (zero_le_one.trans hx) _)
    · exact le_rfl
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
    expTilt_withDensity_ofReal hm_pdf hnn_pdf,
    ← TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
  congr with x; congr 1
  rw [paretoPDFReal_eq, paretoTiltedPDFReal_def, laplaceTransform_paretoMeasure_one hα hlam]
  split_ifs with hx
  · have hlam_ne : (lam ^ α) ≠ 0 := (rpow_pos_of_pos hlam α).ne'
    have hG_ne : Real.upperIncompleteGamma (-α) lam ≠ 0 :=
      (Real.upperIncompleteGamma_pos_of_pos_right hlam).ne'
    have he : -(α + 1) = -α - 1 := by ring
    rw [one_rpow, mul_one, he, rpow_neg hlam.le]; field_simp [hα.ne', hlam_ne, hG_ne]
  · simp

/-! ### Triple-Integral Formula for $\mathbb{E}[\widehat{G}]$ and $R$, and Printed Erratum -/

private lemma gmd_expTilt_paretoMeasure_one_mul_laplace_pow
    {n : ℕ} (hn : 2 ≤ n) {α lam : ℝ} (hα : 1 < α) (hlam : 0 < lam) :
    gmd (expTilt (ProbabilityTheory.paretoMeasure 1 α) lam) *
        laplaceTransform (ProbabilityTheory.paretoMeasure 1 α) lam ^ n =
      ∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ),
        |x - y| * α ^ n * Real.upperIncompleteGamma (-α) lam ^ (n - 2) *
          lam ^ (α * ((n : ℝ) - 2)) * Real.exp (-lam * (x + y)) * (x * y) ^ (-α - 1) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let μ := ProbabilityTheory.paretoMeasure 1 α
  let _ : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hα_pos
  have hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x := by
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with x hx
    exact zero_le_one.trans hx
  let ν := expTilt μ lam
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_expTilt hμ_nn hlam.le
  rw [gmd_eq_integral_abs_sub_prod,
    integral_prod _ (integrable_abs_sub_prod (integrable_id_expTilt hμ_nn hlam))]
  have hiter : (∫ x, ∫ y, |x - y| ∂ν ∂ν) =
      ∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ),
        paretoTiltedPDFReal α lam x * (paretoTiltedPDFReal α lam y * |x - y|) := by
    dsimp only [ν, μ]
    rw [expTilt_paretoMeasure_one_eq_withDensity hα_pos hlam,
      integral_withDensity_ofReal_eq (measurable_paretoTiltedPDFReal α lam)
        (paretoTiltedPDFReal_nonneg hlam)]
    have houter :
        (fun x : ℝ ↦ paretoTiltedPDFReal α lam x *
          ∫ y, |x - y|
            ∂(volume.withDensity fun y ↦ ENNReal.ofReal (paretoTiltedPDFReal α lam y))) =
        (Ici (1 : ℝ)).indicator (fun x : ℝ ↦ paretoTiltedPDFReal α lam x *
          ∫ y in Ioi (1 : ℝ), paretoTiltedPDFReal α lam y * |x - y|) := by
      ext x; rw [indicator_apply]; by_cases hx : (1 : ℝ) ≤ x
      · simp only [mem_Ici.mpr hx, ↓reduceIte]; congr 1
        rw [integral_withDensity_ofReal_eq (measurable_paretoTiltedPDFReal α lam)
          (paretoTiltedPDFReal_nonneg hlam)]
        have hinner : (fun y : ℝ ↦ paretoTiltedPDFReal α lam y * |x - y|) =
            (Ici (1 : ℝ)).indicator (fun y : ℝ ↦ paretoTiltedPDFReal α lam y * |x - y|) := by
          ext y; rw [indicator_apply]; by_cases hy : (1 : ℝ) ≤ y
          · simp [mem_Ici.mpr hy]
          · have hy' : y ∉ Ici (1 : ℝ) := fun h ↦ hy (mem_Ici.mp h)
            simp [hy', paretoTiltedPDFReal_of_lt (not_le.mp hy)]
        conv_lhs => rw [hinner, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
      · have hx' : x ∉ Ici (1 : ℝ) := fun h ↦ hx (mem_Ici.mp h)
        simp [hx', paretoTiltedPDFReal_of_lt (not_le.mp hx)]
    rw [houter, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ (integral_const_mul _ _).symm
  rw [hiter, laplaceTransform_paretoMeasure_one hα_pos hlam, mul_comm _ ((_ * _ * _) ^ n),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : (1 : ℝ) < x) ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : (1 : ℝ) < y) ↦ ?_
  rw [paretoTiltedPDFReal_of_le hx.le, paretoTiltedPDFReal_of_le hy.le]
  have hG_ne : Real.upperIncompleteGamma (-α) lam ≠ 0 :=
    (Real.upperIncompleteGamma_pos_of_pos_right hlam).ne'
  have hG_pow : Real.upperIncompleteGamma (-α) lam ^ n =
      Real.upperIncompleteGamma (-α) lam ^ (n - 2) * Real.upperIncompleteGamma (-α) lam ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hlam_pow : (lam ^ α) ^ n * (lam ^ (-α) * lam ^ (-α)) = lam ^ (α * ((n : ℝ) - 2)) := by
    rw [← rpow_natCast (lam ^ α) n, ← rpow_mul hlam.le, ← rpow_add hlam, ← rpow_add hlam]
    congr 1; ring
  have hxy_pow : x ^ (-α - 1) * y ^ (-α - 1) = (x * y) ^ (-α - 1) :=
    (Real.mul_rpow (zero_lt_one.trans hx).le (zero_lt_one.trans hy).le).symm
  have hexp : Real.exp (-lam * x) * Real.exp (-lam * y) = Real.exp (-lam * (x + y)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (α * lam ^ α * Real.upperIncompleteGamma (-α) lam) ^ n *
          ((lam ^ (-α) * x ^ (-α - 1) / Real.upperIncompleteGamma (-α) lam * Real.exp (-lam * x)) *
            (lam ^ (-α) * y ^ (-α - 1) / Real.upperIncompleteGamma (-α) lam *
              Real.exp (-lam * y) * |x - y|))
      = |x - y| * α ^ n *
          (Real.upperIncompleteGamma (-α) lam ^ n / Real.upperIncompleteGamma (-α) lam ^ 2) *
          ((lam ^ α) ^ n * (lam ^ (-α) * lam ^ (-α))) *
          (Real.exp (-lam * x) * Real.exp (-lam * y)) * (x ^ (-α - 1) * y ^ (-α - 1)) := by ring
    _ = |x - y| * α ^ n * Real.upperIncompleteGamma (-α) lam ^ (n - 2) *
          lam ^ (α * ((n : ℝ) - 2)) * Real.exp (-lam * (x + y)) * (x * y) ^ (-α - 1) := by
        rw [hG_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hG_ne), hlam_pow, hexp, hxy_pow]

/-- **First moment of the sample Gini coefficient under $\mathrm{Pareto}(1, \alpha)$**
(`\label{equ: expectation Gini Pareto}`, repaired exponent $e^{-\lambda(x+y)}$): for i.i.d.
observations $X_1, \dots, X_n \sim \mathrm{Pareto}(1, \alpha)$ with $n \ge 2$ and $\alpha > 1$,
$$\mathbb{E}[\widehat{G}(\mathbf{X})] = \frac{n}{2} \int_0^\infty \int_1^\infty \int_1^\infty
  |x - y|\,\alpha^n \Gamma(-\alpha, \lambda)^{n-2} \lambda^{\alpha(n-2)} e^{-\lambda(x+y)}
  (xy)^{-\alpha-1}\,dy\,dx\,d\lambda.$$ -/
theorem expectation_sampleGini_paretoMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {α : ℝ} (hα : 1 < α) (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.paretoMeasure 1 α) ℙ) :
    ∫ ω, sampleGini r (fun i ↦ X i ω) ∂ℙ =
      ((n : ℝ) / 2) *
        ∫ lam in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (1 : ℝ), ∫ y in Set.Ioi (1 : ℝ),
          |x - y| * α ^ n * Real.upperIncompleteGamma (-α) lam ^ (n - 2) *
            lam ^ (α * ((n : ℝ) - 2)) * Real.exp (-lam * (x + y)) * (x * y) ^ (-α - 1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hzero : ℙ {ω | X i₀ ω = 0} = 0 := by
    have h1_i0 := ae_one_le_of_hasLaw_pareto_one (hLaw i₀); rw [ae_iff] at h1_i0
    refine measure_mono_null (fun ω (hω : X i₀ ω = 0) ↦ ?_) h1_i0; simp [hω]
  have hreal0 : ℙ.real {ω | X i₀ ω = 0} = 0 := by simp [Measure.real, hzero]
  rw [expectation_sampleGini hn r hIndep hLaw (fun i ↦ ae_nonneg_of_hasLaw_pareto_one (hLaw i)),
    hreal0, zero_pow (by omega : n ≠ 0), mul_zero, add_zero]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦
    gmd_expTilt_paretoMeasure_one_mul_laplace_pow hn hα (mem_Ioi.mp hlam)

/-- **Relative expectation $R$ of the sample Gini coefficient under $\mathrm{Pareto}(1, \alpha)$**:
for $\alpha > 1$,
$$R = \frac{\mathbb{E}[\widehat{G}(\mathbf{X})]}{G(\mathrm{Pareto}(1, \alpha))} =
  (2\alpha - 1)\,\mathbb{E}[\widehat{G}(\mathbf{X})].$$ -/
theorem expectation_sampleGini_div_popGini_paretoMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {α : ℝ} (hα : 1 < α) (r : ℝ) :
    (∫ ω, sampleGini r (fun i ↦ X i ω) ∂ℙ) / popGini (ProbabilityTheory.paretoMeasure 1 α) =
      (2 * α - 1) * ∫ ω, sampleGini r (fun i ↦ X i ω) ∂ℙ := by
  have h2α1_ne : 2 * α - 1 ≠ 0 := by linarith
  rw [popGini_paretoMeasure zero_lt_one hα]; field_simp [h2α1_ne]

/-- **Erratum witness for `\label{equ: expectation Gini Pareto}` (`DraftMar27.tex`, line 668):**
replacing $e^{-\lambda(x+y)}$ by the printed factor $e^{-2\lambda(x+y)}$ produces an integral
strictly smaller than $\mathbb{E}[\widehat{G}(\mathbf{X})]$ for every $n \ge 2$ and $\alpha > 1$.
-/
theorem expectation_sampleGini_paretoMeasure_one_printed_lt
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {α : ℝ} (hα : 1 < α) (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.paretoMeasure 1 α) ℙ) :
    ((n : ℝ) / 2) *
        (∫ lam in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (1 : ℝ), ∫ y in Set.Ioi (1 : ℝ),
          |x - y| * α ^ n * Real.upperIncompleteGamma (-α) lam ^ (n - 2) *
            lam ^ (α * ((n : ℝ) - 2)) * Real.exp (-2 * lam * (x + y)) * (x * y) ^ (-α - 1)) <
      ∫ ω, sampleGini r (fun i ↦ X i ω) ∂ℙ := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let μ := ProbabilityTheory.paretoMeasure 1 α
  let _ : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hα_pos
  have hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x := by
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with x hx
    exact zero_le_one.trans hx
  let K : ℝ → ℝ → ℝ → ℝ := fun lam x y ↦
    |x - y| * α ^ n * Real.upperIncompleteGamma (-α) lam ^ (n - 2) *
      lam ^ (α * ((n : ℝ) - 2)) * (x * y) ^ (-α - 1)
  let F_c : ℝ → ℝ → ℝ := fun c lam ↦
    ∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ), K lam x y * Real.exp (c * lam * (x + y))
  have hK_nonneg : ∀ {lam x y : ℝ}, 0 < lam → 1 < x → 1 < y → 0 ≤ K lam x y := fun hlam hx hy ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hα_pos.le _))
      (pow_nonneg (Real.upperIncompleteGamma_nonneg _ _) _)) (rpow_nonneg hlam.le _))
      (rpow_nonneg (mul_pos (zero_lt_one.trans hx) (zero_lt_one.trans hy)).le _)
  have hmeas_xy : ∀ {lam c : ℝ},
      Measurable fun p : ℝ × ℝ ↦ K lam p.1 p.2 * Real.exp (c * lam * (p.1 + p.2)) := by
    intro lam c
    let C : ℝ := α ^ n * Real.upperIncompleteGamma (-α) lam ^ (n - 2) * lam ^ (α * ((n : ℝ) - 2))
    have heq : (fun p : ℝ × ℝ ↦ K lam p.1 p.2 * Real.exp (c * lam * (p.1 + p.2))) =
        fun p : ℝ × ℝ ↦ (|p.1 - p.2| * C) * (p.1 * p.2) ^ (-α - 1) *
          Real.exp (c * lam * (p.1 + p.2)) := by ext p; dsimp only [K, C]; ring
    rw [heq]
    exact (((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).mul
      measurable_const).mul ((measurable_fst.mul measurable_snd).pow_const (-α - 1))).mul
      (Real.measurable_exp.comp (measurable_const.mul (measurable_fst.add measurable_snd)))
  have hInt_true : IntegrableOn (F_c (-1)) (Ioi (0 : ℝ)) := by
    refine (integrableOn_gmd_expTilt_mul_laplaceTransform_pow hn hμ_nn).congr_fun
      (fun lam hlam ↦ ?_) measurableSet_Ioi
    dsimp only [F_c, K]; rw [gmd_expTilt_paretoMeasure_one_mul_laplace_pow hn hα (mem_Ioi.mp hlam)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hInt_xy : ∀ {lam c : ℝ}, (c = -1 ∨ c = -2) → 0 < lam →
      IntegrableOn (fun p : ℝ × ℝ ↦ K lam p.1 p.2 * Real.exp (c * lam * (p.1 + p.2)))
        (Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ)) := by
    intro lam c hc hlam
    have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ K lam p.1 p.2 * Real.exp (-1 * lam * (p.1 + p.2)))
        (Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ)) := by
      have hdom : IntegrableOn (fun p : ℝ × ℝ ↦
          p.1 ^ (-α) * p.2 ^ (-α - 1) + p.1 ^ (-α - 1) * p.2 ^ (-α))
          (Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact ((integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).mul_prod
          (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one)).add
          ((integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one).mul_prod
            (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one))
      let C : ℝ := α ^ n * Real.upperIncompleteGamma (-α) lam ^ (n - 2) * lam ^ (α * ((n : ℝ) - 2))
      have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (pow_nonneg hα_pos.le _)
        (pow_nonneg (Real.upperIncompleteGamma_nonneg _ _) _)) (rpow_nonneg hlam.le _)
      refine (hdom.const_mul C).mono' (hmeas_xy (lam := lam) (c := -1)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      have hp1 : 1 < p.1 := mem_Ioi.mp hp.1
      have hp2 : 1 < p.2 := mem_Ioi.mp hp.2
      have hp1_pos : 0 < p.1 := zero_lt_one.trans hp1
      have hp2_pos : 0 < p.2 := zero_lt_one.trans hp2
      rw [Real.norm_of_nonneg (mul_nonneg (hK_nonneg hlam hp1 hp2) (exp_nonneg _))]
      have habs : |p.1 - p.2| ≤ p.1 + p.2 :=
        (abs_sub p.1 p.2).trans_eq (by rw [abs_of_pos hp1_pos, abs_of_pos hp2_pos])
      have hprod : (p.1 + p.2) * (p.1 * p.2) ^ (-α - 1) =
          p.1 ^ (-α) * p.2 ^ (-α - 1) + p.1 ^ (-α - 1) * p.2 ^ (-α) := by
        rw [Real.mul_rpow hp1_pos.le hp2_pos.le]
        calc (p.1 + p.2) * (p.1 ^ (-α - 1) * p.2 ^ (-α - 1))
            = (p.1 ^ (-α - 1) * p.1) * p.2 ^ (-α - 1) +
                p.1 ^ (-α - 1) * (p.2 ^ (-α - 1) * p.2) := by ring
          _ = p.1 ^ (-α) * p.2 ^ (-α - 1) + p.1 ^ (-α - 1) * p.2 ^ (-α) := by
              rw [rpow_sub_one_mul_self hp1_pos, rpow_sub_one_mul_self hp2_pos]
      calc K lam p.1 p.2 * Real.exp (-1 * lam * (p.1 + p.2))
          ≤ K lam p.1 p.2 * 1 := mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (by nlinarith)) (hK_nonneg hlam hp1 hp2)
        _ = C * |p.1 - p.2| * (p.1 * p.2) ^ (-α - 1) := by dsimp only [K, C]; ring
        _ ≤ C * (p.1 + p.2) * (p.1 * p.2) ^ (-α - 1) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left habs hC_nn) (rpow_nonneg (mul_pos hp1_pos hp2_pos).le _)
        _ = C * (p.1 ^ (-α) * p.2 ^ (-α - 1) + p.1 ^ (-α - 1) * p.2 ^ (-α)) := by
            rw [mul_assoc, hprod]
    rcases hc with rfl | rfl
    · exact h1
    · refine h1.mono' (hmeas_xy (lam := lam) (c := -2)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      have hK := hK_nonneg hlam (mem_Ioi.mp hp.1) (mem_Ioi.mp hp.2)
      rw [Real.norm_of_nonneg (mul_nonneg hK (exp_nonneg _))]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hK
      have hsum : 0 < p.1 + p.2 := by linarith [mem_Ioi.mp hp.1, mem_Ioi.mp hp.2]
      nlinarith
  have hF_meas : Measurable (F_c (-2)) := by
    have hm_G : Measurable fun lam : ℝ ↦ Real.upperIncompleteGamma (-α) lam := by
      have hG_eq : (fun lam : ℝ ↦ Real.upperIncompleteGamma (-α) lam) =
          fun lam : ℝ ↦ ∫ t : ℝ, ({p : ℝ × ℝ | max p.1 0 < p.2}.indicator
            (fun p : ℝ × ℝ ↦ p.2 ^ (-α - 1) * Real.exp (-p.2))) (lam, t) := by
        ext lam; rw [Real.upperIncompleteGamma_def, ← integral_indicator measurableSet_Ioi]; rfl
      rw [hG_eq]
      exact (StronglyMeasurable.integral_prod_right' (StronglyMeasurable.indicator
        ((measurable_snd.pow_const (-α - 1)).mul
          (Real.measurable_exp.comp measurable_snd.neg)).stronglyMeasurable
        (measurableSet_lt (measurable_fst.max measurable_const) measurable_snd))).measurable
    have hm3 : Measurable fun q : ℝ × ℝ × ℝ ↦
        |q.2.1 - q.2.2| * α ^ n * Real.upperIncompleteGamma (-α) q.1 ^ (n - 2) *
          q.1 ^ (α * ((n : ℝ) - 2)) * (q.2.1 * q.2.2) ^ (-α - 1) *
          Real.exp (-2 * q.1 * (q.2.1 + q.2.2)) :=
      (((((continuous_abs.measurable.comp
          ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))).mul
          measurable_const).mul ((hm_G.comp measurable_fst).pow_const (n - 2))).mul
          (measurable_fst.pow_const (α * ((n : ℝ) - 2)))).mul
          (((measurable_fst.comp measurable_snd).mul
            (measurable_snd.comp measurable_snd)).pow_const (-α - 1))).mul
        (Real.measurable_exp.comp ((measurable_const.mul measurable_fst).mul
          ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))))
    have hmeas2 : StronglyMeasurable fun p : ℝ × ℝ ↦
        ∫ y in Ioi (1 : ℝ), K p.1 p.2 y * Real.exp (-2 * p.1 * (p.2 + y)) :=
      StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (1 : ℝ)))
        (hm3.stronglyMeasurable.comp_measurable ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact (StronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (1 : ℝ))) hmeas2).measurable
  have hp_xy : ∀ {lam c : ℝ}, (c = -1 ∨ c = -2) → 0 < lam →
      IntegrableOn (fun p : ℝ × ℝ ↦ K lam p.1 p.2 * Real.exp (c * lam * (p.1 + p.2)))
        (Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ)) (volume.prod volume) := fun hc hlam ↦ by
    rw [← Measure.volume_eq_prod]; exact hInt_xy hc hlam
  have hF_le : ∀ lam ∈ Ioi (0 : ℝ), F_c (-2) lam ≤ F_c (-1) lam := by
    intro lam hlam; have hlam_pos : 0 < lam := mem_Ioi.mp hlam; dsimp only [F_c]
    rw [← setIntegral_prod _ (hp_xy (.inr rfl) hlam_pos),
      ← setIntegral_prod _ (hp_xy (.inl rfl) hlam_pos)]
    refine setIntegral_mono_on (hp_xy (.inr rfl) hlam_pos) (hp_xy (.inl rfl) hlam_pos)
      (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦ ?_
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
      (hK_nonneg hlam_pos (mem_Ioi.mp hp.1) (mem_Ioi.mp hp.2))
    have hsum : 0 < p.1 + p.2 := by linarith [mem_Ioi.mp hp.1, mem_Ioi.mp hp.2]
    nlinarith
  have hInt_print : IntegrableOn (F_c (-2)) (Ioi (0 : ℝ)) := by
    refine hInt_true.mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    have h0 : 0 ≤ F_c (-2) lam := setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      setIntegral_nonneg measurableSet_Ioi fun y hy ↦
        mul_nonneg (hK_nonneg (mem_Ioi.mp hlam) (mem_Ioi.mp hx) (mem_Ioi.mp hy)) (exp_nonneg _)
    rw [Real.norm_of_nonneg h0]; exact hF_le lam hlam
  have hF_lt : ∀ lam ∈ Ioi (0 : ℝ), F_c (-2) lam < F_c (-1) lam := by
    intro lam hlam; have hlam_pos : 0 < lam := mem_Ioi.mp hlam; dsimp only [F_c]
    rw [← setIntegral_prod _ (hp_xy (.inr rfl) hlam_pos),
      ← setIntegral_prod _ (hp_xy (.inl rfl) hlam_pos),
      ← sub_pos, ← integral_sub (hp_xy (.inl rfl) hlam_pos) (hp_xy (.inr rfl) hlam_pos)]
    have hsub_nn : ∀ᵐ p ∂(volume.prod volume).restrict (Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ)),
        0 ≤ K lam p.1 p.2 * Real.exp (-1 * lam * (p.1 + p.2)) -
          K lam p.1 p.2 * Real.exp (-2 * lam * (p.1 + p.2)) := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      refine sub_nonneg.mpr (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
        (hK_nonneg hlam_pos (mem_Ioi.mp hp.1) (mem_Ioi.mp hp.2)))
      have hsum : 0 < p.1 + p.2 := by linarith [mem_Ioi.mp hp.1, mem_Ioi.mp hp.2]
      nlinarith
    refine (setIntegral_pos_iff_support_of_nonneg_ae hsub_nn
      ((hp_xy (.inl rfl) hlam_pos).sub (hp_xy (.inr rfl) hlam_pos))).mpr ?_
    have hsub_set : Ioo (1 : ℝ) 2 ×ˢ Ioo (2 : ℝ) 3 ⊆
        Function.support (fun p : ℝ × ℝ ↦ K lam p.1 p.2 * Real.exp (-1 * lam * (p.1 + p.2)) -
          K lam p.1 p.2 * Real.exp (-2 * lam * (p.1 + p.2))) ∩ (Ioi (1 : ℝ) ×ˢ Ioi (1 : ℝ)) := by
      intro p hp
      have hp2' : 1 < p.2 := by linarith [hp.2.1]
      have hK_pos : 0 < K lam p.1 p.2 := mul_pos (mul_pos (mul_pos
        (mul_pos (abs_pos.mpr (sub_ne_zero.mpr (by linarith [hp.1.2, hp.2.1]))) (pow_pos hα_pos _))
        (pow_pos (Real.upperIncompleteGamma_pos_of_pos_right hlam_pos) _))
        (rpow_pos_of_pos hlam_pos _))
        (rpow_pos_of_pos (mul_pos (zero_lt_one.trans hp.1.1) (zero_lt_one.trans hp2')) _)
      have hsum : 0 < p.1 + p.2 := by linarith [hp.1.1, hp.2.1]
      have hexp_lt : Real.exp (-2 * lam * (p.1 + p.2)) < Real.exp (-1 * lam * (p.1 + p.2)) :=
        exp_lt_exp.mpr (by nlinarith)
      exact ⟨sub_ne_zero.mpr (mul_lt_mul_of_pos_left hexp_lt hK_pos).ne', ⟨hp.1.1, hp2'⟩⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub_set)
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]; norm_num
  have hsupp_eq : Function.support (fun lam ↦ F_c (-1) lam - F_c (-2) lam) ∩ Ioi (0 : ℝ) =
      Ioi (0 : ℝ) := by
    ext lam; simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hF_lt lam h).ne', h⟩⟩
  rw [expectation_sampleGini_paretoMeasure_one hn hα r hIndep hLaw]
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  refine mul_lt_mul_of_pos_left ?_ hn_pos
  have heq_triple : ∀ c : ℝ,
      (∫ lam in Ioi (0 : ℝ), ∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ),
        |x - y| * α ^ n * Real.upperIncompleteGamma (-α) lam ^ (n - 2) *
          lam ^ (α * ((n : ℝ) - 2)) * Real.exp (c * lam * (x + y)) * (x * y) ^ (-α - 1)) =
      ∫ lam in Ioi (0 : ℝ), F_c c lam := fun c ↦
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [K]; ring
  have heq_r : (∫ lam in Ioi (0 : ℝ), ∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ),
        |x - y| * α ^ n * Real.upperIncompleteGamma (-α) lam ^ (n - 2) *
          lam ^ (α * ((n : ℝ) - 2)) * Real.exp (-lam * (x + y)) * (x * y) ^ (-α - 1)) =
      ∫ lam in Ioi (0 : ℝ), F_c (-1) lam := by simpa only [neg_one_mul] using heq_triple (-1)
  rw [heq_triple (-2), heq_r]
  refine setIntegral_lt_setIntegral_of_le_of_pos_support measurableSet_Ioi hInt_print hInt_true
    hF_le ?_
  rw [hsupp_eq, Real.volume_Ioi]; exact ENNReal.zero_lt_top

/-- Unconditional canonical product-space realization of the printed-exponent erratum for
`\label{equ: expectation Gini Pareto}` (`DraftMar27.tex`, line 668) on
`Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.paretoMeasure 1 α)`. -/
theorem integral_sampleGini_pi_paretoMeasure_one_printed_lt
    {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 < α) (r : ℝ) :
    ((n : ℝ) / 2) *
        (∫ lam in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (1 : ℝ), ∫ y in Set.Ioi (1 : ℝ),
          |x - y| * α ^ n * Real.upperIncompleteGamma (-α) lam ^ (n - 2) *
            lam ^ (α * ((n : ℝ) - 2)) * Real.exp (-2 * lam * (x + y)) * (x * y) ^ (-α - 1)) <
      ∫ x : Fin n → ℝ, sampleGini r x
        ∂Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.paretoMeasure 1 α) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one (zero_lt_one.trans hα)
  exact expectation_sampleGini_paretoMeasure_one_printed_lt hn hα r
    (X := fun (i : Fin n) (x : Fin n → ℝ) ↦ x i)
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩)

/-- Concrete zero-hypothesis instance of `integral_sampleGini_pi_paretoMeasure_one_printed_lt`
at $n = 2$, $\alpha = 2$, and $r = 0$. -/
theorem integral_sampleGini_pi_paretoMeasure_one_printed_lt_two :
    ((2 : ℕ) / 2 : ℝ) *
        (∫ lam in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (1 : ℝ), ∫ y in Set.Ioi (1 : ℝ),
          |x - y| * (2 : ℝ) ^ (2 : ℕ) * Real.upperIncompleteGamma (-(2 : ℝ)) lam ^ (2 - 2) *
            lam ^ ((2 : ℝ) * ((2 : ℕ) - 2)) * Real.exp (-2 * lam * (x + y)) *
            (x * y) ^ (-(2 : ℝ) - 1)) <
      ∫ x : Fin 2 → ℝ, sampleGini 0 x
        ∂Measure.pi (fun _ : Fin 2 ↦ ProbabilityTheory.paretoMeasure 1 2) :=
  integral_sampleGini_pi_paretoMeasure_one_printed_lt le_rfl one_lt_two 0

/-! ### Finite-Sample Bias and Debiased / Plug-In Pareto Gini Estimators -/

/-- Maximum likelihood estimator $\hat{\alpha}^{\mathrm{MLE}}(\mathbf{x}) =
n / \sum_{i=1}^n \log(x_i)$ for $x_m = 1$. -/
noncomputable def paretoAlphaMLE {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) / ∑ i : Fin n, Real.log (x i)

/-- Definitional unfolding equation for `paretoAlphaMLE`. -/
theorem paretoAlphaMLE_def {n : ℕ} (x : Fin n → ℝ) :
    paretoAlphaMLE x = (n : ℝ) / ∑ i : Fin n, Real.log (x i) := by rfl

/-- Measurability of `paretoAlphaMLE`. -/
@[fun_prop]
theorem measurable_paretoAlphaMLE {n : ℕ} : Measurable (paretoAlphaMLE (n := n)) := by
  unfold paretoAlphaMLE
  exact measurable_const.div (Finset.measurable_sum Finset.univ fun i _ ↦
    Real.measurable_log.comp (measurable_pi_apply i))

/-- Method-of-moments estimator $\hat{\alpha}^{\mathrm{MoM}}(\mathbf{x}) =
\bar{x}_n / (\bar{x}_n - 1)$ for $x_m = 1$. -/
noncomputable def paretoAlphaMoM {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sampleMean x / (sampleMean x - 1)

/-- Definitional unfolding equation for `paretoAlphaMoM`. -/
theorem paretoAlphaMoM_def {n : ℕ} (x : Fin n → ℝ) :
    paretoAlphaMoM x = sampleMean x / (sampleMean x - 1) := by rfl

/-- Measurability of `paretoAlphaMoM`. -/
@[fun_prop]
theorem measurable_paretoAlphaMoM {n : ℕ} : Measurable (paretoAlphaMoM (n := n)) := by
  unfold paretoAlphaMoM
  exact measurable_sampleMean.div (measurable_sampleMean.sub measurable_const)

/-- Finite-sample bias $\mathrm{bias}(n, r, \alpha) =
\mathbb{E}_{\mathrm{Pareto}(1, \alpha)^{\otimes n}}[\widehat{G}_r(\mathbf{X})] -
G(\mathrm{Pareto}(1, \alpha))$. -/
noncomputable def paretoGiniBias (n : ℕ) (r α : ℝ) : ℝ :=
  (∫ x : Fin n → ℝ, sampleGini r x
      ∂Measure.pi fun _ : Fin n ↦ ProbabilityTheory.paretoMeasure 1 α) -
    popGini (ProbabilityTheory.paretoMeasure 1 α)

/-- Definitional unfolding equation for `paretoGiniBias`. -/
theorem paretoGiniBias_def (n : ℕ) (r α : ℝ) :
    paretoGiniBias n r α =
      (∫ x : Fin n → ℝ, sampleGini r x
          ∂Measure.pi fun _ : Fin n ↦ ProbabilityTheory.paretoMeasure 1 α) -
        popGini (ProbabilityTheory.paretoMeasure 1 α) := by rfl

/-- Closed-form triple-integral expression for `paretoGiniBias n r α` when $n \ge 2$ and
$\alpha > 1$. -/
theorem paretoGiniBias_eq {n : ℕ} (hn : 2 ≤ n) (r : ℝ) {α : ℝ} (hα : 1 < α) :
    paretoGiniBias n r α =
      ((n : ℝ) / 2) *
          (∫ lam in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (1 : ℝ), ∫ y in Set.Ioi (1 : ℝ),
            |x - y| * α ^ n * Real.upperIncompleteGamma (-α) lam ^ (n - 2) *
              lam ^ (α * ((n : ℝ) - 2)) * Real.exp (-lam * (x + y)) * (x * y) ^ (-α - 1)) -
        1 / (2 * α - 1) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one (zero_lt_one.trans hα)
  rw [paretoGiniBias_def,
    expectation_sampleGini_paretoMeasure_one hn hα r
      (X := fun (i : Fin n) (x : Fin n → ℝ) ↦ x i)
      (ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id)
      (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩),
    popGini_paretoMeasure zero_lt_one hα]

/-- Bias-corrected sample Gini estimator $\widehat{G}^{\mathrm{debiased}}(r, \alpha, \mathbf{x}) =
\widehat{G}_r(\mathbf{x}) - \mathrm{bias}(n, r, \alpha)$. -/
noncomputable def sampleGiniDebiased {n : ℕ} (r α : ℝ) (x : Fin n → ℝ) : ℝ :=
  sampleGini r x - paretoGiniBias n r α

/-- Definitional unfolding equation for `sampleGiniDebiased`. -/
theorem sampleGiniDebiased_def {n : ℕ} (r α : ℝ) (x : Fin n → ℝ) :
    sampleGiniDebiased r α x = sampleGini r x - paretoGiniBias n r α := by rfl

/-- Measurability of `sampleGiniDebiased r α`. -/
@[fun_prop]
theorem measurable_sampleGiniDebiased {n : ℕ} (r α : ℝ) :
    Measurable (sampleGiniDebiased (n := n) r α) := by
  unfold sampleGiniDebiased; exact (measurable_sampleGini r).sub measurable_const

/-- Positive scale invariance of `sampleGiniDebiased`. -/
theorem sampleGiniDebiased_const_mul {n : ℕ} {c : ℝ} (hc : 0 < c) (r α : ℝ) (x : Fin n → ℝ) :
    sampleGiniDebiased r α (fun i ↦ c * x i) = sampleGiniDebiased r α x := by
  rw [sampleGiniDebiased_def, sampleGiniDebiased_def, sampleGini_const_mul hc]

/-- MLE-debiased sample Gini estimator $\widehat{G}^{\mathrm{MLE\text{-}debiased}}(r, \mathbf{x}) =
\widehat{G}_r(\mathbf{x}) - \mathrm{bias}(n, r, \hat{\alpha}^{\mathrm{MLE}}(\mathbf{x}))$. -/
noncomputable def sampleGiniMLEDebiased {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : ℝ :=
  sampleGiniDebiased r (paretoAlphaMLE x) x

/-- Definitional unfolding equation for `sampleGiniMLEDebiased`. -/
theorem sampleGiniMLEDebiased_def {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    sampleGiniMLEDebiased r x = sampleGiniDebiased r (paretoAlphaMLE x) x := by rfl

/-- MoM-debiased sample Gini estimator $\widehat{G}^{\mathrm{MoM\text{-}debiased}}(r, \mathbf{x}) =
\widehat{G}_r(\mathbf{x}) - \mathrm{bias}(n, r, \hat{\alpha}^{\mathrm{MoM}}(\mathbf{x}))$. -/
noncomputable def sampleGiniMoMDebiased {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : ℝ :=
  sampleGiniDebiased r (paretoAlphaMoM x) x

/-- Definitional unfolding equation for `sampleGiniMoMDebiased`. -/
theorem sampleGiniMoMDebiased_def {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    sampleGiniMoMDebiased r x = sampleGiniDebiased r (paretoAlphaMoM x) x := by rfl

/-- Direct MLE plug-in estimator $\widehat{G}^{\mathrm{MLE}}(\mathbf{x}) =
(2\hat{\alpha}^{\mathrm{MLE}}(\mathbf{x}) - 1)^{-1}$. -/
noncomputable def paretoGiniMLEPlugin {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (2 * paretoAlphaMLE x - 1)⁻¹

/-- Definitional unfolding equation for `paretoGiniMLEPlugin`. -/
theorem paretoGiniMLEPlugin_def {n : ℕ} (x : Fin n → ℝ) :
    paretoGiniMLEPlugin x = (2 * paretoAlphaMLE x - 1)⁻¹ := by rfl

/-- Direct MoM plug-in estimator $\widehat{G}^{\mathrm{MoM}}(\mathbf{x}) =
(2\hat{\alpha}^{\mathrm{MoM}}(\mathbf{x}) - 1)^{-1}$. -/
noncomputable def paretoGiniMoMPlugin {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (2 * paretoAlphaMoM x - 1)⁻¹

/-- Definitional unfolding equation for `paretoGiniMoMPlugin`. -/
theorem paretoGiniMoMPlugin_def {n : ℕ} (x : Fin n → ℝ) :
    paretoGiniMoMPlugin x = (2 * paretoAlphaMoM x - 1)⁻¹ := by rfl

/-- Unbiasedness of $\widehat{G}^{\mathrm{debiased}}$ in terms of `popGini` at the true shape
parameter $\alpha$ for $X_1, \dots, X_n \sim \mathrm{Pareto}(1, \alpha)$ ($n \ge 2$). -/
theorem expectation_sampleGiniDebiased_true_alpha_eq_popGini
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {α : ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.paretoMeasure 1 α) ℙ) :
    ∫ ω, sampleGiniDebiased r α (fun i ↦ X i ω) ∂ℙ =
      popGini (ProbabilityTheory.paretoMeasure 1 α) := by
  have hInt : Integrable (fun ω ↦ sampleGini r (fun i ↦ X i ω)) ℙ :=
    integrable_sampleGini hn r (fun i ↦ (hLaw i).aemeasurable)
      (fun i ↦ ae_nonneg_of_hasLaw_pareto_one (hLaw i))
  have hExpEq : (∫ ω, sampleGini r (fun i ↦ X i ω) ∂ℙ) =
      ∫ x : Fin n → ℝ, sampleGini r x
        ∂Measure.pi fun _ : Fin n ↦ ProbabilityTheory.paretoMeasure 1 α := by
    simpa [Function.comp_def] using (hasLaw_pi_of_iIndepFun hIndep hLaw).integral_comp
      (measurable_sampleGini r).aestronglyMeasurable
  simp_rw [sampleGiniDebiased_def]
  rw [integral_sub hInt (integrable_const _), integral_const, probReal_univ, one_smul,
    hExpEq, paretoGiniBias_def]; ring

/-- **Exact unbiasedness of $\widehat{G}^{\mathrm{debiased}}$ at the true shape parameter
$\alpha > 1$:** for i.i.d. observations $X_1, \dots, X_n \sim \mathrm{Pareto}(1, \alpha)$
($n \ge 2$),
$$\mathbb{E}[\widehat{G}^{\mathrm{debiased}}(r, \alpha, \mathbf{X})] = \frac{1}{2\alpha - 1}.$$ -/
theorem expectation_sampleGiniDebiased_true_alpha
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {α : ℝ} (hα : 1 < α) (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.paretoMeasure 1 α) ℙ) :
    ∫ ω, sampleGiniDebiased r α (fun i ↦ X i ω) ∂ℙ = 1 / (2 * α - 1) := by
  rw [expectation_sampleGiniDebiased_true_alpha_eq_popGini hn r hIndep hLaw,
    popGini_paretoMeasure zero_lt_one hα]

/-- **Scale-invariant unbiasedness of $\widehat{G}^{\mathrm{debiased}}$ at the true shape parameter
$\alpha > 1$:** for i.i.d. observations $X_1, \dots, X_n \sim \mathrm{Pareto}(x_m, \alpha)$ with
arbitrary scale $x_m > 0$ and $n \ge 2$,
$$\mathbb{E}[\widehat{G}^{\mathrm{debiased}}(r, \alpha, \mathbf{X})] =
  G(\mathrm{Pareto}(x_m, \alpha)).$$ -/
theorem expectation_sampleGiniDebiased_true_alpha_of_pos
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ} {x_m α : ℝ} (hx_m : 0 < x_m) (hα : 1 < α)
    (r : ℝ) (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.paretoMeasure x_m α) ℙ) :
    ∫ ω, sampleGiniDebiased r α (fun i ↦ X i ω) ∂ℙ =
      popGini (ProbabilityTheory.paretoMeasure x_m α) := by
  have hinv_pos : 0 < x_m⁻¹ := inv_pos.mpr hx_m
  let Y : Fin n → Ω → ℝ := fun i ω ↦ x_m⁻¹ * X i ω
  have hIndepY : ProbabilityTheory.iIndepFun Y ℙ :=
    hIndep.comp (fun _ y ↦ x_m⁻¹ * y) (fun _ ↦ measurable_const_mul x_m⁻¹)
  have hLawY : ∀ i, ProbabilityTheory.HasLaw (Y i) (ProbabilityTheory.paretoMeasure 1 α) ℙ := by
    intro i
    refine ⟨(measurable_const_mul x_m⁻¹).comp_aemeasurable (hLaw i).aemeasurable, ?_⟩
    change Measure.map ((x_m⁻¹ * ·) ∘ X i) ℙ = ProbabilityTheory.paretoMeasure 1 α
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul x_m⁻¹).aemeasurable
      (hLaw i).aemeasurable, (hLaw i).map_eq,
      paretoMeasure_map_const_mul hx_m (zero_lt_one.trans hα) hinv_pos, inv_mul_cancel₀ hx_m.ne']
  have hcongr : (fun ω ↦ sampleGiniDebiased r α (fun i ↦ X i ω)) =
      fun ω ↦ sampleGiniDebiased r α (fun i ↦ Y i ω) := by
    ext ω; exact (sampleGiniDebiased_const_mul hinv_pos r α (fun i ↦ X i ω)).symm
  rw [hcongr, expectation_sampleGiniDebiased_true_alpha_eq_popGini hn r hIndepY hLawY,
    popGini_paretoMeasure zero_lt_one hα, popGini_paretoMeasure hx_m hα]

/-- Unconditional canonical product-space realization of scale-invariant debiasing
unbiasedness on `Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.paretoMeasure x_m α)`. -/
theorem integral_sampleGiniDebiased_pi_paretoMeasure
    {n : ℕ} (hn : 2 ≤ n) {x_m α : ℝ} (hx_m : 0 < x_m) (hα : 1 < α) (r : ℝ) :
    ∫ x : Fin n → ℝ, sampleGiniDebiased r α x
        ∂Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.paretoMeasure x_m α) =
      popGini (ProbabilityTheory.paretoMeasure x_m α) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure x_m α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure hx_m (zero_lt_one.trans hα)
  exact expectation_sampleGiniDebiased_true_alpha_of_pos hn hx_m hα r
    (X := fun (i : Fin n) (x : Fin n → ℝ) ↦ x i)
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩)

end Papers.arxiv_2509_14428
