module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giuseppe Toscani,
   "Energy distance and evolution problems: a promising tool for kinetic equations",
   arXiv:2510.09123, https://arxiv.org/abs/2510.09123v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# One-Dimensional Cramér Distance, Fourier Representations, and Gini Index

This file formalizes Section 2 (one-dimensional Cramér distance and Gini index) of
Auricchio and Toscani, *"Energy distance and evolution problems: a promising tool for kinetic
equations"* (`arXiv:2510.09123`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_09123.HasFiniteMoment`: finite `s`-th absolute moment predicate
  for a measure on `ℝ`.
* `Papers.arxiv_2510_09123.integral_id_eq_cdf`: mean value formula in terms of the cumulative
  distribution function.
* `Papers.arxiv_2510_09123.cramerDist` and `Papers.arxiv_2510_09123.cramerDistDensity`:
  one-dimensional Cramér distance and its specialization to probability densities, together with
  metric properties of `Real.sqrt (cramerDist μ ν)`.
* `Papers.arxiv_2510_09123.paperCharFun` and
  `Papers.arxiv_2510_09123.paperFourierTransform`: angular-frequency characteristic function
  and Fourier transform, Parseval identity `cramerDist_eq_parseval`, and characteristic-function
  representation `cramerDist_eq_fourier_charFun`.
* `Papers.arxiv_2510_09123.cdf_map_min`,
  `Papers.arxiv_2510_09123.integral_abs_sub_prod_eq`, and
  `Papers.arxiv_2510_09123.cramerDist_eq_energy`: expectation representation of the
  one-dimensional Cramér distance.
* `Papers.arxiv_2510_09123.giniIndex`, `Papers.arxiv_2510_09123.giniIndex_le_one`,
  `Papers.arxiv_2510_09123.giniIndex_eq_one_sub`, and
  `Papers.arxiv_2510_09123.giniIndex_erratum_counterexample`: Gini index, its upper bound,
  corrected survival representation, and counterexample to the missing factor of `2` in the
  source paper's survival formula.

## Source correspondence

- `Energy-RM.tex`, Section 2 (`\label{sec:basic}`, lines 256–346):
  - Eq. `(2.1)`: `ProbabilityTheory.cdf`, `cdf_eq_measureReal_Iic`.
  - Space `P_s(\mathbb{R})`: `HasFiniteMoment`.
  - Eq. `(2.2)`: `integral_id_eq_cdf`.
  - Eq. `(2.3)`: `cramerDist`, `cramerDistDensity`, `sqrt_cramerDist_triangle`,
    `cramerDist_eq_zero_iff`.
  - Eq. `(2.4)`: `cramerDist_eq_parseval`, `cramerDist_eq_parseval_fourier`.
  - Eq. `(2.5)`: `paperFourierTransform_cdf_sub_cdf`,
    `cramerDist_eq_fourier_charFun`.
  - Eq. `(2.6)`: `cramerDist_eq_energy`.
  - Eq. `(2.7)`: `giniIndex`, `giniIndex_le_one`.
  - Eq. `(2.8)`: `giniIndex_eq_one_sub` (corrected) and
    `giniIndex_erratum_counterexample` (counterexample to printed formula).
  - Eq. `(2.9)`: `cdf_map_min`, `integral_abs_sub_prod_eq`.

## Formalization Notes

* In Section 2 (`\label{Gini2}`, Eq. `(2.8)`), the survival representation of the Gini index is
  printed as `1 - (2 E(X))⁻¹ ∫₀^∞ (1 - F(x))² dx`, with an extraneous factor of `2` in the
  denominator. The true identity is `giniIndex_eq_one_sub`, with prefactor `(E(X))⁻¹`, as
  witnessed on the uniform distribution on `[0, 1]` by `giniIndex_erratum_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal FourierTransform Real

namespace Papers.arxiv_2510_09123

noncomputable section

/-! ### Cumulative distribution functions and finite moments -/

/-- The cumulative distribution function at `x` equals the probability of `(-∞, x]`. -/
theorem cdf_eq_measureReal_Iic (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdf μ x = μ.real (Iic x) :=
  cdf_eq_real μ x

/-- A measure `μ` on `ℝ` has finite `s`-th absolute moment when `x ↦ |x| ^ s` is `μ`-integrable. -/
def HasFiniteMoment (μ : Measure ℝ) (s : ℝ) : Prop :=
  Integrable (fun x : ℝ ↦ |x| ^ s) μ

theorem hasFiniteMoment_def (μ : Measure ℝ) (s : ℝ) :
    HasFiniteMoment μ s ↔ Integrable (fun x : ℝ ↦ |x| ^ s) μ :=
  Iff.rfl

@[simp]
theorem hasFiniteMoment_one_iff_integrable_id (μ : Measure ℝ) :
    HasFiniteMoment μ 1 ↔ Integrable id μ := by
  simp only [HasFiniteMoment, Real.rpow_one]
  exact integrable_norm_iff aestronglyMeasurable_id

theorem integrable_id_of_hasFiniteMoment_one {μ : Measure ℝ} (hμ : HasFiniteMoment μ 1) :
    Integrable id μ :=
  (hasFiniteMoment_one_iff_integrable_id μ).1 hμ

/-- Moment spaces are nested: for a finite measure, a finite `s`-th moment yields a finite `r`-th
moment whenever `0 ≤ r ≤ s`. -/
theorem hasFiniteMoment_mono {μ : Measure ℝ} [IsFiniteMeasure μ] {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) (hμ : HasFiniteMoment μ s) :
    HasFiniteMoment μ r := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ r) μ :=
    ((continuous_abs.rpow_const fun x ↦ Or.inr hr).measurable).aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hμ).mono' hmeas (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) r)]
  rcases le_or_gt |x| 1 with hx | hx
  · exact (Real.rpow_le_one (abs_nonneg x) hx hr).trans (le_add_of_nonneg_right
      (Real.rpow_nonneg (abs_nonneg x) s))
  · exact (Real.rpow_le_rpow_of_exponent_le hx.le hrs).trans (le_add_of_nonneg_left zero_le_one)

theorem hasFiniteMoment_one_of_le {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ}
    (hs : 1 ≤ s) (hμ : HasFiniteMoment μ s) :
    HasFiniteMoment μ 1 :=
  hasFiniteMoment_mono zero_le_one hs hμ

/-! ### Mean value formula via cumulative distribution functions -/

private theorem integrableOn_cdf_Iic_zero_and_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment μ 1) :
    IntegrableOn (cdf μ) (Iic 0) volume ∧
      ∫ x in Iic (0 : ℝ), cdf μ x = -∫ y in Iic (0 : ℝ), y ∂μ := by
  have hid : Integrable id μ := integrable_id_of_hasFiniteMoment_one hμ
  have hmeas_cdf : Measurable (cdf μ) := (monotone_cdf μ).measurable
  have hprod_meas : Measurable fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
      measurable_const
  have htonelli :
      (∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (cdf μ x)) =
        ∫⁻ y, (∫⁻ x in Iic (0 : ℝ), if y ≤ x then (1 : ℝ≥0∞) else 0) ∂μ := by
    calc
      (∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (cdf μ x))
          = ∫⁻ x in Iic (0 : ℝ), (∫⁻ y, if y ≤ x then (1 : ℝ≥0∞) else 0 ∂μ) := by
            refine lintegral_congr fun x ↦ ?_
            rw [ofReal_cdf μ x]
            have hIic : (fun y : ℝ ↦ if y ≤ x then (1 : ℝ≥0∞) else 0) =
                (Iic x).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
              ext y; simp [Set.indicator_apply, mem_Iic]
            rw [hIic, lintegral_indicator_const measurableSet_Iic, one_mul]
      _ = ∫⁻ y, (∫⁻ x in Iic (0 : ℝ), if y ≤ x then (1 : ℝ≥0∞) else 0) ∂μ :=
            lintegral_lintegral_swap hprod_meas.aemeasurable
  have hinner (y : ℝ) :
      (∫⁻ x in Iic (0 : ℝ), if y ≤ x then (1 : ℝ≥0∞) else 0) =
        (Iic (0 : ℝ)).indicator (fun z ↦ ENNReal.ofReal (-z)) y := by
    by_cases hy : y ≤ 0
    · have hind : (fun x : ℝ ↦ if y ≤ x then (1 : ℝ≥0∞) else 0) =
          (Ici y).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x; simp [Set.indicator_apply, mem_Ici]
      rw [hind, lintegral_indicator_const measurableSet_Ici, one_mul,
        Measure.restrict_apply measurableSet_Ici, Ici_inter_Iic, Real.volume_Icc, zero_sub,
        indicator_of_mem (mem_Iic.mpr hy)]
    · have heq : (fun x : ℝ ↦ if y ≤ x then (1 : ℝ≥0∞) else 0) =ᵐ[volume.restrict (Iic 0)]
          fun _ ↦ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
        have hlt : x < y := lt_of_le_of_lt hx (not_le.mp hy)
        simp [hlt.not_ge]
      rw [lintegral_congr_ae heq, lintegral_zero, indicator_of_notMem (by simpa using hy)]
  have hlin_eq :
      (∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (cdf μ x)) =
        ∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (-y) ∂μ := by
    rw [htonelli]
    simp_rw [hinner]
    exact lintegral_indicator measurableSet_Iic _
  have hfin : (∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (-y) ∂μ) < ∞ := by
    have hle : (∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (-y) ∂μ) ≤ ∫⁻ y, ‖y‖ₑ ∂μ := by
      refine (lintegral_mono' Measure.restrict_le_self fun y ↦ ?_).trans_eq rfl
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs y)
    exact hle.trans_lt hid.hasFiniteIntegral
  have hint_cdf : IntegrableOn (cdf μ) (Iic 0) volume := by
    refine ⟨hmeas_cdf.aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (∫⁻ x in Iic (0 : ℝ), ‖cdf μ x‖ₑ) =
        ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (cdf μ x) := by
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (cdf_nonneg μ x)]
    rw [heq, hlin_eq]
    exact hfin
  refine ⟨hint_cdf, ?_⟩
  have hlhs : ∫ x in Iic (0 : ℝ), cdf μ x =
      (∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (cdf μ x)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ cdf_nonneg μ x)
      hmeas_cdf.aestronglyMeasurable.restrict]
  have hrhs : ∫ y in Iic (0 : ℝ), (-y) ∂μ =
      (∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (-y) ∂μ).toReal := by
    refine integral_eq_lintegral_of_nonneg_ae ?_ (continuous_neg.aestronglyMeasurable.restrict)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    exact neg_nonneg.mpr hy
  rw [hlhs, hlin_eq, ← hrhs, integral_neg]

theorem integrableOn_cdf_Iic_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment μ 1) :
    IntegrableOn (cdf μ) (Iic 0) volume :=
  (integrableOn_cdf_Iic_zero_and_eq μ hμ).1

theorem integral_cdf_Iic_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment μ 1) :
    ∫ x in Iic (0 : ℝ), cdf μ x = -∫ y in Iic (0 : ℝ), y ∂μ :=
  (integrableOn_cdf_Iic_zero_and_eq μ hμ).2

private theorem integrableOn_one_sub_cdf_Ioi_zero_and_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment μ 1) :
    IntegrableOn (fun x ↦ 1 - cdf μ x) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), (1 - cdf μ x) = ∫ y in Ioi (0 : ℝ), y ∂μ := by
  have hid : Integrable id μ := integrable_id_of_hasFiniteMoment_one hμ
  have hmeas_surv : Measurable (fun x ↦ 1 - cdf μ x) :=
    measurable_const.sub (monotone_cdf μ).measurable
  have hprod_meas : Measurable fun p : ℝ × ℝ ↦
      if p.1 < p.2 then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
      measurable_const
  have htonelli :
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - cdf μ x)) =
        ∫⁻ y, (∫⁻ x in Ioi (0 : ℝ), if x < y then (1 : ℝ≥0∞) else 0) ∂μ := by
    calc
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - cdf μ x))
          = ∫⁻ x in Ioi (0 : ℝ), (∫⁻ y, if x < y then (1 : ℝ≥0∞) else 0 ∂μ) := by
            refine lintegral_congr fun x ↦ ?_
            rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_def,
              ENNReal.ofReal_toReal (measure_ne_top μ (Ioi x))]
            have hIoi : (fun y : ℝ ↦ if x < y then (1 : ℝ≥0∞) else 0) =
                (Ioi x).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
              ext y; simp [Set.indicator_apply, mem_Ioi]
            rw [hIoi, lintegral_indicator_const measurableSet_Ioi, one_mul]
      _ = ∫⁻ y, (∫⁻ x in Ioi (0 : ℝ), if x < y then (1 : ℝ≥0∞) else 0) ∂μ :=
            lintegral_lintegral_swap hprod_meas.aemeasurable
  have hinner (y : ℝ) :
      (∫⁻ x in Ioi (0 : ℝ), if x < y then (1 : ℝ≥0∞) else 0) =
        (Ioi (0 : ℝ)).indicator ENNReal.ofReal y := by
    by_cases hy : 0 < y
    · have hind : (fun x : ℝ ↦ if x < y then (1 : ℝ≥0∞) else 0) =
          (Iio y).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x; simp [Set.indicator_apply, mem_Iio]
      rw [hind, lintegral_indicator_const measurableSet_Iio, one_mul,
        Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo, sub_zero,
        indicator_of_mem (mem_Ioi.mpr hy)]
    · have heq : (fun x : ℝ ↦ if x < y then (1 : ℝ≥0∞) else 0) =ᵐ[volume.restrict (Ioi 0)]
          fun _ ↦ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hle : y ≤ x := (not_lt.mp hy).trans hx.le
        simp [hle.not_gt]
      rw [lintegral_congr_ae heq, lintegral_zero, indicator_of_notMem (by simpa using hy)]
  have hlin_eq :
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - cdf μ x)) =
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal y ∂μ := by
    rw [htonelli]
    simp_rw [hinner]
    exact lintegral_indicator measurableSet_Ioi _
  have hfin : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal y ∂μ) < ∞ := by
    have hle : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal y ∂μ) ≤ ∫⁻ y, ‖y‖ₑ ∂μ := by
      refine (lintegral_mono' Measure.restrict_le_self fun y ↦ ?_).trans_eq rfl
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self y)
    exact hle.trans_lt hid.hasFiniteIntegral
  have hint_surv : IntegrableOn (fun x ↦ 1 - cdf μ x) (Ioi 0) volume := by
    refine ⟨hmeas_surv.aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (∫⁻ x in Ioi (0 : ℝ), ‖1 - cdf μ x‖ₑ) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - cdf μ x) := by
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one μ x))]
    rw [heq, hlin_eq]
    exact hfin
  refine ⟨hint_surv, ?_⟩
  have hlhs : ∫ x in Ioi (0 : ℝ), (1 - cdf μ x) =
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (1 - cdf μ x)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sub_nonneg.mpr (cdf_le_one μ x))
      hmeas_surv.aestronglyMeasurable.restrict]
  have hrhs : ∫ y in Ioi (0 : ℝ), y ∂μ =
      (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal y ∂μ).toReal := by
    refine integral_eq_lintegral_of_nonneg_ae ?_ (continuous_id.aestronglyMeasurable.restrict)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact hy.le
  rw [hlhs, hlin_eq, ← hrhs]

theorem integrableOn_one_sub_cdf_Ioi_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment μ 1) :
    IntegrableOn (fun x ↦ 1 - cdf μ x) (Ioi 0) volume :=
  (integrableOn_one_sub_cdf_Ioi_zero_and_eq μ hμ).1

theorem integral_one_sub_cdf_Ioi_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment μ 1) :
    ∫ x in Ioi (0 : ℝ), (1 - cdf μ x) = ∫ y in Ioi (0 : ℝ), y ∂μ :=
  (integrableOn_one_sub_cdf_Ioi_zero_and_eq μ hμ).2

/-- **Mean value formula via the CDF**: for a probability measure on `ℝ` with finite first
moment, `E(X) = -∫_{-∞}^0 F(x) dx + ∫_0^{∞} (1 - F(x)) dx`. -/
theorem integral_id_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment μ 1) :
    ∫ x, x ∂μ = -(∫ x in Iic (0 : ℝ), cdf μ x) + ∫ x in Ioi (0 : ℝ), (1 - cdf μ x) := by
  have hid : Integrable id μ := integrable_id_of_hasFiniteMoment_one hμ
  rw [integral_cdf_Iic_zero μ hμ, integral_one_sub_cdf_Ioi_zero μ hμ, neg_neg]
  have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hid
  rw [compl_Iic] at hsplit
  exact hsplit.symm

/-! ### `L¹` and `L²` integrability of differences of CDFs -/

/-- The difference `cdf μ - cdf ν` of two CDFs of distributions with finite first moment is
integrable on `ℝ`. -/
theorem integrable_cdf_sub_cdf {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    Integrable (fun x : ℝ ↦ cdf μ x - cdf ν x) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ cdf μ x - cdf ν x) volume :=
    ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable).aestronglyMeasurable
  have hIic : IntegrableOn (fun x : ℝ ↦ cdf μ x - cdf ν x) (Iic 0) volume := by
    refine ((integrableOn_cdf_Iic_zero μ hμ).add (integrableOn_cdf_Iic_zero ν hν)).mono'
      hmeas.restrict (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (cdf_nonneg μ x),
      abs_of_nonneg (cdf_nonneg ν x)])
  have hIoi : IntegrableOn (fun x : ℝ ↦ cdf μ x - cdf ν x) (Ioi 0) volume := by
    refine ((integrableOn_one_sub_cdf_Ioi_zero μ hμ).add
      (integrableOn_one_sub_cdf_Ioi_zero ν hν)).mono' hmeas.restrict (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, show cdf μ x - cdf ν x =
      (1 - cdf ν x) - (1 - cdf μ x) by ring]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sub_nonneg.mpr (cdf_le_one ν x)),
        abs_of_nonneg (sub_nonneg.mpr (cdf_le_one μ x)), add_comm])
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

theorem integrable_cdf_sub_cdf_sq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    Integrable (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2) volume := by
  have hint := integrable_cdf_sub_cdf hμ hν
  refine hint.norm.mono' (((monotone_cdf μ).measurable.sub
    (monotone_cdf ν).measurable).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hle : |cdf μ x - cdf ν x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [cdf_nonneg μ x, cdf_le_one μ x, cdf_nonneg ν x, cdf_le_one ν x]
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, sq, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) hle

theorem memLp_cdf_sub_cdf_two {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    MemLp (fun x : ℝ ↦ cdf μ x - cdf ν x) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ cdf μ x - cdf ν x) volume :=
    ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hmeas).2 (integrable_cdf_sub_cdf_sq hμ hν)

theorem integrable_ofReal_cdf_sub_cdf {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    Integrable (fun x : ℝ ↦ ((cdf μ x - cdf ν x : ℝ) : ℂ)) volume :=
  (integrable_cdf_sub_cdf hμ hν).ofReal

theorem memLp_ofReal_cdf_sub_cdf_two {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    MemLp (fun x : ℝ ↦ ((cdf μ x - cdf ν x : ℝ) : ℂ)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ((cdf μ x - cdf ν x : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp
      ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using integrable_cdf_sub_cdf_sq hμ hν

/-! ### Cramér distance and metric properties -/

/-- **One-dimensional Cramér distance** between two probability measures on `ℝ`:
`d(μ, ν) = ∫ (cdf μ x - cdf ν x)^2 dx`. -/
def cramerDist (μ ν : Measure ℝ) : ℝ :=
  ∫ x : ℝ, (cdf μ x - cdf ν x) ^ 2

theorem cramerDist_def (μ ν : Measure ℝ) :
    cramerDist μ ν = ∫ x : ℝ, (cdf μ x - cdf ν x) ^ 2 :=
  rfl

theorem cramerDist_nonneg (μ ν : Measure ℝ) : 0 ≤ cramerDist μ ν :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem cramerDist_symm (μ ν : Measure ℝ) : cramerDist μ ν = cramerDist ν μ := by
  simp only [cramerDist, sub_sq]
  congr 1 with x
  ring

@[simp]
theorem cramerDist_self (μ : Measure ℝ) : cramerDist μ μ = 0 := by
  simp [cramerDist]

private lemma eLpNorm_two_sq_eq_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hrw : ((∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹).toReal ^ 2 =
      (((∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ)).toReal := by
    rw [← Real.rpow_two, ENNReal.toReal_rpow]
  have hrpow : ((∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) =
      ∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ) := by
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  rw [hrw, hrpow]
  have hint : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have heq : (∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ)) = ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2) := by
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ← Real.rpow_two,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) zero_le_two]
  rw [heq, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hint.aestronglyMeasurable]

theorem cramerDist_eq_sq_norm_toLp {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    cramerDist μ ν = ‖(memLp_cdf_sub_cdf_two hμ hν).toLp (fun x ↦ cdf μ x - cdf ν x)‖ ^ 2 := by
  set h := memLp_cdf_sub_cdf_two hμ hν
  rw [Lp.norm_def]
  have he : eLpNorm (h.toLp (fun x ↦ cdf μ x - cdf ν x)) 2 volume =
      eLpNorm (fun x ↦ cdf μ x - cdf ν x) 2 volume :=
    eLpNorm_congr_ae h.coeFn_toLp
  rw [he, eLpNorm_two_sq_eq_integral_norm_sq h]
  simp [cramerDist]

theorem sqrt_cramerDist_nonneg (μ ν : Measure ℝ) : 0 ≤ Real.sqrt (cramerDist μ ν) :=
  Real.sqrt_nonneg _

theorem sqrt_cramerDist_symm (μ ν : Measure ℝ) :
    Real.sqrt (cramerDist μ ν) = Real.sqrt (cramerDist ν μ) := by
  rw [cramerDist_symm]

theorem sqrt_cramerDist_self (μ : Measure ℝ) : Real.sqrt (cramerDist μ μ) = 0 := by
  simp

/-- **Triangle inequality for `Real.sqrt (cramerDist · ·)`**, derived from the `L²(ℝ)` norm. -/
theorem sqrt_cramerDist_triangle {μ ν ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) (hρ : HasFiniteMoment ρ 1) :
    Real.sqrt (cramerDist μ ρ) ≤ Real.sqrt (cramerDist μ ν) + Real.sqrt (cramerDist ν ρ) := by
  rw [cramerDist_eq_sq_norm_toLp hμ hρ, cramerDist_eq_sq_norm_toLp hμ hν,
    cramerDist_eq_sq_norm_toLp hν hρ, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hadd :
      (memLp_cdf_sub_cdf_two hμ hρ).toLp (fun x ↦ cdf μ x - cdf ρ x) =
        (memLp_cdf_sub_cdf_two hμ hν).toLp (fun x ↦ cdf μ x - cdf ν x) +
          (memLp_cdf_sub_cdf_two hν hρ).toLp (fun x ↦ cdf ν x - cdf ρ x) := by
    ext1
    filter_upwards [(memLp_cdf_sub_cdf_two hμ hρ).coeFn_toLp,
      Lp.coeFn_add ((memLp_cdf_sub_cdf_two hμ hν).toLp _)
        ((memLp_cdf_sub_cdf_two hν hρ).toLp _),
      (memLp_cdf_sub_cdf_two hμ hν).coeFn_toLp,
      (memLp_cdf_sub_cdf_two hν hρ).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    ring
  rw [hadd]
  exact norm_add_le _ _

/-- Two probability measures with finite first moment have Cramér distance zero if and only if
they are equal. -/
theorem cramerDist_eq_zero_iff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    cramerDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact cramerDist_self μ⟩
  have hae : (fun x : ℝ ↦ (cdf μ x - cdf ν x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_cdf_sub_cdf_sq hμ hν)).1 h0
  have hae_cdf : ∀ᵐ x ∂volume, cdf μ x = cdf ν x := by
    filter_upwards [hae] with x hx
    rw [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at hx
    exact hx
  refine Measure.eq_of_cdf μ ν ?_
  ext x
  have hseq (n : ℕ) : ∃ y ∈ Ioo x (x + 1 / (n + 1 : ℝ)), cdf μ y = cdf ν y := by
    have hpos : 0 < volume (Ioo x (x + 1 / (n + 1 : ℝ))) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      linarith [div_pos zero_lt_one hn]
    by_contra! hne
    have hzero : volume (Ioo x (x + 1 / (n + 1 : ℝ))) = 0 :=
      measure_mono_null (fun y hy ↦ by simpa using hne y hy) (ae_iff.1 hae_cdf)
    exact hpos.ne' hzero
  choose y hy_mem hy_eq using hseq
  have htend : Tendsto y atTop (𝓝[>] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (hy_mem n).1⟩
    have hlim : Tendsto (fun n : ℕ ↦ x + 1 / (n + 1 : ℝ)) atTop (𝓝 (x + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ (hy_mem n).1.le) (fun n ↦ (hy_mem n).2.le)
  have htendμ : Tendsto (fun n ↦ cdf μ (y n)) atTop (𝓝 (cdf μ x)) :=
    ((cdf μ).right_continuous x).mono_left (nhdsWithin_mono x Ioi_subset_Ici_self) |>.comp htend
  have htendν : Tendsto (fun n ↦ cdf ν (y n)) atTop (𝓝 (cdf ν x)) :=
    ((cdf ν).right_continuous x).mono_left (nhdsWithin_mono x Ioi_subset_Ici_self) |>.comp htend
  exact tendsto_nhds_unique htendμ (htendν.congr' (Eventually.of_forall fun n ↦ (hy_eq n).symm))

theorem sqrt_cramerDist_eq_zero_iff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    Real.sqrt (cramerDist μ ν) = 0 ↔ μ = ν := by
  rw [Real.sqrt_eq_zero (cramerDist_nonneg μ ν), cramerDist_eq_zero_iff hμ hν]

/-- Cramér distance specialized to measures presented by real densities `f` and `g`. -/
def cramerDistDensity (f g : ℝ → ℝ) : ℝ :=
  cramerDist (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (volume.withDensity fun x ↦ ENNReal.ofReal (g x))

theorem cramerDistDensity_def (f g : ℝ → ℝ) :
    cramerDistDensity f g =
      cramerDist (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
  rfl

theorem cdf_withDensity_eq_setIntegral {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hf_nn : 0 ≤ᵐ[volume] f)
    (hf_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) (x : ℝ) :
    cdf (volume.withDensity fun t ↦ ENNReal.ofReal (f t)) x = ∫ t in Iic x, f t := by
  have hint : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity rfl hf hf_nn
  rw [cdf_eq_real]
  exact TauCeti.Probability.measureReal_withDensity_ofReal (ae_restrict_of_ae hf_nn)
    measurableSet_Iic hint.integrableOn.aemeasurable

theorem cramerDistDensity_eq_integral {f g : ℝ → ℝ}
    (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (hf_nn : 0 ≤ᵐ[volume] f) (hg_nn : 0 ≤ᵐ[volume] g)
    (hf_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hg_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))) :
    cramerDistDensity f g =
      ∫ x : ℝ, ((∫ t in Iic x, f t) - ∫ t in Iic x, g t) ^ 2 := by
  simp only [cramerDistDensity, cramerDist, cdf_withDensity_eq_setIntegral hf hf_nn hf_prob,
    cdf_withDensity_eq_setIntegral hg hg_nn hg_prob]

/-! ### Fourier and Parseval representations -/

/-- Characteristic function in the paper's angular-frequency convention:
`f̂(ξ) = ∫ exp (-i ξ x) dμ(x)`. -/
def paperCharFun (μ : Measure ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(Complex.I * ξ * x)) ∂μ

theorem paperCharFun_def (μ : Measure ℝ) (ξ : ℝ) :
    paperCharFun μ ξ = ∫ x : ℝ, Complex.exp (-(Complex.I * ξ * x)) ∂μ :=
  rfl

theorem paperCharFun_eq_charFun_neg (μ : Measure ℝ) (ξ : ℝ) :
    paperCharFun μ ξ = charFun μ (-ξ) := by
  rw [paperCharFun, charFun_apply_real]
  congr 1 with x
  congr 1
  push_cast
  ring

@[simp]
theorem paperCharFun_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    paperCharFun μ 0 = 1 := by
  simp [paperCharFun]

/-- Angular-frequency Fourier transform `∫ exp (-i ξ x) u(x) dx`. -/
def paperFourierTransform (u : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(Complex.I * ξ * x)) * u x

theorem paperFourierTransform_def (u : ℝ → ℂ) (ξ : ℝ) :
    paperFourierTransform u ξ = ∫ x : ℝ, Complex.exp (-(Complex.I * ξ * x)) * u x :=
  rfl

theorem paperFourierTransform_eq_fourier (u : ℝ → ℂ) (ξ : ℝ) :
    paperFourierTransform u ξ = 𝓕 u ((2 * Real.pi)⁻¹ * ξ) := by
  have h := TauCeti.integral_exp_smul_eq_fourier u ξ
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hexp : Complex.exp (-(Complex.I * ↑ξ * ↑x)) = Complex.exp (-(↑(ξ * x) * Complex.I)) := by
    congr 1
    push_cast
    ring
  simp only [hexp]

/-- Plancherel identity for `cramerDist` in Mathlib's `𝓕` convention. -/
theorem cramerDist_eq_integral_norm_fourier_sq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    cramerDist μ ν = ∫ ω : ℝ, ‖𝓕 (fun x : ℝ ↦ ((cdf μ x - cdf ν x : ℝ) : ℂ)) ω‖ ^ 2 := by
  set h : ℝ → ℂ := fun x ↦ ((cdf μ x - cdf ν x : ℝ) : ℂ)
  have hint : Integrable h volume := integrable_ofReal_cdf_sub_cdf hμ hν
  have h2 : MemLp h 2 volume := memLp_ofReal_cdf_sub_cdf_two hμ hν
  have hf2 : MemLp (𝓕 h) 2 volume := hint.memLp_fourier_two h2
  have hpl := hint.eLpNorm_fourier_two_eq h2
  have hsq : (eLpNorm (𝓕 h) 2 volume).toReal ^ 2 = (eLpNorm h 2 volume).toReal ^ 2 := by
    rw [hpl]
  rw [eLpNorm_two_sq_eq_integral_norm_sq hf2, eLpNorm_two_sq_eq_integral_norm_sq h2] at hsq
  calc
    cramerDist μ ν = ∫ x : ℝ, ‖h x‖ ^ 2 := by
      simp only [cramerDist, h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = ∫ ω : ℝ, ‖𝓕 h ω‖ ^ 2 := hsq.symm

/-- **Parseval identity** in `2π`-rescaled `𝓕` convention. -/
theorem cramerDist_eq_parseval_fourier {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    cramerDist μ ν =
      (2 * Real.pi)⁻¹ *
        ∫ ξ : ℝ, ‖𝓕 (fun x : ℝ ↦ ((cdf μ x - cdf ν x : ℝ) : ℂ)) (ξ / (2 * Real.pi))‖ ^ 2 := by
  rw [cramerDist_eq_integral_norm_fourier_sq hμ hν]
  have hcov := Measure.integral_comp_div
    (fun ω : ℝ ↦ ‖𝓕 (fun x : ℝ ↦ ((cdf μ x - cdf ν x : ℝ) : ℂ)) ω‖ ^ 2) (2 * Real.pi)
  rw [hcov, abs_of_pos (mul_pos two_pos Real.pi_pos), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]

/-- **Parseval identity** in the paper's angular-frequency convention. -/
theorem cramerDist_eq_parseval {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    cramerDist μ ν =
      (2 * Real.pi)⁻¹ *
        ∫ ξ : ℝ,
          ‖paperFourierTransform (fun x : ℝ ↦ ((cdf μ x - cdf ν x : ℝ) : ℂ)) ξ‖ ^ 2 := by
  rw [cramerDist_eq_parseval_fourier hμ hν]
  congr 2 with ξ
  rw [paperFourierTransform_eq_fourier, div_eq_inv_mul]

private lemma integrable_exp_neg_I_mul_cdf_Ioc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ξ a b : ℝ) :
    Integrable (Function.uncurry fun x y : ℝ ↦
      if y ≤ x then Complex.exp (-(Complex.I * ξ * x)) else 0)
      ((volume.restrict (Ioc a b)).prod μ) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p ↦ ?_)
  · refine Measurable.aestronglyMeasurable ?_
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    exact Complex.continuous_exp.measurable.comp (by fun_prop)
  · dsimp [Function.uncurry]
    split_ifs
    · have hre : (-(Complex.I * ↑ξ * ↑p.1)).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
    · simp

private lemma integrable_exp_neg_I_mul_surv_Ioc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ξ a b : ℝ) :
    Integrable (Function.uncurry fun x y : ℝ ↦
      if x < y then Complex.exp (-(Complex.I * ξ * x)) else 0)
      ((volume.restrict (Ioc a b)).prod μ) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p ↦ ?_)
  · refine Measurable.aestronglyMeasurable ?_
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
    exact Complex.continuous_exp.measurable.comp (by fun_prop)
  · dsimp [Function.uncurry]
    split_ifs
    · have hre : (-(Complex.I * ↑ξ * ↑p.1)).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
    · simp

private lemma intervalIntegral_exp_neg_I_mul {ξ : ℝ} (hξ : ξ ≠ 0) (a b : ℝ) :
    (∫ x in a..b, Complex.exp (-(Complex.I * ξ * x))) =
      (Complex.exp (-(Complex.I * ξ * a)) - Complex.exp (-(Complex.I * ξ * b))) /
        (Complex.I * ξ) := by
  have hc : -(Complex.I * (ξ : ℂ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hξ))
  have heq : (fun x : ℝ ↦ Complex.exp (-(Complex.I * ξ * x))) =
      fun x : ℝ ↦ Complex.exp ((-(Complex.I * ξ)) * x) := by
    ext x; ring_nf
  rw [heq, integral_exp_mul_complex hc]
  rw [div_neg, neg_div', neg_sub]
  ring_nf

private lemma norm_exp_sub_exp_div_le {ξ : ℝ} (hξ : ξ ≠ 0) (a b : ℝ) :
    ‖(Complex.exp (-(Complex.I * ξ * a)) - Complex.exp (-(Complex.I * ξ * b))) /
      (Complex.I * ξ)‖ ≤ 2 / |ξ| := by
  have ha : ‖Complex.exp (-(Complex.I * ξ * a))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hb : ‖Complex.exp (-(Complex.I * ξ * b))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [norm_div, Complex.norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  gcongr
  exact (norm_sub_le _ _).trans (by rw [ha, hb]; norm_num)

private lemma tendsto_integral_exp_cdf_Iic_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun n : ℕ ↦ ∫ x in (-n : ℝ)..0,
        Complex.exp (-(Complex.I * ξ * x)) * (cdf μ x : ℂ))
      atTop (𝓝 (∫ y in Iic (0 : ℝ),
        (Complex.exp (-(Complex.I * ξ * y)) - 1) / (Complex.I * ξ) ∂μ)) := by
  have hswap (n : ℕ) :
      (∫ x in (-n : ℝ)..0, Complex.exp (-(Complex.I * ξ * x)) * (cdf μ x : ℂ)) =
        ∫ y : ℝ, (∫ x in (-n : ℝ)..0,
          if y ≤ x then Complex.exp (-(Complex.I * ξ * x)) else 0) ∂μ := by
    have hrw : (fun x : ℝ ↦ Complex.exp (-(Complex.I * ξ * x)) * (cdf μ x : ℂ)) =
        fun x ↦ ∫ y : ℝ, (if y ≤ x then Complex.exp (-(Complex.I * ξ * x)) else 0) ∂μ := by
      ext x
      have hind : (fun y : ℝ ↦ if y ≤ x then Complex.exp (-(Complex.I * ξ * x)) else 0) =
          (Iic x).indicator (fun _ ↦ Complex.exp (-(Complex.I * ξ * x))) := by
        ext y; simp [Set.indicator_apply, mem_Iic]
      rw [hind, integral_indicator measurableSet_Iic, setIntegral_const, Complex.real_smul,
        cdf_eq_real, mul_comm]
    rw [hrw]
    have hle : (-n : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine intervalIntegral_integral_swap ?_
    rw [Set.uIoc_of_le hle]
    exact integrable_exp_neg_I_mul_cdf_Ioc μ ξ (-n) 0
  simp_rw [hswap]
  have hinner (n : ℕ) (y : ℝ) :
      (∫ x in (-n : ℝ)..0, if y ≤ x then Complex.exp (-(Complex.I * ξ * x)) else 0) =
        if y ≤ 0 then
          (Complex.exp (-(Complex.I * ξ * max (-n : ℝ) y)) - 1) / (Complex.I * ξ)
        else 0 := by
    have hn0 : (-n : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [intervalIntegral.integral_of_le hn0]
    by_cases hy : y ≤ 0
    · rw [ite_eq_left hy]
      have hae : (fun x : ℝ ↦ if y ≤ x then Complex.exp (-(Complex.I * ξ * x)) else 0) =ᵐ[
          volume.restrict (Ioc (-n : ℝ) 0)]
          (Ioc (max (-n : ℝ) y) 0).indicator (fun x ↦ Complex.exp (-(Complex.I * ξ * x))) := by
        have hnull : (volume.restrict (Ioc (-n : ℝ) 0)) {y} = 0 :=
          le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le
        have hmem : ∀ᵐ x ∂volume.restrict (Ioc (-n : ℝ) 0), x ≠ y := compl_mem_ae_iff.mpr hnull
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hmem] with x hx hxy
        simp only [Set.indicator_apply, mem_Ioc]
        by_cases h1 : y ≤ x
        · have hlt : y < x := lt_of_le_of_ne h1 (Ne.symm hxy)
          rw [ite_eq_left h1, ite_eq_left ⟨max_lt hx.1 hlt, hx.2⟩]
        · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 ((le_max_right _ _).trans h.1.le))]
      have hsub : Ioc (max (-n : ℝ) y) 0 ⊆ Ioc (-n : ℝ) 0 :=
        Ioc_subset_Ioc (le_max_left _ _) le_rfl
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left hsub,
        ← intervalIntegral.integral_of_le (max_le hn0 hy), intervalIntegral_exp_neg_I_mul hξ]
      simp [Complex.exp_zero]
    · rw [ite_eq_right hy]
      have hae : (fun x : ℝ ↦ if y ≤ x then Complex.exp (-(Complex.I * ξ * x)) else 0) =ᵐ[
          volume.restrict (Ioc (-n : ℝ) 0)] fun _ ↦ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hlt : x < y := lt_of_le_of_lt hx.2 (not_le.mp hy)
        simp [hlt.not_ge]
      rw [integral_congr_ae hae, integral_zero]
  simp_rw [hinner]
  have hrhs :
      (∫ y in Iic (0 : ℝ), (Complex.exp (-(Complex.I * ξ * y)) - 1) / (Complex.I * ξ) ∂μ) =
        ∫ y : ℝ, (if y ≤ 0 then
          (Complex.exp (-(Complex.I * ξ * y)) - 1) / (Complex.I * ξ) else 0) ∂μ := by
    have hind : (fun y : ℝ ↦ if y ≤ 0 then
        (Complex.exp (-(Complex.I * ξ * y)) - 1) / (Complex.I * ξ) else 0) =
        (Iic (0 : ℝ)).indicator (fun y ↦
          (Complex.exp (-(Complex.I * ξ * y)) - 1) / (Complex.I * ξ)) := by
      ext y; simp [Set.indicator_apply, mem_Iic]
    rw [hind, integral_indicator measurableSet_Iic]
  rw [hrhs]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 / |ξ|) ?_ (integrable_const _)
    (fun n ↦ ae_of_all μ fun y ↦ ?_) (ae_of_all μ fun y ↦ ?_)
  · intro n
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.ite measurableSet_Iic ?_ measurable_const
    exact ((Complex.continuous_exp.measurable.comp (by fun_prop)).sub measurable_const).div_const _
  · split_ifs
    · simpa [Complex.exp_zero] using norm_exp_sub_exp_div_le hξ (max (-n : ℝ) y) 0
    · simp only [norm_zero]; positivity
  · by_cases hy : y ≤ 0
    · simp only [ite_eq_left hy]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil (-y))] with n hn
      have hny : (-n : ℝ) ≤ y := by
        have hle : -y ≤ (n : ℝ) := (Nat.le_ceil (-y)).trans (Nat.cast_le.mpr hn)
        linarith
      rw [max_eq_right hny]
    · simp [hy]

private lemma tendsto_integral_exp_surv_Ioi_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..n,
        Complex.exp (-(Complex.I * ξ * x)) * ((1 - cdf μ x : ℝ) : ℂ))
      atTop (𝓝 (∫ y in Ioi (0 : ℝ),
        (1 - Complex.exp (-(Complex.I * ξ * y))) / (Complex.I * ξ) ∂μ)) := by
  have hswap (n : ℕ) :
      (∫ x in (0 : ℝ)..n, Complex.exp (-(Complex.I * ξ * x)) * ((1 - cdf μ x : ℝ) : ℂ)) =
        ∫ y : ℝ, (∫ x in (0 : ℝ)..n,
          if x < y then Complex.exp (-(Complex.I * ξ * x)) else 0) ∂μ := by
    have hrw : (fun x : ℝ ↦ Complex.exp (-(Complex.I * ξ * x)) * ((1 - cdf μ x : ℝ) : ℂ)) =
        fun x ↦ ∫ y : ℝ, (if x < y then Complex.exp (-(Complex.I * ξ * x)) else 0) ∂μ := by
      ext x
      have hind : (fun y : ℝ ↦ if x < y then Complex.exp (-(Complex.I * ξ * x)) else 0) =
          (Ioi x).indicator (fun _ ↦ Complex.exp (-(Complex.I * ξ * x))) := by
        ext y; simp [Set.indicator_apply, mem_Ioi]
      rw [hind, integral_indicator measurableSet_Ioi, setIntegral_const, Complex.real_smul,
        Measure.measureReal_Ioi_eq_one_sub_cdf, mul_comm]
    rw [hrw]
    have hle : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine intervalIntegral_integral_swap ?_
    rw [Set.uIoc_of_le hle]
    exact integrable_exp_neg_I_mul_surv_Ioc μ ξ 0 n
  simp_rw [hswap]
  have hinner (n : ℕ) (y : ℝ) :
      (∫ x in (0 : ℝ)..n, if x < y then Complex.exp (-(Complex.I * ξ * x)) else 0) =
        if 0 < y then
          (1 - Complex.exp (-(Complex.I * ξ * min (n : ℝ) y))) / (Complex.I * ξ)
        else 0 := by
    have h0n : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [intervalIntegral.integral_of_le h0n]
    by_cases hy : 0 < y
    · rw [ite_eq_left hy]
      have hae : (fun x : ℝ ↦ if x < y then Complex.exp (-(Complex.I * ξ * x)) else 0) =ᵐ[
          volume.restrict (Ioc 0 (n : ℝ))]
          (Ioc 0 (min (n : ℝ) y)).indicator (fun x ↦ Complex.exp (-(Complex.I * ξ * x))) := by
        have hnull : (volume.restrict (Ioc 0 (n : ℝ))) {y} = 0 :=
          le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le
        have hmem : ∀ᵐ x ∂volume.restrict (Ioc 0 (n : ℝ)), x ≠ y := compl_mem_ae_iff.mpr hnull
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hmem] with x hx hxy
        simp only [Set.indicator_apply, mem_Ioc]
        by_cases h1 : x < y
        · rw [ite_eq_left h1, ite_eq_left ⟨hx.1, le_min hx.2 h1.le⟩]
        · rw [ite_eq_right h1]
          have hnmem : ¬ (0 < x ∧ x ≤ min (n : ℝ) y) := fun h ↦ by
            have hxy' : x ≤ y := h.2.trans (min_le_right _ _)
            exact hxy (le_antisymm hxy' (not_lt.mp h1))
          rw [ite_eq_right hnmem]
      have hsub : Ioc 0 (min (n : ℝ) y) ⊆ Ioc 0 (n : ℝ) :=
        Ioc_subset_Ioc le_rfl (min_le_left _ _)
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left hsub,
        ← intervalIntegral.integral_of_le (le_min h0n hy.le), intervalIntegral_exp_neg_I_mul hξ]
      simp [Complex.exp_zero]
    · rw [ite_eq_right hy]
      have hae : (fun x : ℝ ↦ if x < y then Complex.exp (-(Complex.I * ξ * x)) else 0) =ᵐ[
          volume.restrict (Ioc 0 (n : ℝ))] fun _ ↦ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hle : y ≤ x := (not_lt.mp hy).trans hx.1.le
        simp [hle.not_gt]
      rw [integral_congr_ae hae, integral_zero]
  simp_rw [hinner]
  have hrhs :
      (∫ y in Ioi (0 : ℝ), (1 - Complex.exp (-(Complex.I * ξ * y))) / (Complex.I * ξ) ∂μ) =
        ∫ y : ℝ, (if 0 < y then
          (1 - Complex.exp (-(Complex.I * ξ * y))) / (Complex.I * ξ) else 0) ∂μ := by
    have hind : (fun y : ℝ ↦ if 0 < y then
        (1 - Complex.exp (-(Complex.I * ξ * y))) / (Complex.I * ξ) else 0) =
        (Ioi (0 : ℝ)).indicator (fun y ↦
          (1 - Complex.exp (-(Complex.I * ξ * y))) / (Complex.I * ξ)) := by
      ext y; simp [Set.indicator_apply, mem_Ioi]
    rw [hind, integral_indicator measurableSet_Ioi]
  rw [hrhs]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 / |ξ|) ?_ (integrable_const _)
    (fun n ↦ ae_of_all μ fun y ↦ ?_) (ae_of_all μ fun y ↦ ?_)
  · intro n
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_const.sub (Complex.continuous_exp.measurable.comp (by fun_prop))).div_const _
  · split_ifs
    · simpa [Complex.exp_zero] using norm_exp_sub_exp_div_le hξ 0 (min (n : ℝ) y)
    · simp only [norm_zero]; positivity
  · by_cases hy : 0 < y
    · simp only [ite_eq_left hy]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil y)] with n hn
      have hyn : y ≤ (n : ℝ) := (Nat.le_ceil y).trans (Nat.cast_le.mpr hn)
      rw [min_eq_right hyn]
    · simp [hy]

private lemma intervalIntegrable_exp_mul_cdf (μ : Measure ℝ) (ξ a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Complex.exp (-(Complex.I * ξ * x)) * (cdf μ x : ℂ))
      volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x ↦ ?_)
  · refine (Complex.continuous_exp.aestronglyMeasurable.comp_measurable (by fun_prop)).mul ?_
    exact (Complex.continuous_ofReal.measurable.comp
      (monotone_cdf μ).measurable).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp, show (-(Complex.I * ↑ξ * ↑x)).re = 0 by simp, Real.exp_zero,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg μ x)]
    exact cdf_le_one μ x

private lemma intervalIntegrable_exp_mul_surv (μ : Measure ℝ) (ξ a b : ℝ) :
    IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (-(Complex.I * ξ * x)) * ((1 - cdf μ x : ℝ) : ℂ))
      volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x ↦ ?_)
  · refine (Complex.continuous_exp.aestronglyMeasurable.comp_measurable (by fun_prop)).mul ?_
    exact (Complex.continuous_ofReal.measurable.comp
      (measurable_const.sub (monotone_cdf μ).measurable)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp, show (-(Complex.I * ↑ξ * ↑x)).re = 0 by simp, Real.exp_zero,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one μ x))]
    linarith [cdf_nonneg μ x]

/-- **Integration-by-parts identity** connecting the Fourier transform of `cdf μ - cdf ν` to the
difference of characteristic functions for `ξ ≠ 0`. -/
theorem paperFourierTransform_cdf_sub_cdf {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) {ξ : ℝ} (hξ : ξ ≠ 0) :
    paperFourierTransform (fun x : ℝ ↦ ((cdf μ x - cdf ν x : ℝ) : ℂ)) ξ =
      (paperCharFun μ ξ - paperCharFun ν ξ) / (Complex.I * ξ) := by
  set u : ℝ → ℂ := fun x ↦ ((cdf μ x - cdf ν x : ℝ) : ℂ)
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (-(Complex.I * ξ * x)) * u x) volume := by
    refine (integrable_ofReal_cdf_sub_cdf hμ hν).norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (Complex.continuous_exp.aestronglyMeasurable.comp_measurable (by fun_prop)).mul
        (integrable_ofReal_cdf_sub_cdf hμ hν).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp, show (-(Complex.I * ↑ξ * ↑x)).re = 0 by simp, Real.exp_zero,
        one_mul]
  have hcov : AECover volume atTop (fun n : ℕ ↦ Ioc (-n : ℝ) n) :=
    aecover_Ioc (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hlhs_tend :
      Tendsto (fun n : ℕ ↦ ∫ x in (-n : ℝ)..n, Complex.exp (-(Complex.I * ξ * x)) * u x)
        atTop (𝓝 (paperFourierTransform u ξ)) := by
    have hlim := hcov.integral_tendsto_of_countably_generated hint
    refine hlim.congr fun n ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])]
  have hcomb (n : ℕ) :
      (∫ x in (-n : ℝ)..n, Complex.exp (-(Complex.I * ξ * x)) * u x) =
        ((∫ x in (-n : ℝ)..0, Complex.exp (-(Complex.I * ξ * x)) * (cdf μ x : ℂ)) -
          (∫ x in (0 : ℝ)..n,
            Complex.exp (-(Complex.I * ξ * x)) * ((1 - cdf μ x : ℝ) : ℂ))) -
        ((∫ x in (-n : ℝ)..0, Complex.exp (-(Complex.I * ξ * x)) * (cdf ν x : ℂ)) -
          (∫ x in (0 : ℝ)..n,
            Complex.exp (-(Complex.I * ξ * x)) * ((1 - cdf ν x : ℝ) : ℂ))) := by
    have hi1 : IntervalIntegrable (fun x ↦ Complex.exp (-(Complex.I * ξ * x)) * u x)
        volume (-n : ℝ) 0 := hint.intervalIntegrable
    have hi2 : IntervalIntegrable (fun x ↦ Complex.exp (-(Complex.I * ξ * x)) * u x)
        volume 0 n := hint.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hleft :
        (∫ x in (-n : ℝ)..0, Complex.exp (-(Complex.I * ξ * x)) * u x) =
          (∫ x in (-n : ℝ)..0, Complex.exp (-(Complex.I * ξ * x)) * (cdf μ x : ℂ)) -
            ∫ x in (-n : ℝ)..0, Complex.exp (-(Complex.I * ξ * x)) * (cdf ν x : ℂ) := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_exp_mul_cdf μ ξ _ _)
        (intervalIntegrable_exp_mul_cdf ν ξ _ _)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [u, Complex.ofReal_sub]
      ring
    have hright :
        (∫ x in (0 : ℝ)..n, Complex.exp (-(Complex.I * ξ * x)) * u x) =
          (∫ x in (0 : ℝ)..n, Complex.exp (-(Complex.I * ξ * x)) * ((1 - cdf ν x : ℝ) : ℂ)) -
            ∫ x in (0 : ℝ)..n, Complex.exp (-(Complex.I * ξ * x)) * ((1 - cdf μ x : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_exp_mul_surv ν ξ _ _)
        (intervalIntegrable_exp_mul_surv μ ξ _ _)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [u, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hleft, hright]
    ring
  have hchar (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      (∫ y in Iic (0 : ℝ), (Complex.exp (-(Complex.I * ξ * y)) - 1) / (Complex.I * ξ) ∂ρ) -
        (∫ y in Ioi (0 : ℝ), (1 - Complex.exp (-(Complex.I * ξ * y))) / (Complex.I * ξ) ∂ρ) =
        (paperCharFun ρ ξ - 1) / (Complex.I * ξ) := by
    have hneg_eq :
        -(∫ y in Ioi (0 : ℝ), (1 - Complex.exp (-(Complex.I * ξ * y))) / (Complex.I * ξ) ∂ρ) =
          ∫ y in Ioi (0 : ℝ), (Complex.exp (-(Complex.I * ξ * y)) - 1) / (Complex.I * ξ) ∂ρ := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      ring
    have hint_rho : Integrable (fun y : ℝ ↦
        (Complex.exp (-(Complex.I * ξ * y)) - 1) / (Complex.I * ξ)) ρ := by
      refine Integrable.of_bound ?_ (2 / |ξ|) (ae_of_all ρ fun y ↦ ?_)
      · exact (((Complex.continuous_exp.measurable.comp (by fun_prop)).sub
          measurable_const).div_const _).aestronglyMeasurable
      · simpa [Complex.exp_zero] using norm_exp_sub_exp_div_le hξ y 0
    rw [sub_eq_add_neg, hneg_eq]
    have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_rho
    rw [compl_Iic] at hsplit
    rw [hsplit]
    have hdiv :
        (∫ y : ℝ, (Complex.exp (-(Complex.I * ξ * y)) - 1) / (Complex.I * ξ) ∂ρ) =
          (∫ y : ℝ, (Complex.exp (-(Complex.I * ξ * y)) - 1) ∂ρ) / (Complex.I * ξ) :=
      integral_div _ _
    have hint_exp : Integrable (fun y : ℝ ↦ Complex.exp (-(Complex.I * ξ * y))) ρ := by
      refine Integrable.of_bound
        (Complex.continuous_exp.measurable.comp (by fun_prop)).aestronglyMeasurable 1
        (ae_of_all ρ fun y ↦ ?_)
      rw [Complex.norm_exp]; simp
    rw [hdiv, integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ,
      one_smul, paperCharFun]
  have hrhs_tend :
      Tendsto (fun n : ℕ ↦
        ((∫ x in (-n : ℝ)..0, Complex.exp (-(Complex.I * ξ * x)) * (cdf μ x : ℂ)) -
          (∫ x in (0 : ℝ)..n,
            Complex.exp (-(Complex.I * ξ * x)) * ((1 - cdf μ x : ℝ) : ℂ))) -
        ((∫ x in (-n : ℝ)..0, Complex.exp (-(Complex.I * ξ * x)) * (cdf ν x : ℂ)) -
          (∫ x in (0 : ℝ)..n,
            Complex.exp (-(Complex.I * ξ * x)) * ((1 - cdf ν x : ℝ) : ℂ))))
        atTop (𝓝 (((paperCharFun μ ξ - 1) / (Complex.I * ξ)) -
          ((paperCharFun ν ξ - 1) / (Complex.I * ξ)))) := by
    rw [← hchar μ, ← hchar ν]
    exact ((tendsto_integral_exp_cdf_Iic_zero μ hξ).sub
      (tendsto_integral_exp_surv_Ioi_zero μ hξ)).sub
      ((tendsto_integral_exp_cdf_Iic_zero ν hξ).sub
        (tendsto_integral_exp_surv_Ioi_zero ν hξ))
  have heq := tendsto_nhds_unique (hlhs_tend.congr hcomb) hrhs_tend
  rw [heq]
  ring

/-- **Fourier / characteristic-function representation of Cramér distance**:
`d(μ, ν) = (2π)⁻¹ ∫ |f̂(ξ) - ĝ(ξ)|^2 / ξ^2 dξ`. -/
theorem cramerDist_eq_fourier_charFun {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    cramerDist μ ν =
      (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖paperCharFun μ ξ - paperCharFun ν ξ‖ ^ 2 / ξ ^ 2 := by
  rw [cramerDist_eq_parseval hμ hν]
  congr 1
  refine integral_congr_ae ?_
  have h0 : volume ({0} : Set ℝ) = 0 := Real.volume_singleton
  have hae : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := compl_mem_ae_iff.mpr h0
  filter_upwards [hae] with ξ hξ
  rw [paperFourierTransform_cdf_sub_cdf hμ hν hξ, norm_div, Complex.norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, one_mul, div_pow, sq_abs]

/-! ### Expectation representation and 1D energy distance -/

/-- The CDF of `min X Y` for independent `X ~ μ` and `Y ~ ν` is `1 - (1 - F(x)) (1 - G(x))`. -/
theorem cdf_map_min (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x : ℝ) :
    cdf ((μ.prod ν).map fun p : ℝ × ℝ ↦ min p.1 p.2) x =
      1 - (1 - cdf μ x) * (1 - cdf ν x) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) :=
    measurable_fst.min measurable_snd
  rw [cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic]
  have hcompl :
      (μ.prod ν).real ((fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Iic x) =
        1 - (μ.prod ν).real ((Ioi x) ×ˢ (Ioi x)) := by
    have hpre : ((fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Iic x)ᶜ = (Ioi x) ×ˢ (Ioi x) := by
      ext ⟨a, b⟩
      simp [mem_Ioi, min_le_iff]
    rw [← hpre, probReal_compl_eq_one_sub (measurableSet_Iic.preimage hmeas), sub_sub_cancel]
  have hprod_real : (μ.prod ν).real (Ioi x ×ˢ Ioi x) = μ.real (Ioi x) * ν.real (Ioi x) := by
    simp [measureReal_def, Measure.prod_prod]
  rw [hcompl, hprod_real, Measure.measureReal_Ioi_eq_one_sub_cdf μ x,
    Measure.measureReal_Ioi_eq_one_sub_cdf ν x]

private lemma integrable_min_prod {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    Integrable (fun p : ℝ × ℝ ↦ min p.1 p.2) (μ.prod ν) := by
  have hidμ : Integrable id μ := integrable_id_of_hasFiniteMoment_one hμ
  have hidν : Integrable id ν := integrable_id_of_hasFiniteMoment_one hν
  have hid1 : Integrable (fun p : ℝ × ℝ ↦ |p.1|) (μ.prod ν) := hidμ.norm.comp_fst ν
  have hid2 : Integrable (fun p : ℝ × ℝ ↦ |p.2|) (μ.prod ν) := hidν.norm.comp_snd μ
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ min p.1 p.2) (μ.prod ν) :=
    (measurable_fst.min measurable_snd).aestronglyMeasurable
  refine (hid1.add hid2).mono' hmeas (ae_of_all _ fun p ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs]
  rcases le_total p.1 p.2 with h | h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (abs_nonneg _)

private lemma hasFiniteMoment_one_map_min {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    HasFiniteMoment ((μ.prod ν).map fun p : ℝ × ℝ ↦ min p.1 p.2) 1 := by
  rw [hasFiniteMoment_one_iff_integrable_id]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ ↦ min p.1 p.2) (μ.prod ν) :=
    (measurable_fst.min measurable_snd).aemeasurable
  rw [integrable_map_measure aestronglyMeasurable_id hmeas]
  exact integrable_min_prod hμ hν

/-- Expectation of `|X - Y|` for independent `X ~ μ`, `Y ~ ν` in terms of CDFs. -/
theorem integral_abs_sub_prod_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod ν) =
      (∫ x, x ∂μ) + (∫ y, y ∂ν) +
        (2 * ∫ x in Iic (0 : ℝ), (cdf μ x + cdf ν x - cdf μ x * cdf ν x)) -
        (2 * ∫ x in Ioi (0 : ℝ), (1 - cdf μ x - cdf ν x + cdf μ x * cdf ν x)) := by
  have hidμ : Integrable id μ := integrable_id_of_hasFiniteMoment_one hμ
  have hidν : Integrable id ν := integrable_id_of_hasFiniteMoment_one hν
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod ν) := hidμ.comp_fst ν
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod ν) := hidν.comp_snd μ
  have hmin : Integrable (fun p : ℝ × ℝ ↦ min p.1 p.2) (μ.prod ν) :=
    integrable_min_prod hμ hν
  have habs_eq : (fun p : ℝ × ℝ ↦ |p.1 - p.2|) = fun p ↦ p.1 + p.2 - 2 * min p.1 p.2 := by
    ext ⟨a, b⟩
    rcases le_total a b with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, h] <;> ring
  have hadd_eq :
      (∫ p : ℝ × ℝ, p.1 + p.2 ∂(μ.prod ν)) = (∫ x, x ∂μ) + (∫ y, y ∂ν) := by
    rw [integral_add h1 h2]
    have hf : (∫ p : ℝ × ℝ, p.1 ∂(μ.prod ν)) = ∫ x, x ∂μ := by
      have hf' := integral_fun_fst (μ := μ) (ν := ν) (id : ℝ → ℝ)
      simpa using hf'
    have hs : (∫ p : ℝ × ℝ, p.2 ∂(μ.prod ν)) = ∫ y, y ∂ν := by
      have hs' := integral_fun_snd (μ := μ) (ν := ν) (id : ℝ → ℝ)
      simpa using hs'
    rw [hf, hs]
  have hsub_eq :
      (∫ p : ℝ × ℝ, p.1 + p.2 - 2 * min p.1 p.2 ∂(μ.prod ν)) =
        (∫ p : ℝ × ℝ, p.1 + p.2 ∂(μ.prod ν)) - 2 * ∫ p : ℝ × ℝ, min p.1 p.2 ∂(μ.prod ν) := by
    have hsub' := integral_sub (h1.add h2) (hmin.const_mul 2)
    change ∫ p : ℝ × ℝ, p.1 + p.2 - 2 * min p.1 p.2 ∂(μ.prod ν) =
      (∫ p : ℝ × ℝ, p.1 + p.2 ∂(μ.prod ν)) - ∫ p : ℝ × ℝ, 2 * min p.1 p.2 ∂(μ.prod ν) at hsub'
    rw [hsub', integral_const_mul]
  rw [habs_eq, hsub_eq, hadd_eq]
  have hmap_min :
      ∫ p : ℝ × ℝ, min p.1 p.2 ∂(μ.prod ν) =
        ∫ x : ℝ, x ∂((μ.prod ν).map fun p : ℝ × ℝ ↦ min p.1 p.2) := by
    have hmap' := integral_map (μ := μ.prod ν) (φ := fun p : ℝ × ℝ ↦ min p.1 p.2)
      (measurable_fst.min measurable_snd).aemeasurable (aestronglyMeasurable_id (μ :=
        (μ.prod ν).map fun p : ℝ × ℝ ↦ min p.1 p.2))
    simpa using hmap'.symm
  rw [hmap_min, integral_id_eq_cdf _ (hasFiniteMoment_one_map_min hμ hν)]
  have hIic_eq :
      (∫ x in Iic (0 : ℝ), cdf ((μ.prod ν).map fun p : ℝ × ℝ ↦ min p.1 p.2) x) =
        ∫ x in Iic (0 : ℝ), (cdf μ x + cdf ν x - cdf μ x * cdf ν x) := by
    refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
    rw [cdf_map_min]
    ring
  have hIoi_eq :
      (∫ x in Ioi (0 : ℝ), (1 - cdf ((μ.prod ν).map fun p : ℝ × ℝ ↦ min p.1 p.2) x)) =
        ∫ x in Ioi (0 : ℝ), (1 - cdf μ x - cdf ν x + cdf μ x * cdf ν x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [cdf_map_min]
    ring
  rw [hIic_eq, hIoi_eq]
  ring

private lemma integrableOn_cdf_mul_cdf_Iic {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment μ 1) :
    IntegrableOn (fun x : ℝ ↦ cdf μ x * cdf ν x) (Iic 0) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ cdf μ x * cdf ν x) (volume.restrict (Iic 0)) :=
    ((monotone_cdf μ).measurable.mul (monotone_cdf ν).measurable).aestronglyMeasurable.restrict
  refine (integrableOn_cdf_Iic_zero μ hμ).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (cdf_nonneg μ x) (cdf_nonneg ν x))]
  exact mul_le_of_le_one_right (cdf_nonneg μ x) (cdf_le_one ν x)

private lemma integrableOn_surv_mul_surv_Ioi {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment μ 1) :
    IntegrableOn (fun x : ℝ ↦ (1 - cdf μ x) * (1 - cdf ν x)) (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ (1 - cdf μ x) * (1 - cdf ν x)) (volume.restrict (Ioi 0)) :=
    ((measurable_const.sub (monotone_cdf μ).measurable).mul
      (measurable_const.sub (monotone_cdf ν).measurable)).aestronglyMeasurable.restrict
  refine (integrableOn_one_sub_cdf_Ioi_zero μ hμ).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (cdf_le_one μ x))
    (sub_nonneg.mpr (cdf_le_one ν x)))]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (cdf_le_one μ x))
    (by linarith [cdf_nonneg ν x])

/-- **Energy / expectation representation of the 1D Cramér distance**:
`d(μ, ν) = E(|X - Y|) - (1/2) E(|X - X'|) - (1/2) E(|Y - Y'|)`. -/
theorem cramerDist_eq_energy {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment μ 1) (hν : HasFiniteMoment ν 1) :
    cramerDist μ ν =
      (∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod ν)) -
        1 / 2 * (∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod μ)) -
        1 / 2 * (∫ p : ℝ × ℝ, |p.1 - p.2| ∂(ν.prod ν)) := by
  rw [integral_abs_sub_prod_eq hμ hν, integral_abs_sub_prod_eq hμ hμ,
    integral_abs_sub_prod_eq hν hν]
  have hIic_μ := integrableOn_cdf_Iic_zero μ hμ
  have hIic_ν := integrableOn_cdf_Iic_zero ν hν
  have hIic_μμ := integrableOn_cdf_mul_cdf_Iic (ν := μ) hμ
  have hIic_μν := integrableOn_cdf_mul_cdf_Iic (ν := ν) hμ
  have hIic_νν := integrableOn_cdf_mul_cdf_Iic (ν := ν) hν
  have hIoi_μ := integrableOn_one_sub_cdf_Ioi_zero μ hμ
  have hIoi_ν := integrableOn_one_sub_cdf_Ioi_zero ν hν
  have hIoi_μμ := integrableOn_surv_mul_surv_Ioi (ν := μ) hμ
  have hIoi_μν := integrableOn_surv_mul_surv_Ioi (ν := ν) hμ
  have hIoi_νν := integrableOn_surv_mul_surv_Ioi (ν := ν) hν
  have hsplit_cramer :
      cramerDist μ ν =
        (∫ x in Iic (0 : ℝ), (cdf μ x - cdf ν x) ^ 2) +
          ∫ x in Ioi (0 : ℝ), (cdf μ x - cdf ν x) ^ 2 := by
    have hsq := integrable_cdf_sub_cdf_sq hμ hν
    have h := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hsq
    rw [compl_Iic] at h
    exact h.symm
  have hIic_id :
      2 * (∫ x in Iic (0 : ℝ), (cdf μ x + cdf ν x - cdf μ x * cdf ν x)) -
        1 / 2 * (2 * ∫ x in Iic (0 : ℝ), (cdf μ x + cdf μ x - cdf μ x * cdf μ x)) -
        1 / 2 * (2 * ∫ x in Iic (0 : ℝ), (cdf ν x + cdf ν x - cdf ν x * cdf ν x)) =
        ∫ x in Iic (0 : ℝ), (cdf μ x - cdf ν x) ^ 2 := by
    have hi1 : IntegrableOn (fun x ↦ cdf μ x + cdf ν x - cdf μ x * cdf ν x) (Iic 0) volume :=
      (hIic_μ.add hIic_ν).sub hIic_μν
    have hi2 : IntegrableOn (fun x ↦ cdf μ x + cdf μ x - cdf μ x * cdf μ x) (Iic 0) volume :=
      (hIic_μ.add hIic_μ).sub hIic_μμ
    have hi3 : IntegrableOn (fun x ↦ cdf ν x + cdf ν x - cdf ν x * cdf ν x) (Iic 0) volume :=
      (hIic_ν.add hIic_ν).sub hIic_νν
    have hs1 :
        2 * ∫ x in Iic (0 : ℝ), (cdf μ x + cdf ν x - cdf μ x * cdf ν x) =
          ∫ x in Iic (0 : ℝ), 2 * (cdf μ x + cdf ν x - cdf μ x * cdf ν x) :=
      (integral_const_mul _ _).symm
    have hs2 :
        1 / 2 * (2 * ∫ x in Iic (0 : ℝ), (cdf μ x + cdf μ x - cdf μ x * cdf μ x)) =
          ∫ x in Iic (0 : ℝ), 1 / 2 * (2 * (cdf μ x + cdf μ x - cdf μ x * cdf μ x)) := by
      rw [← integral_const_mul, ← integral_const_mul]
    have hs3 :
        1 / 2 * (2 * ∫ x in Iic (0 : ℝ), (cdf ν x + cdf ν x - cdf ν x * cdf ν x)) =
          ∫ x in Iic (0 : ℝ), 1 / 2 * (2 * (cdf ν x + cdf ν x - cdf ν x * cdf ν x)) := by
      rw [← integral_const_mul, ← integral_const_mul]
    rw [hs1, hs2, hs3]
    have hsub1 := (integral_sub (hi1.const_mul 2) ((hi2.const_mul 2).const_mul (1 / 2))).symm
    have hi12 : IntegrableOn (fun x ↦ 2 * (cdf μ x + cdf ν x - cdf μ x * cdf ν x) -
        1 / 2 * (2 * (cdf μ x + cdf μ x - cdf μ x * cdf μ x))) (Iic 0) volume :=
      (hi1.const_mul 2).sub ((hi2.const_mul 2).const_mul (1 / 2))
    have hsub2 := (integral_sub hi12 ((hi3.const_mul 2).const_mul (1 / 2))).symm
    refine (congrArg (· - _) hsub1).trans (hsub2.trans ?_)
    refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
    ring
  have hIoi_id :
      -(2 * ∫ x in Ioi (0 : ℝ), (1 - cdf μ x - cdf ν x + cdf μ x * cdf ν x)) -
        (-(1 / 2 * (2 * ∫ x in Ioi (0 : ℝ), (1 - cdf μ x - cdf μ x + cdf μ x * cdf μ x)))) -
        (-(1 / 2 * (2 * ∫ x in Ioi (0 : ℝ), (1 - cdf ν x - cdf ν x + cdf ν x * cdf ν x)))) =
        ∫ x in Ioi (0 : ℝ), (cdf μ x - cdf ν x) ^ 2 := by
    have hrew (a b : ℝ) : 1 - a - b + a * b = (1 - a) * (1 - b) := by ring
    have hi1 : IntegrableOn (fun x ↦ 1 - cdf μ x - cdf ν x + cdf μ x * cdf ν x) (Ioi 0) volume := by
      simp_rw [hrew]; exact hIoi_μν
    have hi2 : IntegrableOn (fun x ↦ 1 - cdf μ x - cdf μ x + cdf μ x * cdf μ x) (Ioi 0) volume := by
      simp_rw [hrew]; exact hIoi_μμ
    have hi3 : IntegrableOn (fun x ↦ 1 - cdf ν x - cdf ν x + cdf ν x * cdf ν x) (Ioi 0) volume := by
      simp_rw [hrew]; exact hIoi_νν
    have hs1 :
        -(2 * ∫ x in Ioi (0 : ℝ), (1 - cdf μ x - cdf ν x + cdf μ x * cdf ν x)) =
          ∫ x in Ioi (0 : ℝ), -(2 * (1 - cdf μ x - cdf ν x + cdf μ x * cdf ν x)) := by
      rw [← integral_const_mul, ← integral_neg]
    have hs2 :
        -(1 / 2 * (2 * ∫ x in Ioi (0 : ℝ), (1 - cdf μ x - cdf μ x + cdf μ x * cdf μ x))) =
          ∫ x in Ioi (0 : ℝ), -(1 / 2 * (2 * (1 - cdf μ x - cdf μ x + cdf μ x * cdf μ x))) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_neg]
    have hs3 :
        -(1 / 2 * (2 * ∫ x in Ioi (0 : ℝ), (1 - cdf ν x - cdf ν x + cdf ν x * cdf ν x))) =
          ∫ x in Ioi (0 : ℝ), -(1 / 2 * (2 * (1 - cdf ν x - cdf ν x + cdf ν x * cdf ν x))) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_neg]
    rw [hs1, hs2, hs3]
    have hsub1 := (integral_sub ((hi1.const_mul 2).neg)
      (((hi2.const_mul 2).const_mul (1 / 2)).neg)).symm
    have hi12 : IntegrableOn (fun x ↦ -(2 * (1 - cdf μ x - cdf ν x + cdf μ x * cdf ν x)) -
        -(1 / 2 * (2 * (1 - cdf μ x - cdf μ x + cdf μ x * cdf μ x)))) (Ioi 0) volume :=
      ((hi1.const_mul 2).neg).sub (((hi2.const_mul 2).const_mul (1 / 2)).neg)
    have hsub2 := (integral_sub hi12 (((hi3.const_mul 2).const_mul (1 / 2)).neg)).symm
    refine (congrArg (· - _) hsub1).trans (hsub2.trans ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [Pi.neg_apply]
    ring
  set A := ∫ x, x ∂μ
  set B := ∫ y, y ∂ν
  set C12 := ∫ x in Iic (0 : ℝ), (cdf μ x + cdf ν x - cdf μ x * cdf ν x)
  set C11 := ∫ x in Iic (0 : ℝ), (cdf μ x + cdf μ x - cdf μ x * cdf μ x)
  set C22 := ∫ x in Iic (0 : ℝ), (cdf ν x + cdf ν x - cdf ν x * cdf ν x)
  set D12 := ∫ x in Ioi (0 : ℝ), (1 - cdf μ x - cdf ν x + cdf μ x * cdf ν x)
  set D11 := ∫ x in Ioi (0 : ℝ), (1 - cdf μ x - cdf μ x + cdf μ x * cdf μ x)
  set D22 := ∫ x in Ioi (0 : ℝ), (1 - cdf ν x - cdf ν x + cdf ν x * cdf ν x)
  change cramerDist μ ν =
    (A + B + (2 * C12) - (2 * D12)) -
      1 / 2 * (A + A + (2 * C11) - (2 * D11)) -
      1 / 2 * (B + B + (2 * C22) - (2 * D22))
  have hring :
      (A + B + (2 * C12) - (2 * D12)) -
        1 / 2 * (A + A + (2 * C11) - (2 * D11)) -
        1 / 2 * (B + B + (2 * C22) - (2 * D22)) =
        (2 * C12 - 1 / 2 * (2 * C11) - 1 / 2 * (2 * C22)) +
          (- (2 * D12) - (-(1 / 2 * (2 * D11))) - (-(1 / 2 * (2 * D22)))) := by
    ring
  rw [hring, hIic_id, hIoi_id, hsplit_cramer]

/-! ### Gini index and Erratum #1 -/

/-- **Gini index** of a nonnegative real random variable with law `μ`:
`G(μ) = (2 E(X))⁻¹ E(|X - X'|)`. -/
def giniIndex (μ : Measure ℝ) : ℝ :=
  (2 * ∫ x, x ∂μ)⁻¹ * ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod μ)

theorem giniIndex_def (μ : Measure ℝ) :
    giniIndex μ = (2 * ∫ x, x ∂μ)⁻¹ * ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod μ) :=
  rfl

/-- For a nonnegative random variable (`μ (Iio 0) = 0`), the Gini index is nonnegative. -/
theorem giniIndex_nonneg {μ : Measure ℝ}
    (hnn : μ (Iio 0) = 0) : 0 ≤ giniIndex μ := by
  have hmean : 0 ≤ ∫ x, x ∂μ := by
    have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
      have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
      change μ {x : ℝ | ¬ 0 ≤ x} = 0
      rw [hset, hnn]
    exact integral_nonneg_of_ae hae
  have h1 : 0 ≤ ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod μ) := integral_nonneg fun _ ↦ abs_nonneg _
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le hmean)) h1

/-- **Upper bound `G(X) ≤ 1`** for a nonnegative random variable with positive finite mean. -/
theorem giniIndex_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment μ 1) (hnn : μ (Iio 0) = 0) (hpos : 0 < ∫ x, x ∂μ) :
    giniIndex μ ≤ 1 := by
  have hid : Integrable id μ := integrable_id_of_hasFiniteMoment_one hμ
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
    change μ {x : ℝ | ¬ 0 ≤ x} = 0
    rw [hset, hnn]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod μ) := hid.comp_fst μ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod μ) := hid.comp_snd μ
  have hle : (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ≤ᵐ[μ.prod μ] fun p ↦ p.1 + p.2 := by
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 ≤ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hae
    have hae2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 ≤ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hae
    filter_upwards [hae1, hae2] with ⟨a, b⟩ ha hb
    rw [abs_le]
    constructor <;> linarith
  have habs_int : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (μ.prod μ) :=
    (h1.sub h2).norm
  have hint_le : ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod μ) ≤ 2 * ∫ x, x ∂μ := by
    refine (integral_mono_ae habs_int (h1.add h2) hle).trans_eq ?_
    have hf : (∫ p : ℝ × ℝ, p.1 ∂(μ.prod μ)) = ∫ x, x ∂μ := by
      have hf' := integral_fun_fst (μ := μ) (ν := μ) (id : ℝ → ℝ)
      simpa using hf'
    have hs : (∫ p : ℝ × ℝ, p.2 ∂(μ.prod μ)) = ∫ y, y ∂μ := by
      have hs' := integral_fun_snd (μ := μ) (ν := μ) (id : ℝ → ℝ)
      simpa using hs'
    change ∫ p : ℝ × ℝ, p.1 + p.2 ∂(μ.prod μ) = 2 * ∫ x, x ∂μ
    rw [integral_add h1 h2, hf, hs]
    ring
  rw [giniIndex, inv_mul_le_one₀ (mul_pos two_pos hpos)]
  exact hint_le

/-- **Repaired survival representation of the Gini index** (correcting Eq. `(2.8)` of the paper,
which omitted a factor of `2` and wrote `(2 E(X))⁻¹`):
`G(μ) = 1 - (E(X))⁻¹ ∫_0^∞ (1 - F(x))² dx`. -/
theorem giniIndex_eq_one_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment μ 1) (hnn : μ (Iio 0) = 0) (hpos : 0 < ∫ x, x ∂μ) :
    giniIndex μ = 1 - (∫ x, x ∂μ)⁻¹ * ∫ x in Ioi (0 : ℝ), (1 - cdf μ x) ^ 2 := by
  have hcdf_neg : ∀ x < 0, cdf μ x = 0 := fun x hx ↦
    Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ hnn hx
  have hIic_zero : ∫ x in Iic (0 : ℝ), (2 * cdf μ x - cdf μ x * cdf μ x) = 0 := by
    have hnull : (volume.restrict (Iic (0 : ℝ))) {0} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le
    have hne : ∀ᵐ x ∂volume.restrict (Iic (0 : ℝ)), x ≠ 0 := compl_mem_ae_iff.mpr hnull
    have hae : (fun x : ℝ ↦ 2 * cdf μ x - cdf μ x * cdf μ x) =ᵐ[volume.restrict (Iic 0)]
        fun _ ↦ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Iic, hne] with x hx h0
      have hxlt : x < 0 := lt_of_le_of_ne hx h0
      simp [hcdf_neg x hxlt]
    rw [integral_congr_ae hae, integral_zero]
  have hprod := integral_abs_sub_prod_eq hμ hμ
  have hprod' :
      ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod μ) =
        2 * ∫ x, x ∂μ - 2 * ∫ x in Ioi (0 : ℝ), (1 - cdf μ x) ^ 2 := by
    have h1 : (∫ x in Iic (0 : ℝ), (cdf μ x + cdf μ x - cdf μ x * cdf μ x)) =
        ∫ x in Iic (0 : ℝ), (2 * cdf μ x - cdf μ x * cdf μ x) := by
      refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
      ring
    have h2 : (∫ x in Ioi (0 : ℝ), (1 - cdf μ x - cdf μ x + cdf μ x * cdf μ x)) =
        ∫ x in Ioi (0 : ℝ), (1 - cdf μ x) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      ring
    change ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod μ) = _ at hprod
    rw [hprod, h1, hIic_zero, h2]
    ring
  rw [giniIndex, hprod']
  have hm : ∫ x, x ∂μ ≠ 0 := hpos.ne'
  field_simp

/-- **Counterexample to the printed survival formula Eq. `(2.8)`** in Section 2:
for the uniform probability measure on `[0, 1]`, `E(X) = 1 / 2`, `∫_0^∞ (1 - F(x))² dx = 1 / 3`,
the true Gini index is `1 / 3`, whereas the printed formula `1 - (2 E(X))⁻¹ ∫_0^∞ (1 - F(x))² dx`
evaluates to `2 / 3 ≠ 1 / 3`. -/
theorem giniIndex_erratum_counterexample :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    IsProbabilityMeasure μ ∧
      HasFiniteMoment μ 1 ∧
      μ (Iio 0) = 0 ∧
      0 < ∫ x, x ∂μ ∧
      ∫ x, x ∂μ = 1 / 2 ∧
      ∫ x in Ioi (0 : ℝ), (1 - cdf μ x) ^ 2 = 1 / 3 ∧
      giniIndex μ = 1 / 3 ∧
      1 - (2 * ∫ x, x ∂μ)⁻¹ * ∫ x in Ioi (0 : ℝ), (1 - cdf μ x) ^ 2 = 2 / 3 ∧
      1 - (2 * ∫ x, x ∂μ)⁻¹ * ∫ x in Ioi (0 : ℝ), (1 - cdf μ x) ^ 2 ≠ giniIndex μ := by
  intro μ
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hnn : μ (Iio 0) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iio]
    have hempty : Iio (0 : ℝ) ∩ Icc 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro h hx; linarith
    rw [hempty, measure_empty]
  have hmom : HasFiniteMoment μ 1 := by
    rw [hasFiniteMoment_one_iff_integrable_id]
    exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  have hmean : ∫ x, x ∂μ = 1 / 2 := by
    dsimp [μ]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num
  have hpos : 0 < ∫ x, x ∂μ := by rw [hmean]; norm_num
  have hcdf_eq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : cdf μ x = x := by
    rw [cdf_eq_real]
    dsimp [μ]
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic]
    have hinter : Iic x ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) x := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hx.2.le⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hx.1.le]
  have hcdf_top (x : ℝ) (hx : 1 ≤ x) : cdf μ x = 1 := by
    rw [cdf_eq_real]
    dsimp [μ]
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic]
    have hinter : Iic x ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.2.trans hx, h⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hsurv_int : ∫ x in Ioi (0 : ℝ), (1 - cdf μ x) ^ 2 = 1 / 3 := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext x
      simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro hx; by_cases h : x ≤ 1
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (not_le.mp h)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact zero_lt_one.trans hx
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
      rw [disjoint_left]
      intro x hx1 hx2
      exact hx2.not_ge hx1.2
    have hsq_int : IntegrableOn (fun x : ℝ ↦ (1 - cdf μ x) ^ 2) (Ioi 0) volume := by
      refine (integrableOn_one_sub_cdf_Ioi_zero μ hmom).norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((measurable_const.sub (monotone_cdf μ).measurable).pow_const
          2).aestronglyMeasurable.restrict
      · rw [Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (sub_nonneg.mpr (cdf_le_one μ x)), sq]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (cdf_le_one μ x))
          (by linarith [cdf_nonneg μ x])
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      (hsq_int.mono_set (hsplit ▸ subset_union_left))
      (hsq_int.mono_set (hsplit ▸ subset_union_right))]
    have hzero : ∫ x in Ioi (1 : ℝ), (1 - cdf μ x) ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [hcdf_top x hx.le, sub_self, zero_pow two_ne_zero]
    have h01 : ∫ x in Ioc (0 : ℝ) 1, (1 - cdf μ x) ^ 2 = 1 / 3 := by
      rw [integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ x in Ioo (0 : ℝ) 1, (1 - cdf μ x) ^ 2 =
          ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hcdf_eq x hx]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hcomp := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 2) 1 (a := 0) (b := 1)
      simp only [sub_zero, sub_self] at hcomp
      rw [hcomp, intervalIntegral.integral_symm, integral_pow]
      norm_num
    rw [h01, hzero, add_zero]
  have hgini : giniIndex μ = 1 / 3 := by
    rw [giniIndex_eq_one_sub hmom hnn hpos, hmean, hsurv_int]
    norm_num
  refine ⟨hprob, hmom, hnn, hpos, hmean, hsurv_int, hgini, ?_, ?_⟩
  · rw [hmean, hsurv_int]; norm_num
  · rw [hmean, hsurv_int, hgini]; norm_num

end

end Papers.arxiv_2510_09123
