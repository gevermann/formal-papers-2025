module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarna Bhattacharjee, Aninda Kumar Nanda,
   Subhashree Patra, "Use of copula functions in error assessment due to deviation from
   dependence assumption", arXiv:2503.21286v1, https://arxiv.org/abs/2503.21286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Multivariate.Measure
public import PaperLib.Probability.Copula.Multivariate.Survival
public import PaperLib.Probability.Copula.Symmetry
public import PaperLib.Statistics.Survival.HazardAging
public import PaperLib.Statistics.Survival.ReversedHazard

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Relations

/-!
# Series and Parallel System Lifetimes, Poincaré Inclusion–Exclusion, and Copula Errors

Foundational model for `n`-component series systems (`T_S^D`, `T_S^I`) and parallel systems
(`T_P^D`, `T_P^I`) built on genuine multivariate copula probability measures `MultivariateCopula d`
and independent product measures `Measure.pi`, together with Sections 1–2 results of
`arXiv:2503.21286v1`:

- Aging notions (`hazardRate`, `reversedHazardRate`, `meanResidualLife`, and `agingIntensity`
  `L(t) = t r(t) / ∫₀^t r(u) du` bridging `ProbabilityTheory.agingIntensity`);
- System lifetime laws via pushforward along `Finset.inf'` and `Finset.sup'` (`seriesLaw`,
  `seriesIndepLaw`, `parallelLaw`, `parallelIndepLaw`);
- Copula and survival-copula representations of `survivalFun` and `cdf` for dependent and
  independent series and parallel systems (`survivalFun_seriesLaw`, `cdf_parallelLaw`);
- Universal stochastic dominance between series and parallel systems (`theorem_2_1_i`–
  `theorem_2_1_iv`) and hazard-rate ordering under independence (`remark_2_1_hr`);
- Poincaré inclusion–exclusion relating joint survival, joint distribution, copula, and survival
  copula (`proposition_2_1_survival_cdf_inclusion_exclusion`,
  `proposition_2_1_copula_survival_inclusion_exclusion`);
- Relative-error and logarithmic-derivative formulas (`seriesSurvivalRelError`,
  `parallelSurvivalRelError`, `series_hazardRate_sub_eq_neg_deriv_log`,
  `parallel_reversedHazardRate_sub_eq_deriv_log`) and ratio-monotonicity stochastic-order
  criteria (`theorem_2_2_parallel_rhr_incr`, `theorem_2_2_parallel_rhr_decr`,
  `theorem_2_3_series_hr_incr`, `theorem_2_3_series_hr_decr`,
  `theorem_2_4_radial_duality_identical`).

## Main declarations

- `Papers.«arxiv-2503.21286».DependentComponentModel`: `d`-component lifetime model (`d ≥ 1`)
  coupling marginal probability laws on `[0, ∞)` through a `MultivariateCopula d`.
- `Papers.«arxiv-2503.21286».agingIntensity_eq_t_mul_hazardRate_div_integral`,
  `Papers.«arxiv-2503.21286».theorem_2_1_iv`, `Papers.«arxiv-2503.21286».remark_2_1_hr`,
  `Papers.«arxiv-2503.21286».proposition_2_1_copula_survival_inclusion_exclusion`,
  `Papers.«arxiv-2503.21286».theorem_2_2_parallel_rhr_incr`,
  `Papers.«arxiv-2503.21286».theorem_2_3_series_hr_incr`,
  `Papers.«arxiv-2503.21286».theorem_2_4_radial_duality_identical`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_21286

/-! ### 1. Survival Copula Measure Involution and Quantile Component Model -/

/-- Reflection `u ↦ (1 - u i)` pushes `C.measure` forward to `C.survival.measure`. -/
theorem map_one_sub_measure {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    C.measure.map (fun u i ↦ 1 - u i) = C.survival.measure := by
  have hmeas : Measurable (fun (u : Fin d → ℝ) (i : Fin d) ↦ 1 - u i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  let _ : IsProbabilityMeasure (C.measure.map (fun u i ↦ 1 - u i)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [MultivariateCopula.eq_measure_iff_forall_Iic]
  intro x
  rw [map_measureReal_apply hmeas measurableSet_Iic]
  by_cases hneg : ∃ i, x i < 0
  · obtain ⟨i, hi⟩ := hneg
    have h0 : (C.measure.map (fun u i ↦ 1 - u i)).real (Set.Iic x) = 0 := by
      rw [map_measureReal_apply hmeas measurableSet_Iic, measureReal_eq_zero_iff]
      refine measure_mono_null (fun u hu ↦ ?_)
        (ae_iff.mp C.ae_mem_Icc_measure)
      intro hmem
      have hle : 1 - u i ≤ x i := hu i
      have hu1 : u i ≤ 1 := (hmem i).2
      linarith
    rw [map_measureReal_apply hmeas measurableSet_Iic] at h0
    rw [h0, C.survival.map_eq_zero_of_apply_eq_zero (i := i)
      (Set.projIcc_of_le_left zero_le_one hi.le)]
  · push Not at hneg
    let v : Fin d → unitInterval := fun i ↦ Set.projIcc 0 1 zero_le_one (x i)
    let a : Fin d → unitInterval := fun i ↦ unitInterval.symm (v i)
    have hne : ∀ᵐ u ∂C.measure, ∀ i, u i ≠ (a i : ℝ) := by
      rw [ae_all_iff]
      intro i
      rw [ae_iff]
      simp only [not_not]
      have hpre_i : {u : Fin d → ℝ | u i = (a i : ℝ)} =
          (fun u : Fin d → ℝ ↦ u i) ⁻¹' {(a i : ℝ)} := rfl
      rw [hpre_i, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),
        C.map_eval_measure i, unitUniformMeasure_eq_Ioo,
        Measure.restrict_apply (measurableSet_singleton _),
        measure_mono_null Set.inter_subset_left Real.volume_singleton]
    have hae : ((fun (u : Fin d → ℝ) (i : Fin d) ↦ 1 - u i) ⁻¹' Set.Iic x :
        Set (Fin d → ℝ)) =ᵐ[C.measure]
        {u : Fin d → ℝ | ∀ i, (a i : ℝ) < u i ∧ u i ≤ 1} := by
      filter_upwards [C.ae_mem_Ioo_measure, hne] with u hu hune
      refine ⟨fun h i ↦ ⟨?_, (hu i).2.le⟩, fun h i ↦ ?_⟩
      · have hle : 1 - u i ≤ x i := h i
        have h1 : 1 - u i ≤ (v i : ℝ) := by
          rw [Set.coe_projIcc]
          exact le_max_of_le_right (le_min (by linarith [(hu i).1]) hle)
        have hle_u : (a i : ℝ) ≤ u i := by
          rw [unitInterval.coe_symm_eq]
          linarith
        exact lt_of_le_of_ne hle_u (hune i).symm
      · have hlt : 1 - (v i : ℝ) < u i := by
          simpa only [a, unitInterval.coe_symm_eq] using (h i).1
        have hvx : (v i : ℝ) ≤ x i := by
          rw [Set.coe_projIcc]
          exact max_le (hneg i) (min_le_right 1 (x i))
        linarith
    have hvol : hyperrectVol (fun w : Fin d → unitInterval ↦
        C.measure.real {u : Fin d → ℝ | ∀ i, u i ≤ (w i : ℝ)}) a (fun _ ↦ 1) =
        C.measure.real {u : Fin d → ℝ | ∀ i, (a i : ℝ) < u i ∧ u i ≤ 1} :=
      hyperrectVol_measureReal_sublevel C.measure
        (fun (i : Fin d) (u : Fin d → ℝ) ↦ u i) (fun i ↦ measurable_pi_apply i)
        (fun i ↦ unitInterval.le_one' (t := a i))
    have hfun : (fun w : Fin d → unitInterval ↦
        C.measure.real {u : Fin d → ℝ | ∀ i, u i ≤ (w i : ℝ)}) = C :=
      funext C.measureReal_forall_le
    rw [measureReal_congr hae, ← hvol, hfun, C.survival_apply]
    rfl

/-- Strict orthant evaluation of `C.measure`: `P(∀ i, a i < U_i) = C.survival (1 - a)`. -/
theorem measureReal_forall_gt {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (a : Fin d → unitInterval) :
    C.measure.real {u : Fin d → ℝ | ∀ i, (a i : ℝ) < u i} =
      C.survival (fun i ↦ unitInterval.symm (a i)) := by
  have hmeas_symm : Measurable (fun (u : Fin d → ℝ) (i : Fin d) ↦ 1 - u i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
  have hmeas_set : MeasurableSet
      {w : Fin d → ℝ | ∀ i, w i < (unitInterval.symm (a i) : ℝ)} := by
    have heq : {w : Fin d → ℝ | ∀ i, w i < (unitInterval.symm (a i) : ℝ)} =
        ⋂ i : Fin d, (fun w : Fin d → ℝ ↦ w i) ⁻¹'
          Set.Iio (unitInterval.symm (a i) : ℝ) := by ext; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Iio.preimage (measurable_pi_apply i)
  have hpre : (fun (u : Fin d → ℝ) (i : Fin d) ↦ 1 - u i) ⁻¹'
      {w : Fin d → ℝ | ∀ i, w i < (unitInterval.symm (a i) : ℝ)} =
      {u : Fin d → ℝ | ∀ i, (a i : ℝ) < u i} := by
    ext u
    simp only [Set.mem_preimage, unitInterval.coe_symm_eq]
    exact forall_congr' fun i ↦ by constructor <;> intro h <;> linarith
  rw [← hpre, ← map_measureReal_apply hmeas_symm hmeas_set,
    map_one_sub_measure, C.survival.measureReal_forall_lt]

/-- A genuine `d`-component lifetime model (`d ≥ 1`) coupling marginal probability laws
`marginal i` (`i : Fin d`) on `[0, ∞)` through a `MultivariateCopula d`. The dependent joint
law is the quantile pushforward of `copula.measure`, while the independent comparator is
`Measure.pi marginal`. -/
@[ext]
structure DependentComponentModel (d : ℕ) [NeZero d] where
  /-- Marginal component lifetime probability measures. -/
  marginal : Fin d → Measure ℝ
  /-- Each marginal is a probability measure. -/
  isProbability : ∀ i, IsProbabilityMeasure (marginal i)
  /-- Each marginal is carried by `[0, ∞)`. -/
  nonneg_support : ∀ i, marginal i (Set.Iio 0) = 0
  /-- Dependence copula on `[0, 1]^d`. -/
  copula : MultivariateCopula d

/-- Every marginal measure of a `DependentComponentModel` is a probability measure. -/
instance instIsProbabilityMeasureMarginal {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) (i : Fin d) :
    IsProbabilityMeasure (M.marginal i) :=
  M.isProbability i

namespace DependentComponentModel

variable {d : ℕ} [NeZero d] (M : DependentComponentModel d)

/-- Coordinatewise quantile transform sending `u : Fin d → ℝ` to
`i ↦ (M.marginal i).quantile (u i)`. -/
def quantileTransform (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (M.marginal i).quantile (u i)

/-- Measurability of `M.quantileTransform`. -/
@[fun_prop]
lemma measurable_quantileTransform : Measurable M.quantileTransform :=
  measurable_pi_iff.mpr fun i ↦
    (Measure.measurable_quantile (M.marginal i)).comp (measurable_pi_apply i)

/-- Minimum (series) system lifetime functional on `Fin d → ℝ`. -/
def seriesMap (x : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

/-- Maximum (parallel) system lifetime functional on `Fin d → ℝ`. -/
def parallelMap (x : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

/-- Measurability of `seriesMap`. -/
@[fun_prop]
lemma measurable_seriesMap : Measurable (seriesMap (d := d)) := by
  have heq : seriesMap (d := d) = fun x ↦ ⨅ i : Fin d, x i := by
    ext x; simp [seriesMap, Finset.inf'_univ_eq_ciInf]
  rw [heq]
  exact Measurable.iInf fun i ↦ measurable_pi_apply i

/-- Measurability of `parallelMap`. -/
@[fun_prop]
lemma measurable_parallelMap : Measurable (parallelMap (d := d)) := by
  have heq : parallelMap (d := d) = fun x ↦ ⨆ i : Fin d, x i := by
    ext x; simp [parallelMap, Finset.sup'_univ_eq_ciSup]
  rw [heq]
  exact Measurable.iSup fun i ↦ measurable_pi_apply i

/-- Dependent joint lifetime law `T_1, ..., T_d` on `Fin d → ℝ`. -/
def dependentMeasure : Measure (Fin d → ℝ) :=
  M.copula.measure.map M.quantileTransform

/-- Independent joint comparator law `Measure.pi M.marginal` on `Fin d → ℝ`. -/
def indepMeasure : Measure (Fin d → ℝ) :=
  Measure.pi M.marginal

/-- Dependent series system lifetime law `T_S^D`. -/
def seriesLaw : Measure ℝ :=
  M.dependentMeasure.map seriesMap

/-- Independent series system lifetime law `T_S^I`. -/
def seriesIndepLaw : Measure ℝ :=
  M.indepMeasure.map seriesMap

/-- Dependent parallel system lifetime law `T_P^D`. -/
def parallelLaw : Measure ℝ :=
  M.dependentMeasure.map parallelMap

/-- Independent parallel system lifetime law `T_P^I`. -/
def parallelIndepLaw : Measure ℝ :=
  M.indepMeasure.map parallelMap

instance instIsProbabilityMeasureDependentMeasure :
    IsProbabilityMeasure M.dependentMeasure :=
  (Measure.isProbabilityMeasure_map_iff M.measurable_quantileTransform.aemeasurable).mpr
    inferInstance

instance instIsProbabilityMeasureIndepMeasure : IsProbabilityMeasure M.indepMeasure := by
  rw [indepMeasure]; infer_instance

instance instIsProbabilityMeasureSeriesLaw : IsProbabilityMeasure M.seriesLaw :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_seriesMap (d := d)).aemeasurable).mpr inferInstance

instance instIsProbabilityMeasureSeriesIndepLaw : IsProbabilityMeasure M.seriesIndepLaw :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_seriesMap (d := d)).aemeasurable).mpr inferInstance

instance instIsProbabilityMeasureParallelLaw : IsProbabilityMeasure M.parallelLaw :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_parallelMap (d := d)).aemeasurable).mpr inferInstance

instance instIsProbabilityMeasureParallelIndepLaw : IsProbabilityMeasure M.parallelIndepLaw :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_parallelMap (d := d)).aemeasurable).mpr inferInstance

/-- Coordinate `i` of `M.dependentMeasure` has exact marginal law `M.marginal i`. -/
@[simp]
theorem map_eval_dependentMeasure (i : Fin d) :
    M.dependentMeasure.map (fun x ↦ x i) = M.marginal i := by
  rw [dependentMeasure,
    Measure.map_map (measurable_pi_apply i) M.measurable_quantileTransform]
  have hcomp : ((fun f : Fin d → ℝ ↦ f i) ∘ M.quantileTransform) =
      (M.marginal i).quantile ∘ (fun x : Fin d → ℝ ↦ x i) := rfl
  rw [hcomp, ← Measure.map_map (Measure.measurable_quantile _) (measurable_pi_apply i),
    M.copula.map_eval_measure i, unitUniformMeasure_eq_Ioo,
    Measure.map_quantile_volume_Ioo]

/-- Coordinate `i` of `M.indepMeasure` has exact marginal law `M.marginal i`. -/
@[simp]
theorem map_eval_indepMeasure (i : Fin d) :
    M.indepMeasure.map (fun x ↦ x i) = M.marginal i := by
  change (Measure.pi M.marginal).map (Function.eval i) = M.marginal i
  rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]

/-- For `u ∈ (0, 1)`, `(M.marginal i).quantile u ≥ 0`. -/
private lemma quantile_nonneg_of_mem_Ioo (i : Fin d) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ (M.marginal i).quantile u := by
  by_contra hlt
  push Not at hlt
  have hle : (M.marginal i).quantile u ≤ 0 := hlt.le
  have hcdf0 : cdf (M.marginal i) 0 = (M.marginal i).real (Set.Iic 0) := cdf_eq_real _ _
  have hzero : ∀ x < 0, cdf (M.marginal i) x = 0 := fun x hx ↦ by
    rw [cdf_eq_real, measureReal_def,
      measure_mono_null (Set.Iic_subset_Iio.mpr hx) (M.nonneg_support i), ENNReal.toReal_zero]
  have hle_lt : (M.marginal i).quantile u < 0 := hlt
  obtain ⟨y, hyq, hy0⟩ := exists_between hle_lt
  have hy_cdf : u ≤ cdf (M.marginal i) y :=
    (Measure.quantile_le_iff (M.marginal i) hu.1 hu.2).mp hyq.le
  rw [hzero y hy0] at hy_cdf
  exact hu.1.not_ge hy_cdf

/-- `M.seriesLaw` is supported on `[0, ∞)`. -/
theorem seriesLaw_Iio_zero : M.seriesLaw (Set.Iio 0) = 0 := by
  rw [seriesLaw, dependentMeasure,
    Measure.map_map (measurable_seriesMap (d := d)) M.measurable_quantileTransform,
    Measure.map_apply
      ((measurable_seriesMap (d := d)).comp M.measurable_quantileTransform)
      measurableSet_Iio]
  refine measure_mono_null (fun u hu ↦ ?_) (ae_iff.mp M.copula.ae_mem_Ioo_measure)
  intro hmem
  have hlt : seriesMap (M.quantileTransform u) < 0 := hu
  rw [seriesMap, Finset.inf'_lt_iff] at hlt
  obtain ⟨i, _, hi⟩ := hlt
  exact (M.quantile_nonneg_of_mem_Ioo i (hmem i)).not_gt hi

/-- `M.seriesIndepLaw` is supported on `[0, ∞)`. -/
theorem seriesIndepLaw_Iio_zero : M.seriesIndepLaw (Set.Iio 0) = 0 := by
  rw [seriesIndepLaw, Measure.map_apply (measurable_seriesMap (d := d)) measurableSet_Iio]
  have hsub : (seriesMap ⁻¹' Set.Iio (0 : ℝ)) ⊆
      ⋃ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Iio 0 := by
    intro x hx
    have hlt : seriesMap x < 0 := hx
    rw [seriesMap, Finset.inf'_lt_iff] at hlt
    obtain ⟨i, _, hi⟩ := hlt
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Iio,
    M.map_eval_indepMeasure i, M.nonneg_support i]

/-- `M.parallelLaw` is supported on `[0, ∞)`. -/
theorem parallelLaw_Iio_zero : M.parallelLaw (Set.Iio 0) = 0 := by
  rw [parallelLaw, dependentMeasure,
    Measure.map_map (measurable_parallelMap (d := d)) M.measurable_quantileTransform,
    Measure.map_apply
      ((measurable_parallelMap (d := d)).comp M.measurable_quantileTransform)
      measurableSet_Iio]
  refine measure_mono_null (fun u hu ↦ ?_) (ae_iff.mp M.copula.ae_mem_Ioo_measure)
  intro hmem
  have hlt : parallelMap (M.quantileTransform u) < 0 := hu
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  have hle : M.quantileTransform u i₀ ≤ parallelMap (M.quantileTransform u) :=
    Finset.le_sup' (fun j ↦ M.quantileTransform u j) (Finset.mem_univ i₀)
  exact (M.quantile_nonneg_of_mem_Ioo i₀ (hmem i₀)).not_gt (hle.trans_lt hlt)

/-- `M.parallelIndepLaw` is supported on `[0, ∞)`. -/
theorem parallelIndepLaw_Iio_zero : M.parallelIndepLaw (Set.Iio 0) = 0 := by
  rw [parallelIndepLaw, Measure.map_apply (measurable_parallelMap (d := d)) measurableSet_Iio]
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  have hsub : (parallelMap ⁻¹' Set.Iio (0 : ℝ)) ⊆
      (fun x : Fin d → ℝ ↦ x i₀) ⁻¹' Set.Iio 0 := by
    intro x hx
    exact (Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i₀)).trans_lt hx
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (measurable_pi_apply i₀) measurableSet_Iio,
    M.map_eval_indepMeasure i₀, M.nonneg_support i₀]

/-! ### 2. Copula and Survival-Copula Representations (`\label{eq1s}`, `\label{eq2p}`) -/

/-- Exact copula representation of the dependent parallel-system CDF `F_P^D(t)`. -/
theorem cdf_parallelLaw (t : ℝ) :
    cdf M.parallelLaw t = M.copula (fun i ↦ cdfUnit (M.marginal i) t) := by
  rw [cdf_eq_real, parallelLaw, dependentMeasure,
    Measure.map_map (measurable_parallelMap (d := d)) M.measurable_quantileTransform,
    map_measureReal_apply
      ((measurable_parallelMap (d := d)).comp M.measurable_quantileTransform)
      measurableSet_Iic]
  have hae : (((parallelMap ∘ M.quantileTransform) ⁻¹' Set.Iic t : Set (Fin d → ℝ))) =ᵐ[
      M.copula.measure]
      {u : Fin d → ℝ | ∀ i, u i ≤ (cdfUnit (M.marginal i) t : ℝ)} := by
    filter_upwards [M.copula.ae_mem_Ioo_measure] with u hu
    simp only [Set.mem_preimage, comp_apply, Set.mem_Iic,
      parallelMap, Finset.sup'_le_iff, Finset.mem_univ, true_implies,
      quantileTransform, coe_cdfUnit]
    exact forall_congr' fun i ↦ Measure.quantile_le_iff (M.marginal i) (hu i).1 (hu i).2
  rw [measureReal_congr hae, M.copula.measureReal_forall_le]

/-- Exact copula representation of the dependent parallel-system survival
function (`\label{eq2p}`). -/
theorem survivalFun_parallelLaw (t : ℝ) :
    survivalFun M.parallelLaw t = 1 - M.copula (fun i ↦ cdfUnit (M.marginal i) t) := by
  rw [survivalFun_def, M.cdf_parallelLaw]

/-- Exact product representation of the independent parallel-system CDF. -/
theorem cdf_parallelIndepLaw (t : ℝ) :
    cdf M.parallelIndepLaw t = ∏ i : Fin d, cdf (M.marginal i) t := by
  have hind : iIndepFun (fun (i : Fin d) (x : Fin d → ℝ) ↦ x i) M.indepMeasure := by
    simpa [indepMeasure] using
      iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (fun i ↦ measurable_id.aemeasurable)
  have hlaw : ∀ i : Fin d, HasLaw (fun x : Fin d → ℝ ↦ x i) (M.marginal i) M.indepMeasure :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, M.map_eval_indepMeasure i⟩
  have hmap : parallelMap (d := d) =
      fun ω : Fin d → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ω i := rfl
  rw [parallelIndepLaw, hmap]
  exact TauCeti.Probability.cdf_max_indep hind hlaw t

/-- Exact product representation of the independent parallel-system survival function. -/
theorem survivalFun_parallelIndepLaw (t : ℝ) :
    survivalFun M.parallelIndepLaw t = 1 - ∏ i : Fin d, cdf (M.marginal i) t := by
  rw [survivalFun_def, M.cdf_parallelIndepLaw]

/-- Exact survival-copula representation of the dependent series-system survival
(`\label{eq1s}`). -/
theorem survivalFun_seriesLaw (t : ℝ) :
    survivalFun M.seriesLaw t =
      M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) := by
  rw [survivalFun_eq_measureReal_Ioi, seriesLaw, dependentMeasure,
    Measure.map_map (measurable_seriesMap (d := d)) M.measurable_quantileTransform,
    map_measureReal_apply
      ((measurable_seriesMap (d := d)).comp M.measurable_quantileTransform)
      measurableSet_Ioi]
  have hae : (((seriesMap ∘ M.quantileTransform) ⁻¹' Set.Ioi t : Set (Fin d → ℝ))) =ᵐ[
      M.copula.measure]
      {u : Fin d → ℝ | ∀ i, (cdfUnit (M.marginal i) t : ℝ) < u i} := by
    filter_upwards [M.copula.ae_mem_Ioo_measure] with u hu
    simp only [Set.mem_preimage, comp_apply, Set.mem_Ioi,
      seriesMap, Finset.lt_inf'_iff, Finset.mem_univ, true_implies,
      quantileTransform, coe_cdfUnit]
    refine forall_congr' fun i ↦ ?_
    rw [← not_le, ← not_le, not_iff_not]
    exact Measure.quantile_le_iff (M.marginal i) (hu i).1 (hu i).2
  rw [measureReal_congr hae, measureReal_forall_gt]

/-- Exact CDF representation of the dependent series system. -/
theorem cdf_seriesLaw (t : ℝ) :
    cdf M.seriesLaw t =
      1 - M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) := by
  have h := M.survivalFun_seriesLaw t
  rw [survivalFun_def] at h
  linarith

/-- Exact product representation of the independent series-system CDF. -/
theorem cdf_seriesIndepLaw (t : ℝ) :
    cdf M.seriesIndepLaw t = 1 - ∏ i : Fin d, survivalFun (M.marginal i) t := by
  have hind : iIndepFun (fun (i : Fin d) (x : Fin d → ℝ) ↦ x i) M.indepMeasure := by
    simpa [indepMeasure] using
      iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (fun i ↦ measurable_id.aemeasurable)
  have hlaw : ∀ i : Fin d, HasLaw (fun x : Fin d → ℝ ↦ x i) (M.marginal i) M.indepMeasure :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, M.map_eval_indepMeasure i⟩
  have hmap : seriesMap (d := d) =
      fun ω : Fin d → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ ω i := rfl
  rw [seriesIndepLaw, hmap]
  simpa [survivalFun_def] using TauCeti.Probability.cdf_min_indep hind hlaw t

/-- Exact product representation of the independent series-system survival function. -/
theorem survivalFun_seriesIndepLaw (t : ℝ) :
    survivalFun M.seriesIndepLaw t = ∏ i : Fin d, survivalFun (M.marginal i) t := by
  rw [survivalFun_def, M.cdf_seriesIndepLaw]
  ring

/-- Unit-interval survival evaluation `(1 - F_i(t))` as
`unitInterval.symm (cdfUnit (M.marginal i) t)`. -/
theorem coe_symm_cdfUnit (i : Fin d) (t : ℝ) :
    (unitInterval.symm (cdfUnit (M.marginal i) t) : ℝ) = survivalFun (M.marginal i) t := by
  rw [unitInterval.coe_symm_eq, coe_cdfUnit, survivalFun_def]

/-! ### 3. Theorem 2.1 (`\label{multi}`), Remark 2.1, and Remarks 2.2–2.3 -/

/-- Marginal survival dominates the dependent series survival: `T_S^D ≤_st T_k`. -/
theorem stochOrderLe_seriesLaw_marginal (k : Fin d) :
    StochOrderLe M.seriesLaw (M.marginal k) := by
  rw [stochOrderLe_iff]
  intro t
  rw [M.survivalFun_seriesLaw]
  have hup := M.copula.survival.le_frechetUpper
    (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t))
  rw [MultivariateCopula.frechetUpper_apply] at hup
  exact hup.trans ((Finset.inf'_le (fun i ↦ (unitInterval.symm (cdfUnit (M.marginal i) t) : ℝ))
    (Finset.mem_univ k)).trans_eq (M.coe_symm_cdfUnit k t))

/-- Dependent parallel survival dominates every marginal survival: `T_k ≤_st T_P^D`. -/
theorem stochOrderLe_marginal_parallelLaw (k : Fin d) :
    StochOrderLe (M.marginal k) M.parallelLaw := by
  rw [stochOrderLe_iff]
  intro t
  rw [M.survivalFun_parallelLaw, survivalFun_def]
  have hle : M.copula (fun i ↦ cdfUnit (M.marginal i) t) ≤ cdf (M.marginal k) t := by
    have hup := M.copula.le_frechetUpper (fun i ↦ cdfUnit (M.marginal i) t)
    rw [MultivariateCopula.frechetUpper_apply] at hup
    exact hup.trans ((Finset.inf'_le (fun j ↦ (cdfUnit (M.marginal j) t : ℝ))
      (Finset.mem_univ k)).trans_eq (coe_cdfUnit (M.marginal k) t))
  linarith

/-- Marginal survival dominates the independent series survival: `T_S^I ≤_st T_k`. -/
theorem stochOrderLe_seriesIndepLaw_marginal (k : Fin d) :
    StochOrderLe M.seriesIndepLaw (M.marginal k) := by
  rw [stochOrderLe_iff]
  intro t
  rw [M.survivalFun_seriesIndepLaw]
  have hle : ∏ i : Fin d, survivalFun (M.marginal i) t ≤ survivalFun (M.marginal k) t := by
    have hsplit : ∏ i : Fin d, survivalFun (M.marginal i) t =
        survivalFun (M.marginal k) t *
          ∏ i ∈ Finset.univ.erase k, survivalFun (M.marginal i) t := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    rw [hsplit]
    exact mul_le_of_le_one_right (survivalFun_nonneg _ _)
      (Finset.prod_le_one₀ (fun i _ ↦ survivalFun_nonneg _ _)
        (fun i _ ↦ survivalFun_le_one _ _))
  exact hle

/-- Independent parallel survival dominates every marginal survival: `T_k ≤_st T_P^I`. -/
theorem stochOrderLe_marginal_parallelIndepLaw (k : Fin d) :
    StochOrderLe (M.marginal k) M.parallelIndepLaw := by
  rw [stochOrderLe_iff]
  intro t
  rw [M.survivalFun_parallelIndepLaw, survivalFun_def]
  have hle : ∏ i : Fin d, cdf (M.marginal i) t ≤ cdf (M.marginal k) t := by
    have hsplit : ∏ i : Fin d, cdf (M.marginal i) t =
        cdf (M.marginal k) t * ∏ i ∈ Finset.univ.erase k, cdf (M.marginal i) t := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    rw [hsplit]
    exact mul_le_of_le_one_right (cdf_nonneg _ _)
      (Finset.prod_le_one₀ (fun i _ ↦ cdf_nonneg _ _) (fun i _ ↦ cdf_le_one _ _))
  linarith

/-- **Theorem 2.1 (i)**: `T_S^I ≤_st T_P^I` (`S_S^I(t) ≤ S_P^I(t)`). -/
theorem theorem_2_1_i : StochOrderLe M.seriesIndepLaw M.parallelIndepLaw :=
  let k : Fin d := ⟨0, NeZero.pos d⟩
  stochOrderLe_trans (M.stochOrderLe_seriesIndepLaw_marginal k)
    (M.stochOrderLe_marginal_parallelIndepLaw k)

/-- **Theorem 2.1 (ii)**: `T_S^D ≤_st T_P^I` (`S_S^D(t) ≤ S_P^I(t)`). -/
theorem theorem_2_1_ii : StochOrderLe M.seriesLaw M.parallelIndepLaw :=
  let k : Fin d := ⟨0, NeZero.pos d⟩
  stochOrderLe_trans (M.stochOrderLe_seriesLaw_marginal k)
    (M.stochOrderLe_marginal_parallelIndepLaw k)

/-- **Theorem 2.1 (iii)**: `T_S^I ≤_st T_P^D` (`S_S^I(t) ≤ S_P^D(t)`). -/
theorem theorem_2_1_iii : StochOrderLe M.seriesIndepLaw M.parallelLaw :=
  let k : Fin d := ⟨0, NeZero.pos d⟩
  stochOrderLe_trans (M.stochOrderLe_seriesIndepLaw_marginal k)
    (M.stochOrderLe_marginal_parallelLaw k)

/-- **Theorem 2.1 (iv)**: `T_S^D ≤_st T_P^D` (`S_S^D(t) ≤ S_P^D(t)`). -/
theorem theorem_2_1_iv : StochOrderLe M.seriesLaw M.parallelLaw :=
  let k : Fin d := ⟨0, NeZero.pos d⟩
  stochOrderLe_trans (M.stochOrderLe_seriesLaw_marginal k)
    (M.stochOrderLe_marginal_parallelLaw k)

/-- Strict-sublevel counterpart of Theorem 2.1 (iv):
`1 - P(∀ i, T_i < t) ≥ P(∀ i, t < T_i)`. -/
theorem theorem_2_1_iv_strict (t : ℝ) :
    M.dependentMeasure.real {x : Fin d → ℝ | ∀ i, t < x i} ≤
      1 - M.dependentMeasure.real {x : Fin d → ℝ | ∀ i, x i < t} := by
  have hdisj : Disjoint
      {x : Fin d → ℝ | ∀ i, t < x i}
      {x : Fin d → ℝ | ∀ i, x i < t} := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    let i₀ : Fin d := ⟨0, NeZero.pos d⟩
    exact (hx1 i₀).not_gt (hx2 i₀)
  have hm1 : MeasurableSet {x : Fin d → ℝ | ∀ i, t < x i} := by
    have heq : {x : Fin d → ℝ | ∀ i, t < x i} =
        ⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Ioi t := by ext; simp
    rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_Ioi.preimage (measurable_pi_apply i)
  have hm2 : MeasurableSet {x : Fin d → ℝ | ∀ i, x i < t} := by
    have heq : {x : Fin d → ℝ | ∀ i, x i < t} =
        ⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Iio t := by ext; simp
    rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_Iio.preimage (measurable_pi_apply i)
  have hsum :
      M.dependentMeasure.real {x : Fin d → ℝ | ∀ i, t < x i} +
        M.dependentMeasure.real {x : Fin d → ℝ | ∀ i, x i < t} ≤ 1 := by
    rw [← measureReal_union hdisj hm2]
    exact measureReal_mono (Set.subset_univ _) |>.trans_eq probReal_univ
  linarith

/-- Coordinatewise monotonicity of the independent parallel/series survival ratio
`(1 - ∏ (1 - p i)) / ∏ p i`. -/
private lemma indepParallelSeriesRatio_antitone {n : ℕ} (S : Finset (Fin n))
    {p q : Fin n → ℝ} (hp0 : ∀ i ∈ S, 0 < p i) (hp1 : ∀ i ∈ S, p i ≤ 1)
    (hq0 : ∀ i ∈ S, 0 < q i) (hq1 : ∀ i ∈ S, q i ≤ 1) (hpq : ∀ i ∈ S, q i ≤ p i) :
    (1 - ∏ i ∈ S, (1 - p i)) / ∏ i ∈ S, p i ≤
      (1 - ∏ i ∈ S, (1 - q i)) / ∏ i ∈ S, q i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k T hkT ih =>
    have hprod_pT : 0 < ∏ i ∈ T, p i :=
      Finset.prod_pos fun i hi ↦ hp0 i (Finset.mem_insert_of_mem hi)
    have hprod_qT : 0 < ∏ i ∈ T, q i :=
      Finset.prod_pos fun i hi ↦ hq0 i (Finset.mem_insert_of_mem hi)
    have hpk : 0 < p k := hp0 k (Finset.mem_insert_self k T)
    have hpk1 : p k ≤ 1 := hp1 k (Finset.mem_insert_self k T)
    have hqk : 0 < q k := hq0 k (Finset.mem_insert_self k T)
    have hqk1 : q k ≤ 1 := hq1 k (Finset.mem_insert_self k T)
    have hqp : q k ≤ p k := hpq k (Finset.mem_insert_self k T)
    have hB_nonneg : 0 ≤ ∏ i ∈ T, (1 - q i) :=
      Finset.prod_nonneg fun i hi ↦
        sub_nonneg.mpr (hq1 i (Finset.mem_insert_of_mem hi))
    have hB_le_one : ∏ i ∈ T, (1 - q i) ≤ 1 :=
      Finset.prod_le_one₀
        (fun i hi ↦ sub_nonneg.mpr (hq1 i (Finset.mem_insert_of_mem hi)))
        (fun i hi ↦ sub_le_self 1 (hq0 i (Finset.mem_insert_of_mem hi)).le)
    have hB_le : ∏ i ∈ T, (1 - p i) ≤ ∏ i ∈ T, (1 - q i) :=
      Finset.prod_le_prod₀
        (fun i hi ↦ sub_nonneg.mpr (hp1 i (Finset.mem_insert_of_mem hi)))
        (fun i hi ↦ sub_le_sub_left (hpq i (Finset.mem_insert_of_mem hi)) 1)
    have hih := ih (fun i hi ↦ hp0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hp1 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hq0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hq1 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hpq i (Finset.mem_insert_of_mem hi))
    have hstep1 :
        (1 - (1 - p k) * ∏ i ∈ T, (1 - p i)) / (p k * ∏ i ∈ T, p i) ≤
          (1 - (1 - p k) * ∏ i ∈ T, (1 - q i)) / (p k * ∏ i ∈ T, q i) := by
      have hlhs :
          (1 - (1 - p k) * ∏ i ∈ T, (1 - p i)) / (p k * ∏ i ∈ T, p i) =
            ((1 - ∏ i ∈ T, (1 - p i)) / ∏ i ∈ T, p i +
              (1 - (1 - p k)) * (∏ i ∈ T, (1 - p i)) / (p k * ∏ i ∈ T, p i)) +
              (1 / p k - 1) * ((1 - ∏ i ∈ T, (1 - p i)) / ∏ i ∈ T, p i) := by
        field_simp [hpk.ne', hprod_pT.ne']; ring
      have hrhs :
          (1 - (1 - p k) * ∏ i ∈ T, (1 - q i)) / (p k * ∏ i ∈ T, q i) =
            ((1 - ∏ i ∈ T, (1 - q i)) / ∏ i ∈ T, q i +
              (1 - (1 - p k)) * (∏ i ∈ T, (1 - q i)) / (p k * ∏ i ∈ T, q i)) +
              (1 / p k - 1) * ((1 - ∏ i ∈ T, (1 - q i)) / ∏ i ∈ T, q i) := by
        field_simp [hpk.ne', hprod_qT.ne']; ring
      rw [hlhs, hrhs]
      have hcoef : 0 ≤ 1 / p k - 1 := sub_nonneg.mpr ((one_le_div hpk).mpr hpk1)
      have hterm1 : 1 / ∏ i ∈ T, p i ≤ 1 / ∏ i ∈ T, q i := by
        have hprod_le : ∏ i ∈ T, q i ≤ ∏ i ∈ T, p i :=
          Finset.prod_le_prod₀ (fun i hi ↦ (hq0 i (Finset.mem_insert_of_mem hi)).le)
            (fun i hi ↦ hpq i (Finset.mem_insert_of_mem hi))
        exact one_div_le_one_div_of_le hprod_qT hprod_le
      have hnum' :
          (1 - ∏ i ∈ T, (1 - p i)) / ∏ i ∈ T, p i +
              (1 - (1 - p k)) * (∏ i ∈ T, (1 - p i)) / (p k * ∏ i ∈ T, p i) ≤
            (1 - ∏ i ∈ T, (1 - q i)) / ∏ i ∈ T, q i +
              (1 - (1 - p k)) * (∏ i ∈ T, (1 - q i)) / (p k * ∏ i ∈ T, q i) := by
        have h1 : (1 - (1 - p k)) * (∏ i ∈ T, (1 - p i)) / (p k * ∏ i ∈ T, p i) =
            (∏ i ∈ T, (1 - p i)) / ∏ i ∈ T, p i := by field_simp [hpk.ne']; ring
        have h2 : (1 - (1 - p k)) * (∏ i ∈ T, (1 - q i)) / (p k * ∏ i ∈ T, q i) =
            (∏ i ∈ T, (1 - q i)) / ∏ i ∈ T, q i := by field_simp [hpk.ne']; ring
        rw [h1, h2]
        calc (1 - ∏ i ∈ T, (1 - p i)) / ∏ i ∈ T, p i +
              (∏ i ∈ T, (1 - p i)) / ∏ i ∈ T, p i
            = 1 / ∏ i ∈ T, p i := by ring
          _ ≤ 1 / ∏ i ∈ T, q i := hterm1
          _ = (1 - ∏ i ∈ T, (1 - q i)) / ∏ i ∈ T, q i +
              (∏ i ∈ T, (1 - q i)) / ∏ i ∈ T, q i := by ring
      exact add_le_add hnum' (mul_le_mul_of_nonneg_left hih hcoef)
    have hstep2 :
        (1 - (1 - p k) * ∏ i ∈ T, (1 - q i)) / (p k * ∏ i ∈ T, q i) ≤
          (1 - (1 - q k) * ∏ i ∈ T, (1 - q i)) / (q k * ∏ i ∈ T, q i) := by
      have hid1 :
          (1 - (1 - p k) * ∏ i ∈ T, (1 - q i)) / (p k * ∏ i ∈ T, q i) =
            (1 - ∏ i ∈ T, (1 - q i)) / (p k * ∏ i ∈ T, q i) +
              (∏ i ∈ T, (1 - q i)) / ∏ i ∈ T, q i := by
        field_simp [hpk.ne', hprod_qT.ne']; ring
      have hid2 :
          (1 - (1 - q k) * ∏ i ∈ T, (1 - q i)) / (q k * ∏ i ∈ T, q i) =
            (1 - ∏ i ∈ T, (1 - q i)) / (q k * ∏ i ∈ T, q i) +
              (∏ i ∈ T, (1 - q i)) / ∏ i ∈ T, q i := by
        field_simp [hqk.ne', hprod_qT.ne']; ring
      rw [hid1, hid2]
      gcongr
    rw [Finset.prod_insert hkT, Finset.prod_insert hkT, Finset.prod_insert hkT,
      Finset.prod_insert hkT]
    exact hstep1.trans hstep2

/-- **Remark 2.1**: For independent component lifetimes (not necessarily identically distributed),
the series lifetime is smaller in the hazard rate order than the parallel lifetime:
`T_S^I ≤_hr T_P^I`. -/
theorem remark_2_1_hr : HazardRateLe M.seriesIndepLaw M.parallelIndepLaw := by
  rw [hazardRateLe_iff]
  intro s t hs hst
  rcases (survivalFun_nonneg M.seriesIndepLaw t).eq_or_lt with h0 | ht_pos
  · rw [← h0, zero_mul]
    exact mul_nonneg (survivalFun_nonneg M.seriesIndepLaw s)
      (survivalFun_nonneg M.parallelIndepLaw t)
  · rw [M.survivalFun_seriesIndepLaw] at ht_pos
    have hq0 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        0 < survivalFun (M.marginal i) t := fun i _ ↦ by
      by_contra hle
      have hi0 : survivalFun (M.marginal i) t = 0 :=
        le_antisymm (not_lt.mp hle) (survivalFun_nonneg _ _)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0] at ht_pos
      exact lt_irrefl 0 ht_pos
    have hq1 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        survivalFun (M.marginal i) t ≤ 1 := fun i _ ↦ survivalFun_le_one _ _
    have hpq : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        survivalFun (M.marginal i) t ≤ survivalFun (M.marginal i) s :=
      fun i _ ↦ antitone_survivalFun (M.marginal i) hst
    have hp0 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        0 < survivalFun (M.marginal i) s :=
      fun i hi ↦ (hq0 i hi).trans_le (hpq i hi)
    have hp1 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        survivalFun (M.marginal i) s ≤ 1 := fun i _ ↦ survivalFun_le_one _ _
    have hratio := indepParallelSeriesRatio_antitone Finset.univ hp0 hp1 hq0 hq1 hpq
    have hden_s : 0 < ∏ i : Fin d, survivalFun (M.marginal i) s :=
      Finset.prod_pos fun i hi ↦ hp0 i hi
    have hden_t : 0 < ∏ i : Fin d, survivalFun (M.marginal i) t :=
      Finset.prod_pos fun i hi ↦ hq0 i hi
    rw [div_le_div_iff₀ hden_s hden_t] at hratio
    have hS_s : survivalFun M.seriesIndepLaw s = ∏ i : Fin d, survivalFun (M.marginal i) s :=
      M.survivalFun_seriesIndepLaw s
    have hS_t : survivalFun M.seriesIndepLaw t = ∏ i : Fin d, survivalFun (M.marginal i) t :=
      M.survivalFun_seriesIndepLaw t
    have hP_s : survivalFun M.parallelIndepLaw s =
        1 - ∏ i : Fin d, (1 - survivalFun (M.marginal i) s) := by
      rw [M.survivalFun_parallelIndepLaw]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [survivalFun_def, sub_sub_cancel]
    have hP_t : survivalFun M.parallelIndepLaw t =
        1 - ∏ i : Fin d, (1 - survivalFun (M.marginal i) t) := by
      rw [M.survivalFun_parallelIndepLaw]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [survivalFun_def, sub_sub_cancel]
    rw [hS_s, hS_t, hP_s, hP_t]
    linarith

/-- **Remark 2.2**: Specializing Theorem 2.1 (iv) to the independence copula recovers (i), and
Theorem 2.1 (i)–(iii) follow from `(iv)` combined with marginal bounds. -/
theorem remark_2_2_indep_specialization
    (μ : Fin d → Measure ℝ) (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (hsupp : ∀ i, μ i (Set.Iio 0) = 0) :
    let M0 : DependentComponentModel d :=
      ⟨μ, hprob, hsupp, MultivariateCopula.indep d⟩
    StochOrderLe M0.seriesIndepLaw M0.parallelIndepLaw := by
  intro M0
  rw [stochOrderLe_iff]
  intro t
  have h4 := stochOrderLe_iff.mp M0.theorem_2_1_iv t
  have hS : survivalFun M0.seriesLaw t = survivalFun M0.seriesIndepLaw t := by
    rw [M0.survivalFun_seriesLaw, M0.survivalFun_seriesIndepLaw,
      MultivariateCopula.survival_indep, MultivariateCopula.indep_apply]
    refine Finset.prod_congr rfl fun i _ ↦ M0.coe_symm_cdfUnit i t
  have hP : survivalFun M0.parallelLaw t = survivalFun M0.parallelIndepLaw t := by
    rw [M0.survivalFun_parallelLaw, M0.survivalFun_parallelIndepLaw,
      MultivariateCopula.indep_apply]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ coe_cdfUnit (μ i) t
  rwa [← hS, ← hP]

/-- **Remark 2.3**: At every time `t`, both series survival functions lie below both parallel
survival functions: `(S_S^I(t), S_S^D(t)) ≤ (S_P^I(t), S_P^D(t))`. -/
theorem remark_2_3_pairwise_box (t : ℝ) :
    survivalFun M.seriesIndepLaw t ≤ survivalFun M.parallelIndepLaw t ∧
      survivalFun M.seriesIndepLaw t ≤ survivalFun M.parallelLaw t ∧
      survivalFun M.seriesLaw t ≤ survivalFun M.parallelIndepLaw t ∧
      survivalFun M.seriesLaw t ≤ survivalFun M.parallelLaw t :=
  ⟨stochOrderLe_iff.mp M.theorem_2_1_i t, stochOrderLe_iff.mp M.theorem_2_1_iii t,
    stochOrderLe_iff.mp M.theorem_2_1_ii t, stochOrderLe_iff.mp M.theorem_2_1_iv t⟩

end DependentComponentModel

/-! ### 4. Proposition 2.1: Poincaré Inclusion–Exclusion (`\label{poncare}`) -/

section Poincare

/-- **Poincaré inclusion–exclusion** for finite unions of measurable sets under a finite measure,
summed over unordered `k`-element subsets (`Finset.powersetCard k`). -/
theorem poincare_measureReal_iUnion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {n : ℕ} (A : Fin n → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    P.real (⋃ i : Fin n, A i) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k + 1) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, P.real (⋂ i ∈ S, A i) := by
  have hbi : (⋃ i : Fin n, A i) = ⋃ i ∈ (Finset.univ : Finset (Fin n)), A i := by
    ext x; simp
  rw [hbi, measureReal_biUnion_eq_sum_powerset (fun i _ ↦ hA i)]
  have hpart : (Finset.univ : Finset (Fin n)).powerset.filter (·.Nonempty) =
      (Finset.Icc 1 n).biUnion (fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.nonempty_iff_ne_empty, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    constructor
    · intro hne
      refine ⟨S.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
        (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, _⟩, rfl⟩
      exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hk1)
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro S ha hb
    exact hab ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)

/-- **Proposition 2.1 (event form, repaired unordered `S_k`)**: complementary intersection
inclusion–exclusion `P(⋂ i, (A i)ᶜ) = 1 + ∑_{k=1}^n (-1)^k S_k`. -/
theorem proposition_2_1_survival_cdf_inclusion_exclusion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (A : Fin n → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) :
    P.real (⋂ i : Fin n, (A i)ᶜ) =
      1 + ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, P.real (⋂ i ∈ S, A i) := by
  have hcompl : (⋂ i : Fin n, (A i)ᶜ) = (⋃ i : Fin n, A i)ᶜ := by
    ext x; simp
  have hmeas : MeasurableSet (⋃ i : Fin n, A i) := MeasurableSet.iUnion hA
  rw [hcompl, probReal_compl_eq_one_sub hmeas, poincare_measureReal_iUnion P A hA]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ']
  ring

/-- **Proposition 2.1 (copula form, repaired unordered `S_k`)**: for any `d`-copula `C` (`d ≥ 1`)
and `u : Fin d → unitInterval`,
`C.survival (1 - u) = 1 + ∑_{k=1}^d (-1)^k ∑_{|S|=k} C.marginalSlice S u`. -/
theorem proposition_2_1_copula_survival_inclusion_exclusion {d : ℕ} [NeZero d]
    (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    C.survival (fun i ↦ unitInterval.symm (u i)) =
      1 + ∑ k ∈ Finset.Icc 1 d, (-1 : ℝ) ^ k *
        ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k, C.marginalSlice S u := by
  let A : Fin d → Set (Fin d → ℝ) := fun i ↦ {x | x i ≤ (u i : ℝ)}
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦
    measurableSet_le (measurable_pi_apply i) measurable_const
  have hLHS : C.measure.real (⋂ i : Fin d, (A i)ᶜ) =
      C.survival (fun i ↦ unitInterval.symm (u i)) := by
    have heq : (⋂ i : Fin d, (A i)ᶜ) = {x : Fin d → ℝ | ∀ i, (u i : ℝ) < x i} := by
      ext x; simp [A]
    rw [heq, measureReal_forall_gt]
  rw [← hLHS, proposition_2_1_survival_cdf_inclusion_exclusion C.measure A hA]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hinter : (⋂ i ∈ S, A i) = {x : Fin d → ℝ | ∀ i ∈ S, x i ≤ (u i : ℝ)} := by
    ext x; simp [A]
  rw [hinter, C.measureReal_sublevel_le S u, C.marginalSlice_apply]

/-- Bivariate specialization of Proposition 2.1:
`Ĉ(1 - u, 1 - v) = 1 - u - v + C(u, v)`. -/
theorem proposition_2_1_bivariate (C : Copula) (u v : unitInterval) :
    C.survival (unitInterval.symm u) (unitInterval.symm v) = 1 - (u : ℝ) - v + C u v := by
  rw [Copula.survival_apply, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
    unitInterval.symm_symm, unitInterval.symm_symm]
  ring

end Poincare

/-! ### 5. Section 2.2 Relative Error and Log-Derivative Formulas -/

section ErrorAnalysis

namespace DependentComponentModel

variable {d : ℕ} [NeZero d] (M : DependentComponentModel d)

/-- Relative error incurred in the series-system survival function (`\label{series}`):
`E_S^{S}(t) = (S_S^D(t) - S_S^I(t)) / S_S^I(t)`. -/
def seriesSurvivalRelError (t : ℝ) : ℝ :=
  (survivalFun M.seriesLaw t - survivalFun M.seriesIndepLaw t) /
    survivalFun M.seriesIndepLaw t

/-- Relative error incurred in the parallel-system survival function (`\label{parallel}`):
`E_P^{S}(t) = (S_P^D(t) - S_P^I(t)) / S_P^I(t)`. -/
def parallelSurvivalRelError (t : ℝ) : ℝ :=
  (survivalFun M.parallelLaw t - survivalFun M.parallelIndepLaw t) /
    survivalFun M.parallelIndepLaw t

/-- Copula representation of `seriesSurvivalRelError` (`\label{series}`). -/
theorem seriesSurvivalRelError_eq_copula (t : ℝ) :
    M.seriesSurvivalRelError t =
      (M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) -
          ∏ i : Fin d, survivalFun (M.marginal i) t) /
        ∏ i : Fin d, survivalFun (M.marginal i) t := by
  rw [seriesSurvivalRelError, M.survivalFun_seriesLaw, M.survivalFun_seriesIndepLaw]

/-- Copula representation of `parallelSurvivalRelError` (`\label{parallel}`). -/
theorem parallelSurvivalRelError_eq_copula (t : ℝ) :
    M.parallelSurvivalRelError t =
      (∏ i : Fin d, cdf (M.marginal i) t -
          M.copula (fun i ↦ cdfUnit (M.marginal i) t)) /
        (1 - ∏ i : Fin d, cdf (M.marginal i) t) := by
  rw [parallelSurvivalRelError, M.survivalFun_parallelLaw, M.survivalFun_parallelIndepLaw]
  ring_nf

/-- Parallel survival-function difference in terms of the copula and marginal CDFs:
`S_P^D(t) - S_P^I(t) = (∏ i, F_i(t)) - C(u(t))`. -/
theorem parallel_survivalFun_sub_eq_copula (t : ℝ) :
    survivalFun M.parallelLaw t - survivalFun M.parallelIndepLaw t =
      (∏ i : Fin d, cdf (M.marginal i) t) -
        M.copula (fun i ↦ cdfUnit (M.marginal i) t) := by
  rw [M.survivalFun_parallelLaw, M.survivalFun_parallelIndepLaw]
  ring

end DependentComponentModel

variable {d : ℕ} [NeZero d] (M : DependentComponentModel d)

/-- Reversed hazard rate `μ_ν(t) = (d/dt) cdf ν t / cdf ν t` computed via
`deriv (cdf ν) t / cdf ν t`. -/
def reversedHazardRate (ν : Measure ℝ) (t : ℝ) : ℝ :=
  revHazardRate (deriv (cdf ν)) ν t

/-- Definitional expansion of `reversedHazardRate`. -/
theorem reversedHazardRate_def (ν : Measure ℝ) (t : ℝ) :
    reversedHazardRate ν t = deriv (cdf ν) t / cdf ν t := by
  rw [reversedHazardRate, revHazardRate_def]

/-- Logarithmic-derivative formula for the hazard-rate difference `r_S^D(t) - r_S^I(t)`
whenever both survival functions are strictly positive and differentiable at `t` with
densities `-S_μ'(t) = f_μ(t)`. -/
theorem hazardRate_sub_eq_neg_deriv_log {μ ν : Measure ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hSμ : 0 < survivalFun μ t) (hSν : 0 < survivalFun ν t)
    (hderivμ : HasDerivAt (survivalFun μ) (-f t) t)
    (hderivν : HasDerivAt (survivalFun ν) (-g t) t) :
    f t / survivalFun μ t - g t / survivalFun ν t =
      -deriv (fun s ↦ Real.log (survivalFun μ s / survivalFun ν s)) t := by
  have hq : HasDerivAt (fun s ↦ survivalFun μ s / survivalFun ν s)
      (((-f t) * survivalFun ν t - survivalFun μ t * (-g t)) /
        survivalFun ν t ^ 2) t :=
    hderivμ.div hderivν hSν.ne'
  have hlog : HasDerivAt (fun s ↦ Real.log (survivalFun μ s / survivalFun ν s))
      ((((-f t) * survivalFun ν t - survivalFun μ t * (-g t)) /
          survivalFun ν t ^ 2) / (survivalFun μ t / survivalFun ν t)) t :=
    hq.log (div_pos hSμ hSν).ne'
  rw [hlog.deriv]
  field_simp [hSμ.ne', hSν.ne']
  ring

/-- Logarithmic-derivative formula for the reversed-hazard-rate difference `μ_D(t) - μ_I(t)`
whenever both CDFs are strictly positive and differentiable at `t`. -/
theorem reversedHazardRate_sub_eq_deriv_log {μ ν : Measure ℝ} {t : ℝ}
    (hFμ : 0 < cdf μ t) (hFν : 0 < cdf ν t)
    (hderivμ : DifferentiableAt ℝ (cdf μ) t)
    (hderivν : DifferentiableAt ℝ (cdf ν) t) :
    reversedHazardRate μ t - reversedHazardRate ν t =
      deriv (fun s ↦ Real.log (cdf μ s / cdf ν s)) t := by
  have hq : HasDerivAt (fun s ↦ cdf μ s / cdf ν s)
      ((deriv (cdf μ) t * cdf ν t - cdf μ t * deriv (cdf ν) t) / cdf ν t ^ 2) t :=
    hderivμ.hasDerivAt.div hderivν.hasDerivAt hFν.ne'
  have hlog : HasDerivAt (fun s ↦ Real.log (cdf μ s / cdf ν s))
      (((deriv (cdf μ) t * cdf ν t - cdf μ t * deriv (cdf ν) t) / cdf ν t ^ 2) /
        (cdf μ t / cdf ν t)) t :=
    hq.log (div_pos hFμ hFν).ne'
  rw [hlog.deriv, reversedHazardRate_def, reversedHazardRate_def]
  field_simp [hFμ.ne', hFν.ne']

/-- Series hazard-rate difference via survival-copula ratio log-derivative. -/
theorem series_hazardRate_sub_eq_neg_deriv_log {fD fI : ℝ → ℝ} {t : ℝ}
    (hSD : 0 < survivalFun M.seriesLaw t) (hSI : 0 < survivalFun M.seriesIndepLaw t)
    (hderivD : HasDerivAt (survivalFun M.seriesLaw) (-fD t) t)
    (hderivI : HasDerivAt (survivalFun M.seriesIndepLaw) (-fI t) t) :
    fD t / survivalFun M.seriesLaw t - fI t / survivalFun M.seriesIndepLaw t =
      -deriv (fun s ↦ Real.log
        (M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) s)) /
          ∏ i : Fin d, survivalFun (M.marginal i) s)) t := by
  have heq : (fun s ↦ Real.log
      (M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) s)) /
        ∏ i : Fin d, survivalFun (M.marginal i) s)) =
      fun s ↦ Real.log (survivalFun M.seriesLaw s / survivalFun M.seriesIndepLaw s) := by
    ext s; rw [M.survivalFun_seriesLaw, M.survivalFun_seriesIndepLaw]
  rw [heq]
  exact hazardRate_sub_eq_neg_deriv_log hSD hSI hderivD hderivI

/-- Parallel reversed-hazard-rate difference via copula ratio log-derivative. -/
theorem parallel_reversedHazardRate_sub_eq_deriv_log {t : ℝ}
    (hFD : 0 < cdf M.parallelLaw t) (hFI : 0 < cdf M.parallelIndepLaw t)
    (hderivD : DifferentiableAt ℝ (cdf M.parallelLaw) t)
    (hderivI : DifferentiableAt ℝ (cdf M.parallelIndepLaw) t) :
    reversedHazardRate M.parallelLaw t - reversedHazardRate M.parallelIndepLaw t =
      deriv (fun s ↦ Real.log
        (M.copula (fun i ↦ cdfUnit (M.marginal i) s) /
          ∏ i : Fin d, cdf (M.marginal i) s)) t := by
  have heq : (fun s ↦ Real.log
      (M.copula (fun i ↦ cdfUnit (M.marginal i) s) /
        ∏ i : Fin d, cdf (M.marginal i) s)) =
      fun s ↦ Real.log (cdf M.parallelLaw s / cdf M.parallelIndepLaw s) := by
    ext s; rw [M.cdf_parallelLaw, M.cdf_parallelIndepLaw]
  rw [heq]
  exact reversedHazardRate_sub_eq_deriv_log hFD hFI hderivD hderivI

/-- Parallel hazard-rate difference via `(1 - C(u)) / (1 - ∏ u_i)` log-derivative. -/
theorem parallel_hazardRate_sub_eq_neg_deriv_log {fD fI : ℝ → ℝ} {t : ℝ}
    (hSD : 0 < survivalFun M.parallelLaw t) (hSI : 0 < survivalFun M.parallelIndepLaw t)
    (hderivD : HasDerivAt (survivalFun M.parallelLaw) (-fD t) t)
    (hderivI : HasDerivAt (survivalFun M.parallelIndepLaw) (-fI t) t) :
    fD t / survivalFun M.parallelLaw t - fI t / survivalFun M.parallelIndepLaw t =
      -deriv (fun s ↦ Real.log
        ((1 - M.copula (fun i ↦ cdfUnit (M.marginal i) s)) /
          (1 - ∏ i : Fin d, cdf (M.marginal i) s))) t := by
  have heq : (fun s ↦ Real.log
      ((1 - M.copula (fun i ↦ cdfUnit (M.marginal i) s)) /
        (1 - ∏ i : Fin d, cdf (M.marginal i) s))) =
      fun s ↦ Real.log (survivalFun M.parallelLaw s / survivalFun M.parallelIndepLaw s) := by
    ext s; rw [M.survivalFun_parallelLaw, M.survivalFun_parallelIndepLaw]
  rw [heq]
  exact hazardRate_sub_eq_neg_deriv_log hSD hSI hderivD hderivI

/-- Series reversed-hazard-rate difference via `(1 - Ĉ(û)) / (1 - ∏ û_i)` log-derivative. -/
theorem series_reversedHazardRate_sub_eq_deriv_log {t : ℝ}
    (hFD : 0 < cdf M.seriesLaw t) (hFI : 0 < cdf M.seriesIndepLaw t)
    (hderivD : DifferentiableAt ℝ (cdf M.seriesLaw) t)
    (hderivI : DifferentiableAt ℝ (cdf M.seriesIndepLaw) t) :
    reversedHazardRate M.seriesLaw t - reversedHazardRate M.seriesIndepLaw t =
      deriv (fun s ↦ Real.log
        ((1 - M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) s))) /
          (1 - ∏ i : Fin d, survivalFun (M.marginal i) s))) t := by
  have heq : (fun s ↦ Real.log
      ((1 - M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) s))) /
        (1 - ∏ i : Fin d, survivalFun (M.marginal i) s))) =
      fun s ↦ Real.log (cdf M.seriesLaw s / cdf M.seriesIndepLaw s) := by
    ext s; rw [M.cdf_seriesLaw, M.cdf_seriesIndepLaw]
  rw [heq]
  exact reversedHazardRate_sub_eq_deriv_log hFD hFI hderivD hderivI

/-- **Section 1 aging intensity (`L(t)`, `main.tex` line 58, repaired integral limits)**:
for `t ≠ 0`, `ProbabilityTheory.agingIntensity μ t = t * r(t) / ∫₀^t r(u) du` (with lower-tail
cumulative integral `∫₀^t` rather than the divergent upper-tail integral `∫_t^∞` printed in
`main.tex` line 58; see `README.md`). -/
theorem agingIntensity_eq_t_mul_hazardRate_div_integral (μ : Measure ℝ) {t : ℝ} (ht : t ≠ 0) :
    agingIntensity μ t = t * hazardRate μ t / ∫ u in (0 : ℝ)..t, hazardRate μ u := by
  rw [agingIntensity_def, arithMeanHazard_of_ne_zero μ ht, div_div_eq_mul_div, mul_comm]

/-- Cumulative-hazard form of `ProbabilityTheory.agingIntensity` for regular lifetimes:
`L(t) = t r(t) / Λ(t)` whenever `t ≠ 0`, `S_μ(0) = 1`, `cdf μ` is AC on `[0, t]`, and
`S_μ > 0` on `[0, t]`. -/
theorem agingIntensity_eq_t_mul_hazardRate_div_cumHazardFun {μ : Measure ℝ} {t : ℝ} (ht : t ≠ 0)
    (h0 : survivalFun μ 0 = 1) (hac : AbsolutelyContinuousOnInterval (cdf μ) 0 t)
    (hS : ∀ u ∈ Set.uIcc 0 t, 0 < survivalFun μ u) :
    agingIntensity μ t = t * hazardRate μ t / cumHazardFun μ t := by
  rw [agingIntensity_def, arithMeanHazard_eq_cumHazardFun_div ht h0 hac hS,
    div_div_eq_mul_div, mul_comm]

end ErrorAnalysis

/-! ### 6. Section 2.3 Ordering Criteria (Theorems 2.2, 2.3, and 2.4) -/

section RatioOrderingCriteria

namespace DependentComponentModel

variable {d : ℕ} [NeZero d] (M : DependentComponentModel d)

/-- Copula-to-product ratio for a parallel system at time `t`. -/
def parallelCopulaRatio (t : ℝ) : ℝ :=
  M.copula (fun i ↦ cdfUnit (M.marginal i) t) / ∏ i : Fin d, cdf (M.marginal i) t

/-- Definitional unfolding of `parallelCopulaRatio`. -/
theorem parallelCopulaRatio_def (t : ℝ) :
    M.parallelCopulaRatio t =
      M.copula (fun i ↦ cdfUnit (M.marginal i) t) /
        ∏ i : Fin d, cdf (M.marginal i) t := by rfl

/-- Pointwise evaluation of `parallelCopulaRatio`. -/
@[simp, grind =]
theorem parallelCopulaRatio_apply (t : ℝ) :
    M.parallelCopulaRatio t =
      M.copula (fun i ↦ cdfUnit (M.marginal i) t) /
        ∏ i : Fin d, cdf (M.marginal i) t := by rfl

/-- Survival-copula-to-product ratio for a series system at time `t`. -/
def seriesSurvivalCopulaRatio (t : ℝ) : ℝ :=
  M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) /
    ∏ i : Fin d, survivalFun (M.marginal i) t

/-- Definitional unfolding of `seriesSurvivalCopulaRatio`. -/
theorem seriesSurvivalCopulaRatio_def (t : ℝ) :
    M.seriesSurvivalCopulaRatio t =
      M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) /
        ∏ i : Fin d, survivalFun (M.marginal i) t := by rfl

/-- Pointwise evaluation of `seriesSurvivalCopulaRatio`. -/
@[simp, grind =]
theorem seriesSurvivalCopulaRatio_apply (t : ℝ) :
    M.seriesSurvivalCopulaRatio t =
      M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) /
        ∏ i : Fin d, survivalFun (M.marginal i) t := by rfl

end DependentComponentModel

variable {d : ℕ} [NeZero d] (M : DependentComponentModel d)

/-- **Theorem 2.2 (`\label{thp}`, increasing branch)**: if `C(u(t)) / ∏ u_i(t)` is nondecreasing
on `{t ≥ 0 | 0 < ∏ u_i(t)}`, then `T_P^I ≤_rhr T_P^D` and `T_P^I ≤_st T_P^D`. -/
theorem theorem_2_2_parallel_rhr_incr
    (hmono : MonotoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t}) :
    RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw := by
  have hrhr : RevHazardRateLe M.parallelIndepLaw M.parallelLaw := by
    rw [revHazardRateLe_iff]
    intro s t hst
    rcases lt_or_ge s 0 with hs_lt | hs
    · have hcsI : cdf M.parallelIndepLaw s = 0 := by
        rw [cdf_eq_real, measureReal_def,
          measure_mono_null (Set.Iic_subset_Iio.mpr hs_lt) M.parallelIndepLaw_Iio_zero,
          ENNReal.toReal_zero]
      have hcsD : cdf M.parallelLaw s = 0 := by
        rw [cdf_eq_real, measureReal_def,
          measure_mono_null (Set.Iic_subset_Iio.mpr hs_lt) M.parallelLaw_Iio_zero,
          ENNReal.toReal_zero]
      rw [hcsI, hcsD, mul_zero, zero_mul]
    · rw [M.cdf_parallelIndepLaw, M.cdf_parallelIndepLaw, M.cdf_parallelLaw, M.cdf_parallelLaw]
      rcases (Finset.prod_nonneg fun i _ ↦ cdf_nonneg (M.marginal i) s).eq_or_lt with
          h0 | hs_pos
      · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0.symm
        have hcs : M.copula (fun j ↦ cdfUnit (M.marginal j) s) = 0 :=
          M.copula.map_eq_zero_of_apply_eq_zero (i := i) (Subtype.ext (by simp [hi]))
        rw [← h0, hcs, zero_mul, mul_zero]
      · have ht_pos : 0 < ∏ i : Fin d, cdf (M.marginal i) t :=
          hs_pos.trans_le (Finset.prod_le_prod₀ (fun i _ ↦ cdf_nonneg _ _)
            fun i _ ↦ monotone_cdf _ hst)
        have hdiv := hmono ⟨hs, hs_pos⟩ ⟨hs.trans hst, ht_pos⟩ hst
        dsimp only [DependentComponentModel.parallelCopulaRatio] at hdiv
        have hmul := (div_le_div_iff₀ hs_pos ht_pos).mp hdiv
        linarith
  exact ⟨hrhr, stochOrderLe_of_revHazardRateLe hrhr⟩

/-- **Theorem 2.2 (`\label{thp}`, decreasing branch)**: if `C(u(t)) / ∏ u_i(t)` is nonincreasing
on `{t ≥ 0 | 0 < ∏ u_i(t)}`, then `T_P^D ≤_rhr T_P^I` and `T_P^D ≤_st T_P^I`. -/
theorem theorem_2_2_parallel_rhr_decr
    (hanti : AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t}) :
    RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw := by
  have hrhr : RevHazardRateLe M.parallelLaw M.parallelIndepLaw := by
    rw [revHazardRateLe_iff]
    intro s t hst
    rcases lt_or_ge s 0 with hs_lt | hs
    · have hcsD : cdf M.parallelLaw s = 0 := by
        rw [cdf_eq_real, measureReal_def,
          measure_mono_null (Set.Iic_subset_Iio.mpr hs_lt) M.parallelLaw_Iio_zero,
          ENNReal.toReal_zero]
      have hcsI : cdf M.parallelIndepLaw s = 0 := by
        rw [cdf_eq_real, measureReal_def,
          measure_mono_null (Set.Iic_subset_Iio.mpr hs_lt) M.parallelIndepLaw_Iio_zero,
          ENNReal.toReal_zero]
      rw [hcsD, hcsI, mul_zero, zero_mul]
    · rw [M.cdf_parallelLaw, M.cdf_parallelLaw, M.cdf_parallelIndepLaw, M.cdf_parallelIndepLaw]
      rcases (Finset.prod_nonneg fun i _ ↦ cdf_nonneg (M.marginal i) s).eq_or_lt with
          h0 | hs_pos
      · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0.symm
        have hcs : M.copula (fun j ↦ cdfUnit (M.marginal j) s) = 0 :=
          M.copula.map_eq_zero_of_apply_eq_zero (i := i) (Subtype.ext (by simp [hi]))
        rw [← h0, hcs, mul_zero, zero_mul]
      · have ht_pos : 0 < ∏ i : Fin d, cdf (M.marginal i) t :=
          hs_pos.trans_le (Finset.prod_le_prod₀ (fun i _ ↦ cdf_nonneg _ _)
            fun i _ ↦ monotone_cdf _ hst)
        have hdiv := hanti ⟨hs, hs_pos⟩ ⟨hs.trans hst, ht_pos⟩ hst
        dsimp only [DependentComponentModel.parallelCopulaRatio] at hdiv
        exact (div_le_div_iff₀ ht_pos hs_pos).mp hdiv
  exact ⟨hrhr, stochOrderLe_of_revHazardRateLe hrhr⟩

/-- **Theorem 2.3 (`\label{ths}`, increasing branch)**: if `Ĉ(û(t)) / ∏ û_i(t)` is nondecreasing
on `{t ≥ 0 | 0 < ∏ û_i(t)}`, then `T_S^I ≤_hr T_S^D`, and (under finite first moments and
unit/positive initial survival) `T_S^I ≤_mrl T_S^D` and `T_S^I ≤_st T_S^D`. -/
theorem theorem_2_3_series_hr_incr
    (hmono : MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t}) :
    HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw) := by
  have hhr : HazardRateLe M.seriesIndepLaw M.seriesLaw := by
    rw [hazardRateLe_iff]
    intro s t hs hst
    rw [M.survivalFun_seriesLaw, M.survivalFun_seriesLaw,
      M.survivalFun_seriesIndepLaw, M.survivalFun_seriesIndepLaw]
    rcases (Finset.prod_nonneg fun i _ ↦ survivalFun_nonneg (M.marginal i) t).eq_or_lt with
        h0 | ht_pos
    · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0.symm
      have hct : M.copula.survival
          (fun j ↦ unitInterval.symm (cdfUnit (M.marginal j) t)) = 0 :=
        M.copula.survival.map_eq_zero_of_apply_eq_zero (i := i)
          (Subtype.ext (by rw [M.coe_symm_cdfUnit, hi]; rfl))
      rw [← h0, hct, zero_mul, mul_zero]
    · have hs_pos : 0 < ∏ i : Fin d, survivalFun (M.marginal i) s :=
        ht_pos.trans_le (Finset.prod_le_prod₀ (fun i _ ↦ survivalFun_nonneg _ _)
          fun i _ ↦ antitone_survivalFun _ hst)
      have hdiv := hmono ⟨hs, hs_pos⟩ ⟨hs.trans hst, ht_pos⟩ hst
      dsimp only [DependentComponentModel.seriesSurvivalCopulaRatio] at hdiv
      rw [div_le_div_iff₀ hs_pos ht_pos] at hdiv
      linarith
  refine ⟨hhr, fun h0 ↦ ?_, fun hI hD hS0 ↦ ?_⟩
  · have hSI0 : survivalFun M.seriesIndepLaw 0 = 1 := by
      rw [M.survivalFun_seriesIndepLaw]
      exact Finset.prod_eq_one fun i _ ↦ by rw [survivalFun_def, h0 i, sub_zero]
    have hSD0 : survivalFun M.seriesLaw 0 = 1 := by
      rw [M.survivalFun_seriesLaw]
      have h1 : (fun i : Fin d ↦ unitInterval.symm (cdfUnit (M.marginal i) 0)) = 1 := by
        ext i; rw [M.coe_symm_cdfUnit, survivalFun_def, h0 i, sub_zero]; rfl
      rw [h1, M.copula.survival.map_one]
    exact stochOrderLe_of_hazardRateLe
      M.seriesIndepLaw_Iio_zero M.seriesLaw_Iio_zero hSI0 hSD0 hhr
  · exact mrlOrderLe_of_hazardRateLe hI hD hS0 hhr

/-- **Theorem 2.3 (`\label{ths}`, decreasing branch)**: if `Ĉ(û(t)) / ∏ û_i(t)` is nonincreasing
on `{t ≥ 0 | 0 < ∏ û_i(t)}`, then `T_S^D ≤_hr T_S^I`, and (under finite first moments and
unit/positive initial survival) `T_S^D ≤_mrl T_S^I` and `T_S^D ≤_st T_S^I`. -/
theorem theorem_2_3_series_hr_decr
    (hanti : AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t}) :
    HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesLaw M.seriesIndepLaw) ∧
      (Integrable id M.seriesLaw → Integrable id M.seriesIndepLaw →
        0 < survivalFun M.seriesIndepLaw 0 → MrlOrderLe M.seriesLaw M.seriesIndepLaw) := by
  have hhr : HazardRateLe M.seriesLaw M.seriesIndepLaw := by
    rw [hazardRateLe_iff]
    intro s t hs hst
    rw [M.survivalFun_seriesLaw, M.survivalFun_seriesLaw,
      M.survivalFun_seriesIndepLaw, M.survivalFun_seriesIndepLaw]
    rcases (Finset.prod_nonneg fun i _ ↦ survivalFun_nonneg (M.marginal i) t).eq_or_lt with
        h0 | ht_pos
    · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0.symm
      have hct : M.copula.survival
          (fun j ↦ unitInterval.symm (cdfUnit (M.marginal j) t)) = 0 :=
        M.copula.survival.map_eq_zero_of_apply_eq_zero (i := i)
          (Subtype.ext (by rw [M.coe_symm_cdfUnit, hi]; rfl))
      rw [← h0, hct, zero_mul, mul_zero]
    · have hs_pos : 0 < ∏ i : Fin d, survivalFun (M.marginal i) s :=
        ht_pos.trans_le (Finset.prod_le_prod₀ (fun i _ ↦ survivalFun_nonneg _ _)
          fun i _ ↦ antitone_survivalFun _ hst)
      have hdiv := hanti ⟨hs, hs_pos⟩ ⟨hs.trans hst, ht_pos⟩ hst
      dsimp only [DependentComponentModel.seriesSurvivalCopulaRatio] at hdiv
      rw [div_le_div_iff₀ ht_pos hs_pos] at hdiv
      linarith
  refine ⟨hhr, fun h0 ↦ ?_, fun hD hI hS0 ↦ ?_⟩
  · have hSI0 : survivalFun M.seriesIndepLaw 0 = 1 := by
      rw [M.survivalFun_seriesIndepLaw]
      exact Finset.prod_eq_one fun i _ ↦ by rw [survivalFun_def, h0 i, sub_zero]
    have hSD0 : survivalFun M.seriesLaw 0 = 1 := by
      rw [M.survivalFun_seriesLaw]
      have h1 : (fun i : Fin d ↦ unitInterval.symm (cdfUnit (M.marginal i) 0)) = 1 := by
        ext i; rw [M.coe_symm_cdfUnit, survivalFun_def, h0 i, sub_zero]; rfl
      rw [h1, M.copula.survival.map_one]
    exact stochOrderLe_of_hazardRateLe
      M.seriesLaw_Iio_zero M.seriesIndepLaw_Iio_zero hSD0 hSI0 hhr
  · exact mrlOrderLe_of_hazardRateLe hD hI hS0 hhr

/-- For any `d`-component model `M`, the copula-to-survival-copula ratio
`C(u(t)) / Ĉ(û(t)) = F_P^D(t) / S_S^D(t)` is nondecreasing on `{t | 0 < S_S^D(t)}`. -/
theorem copula_div_survival_monotoneOn :
    MonotoneOn
      (fun t ↦ M.copula (fun i ↦ cdfUnit (M.marginal i) t) /
        M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)))
      {t : ℝ | 0 < survivalFun M.seriesLaw t} := by
  intro s hs t ht hst
  dsimp only at hs ht ⊢
  rw [← M.cdf_parallelLaw, ← M.cdf_parallelLaw,
    ← M.survivalFun_seriesLaw, ← M.survivalFun_seriesLaw]
  exact (div_le_div_iff₀ hs ht).mpr
    (mul_le_mul (monotone_cdf _ hst) (antitone_survivalFun _ hst) ht.le (cdf_nonneg _ _))

/-- Radial symmetry predicate for a multivariate `d`-copula: `C.survival = C`. -/
def IsRadiallySymmetric {d : ℕ} (C : MultivariateCopula d) : Prop :=
  C.survival = C

/-- Unfolding characterization of multivariate radial symmetry. -/
@[simp, grind =]
theorem isRadiallySymmetric_iff {d : ℕ} {C : MultivariateCopula d} :
    IsRadiallySymmetric C ↔ C.survival = C := Iff.rfl

/-- Bivariate compatibility between `IsRadiallySymmetric` and `Copula.IsRadiallySymmetric`. -/
theorem isRadiallySymmetric_equivBivariate_iff (C : MultivariateCopula 2) :
    (MultivariateCopula.equivBivariate C).IsRadiallySymmetric ↔ IsRadiallySymmetric C := by
  rw [Copula.isRadiallySymmetric_iff, isRadiallySymmetric_iff,
    ← MultivariateCopula.equivBivariate_survival,
    MultivariateCopula.equivBivariate.apply_eq_iff_eq]

/-- Helper: under identical continuous marginals with `cdf μ 0 = 0`, every level `v ∈ (0, 1)` is
attained by `cdf μ` on `(0, ∞)`. -/
private lemma exists_pos_cdf_eq_of_continuous {μ : Measure ℝ}
    (hcont : Continuous (cdf μ)) (h0 : cdf μ 0 = 0) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    ∃ t > 0, cdf μ t = v := by
  have hlim := tendsto_cdf_atTop μ
  obtain ⟨T, hT⟩ := (hlim.eventually (eventually_gt_nhds hv1)).exists_forall_of_atTop
  have hT_gt : 0 < T := by
    by_contra hT0
    have hle : cdf μ T ≤ cdf μ 0 := monotone_cdf μ (not_lt.mp hT0)
    linarith [hT T le_rfl]
  have hivt := intermediate_value_Icc hT_gt.le hcont.continuousOn
  have hv_mem : v ∈ Set.Icc (cdf μ 0) (cdf μ T) := ⟨by rw [h0]; exact hv0.le, (hT T le_rfl).le⟩
  obtain ⟨t, ht, htcdf⟩ := hivt hv_mem
  have ht_pos : 0 < t := by
    rcases ht.1.eq_or_lt with rfl | hpos
    · exfalso; linarith
    · exact hpos
  exact ⟨t, ht_pos, htcdf⟩

/-- Helper: monotonicity of `t ↦ ψ (cdfUnit μ t)` on `{t ≥ 0 | 0 < cdf μ t}` is equivalent to
monotonicity of `x ↦ ψ (projIcc 0 1 x)` on `(0, 1)`. -/
private lemma monotoneOn_comp_cdfUnit_iff {μ : Measure ℝ}
    (hcont : Continuous (cdf μ)) (h0 : cdf μ 0 = 0) (ψ : unitInterval → ℝ)
    (hlim : Tendsto (fun x : ℝ ↦ ψ (Set.projIcc 0 1 zero_le_one x)) (𝓝[<] 1) (𝓝 (ψ 1))) :
    MonotoneOn (fun t ↦ ψ (cdfUnit μ t)) {t : ℝ | 0 ≤ t ∧ 0 < cdf μ t} ↔
      MonotoneOn (fun x : ℝ ↦ ψ (Set.projIcc 0 1 zero_le_one x)) (Set.Ioo 0 1) := by
  have hcdf_eq : ∀ t, cdfUnit μ t = Set.projIcc 0 1 zero_le_one (cdf μ t) := fun t ↦ by
    ext; simp [coe_cdfUnit, Set.projIcc_of_mem zero_le_one ⟨cdf_nonneg _ _, cdf_le_one _ _⟩]
  constructor
  · intro h x hx y hy hxy
    obtain ⟨s, hs, hxs⟩ := exists_pos_cdf_eq_of_continuous hcont h0 hx.1 hx.2
    obtain ⟨t, ht, hyt⟩ := exists_pos_cdf_eq_of_continuous hcont h0 hy.1 hy.2
    rcases eq_or_lt_of_le hxy with rfl | hlt_xy
    · exact le_rfl
    · have hst : s ≤ t := by
        by_contra hlt
        have := monotone_cdf μ (not_le.mp hlt).le
        linarith
      have hres := h ⟨hs.le, hxs ▸ hx.1⟩ ⟨ht.le, hyt ▸ hy.1⟩ hst
      have hux : cdfUnit μ s = Set.projIcc 0 1 zero_le_one x := by rw [hcdf_eq, hxs]
      have huy : cdfUnit μ t = Set.projIcc 0 1 zero_le_one y := by rw [hcdf_eq, hyt]
      dsimp only at hres ⊢
      rwa [hux, huy] at hres
  · intro h s hs t ht hst
    rcases (cdf_le_one μ t).eq_or_lt with hct1 | hct1
    · have hc1 : cdfUnit μ t = 1 := by ext; simp [coe_cdfUnit, hct1]
      dsimp only
      rw [hc1]
      rcases (cdf_le_one μ s).eq_or_lt with hcs1 | hcs1
      · have hs1 : cdfUnit μ s = 1 := by ext; simp [coe_cdfUnit, hcs1]
        rw [hs1]
      · refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hcs1] with x hx
        have hstep := h ⟨hs.2, hcs1⟩ ⟨hs.2.trans hx.1, hx.2⟩ hx.1.le
        dsimp only at hstep
        rwa [← hcdf_eq s] at hstep
    · have hcs1 : cdf μ s < 1 := (monotone_cdf μ hst).trans_lt hct1
      have hstep := h ⟨hs.2, hcs1⟩ ⟨ht.2, hct1⟩ (monotone_cdf μ hst)
      dsimp only at hstep ⊢
      rwa [← hcdf_eq s, ← hcdf_eq t] at hstep

/-- Helper: antitonicity of `t ↦ ψ (1 - cdfUnit μ t)` on `{t ≥ 0 | cdf μ t < 1}` is equivalent
to monotonicity of `x ↦ ψ (projIcc 0 1 x)` on `(0, 1)`. -/
private lemma antitoneOn_comp_symm_cdfUnit_iff {μ : Measure ℝ}
    (hcont : Continuous (cdf μ)) (h0 : cdf μ 0 = 0) (ψ : unitInterval → ℝ)
    (hlim : Tendsto (fun x : ℝ ↦ ψ (Set.projIcc 0 1 zero_le_one x)) (𝓝[<] 1) (𝓝 (ψ 1))) :
    AntitoneOn (fun t ↦ ψ (unitInterval.symm (cdfUnit μ t))) {t : ℝ | 0 ≤ t ∧ cdf μ t < 1} ↔
      MonotoneOn (fun x : ℝ ↦ ψ (Set.projIcc 0 1 zero_le_one x)) (Set.Ioo 0 1) := by
  have hsymm_eq : ∀ t, unitInterval.symm (cdfUnit μ t) =
      Set.projIcc 0 1 zero_le_one (1 - cdf μ t) := fun t ↦ by
    ext
    simp [unitInterval.coe_symm_eq, coe_cdfUnit,
      Set.projIcc_of_mem zero_le_one ⟨sub_nonneg.mpr (cdf_le_one _ _),
        sub_le_self 1 (cdf_nonneg _ _)⟩]
  constructor
  · intro h x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt_xy
    · exact le_rfl
    · obtain ⟨s, hs, hxs⟩ := exists_pos_cdf_eq_of_continuous hcont h0
        (sub_pos.mpr hy.2) (sub_lt_self 1 hy.1)
      obtain ⟨t, ht, hyt⟩ := exists_pos_cdf_eq_of_continuous hcont h0
        (sub_pos.mpr hx.2) (sub_lt_self 1 hx.1)
      have hst : s ≤ t := by
        by_contra hlt
        have := monotone_cdf μ (not_le.mp hlt).le
        linarith
      have hres := h ⟨hs.le, by linarith [hy.1]⟩ ⟨ht.le, by linarith [hx.1]⟩ hst
      have hux : unitInterval.symm (cdfUnit μ s) = Set.projIcc 0 1 zero_le_one y := by
        rw [hsymm_eq, hxs, sub_sub_cancel]
      have huy : unitInterval.symm (cdfUnit μ t) = Set.projIcc 0 1 zero_le_one x := by
        rw [hsymm_eq, hyt, sub_sub_cancel]
      dsimp only at hres ⊢
      rwa [hux, huy] at hres
  · intro h s hs t ht hst
    have hcs1 : cdf μ s < 1 := (monotone_cdf μ hst).trans_lt ht.2
    dsimp only
    rcases (cdf_nonneg μ s).eq_or_lt with hcs0 | hcs0
    · have hs1 : unitInterval.symm (cdfUnit μ s) = 1 := by
        ext; simp [unitInterval.coe_symm_eq, coe_cdfUnit, ← hcs0]
      rw [hs1]
      rcases (cdf_nonneg μ t).eq_or_lt with hct0 | hct0
      · have ht1 : unitInterval.symm (cdfUnit μ t) = 1 := by
          ext; simp [unitInterval.coe_symm_eq, coe_cdfUnit, ← hct0]
        rw [ht1]
      · refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1 hct0)] with x hx
        have hstep := h ⟨sub_pos.mpr ht.2, sub_lt_self 1 hct0⟩
          ⟨(sub_pos.mpr ht.2).trans hx.1, hx.2⟩ hx.1.le
        dsimp only at hstep
        rwa [← hsymm_eq t] at hstep
    · have hct0 : 0 < cdf μ t := hcs0.trans_le (monotone_cdf μ hst)
      have hstep := h ⟨sub_pos.mpr ht.2, sub_lt_self 1 hct0⟩
        ⟨sub_pos.mpr hcs1, sub_lt_self 1 hcs0⟩ (sub_le_sub_left (monotone_cdf μ hst) 1)
      dsimp only at hstep
      rwa [← hsymm_eq s, ← hsymm_eq t] at hstep

/-- **Theorem 2.4 (repaired for identical continuous marginals on `(0, ∞)`)**: when `C` is
radially symmetric and all components share a continuous marginal `μ` with `cdf μ 0 = 0`,
`C(u(t)) / ∏ u_i(t)` is nondecreasing (nonincreasing) on `{t ≥ 0 | 0 < ∏ u_i(t)}` if and only
if `Ĉ(û(t)) / ∏ û_i(t)` is nonincreasing (nondecreasing) on `{t ≥ 0 | 0 < ∏ û_i(t)}`. -/
theorem theorem_2_4_radial_duality_identical
    (hrad : IsRadiallySymmetric M.copula) {μ : Measure ℝ}
    (hcont : Continuous (cdf μ)) (h0 : cdf μ 0 = 0) (hmarg : ∀ i, M.marginal i = μ) :
    (MonotoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ↔
      AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t}) ∧
    (AntitoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ↔
      MonotoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t}) := by
  have hcdf_set :
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} =
        {t : ℝ | 0 ≤ t ∧ 0 < cdf μ t} := by
    ext t
    simp only [Set.mem_ofPred_eq, hmarg, Finset.prod_const, Finset.card_fin]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ lt_of_not_ge fun hle ↦ h.not_ge ?_, fun h ↦ pow_pos h d⟩
    rw [le_antisymm hle (cdf_nonneg _ _), zero_pow (NeZero.ne d)]
  have hsurv_set :
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} =
        {t : ℝ | 0 ≤ t ∧ cdf μ t < 1} := by
    ext t
    simp only [Set.mem_ofPred_eq, hmarg, Finset.prod_const, Finset.card_fin, survivalFun_def]
    refine and_congr_right fun _ ↦
      ⟨fun h ↦ by_contra fun hle ↦ ?_, fun h ↦ pow_pos (sub_pos.mpr h) d⟩
    have heq : 1 - cdf μ t = 0 := by linarith [not_lt.mp hle, cdf_le_one μ t]
    rw [heq, zero_pow (NeZero.ne d)] at h
    exact lt_irrefl 0 h
  let φ (v : unitInterval) : ℝ := M.copula (fun _ ↦ v) / (v : ℝ) ^ d
  have hpar_eq : ∀ t, M.parallelCopulaRatio t = φ (cdfUnit μ t) := fun t ↦ by
    simp only [DependentComponentModel.parallelCopulaRatio, hmarg, φ, coe_cdfUnit,
      Finset.prod_const, Finset.card_fin]
  have hser_eq : ∀ t, M.seriesSurvivalCopulaRatio t = φ (unitInterval.symm (cdfUnit μ t)) :=
    fun t ↦ by
      rw [isRadiallySymmetric_iff] at hrad
      simp only [DependentComponentModel.seriesSurvivalCopulaRatio, hmarg, φ, hrad,
        unitInterval.coe_symm_eq, coe_cdfUnit, survivalFun_def,
        Finset.prod_const, Finset.card_fin]
  have hlim : Tendsto (fun x : ℝ ↦ φ (Set.projIcc 0 1 zero_le_one x)) (𝓝[<] 1) (𝓝 (φ 1)) := by
    have hcφ : Continuous (fun v : unitInterval ↦ M.copula (fun _ ↦ v)) :=
      M.copula.continuous.comp (continuous_pi fun _ ↦ continuous_id)
    have hpow : Continuous (fun v : unitInterval ↦ (v : ℝ) ^ d) :=
      continuous_subtype_val.pow d
    have hcont1 : ContinuousAt (fun x : ℝ ↦ φ (Set.projIcc 0 1 zero_le_one x)) 1 :=
      ContinuousAt.div
        ((hcφ.continuousAt).comp continuous_projIcc.continuousAt)
        ((hpow.continuousAt).comp continuous_projIcc.continuousAt) (by simp)
    have h1val : φ (Set.projIcc 0 1 zero_le_one 1) = φ 1 := by simp
    exact h1val ▸ hcont1.continuousWithinAt.tendsto
  have hanti_neg : ∀ (g : ℝ → ℝ) (s : Set ℝ),
      AntitoneOn g s ↔ MonotoneOn (fun x ↦ -g x) s :=
    fun g s ↦ forall₄_congr fun _ _ _ _ ↦ imp_congr_right fun _ ↦ neg_le_neg_iff.symm
  have hmono_neg : ∀ (g : ℝ → ℝ) (s : Set ℝ),
      MonotoneOn g s ↔ AntitoneOn (fun x ↦ -g x) s :=
    fun g s ↦ forall₄_congr fun _ _ _ _ ↦ imp_congr_right fun _ ↦ neg_le_neg_iff.symm
  have hcongr_mono : ∀ (f g : ℝ → ℝ) (s : Set ℝ), (∀ x ∈ s, f x = g x) →
      (MonotoneOn f s ↔ MonotoneOn g s) :=
    fun _ _ _ hfg ↦ ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr fun x hx ↦ (hfg x hx).symm⟩
  have hcongr_anti : ∀ (f g : ℝ → ℝ) (s : Set ℝ), (∀ x ∈ s, f x = g x) →
      (AntitoneOn f s ↔ AntitoneOn g s) :=
    fun _ _ _ hfg ↦ ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr fun x hx ↦ (hfg x hx).symm⟩
  have hpar_mono_iff :
      MonotoneOn M.parallelCopulaRatio
          {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ↔
        MonotoneOn (fun x : ℝ ↦ φ (Set.projIcc 0 1 zero_le_one x)) (Set.Ioo 0 1) := by
    rw [hcdf_set, hcongr_mono _ (fun t ↦ φ (cdfUnit μ t)) _ (fun t _ ↦ hpar_eq t)]
    exact monotoneOn_comp_cdfUnit_iff hcont h0 φ hlim
  have hser_anti_iff :
      AntitoneOn M.seriesSurvivalCopulaRatio
          {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} ↔
        MonotoneOn (fun x : ℝ ↦ φ (Set.projIcc 0 1 zero_le_one x)) (Set.Ioo 0 1) := by
    rw [hsurv_set, hcongr_anti _ (fun t ↦ φ (unitInterval.symm (cdfUnit μ t))) _
      (fun t _ ↦ hser_eq t)]
    exact antitoneOn_comp_symm_cdfUnit_iff hcont h0 φ hlim
  have hpar_anti_iff :
      AntitoneOn M.parallelCopulaRatio
          {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ↔
        MonotoneOn (fun x : ℝ ↦ -φ (Set.projIcc 0 1 zero_le_one x)) (Set.Ioo 0 1) := by
    rw [hcdf_set, hanti_neg, hcongr_mono _ (fun t ↦ -φ (cdfUnit μ t)) _
      (fun t _ ↦ congrArg Neg.neg (hpar_eq t))]
    exact monotoneOn_comp_cdfUnit_iff hcont h0 (fun v ↦ -φ v) hlim.neg
  have hser_mono_iff :
      MonotoneOn M.seriesSurvivalCopulaRatio
          {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} ↔
        MonotoneOn (fun x : ℝ ↦ -φ (Set.projIcc 0 1 zero_le_one x)) (Set.Ioo 0 1) := by
    rw [hsurv_set, hmono_neg, hcongr_anti _ (fun t ↦ -φ (unitInterval.symm (cdfUnit μ t))) _
      (fun t _ ↦ congrArg Neg.neg (hser_eq t))]
    exact antitoneOn_comp_symm_cdfUnit_iff hcont h0 (fun v ↦ -φ v) hlim.neg
  exact ⟨hpar_mono_iff.trans hser_anti_iff.symm, hpar_anti_iff.trans hser_mono_iff.symm⟩

end RatioOrderingCriteria

end Papers.arxiv_2503_21286
