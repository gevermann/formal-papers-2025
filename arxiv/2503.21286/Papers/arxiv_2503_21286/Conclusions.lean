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

public import Papers.arxiv_2503_21286.CopulaFamiliesA
public import Papers.arxiv_2503_21286.CopulaFamiliesA2
public import Papers.arxiv_2503_21286.CopulaFamiliesB
public import Papers.arxiv_2503_21286.CopulaFamiliesC
public import Papers.arxiv_2503_21286.CopulaFamiliesD
public import Papers.arxiv_2503_21286.CopulaFamiliesF
public import Papers.arxiv_2503_21286.CopulaFamiliesG

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 3.1, Section 4 Conclusions, and Cross-Family Synthesis (`arXiv:2503.21286v1`)

This module formalizes Example 3.1, Section 4 (Conclusion), and cross-family reliability-error
synthesis for `arXiv:2503.21286v1` on genuine copulas (`Copula`, `MultivariateCopula`) and
dependent component lifetime models (`DependentComponentModel`):

- **Moment & hazard-rate ordering bridges**: automatic first-moment integrability of
  `seriesLaw`, `seriesIndepLaw`, `parallelLaw`, and `parallelIndepLaw` from marginal first
  moments (`integrable_id_seriesLaw`, `integrable_id_parallelLaw`), and pointwise hazard-rate
  bridges with `HazardRateLe` (`hazardRate_le_of_hazardRateLe`,
  `hazardRateLe_of_cumHazardFun_deriv`, `hasDerivAt_cumHazardFun_of_survivalFun`).
- **Example 3.1 (Bivariate Gumbel–II distribution, `main.tex` lines 260–272)**: exact survival
  representation of `gumbelIIBivSurvival` via the bivariate FGM survival copula (`Copula.fgm`)
  with exponential marginals `expMeasure λᵢ`, full `DependentComponentModel 2` instantiation
  (`gumbelIIModel`), explicit series hazard rate formula, and HR/ST/MRL comparisons
  (`gumbelIIModel_series_orderings_nonneg`, `gumbelIIModel_series_orderings_nonpos`).
- **Section 4(i) (Gumbel–I and Gumbel–III exponential models, `main.tex` lines 631–633)**:
  realization of Gumbel–I via `gumbelBarnettExt` survival copula (`section4GumbelIModel`,
  consuming `example_3_5_1_gumbelI` and `remark_3_5_1_gumbelBarnettExt_survival_series_repaired`)
  and Gumbel–III via `gumbelHougaardCopula` (`section4GumbelIIIModel`, consuming
  `example_3_4_1_gumbelIII`), proving `T_S^D ≤_hr T_S^I` (UA in HR, OA in SF and MRL) for
  Gumbel–I (`0 ≤ λ₁₂ ≤ λ₁ λ₂`) and `T_S^I ≤_hr T_S^D` (OA in HR, UA in SF and MRL) for
  Gumbel–III (`1 ≤ α`).
- **Section 4(ii) (Nanda et al. 2022 discrepancy analysis & erratum witnesses, `main.tex`
  line 634)**: structural OA/UA implication theorems (`section_4_ii_oa_hr_implies_ua_sf_mrl`,
  `section_4_ii_ua_hr_implies_oa_sf_mrl`) and concrete Gumbel–II witnesses resolving the sign
  reversal in Section 4(ii) where OA in hazard rate (`r_S^D ≤ r_S^I`, i.e., `T_S^I ≤_hr T_S^D`)
  was written as `T_S^D ≤_hr T_S^I`.
- **Table 1 cross-family benchmark**: joint non-vacuity and ordering synthesis across all twelve
  copula families (`C_1`–`C_{11}` and Linear Spearman) in `arXiv:2503.21286v1`
  (`table1_synthesis_benchmark`).

## Main declarations

- `Papers.«arxiv-2503.21286».integrable_id_seriesLaw`, `integrable_id_parallelLaw`,
  `hazardRate_le_of_hazardRateLe`, `hazardRateLe_of_cumHazardFun_deriv`.
- `Papers.«arxiv-2503.21286».gumbelIIBivSurvival`, `example_3_2_1_gumbelII_fgm`,
  `gumbelIIModel`, `gumbelIIModel_series_orderings_nonneg`,
  `gumbelIIModel_series_orderings_nonpos`.
- `Papers.«arxiv-2503.21286».section4GumbelIModel`,
  `section4GumbelIModel_seriesLaw_survivalFun`,
  `section4GumbelIModel_series_hazardRate_eq`,
  `section4GumbelIModel_series_orderings`,
  `section4GumbelIIIModel`,
  `section4GumbelIIIModel_seriesLaw_eq`,
  `section4GumbelIIIModel_series_orderings`.
- `Papers.«arxiv-2503.21286».section_4_ii_oa_hr_implies_ua_sf_mrl`,
  `section_4_ii_ua_hr_implies_oa_sf_mrl`, `section_4_ii_hr_direction_erratum_gumbelII`,
  `section_4_ii_hr_direction_erratum_gumbelII_neg`, `table1_synthesis_benchmark`.

## Source correspondence

- Example 3.1 (`\label{ex2}`, `main.tex` lines 260–272): `gumbelIIBivSurvival`–
  `gumbelIIModel_series_orderings_nonpos`.
- Section 4 (`\section{Conclusion}`, `main.tex` lines 631–635) & Table 1 (`main.tex` lines
  590–676): `section4GumbelIModel`–`table1_synthesis_benchmark`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2503_21286

/-! ### 1. Moment Integrability and Hazard-Rate Bridges -/

section Bridges

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (h0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]; convert h0 using 2; ext x; simp

private lemma expMeasure_Iio_eq_zero (r : ℝ) : expMeasure r (Set.Iio 0) = 0 :=
  measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
    (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure r))

private lemma integrable_id_expMeasure {r : ℝ} (hr : 0 < r) : Integrable id (expMeasure r) :=
  (TauCeti.Probability.integrable_pow_expMeasure hr 1).congr (ae_of_all _ fun x ↦ pow_one x)

private lemma coe_symm_cdfUnit_expMeasure {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    (unitInterval.symm (cdfUnit (expMeasure lam) t) : ℝ) = Real.exp (-lam * t) := by
  simp only [unitInterval.coe_symm_eq, coe_cdfUnit, ← survivalFun_def,
    survivalFun_expMeasure_of_nonneg hlam ht]

private lemma cdf_expMeasure_zero {lam : ℝ} (hlam : 0 < lam) : cdf (expMeasure lam) 0 = 0 := by
  have hs := survivalFun_expMeasure_of_nonneg hlam le_rfl
  rw [survivalFun_def, mul_zero, Real.exp_zero] at hs; linarith

private lemma lintegral_ofReal_id_eq_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∫⁻ x : ℝ, ENNReal.ofReal (max x 0) ∂μ =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun μ t) := by
  rw [lintegral_eq_lintegral_meas_lt μ (f := fun x : ℝ ↦ max x 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  congr 1; ext x; simp only [mem_Ioi, mem_ofPred_eq, lt_max_iff, hs.not_gt, or_false]

/-- A probability measure carried by `[0, ∞)` that is stochastically dominated (`StochOrderLe`)
by an integrable probability measure has integrable identity (`Integrable id`). -/
theorem integrable_id_of_stochOrderLe {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0) (hst : StochOrderLe μ ν)
    (hν : Integrable id ν) : Integrable id μ := by
  have hmax_lt_top : ∫⁻ x : ℝ, ENNReal.ofReal (max x 0) ∂μ < ⊤ := by
    rw [lintegral_ofReal_id_eq_survivalFun]
    have hle : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun μ t) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun ν t) :=
      setLIntegral_mono' measurableSet_Ioi fun t _ ↦
        ENNReal.ofReal_le_ofReal (stochOrderLe_iff.mp hst t)
    have hfin : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun ν t) < ⊤ :=
      ((lintegral_ofReal_ne_top_iff_integrable
        (measurable_survivalFun ν).aestronglyMeasurable
        (ae_of_all _ fun t ↦ survivalFun_nonneg ν t)).mpr
          (integrableOn_survivalFun_Ioi_zero hν)).lt_top
    exact hle.trans_lt hfin
  have hmax_int : Integrable (fun x : ℝ ↦ max x 0) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun _ ↦ le_max_right _ _)).mp hmax_lt_top.ne
  exact hmax_int.congr ((ae_nonneg_of_Iio_zero hμ0).mono fun _ hx ↦ max_eq_left hx)

/-- Automatic first-moment integrability of `M.seriesLaw` and `M.seriesIndepLaw` whenever at
least one marginal has `Integrable id (M.marginal k)`. -/
theorem integrable_id_seriesLaw {d : ℕ} [NeZero d] (M : DependentComponentModel d)
    (k : Fin d) (hk : Integrable id (M.marginal k)) :
    Integrable id M.seriesLaw ∧ Integrable id M.seriesIndepLaw :=
  ⟨integrable_id_of_stochOrderLe M.seriesLaw_Iio_zero (M.stochOrderLe_seriesLaw_marginal k) hk,
   integrable_id_of_stochOrderLe M.seriesIndepLaw_Iio_zero
     (M.stochOrderLe_seriesIndepLaw_marginal k) hk⟩

private lemma one_sub_copula_le_sum {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) :
    1 - C u ≤ ∑ i : Fin d, (1 - (u i : ℝ)) := by
  have hcompl : {x : Fin d → ℝ | ∀ i, x i ≤ (u i : ℝ)}ᶜ =
      ⋃ i : Fin d, {x : Fin d → ℝ | (u i : ℝ) < x i} := by ext x; simp [not_forall, not_le]
  have hm : MeasurableSet {x : Fin d → ℝ | ∀ i, x i ≤ (u i : ℝ)} := by
    rw [show {x : Fin d → ℝ | ∀ i, x i ≤ (u i : ℝ)} =
        ⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Iic (u i : ℝ) by ext; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (measurable_pi_apply i)
  have h1 : 1 - C u = C.measure.real (⋃ i : Fin d, {x : Fin d → ℝ | (u i : ℝ) < x i}) := by
    rw [← C.measureReal_forall_le u, ← hcompl, probReal_compl_eq_one_sub hm]
  have hi : ∀ i : Fin d, C.measure.real {x : Fin d → ℝ | (u i : ℝ) < x i} = 1 - (u i : ℝ) :=
    fun i ↦ by
      have heq : {x : Fin d → ℝ | (u i : ℝ) < x i} =
          ((fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Iic (u i : ℝ))ᶜ := by ext x; simp [not_le]
      have hae : ((fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Iic (u i : ℝ)) =ᵐ[C.measure]
          {x : Fin d → ℝ | ∀ j,
            x j ≤ (Function.update (1 : Fin d → unitInterval) i (u i) j : ℝ)} := by
        filter_upwards [C.ae_mem_Icc_measure] with x hx
        refine ⟨fun hxi j ↦ ?_, fun h ↦ by simpa using h i⟩
        rcases eq_or_ne j i with rfl | hji
        · simpa using hxi
        · simp only [Function.update_of_ne hji, Pi.one_apply, Set.Icc.coe_one]; exact (hx j).2
      rw [heq, probReal_compl_eq_one_sub (measurableSet_Iic.preimage (measurable_pi_apply i)),
        measureReal_congr hae, C.measureReal_forall_le, C.uniform_margin]
  rw [h1]
  exact (measureReal_iUnion_fintype_le _).trans_eq (Finset.sum_congr rfl fun i _ ↦ hi i)

private lemma survivalFun_parallelLaw_le_sum {d : ℕ} [NeZero d] (M : DependentComponentModel d)
    (t : ℝ) : survivalFun M.parallelLaw t ≤ ∑ i : Fin d, survivalFun (M.marginal i) t := by
  rw [M.survivalFun_parallelLaw]
  simpa only [coe_cdfUnit, survivalFun_def] using
    one_sub_copula_le_sum M.copula (fun i ↦ cdfUnit (M.marginal i) t)

private lemma survivalFun_parallelIndepLaw_le_sum {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) (t : ℝ) :
    survivalFun M.parallelIndepLaw t ≤ ∑ i : Fin d, survivalFun (M.marginal i) t := by
  rw [M.survivalFun_parallelIndepLaw]
  simpa only [MultivariateCopula.indep_apply, coe_cdfUnit, survivalFun_def] using
    one_sub_copula_le_sum (MultivariateCopula.indep d) (fun i ↦ cdfUnit (M.marginal i) t)

/-- Automatic first-moment integrability of `M.parallelLaw` and `M.parallelIndepLaw` whenever
every marginal has `Integrable id (M.marginal i)`. -/
theorem integrable_id_parallelLaw {d : ℕ} [NeZero d] (M : DependentComponentModel d)
    (hm : ∀ i : Fin d, Integrable id (M.marginal i)) :
    Integrable id M.parallelLaw ∧ Integrable id M.parallelIndepLaw := by
  have hint_finset : ∀ S : Finset (Fin d),
      IntegrableOn (fun t ↦ ∑ i ∈ S, survivalFun (M.marginal i) t) (Set.Ioi 0) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [show (fun t ↦ ∑ i ∈ insert a T, survivalFun (M.marginal i) t) =
          survivalFun (M.marginal a) + fun t ↦ ∑ i ∈ T, survivalFun (M.marginal i) t by
        ext t; simp [Finset.sum_insert ha]]
      exact (integrableOn_survivalFun_Ioi_zero (hm a)).add ih
  have helper : ∀ (ν : Measure ℝ), IsProbabilityMeasure ν → ν (Set.Iio 0) = 0 →
      (∀ t : ℝ, survivalFun ν t ≤ ∑ i : Fin d, survivalFun (M.marginal i) t) →
      Integrable id ν := fun ν _ h0 hbound ↦ by
    have hsum_fin : ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (∑ i : Fin d, survivalFun (M.marginal i) t) < ⊤ :=
      ((lintegral_ofReal_ne_top_iff_integrable
        (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_survivalFun (M.marginal i)).aestronglyMeasurable
        (ae_of_all _ fun t ↦ Finset.sum_nonneg fun i _ ↦ survivalFun_nonneg _ t)).mpr
          (hint_finset Finset.univ)).lt_top
    have hmax_lt_top : ∫⁻ x : ℝ, ENNReal.ofReal (max x 0) ∂ν < ⊤ := by
      rw [lintegral_ofReal_id_eq_survivalFun]
      exact (setLIntegral_mono' measurableSet_Ioi fun t _ ↦
        ENNReal.ofReal_le_ofReal (hbound t)).trans_lt hsum_fin
    have hmax_int : Integrable (fun x : ℝ ↦ max x 0) ν :=
      (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
        (ae_of_all _ fun _ ↦ le_max_right _ _)).mp hmax_lt_top.ne
    exact hmax_int.congr ((ae_nonneg_of_Iio_zero h0).mono fun _ hx ↦ max_eq_left hx)
  exact ⟨helper M.parallelLaw inferInstance M.parallelLaw_Iio_zero
      (survivalFun_parallelLaw_le_sum M),
    helper M.parallelIndepLaw inferInstance M.parallelIndepLaw_Iio_zero
      (survivalFun_parallelIndepLaw_le_sum M)⟩

/-- Pointwise right-hand hazard-rate ordering follows from `HazardRateLe`: if `HazardRateLe μ ν`
and both survival functions are positive with right-differentiable cumulative hazards at `t ≥ 0`,
then `hazardRate ν t ≤ hazardRate μ t`. -/
theorem hazardRate_le_of_hazardRateLe {μ ν : Measure ℝ} {t : ℝ}
    (hhr : HazardRateLe μ ν) (ht : 0 ≤ t) (hSμ : 0 < survivalFun μ t)
    (hSν : 0 < survivalFun ν t)
    (hdiffμ : DifferentiableWithinAt ℝ (cumHazardFun μ) (Set.Ici t) t)
    (hdiffν : DifferentiableWithinAt ℝ (cumHazardFun ν) (Set.Ici t) t) :
    hazardRate ν t ≤ hazardRate μ t := by
  obtain ⟨δ, hδ, hIcc⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (rightContinuous_survivalFun μ t (Ioi_mem_nhds hSμ))
  have hmono : ∀ u ∈ Set.Ico t δ,
      cumHazardFun μ t - cumHazardFun ν t ≤ cumHazardFun μ u - cumHazardFun ν u := fun u hu ↦ by
    have hμu : 0 < survivalFun μ u := hIcc ⟨hu.1, hu.2.le⟩
    have hle := (hazardRateLe_iff.mp hhr) ht hu.1
    have hνu : 0 < survivalFun ν u :=
      pos_of_mul_pos_right ((mul_pos hμu hSν).trans_le hle) (survivalFun_nonneg μ t)
    have hlog := Real.log_le_log (mul_pos hμu hSν) hle
    rw [Real.log_mul hμu.ne' hSν.ne', Real.log_mul hSμ.ne' hνu.ne'] at hlog
    simp only [cumHazardFun_def]; linarith
  have hderiv : HasDerivWithinAt (fun u ↦ cumHazardFun μ u - cumHazardFun ν u)
      (hazardRate μ t - hazardRate ν t) (Set.Ici t) t := by
    rw [hazardRate_def, hazardRate_def]; exact hdiffμ.hasDerivWithinAt.sub hdiffν.hasDerivWithinAt
  have hs_eq : Set.Ici t \ {t} = Set.Ioi t := by ext x; simp [lt_iff_le_and_ne]
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  rw [hs_eq] at hs
  have hnonneg : 0 ≤ hazardRate μ t - hazardRate ν t := by
    refine ge_of_tendsto hs ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono u ⟨hu.1.le, hu.2⟩)) (sub_nonneg.mpr hu.1.le)
  linarith

/-- Sufficient derivative criterion for `HazardRateLe`: if `survivalFun μ` and `survivalFun ν` are
positive and continuous on `[0, ∞)` with cumulative-hazard derivatives `rμ t ≥ rν t` on `(0, ∞)`,
then `HazardRateLe μ ν`. -/
theorem hazardRateLe_of_cumHazardFun_deriv {μ ν : Measure ℝ} {rμ rν : ℝ → ℝ}
    (hSμ_pos : ∀ t ≥ 0, 0 < survivalFun μ t) (hSν_pos : ∀ t ≥ 0, 0 < survivalFun ν t)
    (hcontμ : ContinuousOn (survivalFun μ) (Set.Ici 0))
    (hcontν : ContinuousOn (survivalFun ν) (Set.Ici 0))
    (hdμ : ∀ t > 0, HasDerivAt (cumHazardFun μ) (rμ t) t)
    (hdν : ∀ t > 0, HasDerivAt (cumHazardFun ν) (rν t) t)
    (hr : ∀ t > 0, rν t ≤ rμ t) :
    HazardRateLe μ ν := by
  have hcont_diff : ContinuousOn (cumHazardFun μ - cumHazardFun ν) (Set.Ici 0) := by
    have hΛμ : ContinuousOn (cumHazardFun μ) (Set.Ici 0) := by
      rw [funext (cumHazardFun_def μ)]; exact (hcontμ.log fun t ht ↦ (hSμ_pos t ht).ne').neg
    have hΛν : ContinuousOn (cumHazardFun ν) (Set.Ici 0) := by
      rw [funext (cumHazardFun_def ν)]; exact (hcontν.log fun t ht ↦ (hSν_pos t ht).ne').neg
    exact hΛμ.sub hΛν
  have hmono : MonotoneOn (cumHazardFun μ - cumHazardFun ν) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont_diff (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact ((hdμ t ht).sub (hdν t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht; rw [((hdμ t ht).sub (hdν t ht)).deriv]
      exact sub_nonneg.mpr (hr t ht)
  rw [hazardRateLe_iff]
  intro s t hs hst
  have hle := hmono hs (hs.trans hst) hst
  simp only [Pi.sub_apply, cumHazardFun_def] at hle
  have hlog : Real.log (survivalFun μ t * survivalFun ν s) ≤
      Real.log (survivalFun μ s * survivalFun ν t) := by
    rw [Real.log_mul (hSμ_pos t (hs.trans hst)).ne' (hSν_pos s hs).ne',
      Real.log_mul (hSμ_pos s hs).ne' (hSν_pos t (hs.trans hst)).ne']; linarith
  exact (Real.log_le_log_iff (mul_pos (hSμ_pos t (hs.trans hst)) (hSν_pos s hs))
    (mul_pos (hSμ_pos s hs) (hSν_pos t (hs.trans hst)))).mp hlog

/-- Cumulative-hazard derivative and `hazardRate` evaluation from `HasDerivAt (survivalFun μ) d t`
when `0 < survivalFun μ t`. -/
theorem hasDerivAt_cumHazardFun_of_survivalFun {μ : Measure ℝ} {t d : ℝ}
    (hd : HasDerivAt (survivalFun μ) d t) (ht : 0 < survivalFun μ t) :
    HasDerivAt (cumHazardFun μ) (-d / survivalFun μ t) t ∧
      hazardRate μ t = -d / survivalFun μ t := by
  have hlog : HasDerivAt (fun s ↦ -Real.log (survivalFun μ s)) (-d / survivalFun μ t) t :=
    ((hd.log ht.ne').neg).congr_deriv (by ring)
  have hΛ : HasDerivAt (cumHazardFun μ) (-d / survivalFun μ t) t := by
    rw [funext (cumHazardFun_def μ)]; exact hlog
  rw [hazardRate_def]
  exact ⟨hΛ, hΛ.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)⟩

private lemma expMeasure_biv_seriesIndepLaw_eq (M : DependentComponentModel 2) {lam1 lam2 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (hm0 : M.marginal 0 = expMeasure lam1)
    (hm1 : M.marginal 1 = expMeasure lam2) :
    M.seriesIndepLaw = expMeasure (lam1 + lam2) := by
  have _ := isProbabilityMeasure_expMeasure (add_pos h1 h2)
  refine (survivalFun_eq_iff M.seriesIndepLaw (expMeasure (lam1 + lam2))).mp fun t ↦ ?_
  rcases le_or_gt 0 t with ht | ht
  · rw [M.survivalFun_seriesIndepLaw, Fin.prod_univ_two, hm0, hm1,
      survivalFun_expMeasure_of_nonneg h1 ht, survivalFun_expMeasure_of_nonneg h2 ht,
      survivalFun_expMeasure_of_nonneg (add_pos h1 h2) ht, ← Real.exp_add]
    congr 1; ring
  · have hM0 : M.seriesIndepLaw (Set.Iic t) = 0 :=
      measure_mono_null (Set.Iic_subset_Iio.mpr ht) M.seriesIndepLaw_Iio_zero
    rw [survivalFun_eq_one_of_measure_Iic_eq_zero hM0,
      survivalFun_expMeasure_of_neg (add_pos h1 h2) ht]

private lemma not_mrlOrderLe_at_zero_of_gap {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {rI c : ℝ} (hrI : 0 < rI) (hc : 0 < c) (hν0 : ν (Set.Iio 0) = 0)
    (hS0 : survivalFun ν 0 = 1) (hle : ∀ t, survivalFun ν t ≤ survivalFun (expMeasure rI) t)
    (hIntν : Integrable id ν)
    (hgap : ∀ u ∈ Set.Ioc (1 : ℝ) 2, c ≤ survivalFun (expMeasure rI) u - survivalFun ν u) :
    ¬ MrlOrderLe (expMeasure rI) ν := fun hmrl ↦ by
  have _ := isProbabilityMeasure_expMeasure hrI
  have h0_le := ((mrlOrderLe_iff.mp hmrl) 0 le_rfl (survivalFun_expMeasure_pos hrI 0)).2
  rw [meanResidualLife_def, meanResidualLife_def, survivalFun_expMeasure_of_nonneg hrI le_rfl,
    hS0, mul_zero, Real.exp_zero, div_one, div_one] at h0_le
  have hint_I : IntegrableOn (survivalFun (expMeasure rI)) (Set.Ioi 0) :=
    integrableOn_survivalFun_Ioi_zero (integrable_id_expMeasure hrI)
  have hint_D : IntegrableOn (survivalFun ν) (Set.Ioi 0) := integrableOn_survivalFun_Ioi_zero hIntν
  have hIoc :
      ∫ u in Set.Ioc (1 : ℝ) 2, (survivalFun (expMeasure rI) u - survivalFun ν u) ≤
        ∫ u in Set.Ioi (0 : ℝ), (survivalFun (expMeasure rI) u - survivalFun ν u) :=
    setIntegral_mono_set (hint_I.sub hint_D) (ae_of_all _ fun u ↦ by
      dsimp only [Pi.zero_apply]
      rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
      · have hν_eq : survivalFun ν u = 1 :=
          survivalFun_eq_one_of_measure_Iic_eq_zero
            (measure_mono_null (Set.Iic_subset_Iio.mpr hu_neg) hν0)
        rw [survivalFun_expMeasure_of_neg hrI hu_neg, hν_eq, sub_self]
      · simp [survivalFun_expMeasure_of_nonneg hrI le_rfl, hS0]
      · exact sub_nonneg.mpr (hle u))
      (Eventually.of_forall (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one)))
  have hstep := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((hint_I.sub hint_D).mono_set (Set.Ioc_subset_Ioi_self.trans
      (Set.Ioi_subset_Ioi zero_le_one))) measurableSet_Ioc hgap
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - 1),
    show (2 - 1 : ℝ) • c = c by norm_num] at hstep
  have hc_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), (survivalFun (expMeasure rI) u - survivalFun ν u) :=
    hc.trans_le (hstep.trans hIoc)
  rw [integral_sub hint_I hint_D] at hc_pos
  linarith

end Bridges

/-! ### 2. Example 3.1: Bivariate Gumbel–II Distribution via FGM (`\label{ex2}`) -/

section Example321GumbelII

/-- Joint survival function of the bivariate **Gumbel–II** distribution (`\label{ex2}`):
`(1 + α (1 - exp(-λ₁ t₁)) (1 - exp(-λ₂ t₂))) exp(-λ₁ t₁ - λ₂ t₂)`. -/
@[expose]
def gumbelIIBivSurvival (α lam1 lam2 t1 t2 : ℝ) : ℝ :=
  (1 + α * (1 - Real.exp (-lam1 * t1)) * (1 - Real.exp (-lam2 * t2))) *
    Real.exp (-lam1 * t1 - lam2 * t2)

/-- Definitional unfolding of `gumbelIIBivSurvival`. -/
theorem gumbelIIBivSurvival_def (α lam1 lam2 t1 t2 : ℝ) :
    gumbelIIBivSurvival α lam1 lam2 t1 t2 =
      (1 + α * (1 - Real.exp (-lam1 * t1)) * (1 - Real.exp (-lam2 * t2))) *
        Real.exp (-lam1 * t1 - lam2 * t2) := rfl

/-- Pointwise evaluation of `gumbelIIBivSurvival`. -/
@[simp, grind =]
theorem gumbelIIBivSurvival_apply (α lam1 lam2 t1 t2 : ℝ) :
    gumbelIIBivSurvival α lam1 lam2 t1 t2 =
      (1 + α * (1 - Real.exp (-lam1 * t1)) * (1 - Real.exp (-lam2 * t2))) *
        Real.exp (-lam1 * t1 - lam2 * t2) := rfl

/-- **Example 3.1 (`\label{ex2}`, `main.tex` lines 260–272)**: the bivariate Gumbel–II survival
function equals the bivariate FGM survival copula `(Copula.fgm α hα).survival` (and `Copula.fgm`)
evaluated at exponential marginal survivals `ûᵢ(tᵢ) = exp(-λᵢ tᵢ)`. -/
theorem example_3_2_1_gumbelII_fgm {α lam1 lam2 t1 t2 : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) :
    let u₁ : unitInterval := unitInterval.symm (cdfUnit (expMeasure lam1) t1)
    let u₂ : unitInterval := unitInterval.symm (cdfUnit (expMeasure lam2) t2)
    (u₁ : ℝ) = Real.exp (-lam1 * t1) ∧
      (u₂ : ℝ) = Real.exp (-lam2 * t2) ∧
      gumbelIIBivSurvival α lam1 lam2 t1 t2 = (Copula.fgm α hα).survival u₁ u₂ ∧
      gumbelIIBivSurvival α lam1 lam2 t1 t2 = Copula.fgm α hα u₁ u₂ := by
  intro u₁ u₂
  have hu1 : (u₁ : ℝ) = Real.exp (-lam1 * t1) := coe_symm_cdfUnit_expMeasure h1 ht1
  have hu2 : (u₂ : ℝ) = Real.exp (-lam2 * t2) := coe_symm_cdfUnit_expMeasure h2 ht2
  have hfgm : gumbelIIBivSurvival α lam1 lam2 t1 t2 = Copula.fgm α hα u₁ u₂ := by
    rw [gumbelIIBivSurvival_apply, Copula.fgm_apply, hu1, hu2,
      show Real.exp (-lam1 * t1 - lam2 * t2) = Real.exp (-lam1 * t1) * Real.exp (-lam2 * t2) by
        rw [← Real.exp_add]; congr 1; ring]
    ring
  have hsurv : (Copula.fgm α hα).survival u₁ u₂ = Copula.fgm α hα u₁ u₂ := by
    rw [← MultivariateCopula.equivBivariate_fgm α hα,
      ← MultivariateCopula.equivBivariate_survival, MultivariateCopula.survival_fgm]
    simp
  exact ⟨hu1, hu2, hfgm.trans hsurv.symm, hfgm⟩

/-- Genuine `DependentComponentModel 2` instantiation for the bivariate Gumbel–II distribution
with `expMeasure lam1`, `expMeasure lam2` marginals and FGM copula
`MultivariateCopula.fgm α hα`. -/
def gumbelIIModel (α lam1 lam2 : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) : DependentComponentModel 2 where
  marginal := ![expMeasure lam1, expMeasure lam2]
  isProbability i := by
    fin_cases i <;>
      [exact isProbabilityMeasure_expMeasure h1; exact isProbabilityMeasure_expMeasure h2]
  nonneg_support i := by
    fin_cases i <;> exact expMeasure_Iio_eq_zero _
  copula := MultivariateCopula.fgm α hα

/-- Series survival function of `gumbelIIModel` on `[0, ∞)`. -/
theorem gumbelIIModel_seriesLaw_survivalFun {α lam1 lam2 : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) {t : ℝ} (ht : 0 ≤ t) :
    survivalFun (gumbelIIModel α lam1 lam2 hα h1 h2).seriesLaw t =
      gumbelIIBivSurvival α lam1 lam2 t t := by
  let M := gumbelIIModel α lam1 lam2 hα h1 h2
  rw [M.survivalFun_seriesLaw]
  have hsurv : M.copula.survival = MultivariateCopula.fgm α hα := by
    simp [M, gumbelIIModel, MultivariateCopula.survival_fgm]
  rw [hsurv, MultivariateCopula.fgm_apply, Fin.prod_univ_two, Fin.prod_univ_two,
    M.coe_symm_cdfUnit, M.coe_symm_cdfUnit]
  simp only [M, gumbelIIModel, Matrix.cons_val_zero, Matrix.cons_val_one,
    survivalFun_expMeasure_of_nonneg h1 ht, survivalFun_expMeasure_of_nonneg h2 ht,
    gumbelIIBivSurvival_apply, show Real.exp (-lam1 * t - lam2 * t) =
      Real.exp (-lam1 * t) * Real.exp (-lam2 * t) by rw [← Real.exp_add]; congr 1; ring]
  ring

/-- The independent series comparator of `gumbelIIModel` is exactly `expMeasure (lam1 + lam2)`. -/
theorem gumbelIIModel_seriesIndepLaw_eq {α lam1 lam2 : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) :
    (gumbelIIModel α lam1 lam2 hα h1 h2).seriesIndepLaw = expMeasure (lam1 + lam2) :=
  expMeasure_biv_seriesIndepLaw_eq _ h1 h2 rfl rfl

private lemma gumbelII_denom_pos {α lam1 lam2 t : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (ht : 0 ≤ t) :
    0 < 1 + α * (1 - Real.exp (-lam1 * t)) * (1 - Real.exp (-lam2 * t)) := by
  have he1 : 0 < Real.exp (-lam1 * t) ∧ Real.exp (-lam1 * t) ≤ 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith)⟩
  have he2 : 0 < Real.exp (-lam2 * t) ∧ Real.exp (-lam2 * t) ≤ 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith)⟩
  have hp_lt : (1 - Real.exp (-lam1 * t)) * (1 - Real.exp (-lam2 * t)) < 1 := by nlinarith
  have hp_nn : 0 ≤ (1 - Real.exp (-lam1 * t)) * (1 - Real.exp (-lam2 * t)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [hα.1, hα.2]

/-- Closed-form series hazard rate of `gumbelIIModel` on `(0, ∞)` (plus right-hand hazard rate
at `0`): `r_S^D(t) = (λ₁ + λ₂) - α (λ₁ e^{-λ₁ t}(1 - e^{-λ₂ t}) + λ₂ e^{-λ₂ t}(1 - e^{-λ₁ t})) /
(1 + α (1 - e^{-λ₁ t})(1 - e^{-λ₂ t}))`. -/
theorem gumbelIIModel_series_hazardRate_eq {α lam1 lam2 : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) {t : ℝ} (ht : 0 ≤ t) :
    let M := gumbelIIModel α lam1 lam2 hα h1 h2
    let e1 := Real.exp (-lam1 * t)
    let e2 := Real.exp (-lam2 * t)
    let rD := (lam1 + lam2) - α * (lam1 * e1 * (1 - e2) + lam2 * e2 * (1 - e1)) /
      (1 + α * (1 - e1) * (1 - e2))
    (0 < t → HasDerivAt (cumHazardFun M.seriesLaw) rD t) ∧
      DifferentiableWithinAt ℝ (cumHazardFun M.seriesLaw) (Set.Ici t) t ∧
      hazardRate M.seriesLaw t = rD := by
  intro M e1 e2 rD
  let Q (s : ℝ) : ℝ := 1 + α * (1 - Real.exp (-lam1 * s)) * (1 - Real.exp (-lam2 * s))
  have hQ_pos : ∀ s ≥ 0, 0 < Q s := fun s hs ↦ gumbelII_denom_pos hα h1 h2 hs
  have hQ_deriv (s : ℝ) : HasDerivAt Q
      (α * (lam1 * Real.exp (-lam1 * s) * (1 - Real.exp (-lam2 * s)) +
        lam2 * Real.exp (-lam2 * s) * (1 - Real.exp (-lam1 * s)))) s := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-lam1 * x))
        (lam1 * Real.exp (-lam1 * s)) s := by
      have h := (((hasDerivAt_id s).const_mul (-lam1)).exp).const_sub 1
      simpa [mul_comm] using h
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-lam2 * x))
        (lam2 * Real.exp (-lam2 * s)) s := by
      have h := (((hasDerivAt_id s).const_mul (-lam2)).exp).const_sub 1
      simpa [mul_comm] using h
    refine (((hd1.const_mul α).mul hd2).const_add (1 : ℝ)).congr_deriv ?_
    ring
  have hΛ_eq : ∀ s ≥ 0, cumHazardFun M.seriesLaw s = (lam1 + lam2) * s - Real.log (Q s) :=
    fun s hs ↦ by
      rw [cumHazardFun_def, gumbelIIModel_seriesLaw_survivalFun hα h1 h2 hs,
        gumbelIIBivSurvival_apply]
      change -Real.log (Q s * Real.exp (-lam1 * s - lam2 * s)) = _
      rw [Real.log_mul (hQ_pos s hs).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
  have hfull : HasDerivAt (fun s : ℝ ↦ (lam1 + lam2) * s - Real.log (Q s)) rD t := by
    have hl := ((hasDerivAt_id t).const_mul (lam1 + lam2)).sub
      ((hQ_deriv t).log (hQ_pos t ht).ne')
    refine hl.congr_deriv ?_
    dsimp only [rD, Q, e1, e2, id_eq]; ring
  have hwithin : HasDerivWithinAt (cumHazardFun M.seriesLaw) rD (Set.Ici t) t :=
    hfull.hasDerivWithinAt.congr (fun s hs ↦ hΛ_eq s (ht.trans hs)) (hΛ_eq t ht)
  refine ⟨fun ht_pos ↦ ?_, hwithin.differentiableWithinAt, ?_⟩
  · exact hfull.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds ht_pos) fun s hs ↦ hΛ_eq s (Set.mem_Ioi.mp hs).le)
  · rw [hazardRate_def]; exact hwithin.derivWithin (uniqueDiffWithinAt_Ici t)

/-- Unconditional series system orderings for Gumbel–II (`α ∈ [0, 1]`):
`T_S^I ≤_hr T_S^D` (OA in hazard rate), `T_S^I ≤_st T_S^D` (UA in survival), and
`T_S^I ≤_mrl T_S^D` (UA in mean residual life). -/
theorem gumbelIIModel_series_orderings_nonneg {α lam1 lam2 : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (h1 : 0 < lam1) (h2 : 0 < lam2) :
    let hα_mem : α ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
    let M := gumbelIIModel α lam1 lam2 hα_mem h1 h2
    HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      StochOrderLe M.seriesIndepLaw M.seriesLaw ∧
      MrlOrderLe M.seriesIndepLaw M.seriesLaw := by
  intro hα_mem M
  have hthm := theorem_3_1_ii_even_nonneg M (by decide : Even 2) hα_mem hα.1 rfl
  have h0 : ∀ i : Fin 2, cdf (M.marginal i) 0 = 0 := fun i ↦ by
    fin_cases i <;> [exact cdf_expMeasure_zero h1; exact cdf_expMeasure_zero h2]
  obtain ⟨hIntD, hIntI⟩ := integrable_id_seriesLaw M 0 (integrable_id_expMeasure h1)
  have hS0 : 0 < survivalFun M.seriesLaw 0 := by
    rw [gumbelIIModel_seriesLaw_survivalFun hα_mem h1 h2 le_rfl, gumbelIIBivSurvival_apply]
    norm_num
  exact ⟨hthm.1, hthm.2.1 h0, hthm.2.2 hIntI hIntD hS0⟩

/-- Unconditional series system orderings for Gumbel–II (`α ∈ [-1, 0]`):
`T_S^D ≤_hr T_S^I` (UA in hazard rate), `T_S^D ≤_st T_S^I` (OA in survival), and
`T_S^D ≤_mrl T_S^I` (OA in mean residual life). -/
theorem gumbelIIModel_series_orderings_nonpos {α lam1 lam2 : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0)
    (h1 : 0 < lam1) (h2 : 0 < lam2) :
    let hα_mem : α ∈ Set.Icc (-1 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
    let M := gumbelIIModel α lam1 lam2 hα_mem h1 h2
    HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      StochOrderLe M.seriesLaw M.seriesIndepLaw ∧
      MrlOrderLe M.seriesLaw M.seriesIndepLaw := by
  intro hα_mem M
  have hthm := theorem_3_1_ii_even_nonpos M (by decide : Even 2) hα_mem hα.2 rfl
  have h0 : ∀ i : Fin 2, cdf (M.marginal i) 0 = 0 := fun i ↦ by
    fin_cases i <;> [exact cdf_expMeasure_zero h1; exact cdf_expMeasure_zero h2]
  obtain ⟨hIntD, hIntI⟩ := integrable_id_seriesLaw M 0 (integrable_id_expMeasure h1)
  have hS0 : 0 < survivalFun M.seriesIndepLaw 0 := by
    rw [gumbelIIModel_seriesIndepLaw_eq]; exact survivalFun_expMeasure_pos (add_pos h1 h2) 0
  exact ⟨hthm.1, hthm.2.1 h0, hthm.2.2 hIntD hIntI hS0⟩

end Example321GumbelII

/-! ### 3. Section 4(i): Gumbel–I (`C_6` Gumbel–Barnett) and Gumbel–III (`C_5` Gumbel–Hougaard) -/

section Section4GumbelIAndIII

private lemma symm_cdfUnit_eq_survivalSubtype (μ : Measure ℝ) (t : ℝ) :
    unitInterval.symm (cdfUnit μ t) =
      ⟨survivalFun μ t, survivalFun_nonneg μ t, survivalFun_le_one μ t⟩ :=
  Subtype.ext <| (unitInterval.coe_symm_eq _).trans <|
    (congrArg (1 - ·) (coe_cdfUnit μ t)).trans (survivalFun_def μ t).symm

/-! #### 3a. Gumbel–I model via `gumbelBarnettExt` (`C_6`) -/

/-- Genuine `DependentComponentModel 2` instantiation for Gumbel–I (`0 ≤ λ₁₂ ≤ λ₁ λ₂`) with
`expMeasure lam1`, `expMeasure lam2` marginals and survival copula `gumbelBarnettExt`. -/
def section4GumbelIModel (lam1 lam2 lam12 : ℝ) (h1 : 0 < lam1) (h2 : 0 < lam2)
    (h12_nonneg : 0 ≤ lam12) (h12_le : lam12 ≤ lam1 * lam2) : DependentComponentModel 2 where
  marginal := ![expMeasure lam1, expMeasure lam2]
  isProbability i := by
    fin_cases i <;> [exact isProbabilityMeasure_expMeasure h1;
      exact isProbabilityMeasure_expMeasure h2]
  nonneg_support i := by fin_cases i <;> exact expMeasure_Iio_eq_zero _
  copula :=
    (MultivariateCopula.equivBivariate.symm
      (gumbelBarnettExt (lam12 / (lam1 * lam2))
        (div_nonneg h12_nonneg (mul_pos h1 h2).le)
        ((div_le_one (mul_pos h1 h2)).mpr h12_le))).survival

/-- Closed-form series survival function of `section4GumbelIModel` on `[0, ∞)` via
`example_3_5_1_gumbelI`. -/
theorem section4GumbelIModel_seriesLaw_survivalFun {lam1 lam2 lam12 : ℝ} (h1 : 0 < lam1)
    (h2 : 0 < lam2) (h12_nonneg : 0 ≤ lam12) (h12_le : lam12 ≤ lam1 * lam2) {t : ℝ}
    (ht : 0 ≤ t) :
    survivalFun (section4GumbelIModel lam1 lam2 lam12 h1 h2 h12_nonneg h12_le).seriesLaw t =
      Real.exp (-(lam1 + lam2) * t - lam12 * t ^ 2) := by
  let M := section4GumbelIModel lam1 lam2 lam12 h1 h2 h12_nonneg h12_le
  rw [M.survivalFun_seriesLaw]
  have hsurv : M.copula.survival = MultivariateCopula.equivBivariate.symm
      (gumbelBarnettExt (lam12 / (lam1 * lam2))
        (div_nonneg h12_nonneg (mul_pos h1 h2).le)
        ((div_le_one (mul_pos h1 h2)).mpr h12_le)) := by
    simp [M, section4GumbelIModel]
  rw [hsurv, MultivariateCopula.equivBivariate_symm_apply]
  simp only [M, section4GumbelIModel, Matrix.cons_val_zero, Matrix.cons_val_one,
    symm_cdfUnit_eq_survivalSubtype]
  rw [← example_3_5_1_gumbelI h1 h2 h12_nonneg h12_le ht ht, gumbelIBivSurvival_apply]
  congr 1; ring

/-- Exact series hazard rate of `section4GumbelIModel`: `λ₁ + λ₂ + 2 λ₁₂ t` for `t ≥ 0`. -/
theorem section4GumbelIModel_series_hazardRate_eq {lam1 lam2 lam12 : ℝ} (h1 : 0 < lam1)
    (h2 : 0 < lam2) (h12_nonneg : 0 ≤ lam12) (h12_le : lam12 ≤ lam1 * lam2) {t : ℝ}
    (ht : 0 ≤ t) :
    let M := section4GumbelIModel lam1 lam2 lam12 h1 h2 h12_nonneg h12_le
    (0 < t → HasDerivAt (cumHazardFun M.seriesLaw) (lam1 + lam2 + 2 * lam12 * t) t) ∧
      hazardRate M.seriesLaw t = lam1 + lam2 + 2 * lam12 * t := by
  intro M
  have hΛ : ∀ s ≥ 0, cumHazardFun M.seriesLaw s = (lam1 + lam2) * s + lam12 * s ^ 2 :=
    fun s hs ↦ by
      rw [cumHazardFun_def, section4GumbelIModel_seriesLaw_survivalFun h1 h2 h12_nonneg h12_le hs,
        Real.log_exp]; ring
  have hfull : HasDerivAt (fun s : ℝ ↦ (lam1 + lam2) * s + lam12 * s ^ 2)
      (lam1 + lam2 + 2 * lam12 * t) t := by
    have hd := ((hasDerivAt_id t).const_mul (lam1 + lam2)).add
      (((hasDerivAt_id t).pow 2).const_mul lam12)
    exact hd.congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring)
  refine ⟨fun ht_pos ↦ hfull.congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds ht_pos) fun s hs ↦ hΛ s (Set.mem_Ioi.mp hs).le), ?_⟩
  rw [hazardRate_def]
  exact (hfull.hasDerivWithinAt.congr (fun s hs ↦ hΛ s (ht.trans hs)) (hΛ t ht)).derivWithin
    (uniqueDiffWithinAt_Ici t)

/-- **Section 4(i)–(ii) Gumbel–I series orderings**: `T_S^D ≤_hr T_S^I` (UA in HR),
`T_S^D ≤_st T_S^I` (OA in SF), and `T_S^D ≤_mrl T_S^I` (OA in MRL) for all `0 ≤ λ₁₂ ≤ λ₁ λ₂`,
while all three reverse orderings strictly fail whenever `λ₁₂ > 0`. -/
theorem section4GumbelIModel_series_orderings {lam1 lam2 lam12 : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2)
    (h12_nonneg : 0 ≤ lam12) (h12_le : lam12 ≤ lam1 * lam2) :
    let M := section4GumbelIModel lam1 lam2 lam12 h1 h2 h12_nonneg h12_le
    HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      StochOrderLe M.seriesLaw M.seriesIndepLaw ∧
      MrlOrderLe M.seriesLaw M.seriesIndepLaw ∧
      (0 < lam12 →
        ¬ HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
        ¬ StochOrderLe M.seriesIndepLaw M.seriesLaw ∧
        ¬ MrlOrderLe M.seriesIndepLaw M.seriesLaw) := by
  intro M
  have hsurv : M.copula.survival = MultivariateCopula.equivBivariate.symm
      (gumbelBarnettExt (lam12 / (lam1 * lam2))
        (div_nonneg h12_nonneg (mul_pos h1 h2).le)
        ((div_le_one (mul_pos h1 h2)).mpr h12_le)) := by
    simp [M, section4GumbelIModel]
  have hthm := remark_3_5_1_gumbelBarnettExt_survival_series_repaired M
    (div_nonneg h12_nonneg (mul_pos h1 h2).le) ((div_le_one (mul_pos h1 h2)).mpr h12_le) hsurv
  have h0 : ∀ i : Fin 2, cdf (M.marginal i) 0 = 0 := fun i ↦ by
    fin_cases i <;> [exact cdf_expMeasure_zero h1; exact cdf_expMeasure_zero h2]
  obtain ⟨hIntD, hIntI⟩ := integrable_id_seriesLaw M 0 (integrable_id_expMeasure h1)
  have hIndep_eq : M.seriesIndepLaw = expMeasure (lam1 + lam2) :=
    expMeasure_biv_seriesIndepLaw_eq M h1 h2 rfl rfl
  have hS0 : 0 < survivalFun M.seriesIndepLaw 0 := by
    rw [hIndep_eq]; exact survivalFun_expMeasure_pos (add_pos h1 h2) 0
  have hD0 : survivalFun M.seriesLaw 0 = 1 := by
    rw [section4GumbelIModel_seriesLaw_survivalFun h1 h2 h12_nonneg h12_le le_rfl]; norm_num
  refine ⟨hthm.2.1, hthm.2.2.1 h0, hthm.2.2.2 hIntD hIntI hS0, fun h12_pos ↦ ?_⟩
  have hSt_fail : ¬ StochOrderLe M.seriesIndepLaw M.seriesLaw := fun hst ↦ by
    have h1_le := stochOrderLe_iff.mp hst 1
    rw [hIndep_eq, survivalFun_expMeasure_of_nonneg (add_pos h1 h2) zero_le_one,
      section4GumbelIModel_seriesLaw_survivalFun h1 h2 h12_nonneg h12_le zero_le_one,
      Real.exp_le_exp] at h1_le
    norm_num at h1_le; linarith
  have hHr_fail : ¬ HazardRateLe M.seriesIndepLaw M.seriesLaw := fun hhr ↦ by
    have hI0 : survivalFun M.seriesIndepLaw 0 = 1 := by
      rw [hIndep_eq, survivalFun_expMeasure_of_nonneg (add_pos h1 h2) le_rfl, mul_zero,
        Real.exp_zero]
    exact hSt_fail (stochOrderLe_of_hazardRateLe M.seriesIndepLaw_Iio_zero M.seriesLaw_Iio_zero
      hI0 hD0 hhr)
  have hMrl_fail : ¬ MrlOrderLe M.seriesIndepLaw M.seriesLaw := by
    rw [hIndep_eq]
    refine not_mrlOrderLe_at_zero_of_gap (add_pos h1 h2)
      (c := Real.exp (-(lam1 + lam2) * 2) * (1 - Real.exp (-lam12)))
      (mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))))
      M.seriesLaw_Iio_zero hD0 (fun t ↦ by
        rw [← hIndep_eq]; exact stochOrderLe_iff.mp (hthm.2.2.1 h0) t) hIntD fun u hu ↦ ?_
    have hu0 : 0 ≤ u := zero_le_one.trans hu.1.le
    rw [survivalFun_expMeasure_of_nonneg (add_pos h1 h2) hu0,
      section4GumbelIModel_seriesLaw_survivalFun h1 h2 h12_nonneg h12_le hu0,
      show Real.exp (-(lam1 + lam2) * u - lam12 * u ^ 2) =
        Real.exp (-(lam1 + lam2) * u) * Real.exp (-lam12 * u ^ 2) by
        rw [← Real.exp_add]; congr 1; ring,
      ← mul_one_sub]
    have he1 : Real.exp (-(lam1 + lam2) * 2) ≤ Real.exp (-(lam1 + lam2) * u) :=
      Real.exp_le_exp.mpr (by nlinarith [hu.2])
    have he2 : 1 - Real.exp (-lam12) ≤ 1 - Real.exp (-lam12 * u ^ 2) := by
      have hu2 : 1 ≤ u ^ 2 := by nlinarith [hu.1]
      linarith [Real.exp_le_exp.mpr (by nlinarith : -lam12 * u ^ 2 ≤ -lam12)]
    exact mul_le_mul he1 he2 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      (Real.exp_pos _).le
  exact ⟨hHr_fail, hSt_fail, hMrl_fail⟩

/-! #### 3b. Gumbel–III model via `gumbelHougaardCopula` (`C_5`) -/

/-- Genuine `DependentComponentModel 2` instantiation for Gumbel–III (`1 ≤ α`) with
`expMeasure lam1`, `expMeasure lam2` marginals and survival copula `gumbelHougaardCopula`. -/
def section4GumbelIIIModel (α lam1 lam2 : ℝ) (hα : 1 ≤ α) (h1 : 0 < lam1) (h2 : 0 < lam2) :
    DependentComponentModel 2 where
  marginal := ![expMeasure lam1, expMeasure lam2]
  isProbability i := by
    fin_cases i <;> [exact isProbabilityMeasure_expMeasure h1;
      exact isProbabilityMeasure_expMeasure h2]
  nonneg_support i := by fin_cases i <;> exact expMeasure_Iio_eq_zero _
  copula := (MultivariateCopula.equivBivariate.symm (gumbelHougaardCopula α hα)).survival

/-- The dependent series lifetime of `section4GumbelIIIModel` is exactly exponential with rate
`(λ₁^α + λ₂^α)^{1/α}` (consuming `example_3_4_1_gumbelIII`). -/
theorem section4GumbelIIIModel_seriesLaw_eq {α lam1 lam2 : ℝ} (hα : 1 ≤ α) (h1 : 0 < lam1)
    (h2 : 0 < lam2) :
    (section4GumbelIIIModel α lam1 lam2 hα h1 h2).seriesLaw =
      expMeasure ((lam1 ^ α + lam2 ^ α) ^ (1 / α)) := by
  let M := section4GumbelIIIModel α lam1 lam2 hα h1 h2
  have hr_pos : 0 < (lam1 ^ α + lam2 ^ α) ^ (1 / α) :=
    Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos h1 α) (Real.rpow_pos_of_pos h2 α)) _
  have _ := isProbabilityMeasure_expMeasure hr_pos
  refine (survivalFun_eq_iff M.seriesLaw (expMeasure ((lam1 ^ α + lam2 ^ α) ^ (1 / α)))).mp
    fun t ↦ ?_
  rcases le_or_gt 0 t with ht | ht
  · rw [M.survivalFun_seriesLaw]
    have hsurv : M.copula.survival =
        MultivariateCopula.equivBivariate.symm (gumbelHougaardCopula α hα) := by
      simp [M, section4GumbelIIIModel]
    rw [hsurv, MultivariateCopula.equivBivariate_symm_apply]
    simp only [M, section4GumbelIIIModel, Matrix.cons_val_zero, Matrix.cons_val_one,
      symm_cdfUnit_eq_survivalSubtype]
    rw [← example_3_4_1_gumbelIII hα h1 h2 ht ht, gumbelIIIBivSurvival_apply,
      survivalFun_expMeasure_of_nonneg hr_pos ht]
    congr 2
    rw [Real.mul_rpow h1.le ht, Real.mul_rpow h2.le ht, ← add_mul,
      Real.mul_rpow (add_pos (Real.rpow_pos_of_pos h1 α) (Real.rpow_pos_of_pos h2 α)).le
        (Real.rpow_nonneg ht α),
      ← Real.rpow_mul ht, mul_one_div_cancel (zero_lt_one.trans_le hα).ne', Real.rpow_one]
    ring
  · have hM0 : M.seriesLaw (Set.Iic t) = 0 :=
      measure_mono_null (Set.Iic_subset_Iio.mpr ht) M.seriesLaw_Iio_zero
    rw [survivalFun_eq_one_of_measure_Iic_eq_zero hM0, survivalFun_expMeasure_of_neg hr_pos ht]

/-- **Section 4(i)–(ii) Gumbel–III series orderings**: since `(λ₁^α + λ₂^α)^{1/α} ≤ λ₁ + λ₂` for
`1 ≤ α` (strict when `1 < α`), `T_S^I ≤_hr T_S^D` (OA in HR), `T_S^I ≤_st T_S^D` (UA in SF), and
`T_S^I ≤_mrl T_S^D` (UA in MRL). -/
theorem section4GumbelIIIModel_series_orderings {α lam1 lam2 : ℝ} (hα : 1 ≤ α) (h1 : 0 < lam1)
    (h2 : 0 < lam2) :
    let M := section4GumbelIIIModel α lam1 lam2 hα h1 h2
    HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      StochOrderLe M.seriesIndepLaw M.seriesLaw ∧
      MrlOrderLe M.seriesIndepLaw M.seriesLaw ∧
      (1 < α →
        (∀ t ≥ 0, hazardRate M.seriesLaw t < hazardRate M.seriesIndepLaw t) ∧
        (∀ t > 0, survivalFun M.seriesIndepLaw t < survivalFun M.seriesLaw t) ∧
        (∀ t ≥ 0, meanResidualLife M.seriesIndepLaw t < meanResidualLife M.seriesLaw t)) := by
  intro M
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hrD_pos : 0 < (lam1 ^ α + lam2 ^ α) ^ (1 / α) :=
    Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos h1 α) (Real.rpow_pos_of_pos h2 α)) _
  have hrI_pos : 0 < lam1 + lam2 := add_pos h1 h2
  have hM_D : M.seriesLaw = expMeasure ((lam1 ^ α + lam2 ^ α) ^ (1 / α)) :=
    section4GumbelIIIModel_seriesLaw_eq hα h1 h2
  have hM_I : M.seriesIndepLaw = expMeasure (lam1 + lam2) :=
    expMeasure_biv_seriesIndepLaw_eq M h1 h2 rfl rfl
  have hnorm_le : (lam1 ^ α + lam2 ^ α) ^ (1 / α) ≤ lam1 + lam2 := by
    have hpow_le : lam1 ^ α + lam2 ^ α ≤ (lam1 + lam2) ^ α := by
      have r1 := Real.rpow_le_rpow_of_exponent_ge (div_pos h1 hrI_pos)
        ((div_le_one hrI_pos).mpr (by linarith)) hα
      have r2 := Real.rpow_le_rpow_of_exponent_ge (div_pos h2 hrI_pos)
        ((div_le_one hrI_pos).mpr (by linarith)) hα
      rw [Real.rpow_one] at r1 r2
      have hadd : lam1 / (lam1 + lam2) + lam2 / (lam1 + lam2) = 1 := by field_simp [hrI_pos.ne']
      have hsum : (lam1 / (lam1 + lam2)) ^ α + (lam2 / (lam1 + lam2)) ^ α ≤ 1 := by linarith
      rwa [Real.div_rpow h1.le hrI_pos.le, Real.div_rpow h2.le hrI_pos.le, ← add_div,
        div_le_one (Real.rpow_pos_of_pos hrI_pos α)] at hsum
    have hr := Real.rpow_le_rpow (add_pos (Real.rpow_pos_of_pos h1 α)
      (Real.rpow_pos_of_pos h2 α)).le hpow_le (one_div_nonneg.mpr hα_pos.le)
    rwa [← Real.rpow_mul hrI_pos.le, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at hr
  rw [hM_D, hM_I, hazardRateLe_expMeasure_iff hrI_pos hrD_pos,
    stochOrderLe_expMeasure_iff hrI_pos hrD_pos, mrlOrderLe_expMeasure_iff hrI_pos hrD_pos]
  refine ⟨hnorm_le, hnorm_le, hnorm_le, fun hα_gt ↦ ?_⟩
  have hnorm_lt : (lam1 ^ α + lam2 ^ α) ^ (1 / α) < lam1 + lam2 := by
    have r1 := Real.rpow_lt_rpow_of_exponent_gt (div_pos h1 hrI_pos)
      ((div_lt_one hrI_pos).mpr (by linarith)) hα_gt
    have r2 := Real.rpow_lt_rpow_of_exponent_gt (div_pos h2 hrI_pos)
      ((div_lt_one hrI_pos).mpr (by linarith)) hα_gt
    rw [Real.rpow_one] at r1 r2
    have hadd : lam1 / (lam1 + lam2) + lam2 / (lam1 + lam2) = 1 := by field_simp [hrI_pos.ne']
    have hsum : (lam1 / (lam1 + lam2)) ^ α + (lam2 / (lam1 + lam2)) ^ α < 1 := by linarith
    rw [Real.div_rpow h1.le hrI_pos.le, Real.div_rpow h2.le hrI_pos.le, ← add_div,
      div_lt_one (Real.rpow_pos_of_pos hrI_pos α)] at hsum
    have hr := Real.rpow_lt_rpow (add_pos (Real.rpow_pos_of_pos h1 α)
      (Real.rpow_pos_of_pos h2 α)).le hsum (one_div_pos.mpr hα_pos)
    rwa [← Real.rpow_mul hrI_pos.le, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at hr
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hazardRate_expMeasure hrD_pos ht, hazardRate_expMeasure hrI_pos ht]; exact hnorm_lt
  · rw [survivalFun_expMeasure_of_nonneg hrI_pos ht.le,
      survivalFun_expMeasure_of_nonneg hrD_pos ht.le, Real.exp_lt_exp]; nlinarith
  · rw [meanResidualLife_expMeasure hrI_pos ht, meanResidualLife_expMeasure hrD_pos ht]
    exact (inv_lt_inv₀ hrI_pos hrD_pos).mpr hnorm_lt

end Section4GumbelIAndIII

/-! ### 4. Section 4(ii): Nanda et al. (2022) OA/UA Consistency & Sign-Direction Erratum -/

section Section4Discrepancy

/-- **Section 4(ii) structural consistency (Gumbel–II / Gumbel–III case)**:
whenever a dependent series system has OA in hazard rate (`T_S^I ≤_hr T_S^D`, so `r_S^D ≤ r_S^I`)
with continuous/zero-mass marginals at `0`, finite marginal first moments, and positive initial
survival, it necessarily has **UA in survival function** (`S_S^I ≤ S_S^D`) and **UA in mean
residual life** (`m_S^I ≤ m_S^D`). -/
theorem section_4_ii_oa_hr_implies_ua_sf_mrl {d : ℕ} [NeZero d] (M : DependentComponentModel d)
    (h0 : ∀ i : Fin d, cdf (M.marginal i) 0 = 0)
    (hm : Integrable id (M.marginal ⟨0, NeZero.pos d⟩))
    (hS0 : 0 < survivalFun M.seriesLaw 0)
    (hhr : HazardRateLe M.seriesIndepLaw M.seriesLaw) :
    StochOrderLe M.seriesIndepLaw M.seriesLaw ∧
      MrlOrderLe M.seriesIndepLaw M.seriesLaw := by
  have hSI0 : survivalFun M.seriesIndepLaw 0 = 1 := by
    rw [M.survivalFun_seriesIndepLaw]
    exact Finset.prod_eq_one fun i _ ↦ by rw [survivalFun_def, h0 i, sub_zero]
  have hSD0 : survivalFun M.seriesLaw 0 = 1 := by
    rw [M.survivalFun_seriesLaw]
    have h1 : (fun i : Fin d ↦ unitInterval.symm (cdfUnit (M.marginal i) 0)) = 1 := by
      ext i; rw [M.coe_symm_cdfUnit, survivalFun_def, h0 i, sub_zero]; rfl
    rw [h1, M.copula.survival.map_one]
  obtain ⟨hIntD, hIntI⟩ := integrable_id_seriesLaw M ⟨0, NeZero.pos d⟩ hm
  exact ⟨stochOrderLe_of_hazardRateLe M.seriesIndepLaw_Iio_zero M.seriesLaw_Iio_zero
      hSI0 hSD0 hhr,
    mrlOrderLe_of_hazardRateLe hIntI hIntD hS0 hhr⟩

/-- **Section 4(ii) structural consistency (Gumbel–I case)**:
whenever a dependent series system has UA in hazard rate (`T_S^D ≤_hr T_S^I`, so `r_S^I ≤ r_S^D`)
with `cdf (M.marginal i) 0 = 0`, finite marginal first moments, and positive initial survival,
it necessarily has **OA in survival function** (`S_S^D ≤ S_S^I`) and **OA in mean residual life**
(`m_S^D ≤ m_S^I`). -/
theorem section_4_ii_ua_hr_implies_oa_sf_mrl {d : ℕ} [NeZero d] (M : DependentComponentModel d)
    (h0 : ∀ i : Fin d, cdf (M.marginal i) 0 = 0)
    (hm : Integrable id (M.marginal ⟨0, NeZero.pos d⟩))
    (hS0 : 0 < survivalFun M.seriesIndepLaw 0)
    (hhr : HazardRateLe M.seriesLaw M.seriesIndepLaw) :
    StochOrderLe M.seriesLaw M.seriesIndepLaw ∧
      MrlOrderLe M.seriesLaw M.seriesIndepLaw := by
  have hSI0 : survivalFun M.seriesIndepLaw 0 = 1 := by
    rw [M.survivalFun_seriesIndepLaw]
    exact Finset.prod_eq_one fun i _ ↦ by rw [survivalFun_def, h0 i, sub_zero]
  have hSD0 : survivalFun M.seriesLaw 0 = 1 := by
    rw [M.survivalFun_seriesLaw]
    have h1 : (fun i : Fin d ↦ unitInterval.symm (cdfUnit (M.marginal i) 0)) = 1 := by
      ext i; rw [M.coe_symm_cdfUnit, survivalFun_def, h0 i, sub_zero]; rfl
    rw [h1, M.copula.survival.map_one]
  obtain ⟨hIntD, hIntI⟩ := integrable_id_seriesLaw M ⟨0, NeZero.pos d⟩ hm
  exact ⟨stochOrderLe_of_hazardRateLe M.seriesLaw_Iio_zero M.seriesIndepLaw_Iio_zero
      hSD0 hSI0 hhr,
    mrlOrderLe_of_hazardRateLe hIntD hIntI hS0 hhr⟩

/-- **Section 4(ii) HR ordering-direction erratum witness (positive Gumbel–II)**:
in `main.tex` line 634, Section 4(ii) writes *"over assessment (OA) in hazard rate, i.e.,
`T_S^D ≤_hr T_S^I`"*. On the Gumbel–II model (`α = 1/2`, `λ₁ = λ₂ = 1`), there is genuine OA in
hazard rate (`hazardRate M.seriesLaw 1 < hazardRate M.seriesIndepLaw 1`), which corresponds to
`HazardRateLe M.seriesIndepLaw M.seriesLaw` (`T_S^I ≤_hr T_S^D`) together with UA in SF and MRL,
whereas `HazardRateLe M.seriesLaw M.seriesIndepLaw` (`T_S^D ≤_hr T_S^I`) fails. -/
theorem section_4_ii_hr_direction_erratum_gumbelII :
    let M := gumbelIIModel (1 / 2) 1 1 (by norm_num) one_pos one_pos
    HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      StochOrderLe M.seriesIndepLaw M.seriesLaw ∧
      MrlOrderLe M.seriesIndepLaw M.seriesLaw ∧
      hazardRate M.seriesLaw 1 < hazardRate M.seriesIndepLaw 1 ∧
      ¬ HazardRateLe M.seriesLaw M.seriesIndepLaw := by
  intro M
  have hord := gumbelIIModel_series_orderings_nonneg (α := 1 / 2) (by norm_num) one_pos one_pos
  have hrD := (gumbelIIModel_series_hazardRate_eq (α := 1 / 2) (by norm_num)
    one_pos one_pos zero_le_one).2.2
  have hIndep_eq : M.seriesIndepLaw = expMeasure 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact gumbelIIModel_seriesIndepLaw_eq (by norm_num) one_pos one_pos
  have hrI : hazardRate M.seriesIndepLaw 1 = 2 := by
    rw [hIndep_eq, hazardRate_expMeasure two_pos zero_le_one]
  have hlt : hazardRate M.seriesLaw 1 < hazardRate M.seriesIndepLaw 1 := by
    rw [hrD, hrI]
    have he1 : 0 < Real.exp (-1) := Real.exp_pos _
    have he_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hnum_pos : 0 < (1 / 2 : ℝ) *
        (1 * Real.exp (-1 * 1) * (1 - Real.exp (-1 * 1)) +
          1 * Real.exp (-1 * 1) * (1 - Real.exp (-1 * 1))) := by
      simp only [mul_one, one_mul]
      exact mul_pos (by norm_num) (add_pos (mul_pos he1 (sub_pos.mpr he_lt))
        (mul_pos he1 (sub_pos.mpr he_lt)))
    have hden_pos : 0 < 1 + (1 / 2 : ℝ) * (1 - Real.exp (-1 * 1)) * (1 - Real.exp (-1 * 1)) :=
      gumbelII_denom_pos (α := 1 / 2) (by norm_num) one_pos one_pos zero_le_one
    linarith [div_pos hnum_pos hden_pos]
  refine ⟨hord.1, hord.2.1, hord.2.2, hlt, fun hrev ↦ ?_⟩
  have hS_I1 : 0 < survivalFun M.seriesIndepLaw 1 := by
    rw [hIndep_eq]; exact survivalFun_expMeasure_pos two_pos 1
  have hS_D1 : 0 < survivalFun M.seriesLaw 1 := by
    rw [gumbelIIModel_seriesLaw_survivalFun (α := 1 / 2) (by norm_num) one_pos one_pos zero_le_one,
      gumbelIIBivSurvival_apply]
    exact mul_pos (gumbelII_denom_pos (α := 1 / 2) (by norm_num) one_pos one_pos zero_le_one)
      (Real.exp_pos _)
  have hdiffD := (gumbelIIModel_series_hazardRate_eq (α := 1 / 2) (by norm_num)
    one_pos one_pos zero_le_one).2.1
  have hdiffI : DifferentiableWithinAt ℝ (cumHazardFun M.seriesIndepLaw) (Set.Ici 1) 1 := by
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul (2 : ℝ)
    exact (hd.hasDerivWithinAt.congr
      (fun s hs ↦ by
        rw [hIndep_eq, cumHazardFun_expMeasure_of_nonneg two_pos (zero_le_one.trans hs)])
      (by rw [hIndep_eq, cumHazardFun_expMeasure_of_nonneg two_pos zero_le_one]))
      |>.differentiableWithinAt
  have hge := hazardRate_le_of_hazardRateLe hrev zero_le_one hS_D1 hS_I1 hdiffD hdiffI
  linarith

/-- **Section 4(ii) HR ordering-direction erratum witness (negative Gumbel–II)**:
when `T_S^D ≤_hr T_S^I` (`HazardRateLe M.seriesLaw M.seriesIndepLaw`) actually holds (e.g., on
`gumbelIIModel (-1/2) 1 1`), the hazard rate has UA (`r_S^I < r_S^D`), and both SF and MRL have
OA (`¬ StochOrderLe M.seriesIndepLaw M.seriesLaw`, `¬ MrlOrderLe M.seriesIndepLaw M.seriesLaw`),
not UA. -/
theorem section_4_ii_hr_direction_erratum_gumbelII_neg :
    let M := gumbelIIModel (-(1 / 2)) 1 1 (by norm_num) one_pos one_pos
    HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      hazardRate M.seriesIndepLaw 1 < hazardRate M.seriesLaw 1 ∧
      ¬ StochOrderLe M.seriesIndepLaw M.seriesLaw ∧
      ¬ MrlOrderLe M.seriesIndepLaw M.seriesLaw := by
  intro M
  have hord := gumbelIIModel_series_orderings_nonpos (α := -(1 / 2)) (by norm_num) one_pos one_pos
  have hrD := (gumbelIIModel_series_hazardRate_eq (α := -(1 / 2)) (by norm_num)
    one_pos one_pos zero_le_one).2.2
  have hIndep_eq : M.seriesIndepLaw = expMeasure 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact gumbelIIModel_seriesIndepLaw_eq (by norm_num) one_pos one_pos
  have hrI : hazardRate M.seriesIndepLaw 1 = 2 := by
    rw [hIndep_eq, hazardRate_expMeasure two_pos zero_le_one]
  have hlt : hazardRate M.seriesIndepLaw 1 < hazardRate M.seriesLaw 1 := by
    rw [hrD, hrI]
    have he1 : 0 < Real.exp (-1) := Real.exp_pos _
    have he_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hnum_pos : 0 < (1 / 2 : ℝ) *
        (1 * Real.exp (-1 * 1) * (1 - Real.exp (-1 * 1)) +
          1 * Real.exp (-1 * 1) * (1 - Real.exp (-1 * 1))) := by
      simp only [mul_one, one_mul]
      exact mul_pos (by norm_num) (add_pos (mul_pos he1 (sub_pos.mpr he_lt))
        (mul_pos he1 (sub_pos.mpr he_lt)))
    have hden_pos : 0 < 1 + -(1 / 2 : ℝ) * (1 - Real.exp (-1 * 1)) * (1 - Real.exp (-1 * 1)) :=
      gumbelII_denom_pos (α := -(1 / 2)) (by norm_num) one_pos one_pos zero_le_one
    have hdiv := div_pos hnum_pos hden_pos
    have heq : (-(1 / 2 : ℝ) * (1 * Real.exp (-1 * 1) * (1 - Real.exp (-1 * 1)) +
          1 * Real.exp (-1 * 1) * (1 - Real.exp (-1 * 1)))) /
        (1 + -(1 / 2 : ℝ) * (1 - Real.exp (-1 * 1)) * (1 - Real.exp (-1 * 1))) =
      -((1 / 2 : ℝ) * (1 * Real.exp (-1 * 1) * (1 - Real.exp (-1 * 1)) +
          1 * Real.exp (-1 * 1) * (1 - Real.exp (-1 * 1))) /
        (1 + -(1 / 2 : ℝ) * (1 - Real.exp (-1 * 1)) * (1 - Real.exp (-1 * 1)))) := by ring
    linarith
  have hst_fail : ¬ StochOrderLe M.seriesIndepLaw M.seriesLaw := fun hst ↦ by
    have h1 := stochOrderLe_iff.mp hst 1
    rw [hIndep_eq, survivalFun_expMeasure_of_nonneg two_pos zero_le_one,
      gumbelIIModel_seriesLaw_survivalFun (α := -(1 / 2)) (by norm_num) one_pos one_pos
        zero_le_one, gumbelIIBivSurvival_apply] at h1
    have he1 : 0 < Real.exp (-1) := Real.exp_pos _
    have he_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have he2 : Real.exp (-2 : ℝ) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2' : Real.exp (-1 * 1 - 1 * 1) = Real.exp (-2 : ℝ) := by congr 1; ring
    rw [show -(2 : ℝ) * 1 = -2 by ring, he2', he2] at h1
    have hgap : 0 < Real.exp (-1) * Real.exp (-1) * ((1 - Real.exp (-1)) * (1 - Real.exp (-1))) :=
      mul_pos (mul_pos he1 he1) (mul_pos (sub_pos.mpr he_lt) (sub_pos.mpr he_lt))
    simp only [mul_one] at h1
    linarith
  have hmrl_fail : ¬ MrlOrderLe M.seriesIndepLaw M.seriesLaw := by
    rw [hIndep_eq]
    have hD0 : survivalFun M.seriesLaw 0 = 1 := by
      rw [gumbelIIModel_seriesLaw_survivalFun (α := -(1 / 2)) (by norm_num) one_pos one_pos le_rfl]
      norm_num
    have hIntD := (integrable_id_seriesLaw M 0 (integrable_id_expMeasure one_pos)).1
    have he_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    refine not_mrlOrderLe_at_zero_of_gap two_pos
      (c := Real.exp (-4) * ((1 / 2) * (1 - Real.exp (-1)) ^ 2))
      (mul_pos (Real.exp_pos _) (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr he_lt))))
      M.seriesLaw_Iio_zero hD0 (fun t ↦ by
        rw [← hIndep_eq]; exact stochOrderLe_iff.mp hord.2.1 t) hIntD fun u hu ↦ ?_
    have hu0 : 0 ≤ u := zero_le_one.trans hu.1.le
    rw [survivalFun_expMeasure_of_nonneg two_pos hu0,
      gumbelIIModel_seriesLaw_survivalFun (α := -(1 / 2)) (by norm_num) one_pos one_pos hu0,
      gumbelIIBivSurvival_apply]
    have he_2u : Real.exp (-1 * u - 1 * u) = Real.exp (-2 * u) := by congr 1; ring
    rw [he_2u]
    have hdiff : Real.exp (-2 * u) - (1 + -(1 / 2 : ℝ) * (1 - Real.exp (-1 * u)) *
        (1 - Real.exp (-1 * u))) * Real.exp (-2 * u) =
        Real.exp (-2 * u) * ((1 / 2 : ℝ) * (1 - Real.exp (-u)) ^ 2) := by
      simp only [neg_one_mul]; ring
    rw [hdiff]
    have he1 : Real.exp (-4 : ℝ) ≤ Real.exp (-2 * u) := Real.exp_le_exp.mpr (by linarith [hu.2])
    have he2 : 1 - Real.exp (-1 : ℝ) ≤ 1 - Real.exp (-u) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by linarith [hu.1])) 1
    have he_nn : 0 ≤ 1 - Real.exp (-1 : ℝ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    have hsq : (1 / 2 : ℝ) * (1 - Real.exp (-1)) ^ 2 ≤ (1 / 2 : ℝ) * (1 - Real.exp (-u)) ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) he2) (by norm_num)
    exact mul_le_mul he1 hsq (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.exp_pos _).le
  exact ⟨hord.1, hlt, hst_fail, hmrl_fail⟩

end Section4Discrepancy

/-! ### 5. Cross-Family Table 1 Synthesis Benchmark (`main.tex` lines 590–676) -/

section Table1Synthesis

/-- **Cross-family Table 1 synthesis benchmark**: simultaneous non-vacuous instantiation on
exponential marginals (`expMeasure 1`) of all twelve copula families (`C_1`, `C_2`, `C_3`, `C_4`,
`C_5`, `C_6`, `C_7`, `C_8`, `C_9`, `C_{10}`, `C_{11}`, Linear Spearman), verifying the exact
Table 1 and Section 4 system-level stochastic orders in Lean under standard Lean axioms. -/
theorem table1_synthesis_benchmark :
    ∃ (M_ind M_fgm M_fk M_cl_par M_cl_ser M_gh M_gb M_nt M_mo M_amh M_fh M_rl M_ls :
        DependentComponentModel 2),
      (∀ i, M_ind.marginal i = expMeasure 1) ∧ (∀ i, M_fgm.marginal i = expMeasure 1) ∧
      (∀ i, M_fk.marginal i = expMeasure 1) ∧ (∀ i, M_cl_par.marginal i = expMeasure 1) ∧
      (∀ i, M_cl_ser.marginal i = expMeasure 1) ∧ (∀ i, M_gh.marginal i = expMeasure 1) ∧
      (∀ i, M_gb.marginal i = expMeasure 1) ∧ (∀ i, M_nt.marginal i = expMeasure 1) ∧
      (∀ i, M_mo.marginal i = expMeasure 1) ∧ (∀ i, M_amh.marginal i = expMeasure 1) ∧
      (∀ i, M_fh.marginal i = expMeasure 1) ∧ (∀ i, M_rl.marginal i = expMeasure 1) ∧
      (∀ i, M_ls.marginal i = expMeasure 1) ∧
      M_ind.copula = MultivariateCopula.indep 2 ∧
      M_fgm.copula = MultivariateCopula.fgm (1 / 2) (by norm_num) ∧
      M_fk.copula = MultivariateCopula.equivBivariate.symm
        (fischerKockCopula (1 / 2) 2 (by norm_num) (by norm_num)) ∧
      M_cl_par.copula = claytonMultivariate 2 1 one_pos ∧
      M_cl_ser.copula = (claytonMultivariate 2 1 one_pos).survival ∧
      M_gh.copula = (MultivariateCopula.equivBivariate.symm
        (gumbelHougaardCopula 2 (by norm_num))).survival ∧
      M_gb.copula = (MultivariateCopula.equivBivariate.symm
        (gumbelBarnettExt (1 / 2) (by norm_num) (by norm_num))).survival ∧
      M_nt.copula = MultivariateCopula.equivBivariate.symm
        (nelsenTenCopula (1 / 2) (by norm_num) (by norm_num)) ∧
      M_mo.copula = MultivariateCopula.equivBivariate.symm
        (marshallOlkinCopula (1 / 2) (1 / 3) (by norm_num) (by norm_num)) ∧
      M_amh.copula = MultivariateCopula.equivBivariate.symm
        (Copula.aliMikhailHaq (-(1 / 2)) (by norm_num)) ∧
      M_fh.copula = fischerHinzmannOneCopula 2 ⟨1 / 2, by norm_num, by norm_num⟩ ∧
      M_rl.copula = rodriguezLallenaCopula 2 1 (by norm_num) (fun _ ↦ 2) (fun _ ↦ 2)
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) ∧
      M_ls.copula = MultivariateCopula.equivBivariate.symm
        (linearSpearmanCopula (1 / 2) (by norm_num)) ∧
      M_ind.seriesLaw = M_ind.seriesIndepLaw ∧
      (HazardRateLe M_fgm.seriesIndepLaw M_fgm.seriesLaw ∧
        MrlOrderLe M_fgm.seriesIndepLaw M_fgm.seriesLaw) ∧
      RevHazardRateLe M_fk.parallelLaw M_fk.parallelIndepLaw ∧
      (RevHazardRateLe M_cl_par.parallelLaw M_cl_par.parallelIndepLaw ∧
        HazardRateLe M_cl_ser.seriesIndepLaw M_cl_ser.seriesLaw) ∧
      (HazardRateLe M_gh.seriesIndepLaw M_gh.seriesLaw ∧
        StochOrderLe M_gh.seriesIndepLaw M_gh.seriesLaw ∧
        MrlOrderLe M_gh.seriesIndepLaw M_gh.seriesLaw) ∧
      (HazardRateLe M_gb.seriesLaw M_gb.seriesIndepLaw ∧
        StochOrderLe M_gb.seriesLaw M_gb.seriesIndepLaw ∧
        MrlOrderLe M_gb.seriesLaw M_gb.seriesIndepLaw) ∧
      (RevHazardRateLe M_nt.parallelIndepLaw M_nt.parallelLaw ∧
        HazardRateLe M_nt.seriesLaw M_nt.seriesIndepLaw) ∧
      RevHazardRateLe M_mo.parallelLaw M_mo.parallelIndepLaw ∧
      HazardRateLe M_amh.seriesIndepLaw M_amh.seriesLaw ∧
      HazardRateLe M_fh.seriesIndepLaw M_fh.seriesLaw ∧
      (¬ MonotoneOn M_rl.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M_rl.marginal i) t}) ∧
      RevHazardRateLe M_ls.parallelLaw M_ls.parallelIndepLaw := by
  have hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hsupp : expMeasure (1 : ℝ) (Set.Iio 0) = 0 := expMeasure_Iio_eq_zero 1
  let M_ind : DependentComponentModel 2 :=
    ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp, MultivariateCopula.indep 2⟩
  let M_fgm := gumbelIIModel (1 / 2) 1 1 (by norm_num) one_pos one_pos
  let M_fk : DependentComponentModel 2 :=
    ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
      MultivariateCopula.equivBivariate.symm
        (fischerKockCopula (1 / 2) 2 (by norm_num) (by norm_num))⟩
  let M_cl_par : DependentComponentModel 2 :=
    ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp, claytonMultivariate 2 1 one_pos⟩
  let M_cl_ser : DependentComponentModel 2 :=
    ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
      (claytonMultivariate 2 1 one_pos).survival⟩
  let M_gh := section4GumbelIIIModel 2 1 1 (by norm_num) one_pos one_pos
  let M_gb := section4GumbelIModel 1 1 (1 / 2) one_pos one_pos (by norm_num) (by norm_num)
  let M_nt : DependentComponentModel 2 :=
    ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
      MultivariateCopula.equivBivariate.symm
        (nelsenTenCopula (1 / 2) (by norm_num) (by norm_num))⟩
  let M_mo : DependentComponentModel 2 :=
    ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
      MultivariateCopula.equivBivariate.symm
        (marshallOlkinCopula (1 / 2) (1 / 3) (by norm_num) (by norm_num))⟩
  let M_amh : DependentComponentModel 2 :=
    ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
      MultivariateCopula.equivBivariate.symm (Copula.aliMikhailHaq (-(1 / 2)) (by norm_num))⟩
  let M_fh : DependentComponentModel 2 :=
    ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
      fischerHinzmannOneCopula 2 ⟨1 / 2, by norm_num, by norm_num⟩⟩
  let M_rl : DependentComponentModel 2 :=
    ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
      rodriguezLallenaCopula 2 1 (by norm_num) (fun _ ↦ 2) (fun _ ↦ 2)
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)⟩
  let M_ls : DependentComponentModel 2 :=
    ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
      MultivariateCopula.equivBivariate.symm (linearSpearmanCopula (1 / 2) (by norm_num))⟩
  have hfgm_marg : ∀ i, M_fgm.marginal i = expMeasure 1 := fun i ↦ by fin_cases i <;> rfl
  have hgh_marg : ∀ i, M_gh.marginal i = expMeasure 1 := fun i ↦ by fin_cases i <;> rfl
  have hgb_marg : ∀ i, M_gb.marginal i = expMeasure 1 := fun i ↦ by fin_cases i <;> rfl
  have hgb_cop : M_gb.copula = (MultivariateCopula.equivBivariate.symm
      (gumbelBarnettExt (1 / 2) (by norm_num) (by norm_num))).survival := by
    simp only [M_gb, section4GumbelIModel, mul_one, div_one]
  have hfgm := gumbelIIModel_series_orderings_nonneg (α := 1 / 2) (by norm_num) one_pos one_pos
  have hgh := section4GumbelIIIModel_series_orderings (α := 2) (by norm_num) one_pos one_pos
  have hgb := section4GumbelIModel_series_orderings (lam1 := 1) (lam2 := 1) (lam12 := 1 / 2)
    one_pos one_pos (by norm_num) (by norm_num)
  have hrl_not_mono : ¬ MonotoneOn M_rl.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M_rl.marginal i) t} := fun hmono ↦ by
    let t2 : ℝ := Real.log (3 / 2); let t3 : ℝ := Real.log 3
    have ht2 : 0 ≤ t2 := Real.log_nonneg (by norm_num)
    have ht23 : t2 ≤ t3 := Real.log_le_log (by norm_num) (by norm_num)
    have hcdf (t x : ℝ) (ht : 0 ≤ t) (hx : Real.exp (-t) = x) :
        cdf (expMeasure 1) t = 1 - x := by
      have hs := survivalFun_expMeasure_of_nonneg one_pos ht
      rw [survivalFun_def, neg_one_mul, hx] at hs; linarith
    have hc2 : cdf (expMeasure 1) t2 = 1 / 3 := by
      rw [hcdf t2 (2 / 3) ht2 (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)]
      norm_num
    have hc3 : cdf (expMeasure 1) t3 = 2 / 3 := by
      rw [hcdf t3 (1 / 3) (ht2.trans ht23)
        (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)]; norm_num
    have hp2 : 0 < ∏ i : Fin 2, cdf (M_rl.marginal i) t2 := by simp [M_rl, hc2]
    have hp3 : 0 < ∏ i : Fin 2, cdf (M_rl.marginal i) t3 := by simp [M_rl, hc3]
    have hle := hmono ⟨ht2, hp2⟩ ⟨ht2.trans ht23, hp3⟩ ht23
    rw [DependentComponentModel.parallelCopulaRatio_apply,
      DependentComponentModel.parallelCopulaRatio_apply] at hle
    simp only [M_rl, rodriguezLallenaCopula_apply, coe_cdfUnit, Fin.prod_univ_two, hc2, hc3] at hle
    norm_num at hle
  refine ⟨M_ind, M_fgm, M_fk, M_cl_par, M_cl_ser, M_gh, M_gb, M_nt, M_mo, M_amh, M_fh, M_rl, M_ls,
    fun _ ↦ rfl, hfgm_marg, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hgh_marg, hgb_marg,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, hgb_cop, rfl, rfl, rfl, rfl, rfl, rfl,
    indep_seriesLaw_eq M_ind rfl, ⟨hfgm.1, hfgm.2.2⟩,
    (theorem_3_3_i_biv_nonneg M_fk (by norm_num) (by norm_num) (by norm_num) rfl).1,
    ⟨(clayton_parallelCopulaRatio_antitoneOn M_cl_par one_pos rfl).2.1,
      (clayton_seriesSurvivalCopulaRatio_monotoneOn M_cl_ser one_pos rfl).2.1⟩,
    ⟨hgh.1, hgh.2.1, hgh.2.2.1⟩, ⟨hgb.1, hgb.2.1, hgb.2.2.1⟩,
    ⟨(theorem_3_6_1_nelsenTen_parallel M_nt (by norm_num) (by norm_num) rfl).2.1,
      (theorem_3_6_1_nelsenTen_series M_nt (by norm_num) (by norm_num) rfl).2.1⟩,
    (theorem_3_7_marshallOlkin_parallel M_mo (by norm_num) (by norm_num) rfl).1,
    (theorem_3_8_amh_pos M_amh (α := 1 / 2) (by norm_num) (by norm_num) rfl).2.1,
    (theorem_3_9_fischerHinzmannOne M_fh ⟨1 / 2, by norm_num, by norm_num⟩ rfl).2.2.2.1,
    hrl_not_mono,
    (theorem_3_11_i_nonneg M_ls (θ := 1 / 2) (by norm_num) (by norm_num) rfl).2.1⟩

end Table1Synthesis

end Papers.arxiv_2503_21286
