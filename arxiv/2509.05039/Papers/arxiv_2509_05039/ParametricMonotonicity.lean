module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Christian Rohde, "Numerical
   approximations to statistical conservation laws for scalar hyperbolic equations",
   arXiv:2509.05039, https://arxiv.org/abs/2509.05039. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ParabolicPositivity
public import PaperLib.Analysis.PDE.ViscousBurgers
public import PaperLib.Probability.Cdf.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.Cdf.Density
public import TauCeti.Probability.Density

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace

/-!
# Parametric Monotonicity and Case I Separable Viscous Burgers

Formalization of Section 5 intro (, lines 532–543) and Section 5.1
(, lines 545–614) of Qian Huang and Christian Rohde, *Numerical
approximations to statistical conservation laws for scalar hyperbolic equations*
(`arXiv:2509.05039`, `SPP_scalar.tex`).

## Errata handled

*  (line 541) and  (line 588) omit `ε > 0`
  present in  (line 160); restored here with
  `condExp_analytic_unclosed_missing_eps_witness`.
*  (line 550) states global `∂_ξ u₀ ≢ 0`, whereas line 560 requires
  pointwise-in-`ξ` `∀ ξ, ∂_ξ u₀(·, ξ) ≢ 0` (disproved by
  `monotonicity_global_nonvanishing_counterexample`); lines 556–558 also write `w = exp(M*t) u_ξ`
  with `+(g''(u) · ∇u + M) w` instead of `w = exp(-M*t) u_ξ` (or `-M`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05039

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Laplacian ENNReal RealInnerProductSpace

/-! ### 1. Analytic CDF, PDF, and unclosed drift (`eq:F_anal`, `eq:f_anal`, `eq:unc_anal`) -/

section ParametricDistribution

/-- The range of a continuous strictly increasing map `ℝ → ℝ` is open. -/
lemma isOpen_range_of_continuous_strictMono {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_mono : StrictMono u) : IsOpen (Set.range u) := by
  rw [Metric.isOpen_iff]; rintro _ ⟨x, rfl⟩
  refine ⟨min (u x - u (x - 1)) (u (x + 1) - u x), lt_min (sub_pos.mpr (hu_mono (by linarith)))
    (sub_pos.mpr (hu_mono (by linarith))), fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (by linarith : x - 1 ≤ x + 1) hu_cont.continuousOn
    (⟨by linarith [hy.1, min_le_left (u x - u (x - 1)) (u (x + 1) - u x)],
      by linarith [hy.2, min_le_right (u x - u (x - 1)) (u (x + 1) - u x)]⟩ :
        y ∈ Icc (u (x - 1)) (u (x + 1)))
  exact ⟨z, hz⟩

/-- The range of a continuous strictly decreasing map `ℝ → ℝ` is open. -/
lemma isOpen_range_of_continuous_strictAnti {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_anti : StrictAnti u) : IsOpen (Set.range u) := by
  have hneg : Set.range u = Neg.neg ⁻¹' Set.range (fun x ↦ -u x) := by
    ext v; simp [neg_eq_iff_eq_neg, eq_comm]
  exact hneg ▸
    (isOpen_range_of_continuous_strictMono hu_cont.neg hu_anti.neg).preimage continuous_neg

private lemma continuousAt_invFun_of_continuous_strictMono {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_mono : StrictMono u) {v : ℝ} (hv : v ∈ Set.range u) :
    ContinuousAt (Function.invFun u) v := by
  refine ContinuousWithinAt.continuousAt ?_
    ((isOpen_range_of_continuous_strictMono hu_cont hu_mono).mem_nhds hv)
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  let ξ₀ := Function.invFun u v; have hξ₀ : u ξ₀ = v := Function.invFun_eq hv
  refine ⟨min (v - u (ξ₀ - ε)) (u (ξ₀ + ε) - v),
    lt_min (sub_pos.mpr (hξ₀ ▸ hu_mono (by linarith)))
      (sub_pos.mpr (hξ₀ ▸ hu_mono (by linarith))), fun y hy_mem hy_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy_dist ⊢
  have h1 : u (ξ₀ - ε) < u (Function.invFun u y) := by
    rw [Function.invFun_eq hy_mem]; linarith [hy_dist.1, min_le_left (v - u (ξ₀ - ε))
      (u (ξ₀ + ε) - v)]
  have h2 : u (Function.invFun u y) < u (ξ₀ + ε) := by
    rw [Function.invFun_eq hy_mem]; linarith [hy_dist.2, min_le_right (v - u (ξ₀ - ε))
      (u (ξ₀ + ε) - v)]
  rw [hu_mono.lt_iff_lt] at h1 h2; exact ⟨by linarith, by linarith⟩

private lemma invFun_neg_eq {u : ℝ → ℝ} (hu_inj : Function.Injective u) (v : ℝ) :
    Function.invFun u v = Function.invFun (fun x ↦ -u x) (-v) := by
  by_cases hv : v ∈ Set.range u
  · obtain ⟨x, rfl⟩ := hv
    rw [Function.leftInverse_invFun hu_inj x,
      Function.leftInverse_invFun (fun _ _ h ↦ hu_inj (neg_inj.mp h)) x]
  · have hnv : ¬ ∃ x, -u x = -v := fun ⟨x, hx⟩ ↦ hv ⟨x, neg_inj.mp hx⟩
    have hv' : ¬ ∃ x, u x = v := hv
    simp only [Function.invFun, hv', hnv, dite_false]

/-- Borel measurability of `Function.invFun u` for continuous strictly increasing `u : ℝ → ℝ`. -/
lemma measurable_invFun_of_continuous_strictMono {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_mono : StrictMono u) : Measurable (Function.invFun u) := by
  change @Measurable ℝ ℝ Real.measurableSpace (borel ℝ) (Function.invFun u)
  rw [borel_eq_generateFrom_Iic ℝ]; refine measurable_generateFrom ?_; rintro _ ⟨a, rfl⟩
  have hr : MeasurableSet (Set.range u) :=
    (isOpen_range_of_continuous_strictMono hu_cont hu_mono).measurableSet
  have heq : Function.invFun u ⁻¹' Iic a =
      (Set.range u ∩ Iic (u a)) ∪ (if Classical.arbitrary ℝ ≤ a then (Set.range u)ᶜ else ∅) := by
    ext y; by_cases hy : y ∈ Set.range u
    · have hle : Function.invFun u y ≤ a ↔ y ≤ u a := by
        rw [← hu_mono.le_iff_le, Function.invFun_eq hy]
      by_cases h0 : Classical.arbitrary ℝ ≤ a <;> simp [hy, hle, h0]
    · have h1 : ¬ ∃ x, u x = y := hy
      by_cases h0 : Classical.arbitrary ℝ ≤ a <;> simp [Function.invFun, h1, hy, h0]
  rw [heq]; refine (hr.inter measurableSet_Iic).union ?_; split_ifs <;> simp [hr]

/-- Borel measurability of `Function.invFun u` for continuous strictly decreasing `u : ℝ → ℝ`. -/
lemma measurable_invFun_of_continuous_strictAnti {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_anti : StrictAnti u) : Measurable (Function.invFun u) := by
  rw [show Function.invFun u = fun v ↦ Function.invFun (fun x ↦ -u x) (-v) from
    funext (invFun_neg_eq hu_anti.injective)]
  exact (measurable_invFun_of_continuous_strictMono hu_cont.neg hu_anti.neg).comp measurable_neg

private lemma cdf_map_eq_setIntegral_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} {p : ℝ → ℝ} (hp_meas : AEMeasurable p volume)
    (hp_nn : 0 ≤ᵐ[volume] p)
    (hξ : HasLaw ξ (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) P) (x : ℝ) :
    cdf (P.map ξ) x = ∫ z in Iic x, p z := by
  rw [cdf_eq_real, hξ.map_eq]
  exact TauCeti.Probability.measureReal_withDensity_ofReal (ae_restrict_of_ae hp_nn)
    measurableSet_Iic hp_meas.restrict

/-- **Analytic CDF representation** for strictly increasing `u`. -/
theorem cdf_analytic_of_strictMono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} {p : ℝ → ℝ} (hp_meas : AEMeasurable p volume)
    (hp_nn : 0 ≤ᵐ[volume] p)
    (hξ : HasLaw ξ (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) P)
    {u : ℝ → ℝ} (hu_mono : StrictMono u) {v : ℝ} (hv : v ∈ Set.range u) :
    P.real {ω | u (ξ ω) ≤ v} = cdf (P.map ξ) (Function.invFun u v) ∧
      cdf (P.map ξ) (Function.invFun u v) = ∫ z in Iic (Function.invFun u v), p z := by
  have hset : {ω | u (ξ ω) ≤ v} = ξ ⁻¹' Iic (Function.invFun u v) := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_Iic]
    exact ⟨fun h ↦ hu_mono.le_iff_le.mp (h.trans_eq (Function.invFun_eq hv).symm),
      fun h ↦ (hu_mono.le_iff_le.mpr h).trans_eq (Function.invFun_eq hv)⟩
  have h1 : P.real (ξ ⁻¹' Iic (Function.invFun u v)) = cdf (P.map ξ) (Function.invFun u v) := by
    rw [cdf_eq_real, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hξ.aemeasurable measurableSet_Iic]
  rw [hset]; exact ⟨h1, cdf_map_eq_setIntegral_Iic hp_meas hp_nn hξ _⟩

/-- **Analytic CDF representation** for strictly decreasing `u`. -/
theorem cdf_analytic_of_strictAnti {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} {p : ℝ → ℝ} (hp_meas : AEMeasurable p volume)
    (hp_nn : 0 ≤ᵐ[volume] p)
    (hξ : HasLaw ξ (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) P)
    {u : ℝ → ℝ} (hu_anti : StrictAnti u) {v : ℝ} (hv : v ∈ Set.range u) :
    P.real {ω | u (ξ ω) ≤ v} = 1 - cdf (P.map ξ) (Function.invFun u v) ∧
      1 - cdf (P.map ξ) (Function.invFun u v) = 1 - ∫ z in Iic (Function.invFun u v), p z := by
  let x := Function.invFun u v
  have hset : {ω | u (ξ ω) ≤ v} = ξ ⁻¹' Ici x := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_Ici]
    exact ⟨fun h ↦ hu_anti.le_iff_ge.mp (h.trans_eq (Function.invFun_eq hv).symm),
      fun h ↦ (hu_anti.le_iff_ge.mpr h).trans_eq (Function.invFun_eq hv)⟩
  have hmap_ic : (P.map ξ).real (Iic x) = (P.map ξ).real (Iio x) := by
    rw [hξ.map_eq, TauCeti.Probability.measureReal_withDensity_ofReal (ae_restrict_of_ae hp_nn)
        measurableSet_Iic hp_meas.restrict,
      TauCeti.Probability.measureReal_withDensity_ofReal (ae_restrict_of_ae hp_nn)
        measurableSet_Iio hp_meas.restrict]
    exact setIntegral_congr_set Iio_ae_eq_Iic.symm
  have hcompl : (P.map ξ).real (Ici x) = 1 - (P.map ξ).real (Iio x) := by
    have hadd : (P.map ξ) (Iio x) + (P.map ξ) (Ici x) = 1 := by
      have hu : (P.map ξ) univ = 1 := by
        rw [Measure.map_apply_of_aemeasurable hξ.aemeasurable .univ, preimage_univ, measure_univ]
      rw [← hu, show Ici x = (Iio x)ᶜ from by ext z; simp]
      exact measure_add_measure_compl measurableSet_Iio
    have hr := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (hadd ▸ le_self_add))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hadd ▸ le_add_self)), ENNReal.toReal_one] at hr
    change (P.map ξ).real (Iio x) + (P.map ξ).real (Ici x) = 1 at hr; linarith
  have hcdf : P.real {ω | u (ξ ω) ≤ v} = 1 - cdf (P.map ξ) x := by
    rw [hset, Measure.real_def,
      ← Measure.map_apply_of_aemeasurable hξ.aemeasurable measurableSet_Ici,
      ← Measure.real_def, hcompl, ← hmap_ic, ← cdf_eq_real]
  exact ⟨hcdf, by rw [cdf_map_eq_setIntegral_Iic hp_meas hp_nn hξ x]⟩

/-- **Analytic PDF representation** for strictly increasing `u`. -/
theorem hasDerivAt_cdf_analytic_of_strictMono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} {p : ℝ → ℝ} (hp_meas : AEMeasurable p volume)
    (hp_nn : 0 ≤ᵐ[volume] p)
    (hξ : HasLaw ξ (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) P)
    {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_mono : StrictMono u)
    {v u' : ℝ} (hv : v ∈ Set.range u) (hp_cont : ContinuousAt p (Function.invFun u v))
    (hu_deriv : HasDerivAt u u' (Function.invFun u v)) (hu' : u' ≠ 0) :
    HasDerivAt (fun w ↦ P.real {ω | u (ξ ω) ≤ w}) (p (Function.invFun u v) / |u'|) v := by
  have hopen := isOpen_range_of_continuous_strictMono hu_cont hu_mono
  have hinv_d := hu_deriv.of_local_left_inverse
    (continuousAt_invFun_of_continuous_strictMono hu_cont hu_mono hv) hu'
    (Filter.Eventually.mono (hopen.mem_nhds hv) fun _ hy ↦ Function.invFun_eq hy)
  have hcdf_d :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hξ.map_eq hp_meas hp_nn hp_cont
  have hu'_pos : 0 < u' :=
    lt_of_le_of_ne (hu_deriv.deriv ▸ hu_mono.monotone.deriv_nonneg) hu'.symm
  rw [abs_of_pos hu'_pos, div_eq_mul_inv]
  exact (hcdf_d.comp v hinv_d).congr_of_eventuallyEq (Filter.Eventually.mono (hopen.mem_nhds hv)
    fun _ hy ↦ (cdf_analytic_of_strictMono hp_meas hp_nn hξ hu_mono hy).1)

/-- **Analytic PDF representation** for strictly decreasing `u`. -/
theorem hasDerivAt_cdf_analytic_of_strictAnti {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} {p : ℝ → ℝ} (hp_meas : AEMeasurable p volume)
    (hp_nn : 0 ≤ᵐ[volume] p)
    (hξ : HasLaw ξ (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) P)
    {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_anti : StrictAnti u)
    {v u' : ℝ} (hv : v ∈ Set.range u) (hp_cont : ContinuousAt p (Function.invFun u v))
    (hu_deriv : HasDerivAt u u' (Function.invFun u v)) (hu' : u' ≠ 0) :
    HasDerivAt (fun w ↦ P.real {ω | u (ξ ω) ≤ w}) (p (Function.invFun u v) / |u'|) v := by
  have hnv : -v ∈ Set.range (fun x ↦ -u x) := by obtain ⟨x, rfl⟩ := hv; exact ⟨x, rfl⟩
  have hinv_cont : ContinuousAt (Function.invFun u) v := by
    rw [show Function.invFun u = fun y ↦ Function.invFun (fun x ↦ -u x) (-y) from
      funext (invFun_neg_eq hu_anti.injective)]
    exact (continuousAt_invFun_of_continuous_strictMono hu_cont.neg hu_anti.neg hnv).comp
      continuous_neg.continuousAt
  have hopen := isOpen_range_of_continuous_strictAnti hu_cont hu_anti
  have hinv_d := hu_deriv.of_local_left_inverse hinv_cont hu'
    (Filter.Eventually.mono (hopen.mem_nhds hv) fun _ hy ↦ Function.invFun_eq hy)
  have hcdf_d :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hξ.map_eq hp_meas hp_nn hp_cont
  have hu'_neg : u' < 0 := lt_of_le_of_ne
    (by have h := hu_deriv.neg.deriv ▸ hu_anti.neg.monotone.deriv_nonneg; linarith) hu'
  rw [abs_of_neg hu'_neg]
  refine ((hasDerivAt_const v 1).fun_sub (hcdf_d.comp v hinv_d)).congr_of_eventuallyEq
    (Filter.Eventually.mono (hopen.mem_nhds hv) fun _ hy ↦
      (cdf_analytic_of_strictAnti hp_meas hp_nn hξ hu_anti hy).1) |>.congr_deriv ?_
  rw [zero_sub, div_neg, div_eq_mul_inv, neg_mul_eq_mul_neg, neg_inv]

private lemma condExp_analytic_unclosed_eq_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξm : Measurable ξ) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_inj : Function.Injective u)
    (hinv_m : Measurable (Function.invFun u)) {ε : ℝ} {lap : ℝ → ℝ} (hlap_meas : Measurable lap)
    (hlap_int : Integrable (fun ω ↦ ε * lap (ξ ω)) P) :
    P[fun ω ↦ ε * lap (ξ ω) | MeasurableSpace.comap (fun ω ↦ u (ξ ω)) inferInstance] =
      fun ω ↦ ε * lap (ξ ω) := by
  have hξ_m : Measurable[MeasurableSpace.comap (fun ω ↦ u (ξ ω)) inferInstance] ξ := by
    intro s hs; refine ⟨Function.invFun u ⁻¹' s, hinv_m hs, ?_⟩
    ext ω; simp [Function.leftInverse_invFun hu_inj (ξ ω)]
  exact condExp_of_stronglyMeasurable (hu_cont.measurable.comp hξm).comap_le
    ((measurable_const.mul hlap_meas).comp hξ_m).stronglyMeasurable hlap_int

/-- **Unclosed conditional drift collapse** for strictly increasing `u`. -/
theorem condExp_analytic_unclosed_eq_of_strictMono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξm : Measurable ξ) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_mono : StrictMono u) {ε : ℝ} {lap : ℝ → ℝ}
    (hlap_meas : Measurable lap) (hlap_int : Integrable (fun ω ↦ ε * lap (ξ ω)) P) :
    P[fun ω ↦ ε * lap (ξ ω) | MeasurableSpace.comap (fun ω ↦ u (ξ ω)) inferInstance] =
      fun ω ↦ ε * lap (ξ ω) :=
  condExp_analytic_unclosed_eq_aux hξm hu_cont hu_mono.injective
    (measurable_invFun_of_continuous_strictMono hu_cont hu_mono) hlap_meas hlap_int

/-- **Unclosed conditional drift collapse** for strictly decreasing `u`. -/
theorem condExp_analytic_unclosed_eq_of_strictAnti {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξm : Measurable ξ) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_anti : StrictAnti u) {ε : ℝ} {lap : ℝ → ℝ}
    (hlap_meas : Measurable lap) (hlap_int : Integrable (fun ω ↦ ε * lap (ξ ω)) P) :
    P[fun ω ↦ ε * lap (ξ ω) | MeasurableSpace.comap (fun ω ↦ u (ξ ω)) inferInstance] =
      fun ω ↦ ε * lap (ξ ω) :=
  condExp_analytic_unclosed_eq_aux hξm hu_cont hu_anti.injective
    (measurable_invFun_of_continuous_strictAnti hu_cont hu_anti) hlap_meas hlap_int

/-- **Weak/set-integral identity for the unclosed term**. -/
theorem setIntegral_analytic_unclosed_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {p : ℝ → ℝ} (hp_meas : AEMeasurable p volume)
    (hp_nn : 0 ≤ᵐ[volume] p)
    (hξ : HasLaw ξ (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) P)
    {u u' : ℝ → ℝ} (hu_inj : Function.Injective u) (hu_cont : Continuous u)
    (hu_deriv : ∀ z, HasDerivAt u (u' z) z) (hu' : ∀ z, u' z ≠ 0)
    {ε : ℝ} {lap : ℝ → ℝ} (hlap_meas : Measurable lap) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ ω in (fun ω ↦ u (ξ ω)) ⁻¹' S, ε * lap (ξ ω) ∂P =
      ∫ v in S ∩ Set.range u,
        (ε * lap (Function.invFun u v)) *
          (p (Function.invFun u v) / |u' (Function.invFun u v)|) := by
  have huS : MeasurableSet (u ⁻¹' S) := hS.preimage hu_cont.measurable
  rw [show (fun ω ↦ u (ξ ω)) ⁻¹' S = ξ ⁻¹' (u ⁻¹' S) from rfl,
    ← setIntegral_map (f := fun z ↦ ε * lap z) huS
      (measurable_const.mul hlap_meas).aestronglyMeasurable hξ.aemeasurable,
    hξ.map_eq, restrict_withDensity huS,
    TauCeti.Probability.integral_withDensity_ofReal hp_meas.restrict (ae_restrict_of_ae hp_nn),
    ← Set.image_preimage_eq_inter_range (f := u) (t := S),
    integral_image_eq_integral_abs_deriv_smul huS (fun z _ ↦ (hu_deriv z).hasDerivWithinAt)
      hu_inj.injOn]
  refine setIntegral_congr_fun huS fun z _ ↦ ?_
  rw [smul_eq_mul, Function.leftInverse_invFun hu_inj z, div_eq_mul_inv]
  have hne : |u' z| ≠ 0 := abs_ne_zero.mpr (hu' z)
  calc p z * (ε * lap z) = p z * (ε * lap z) * (|u' z| * |u' z|⁻¹) := by
        rw [mul_inv_cancel₀ hne, mul_one]
    _ = |u' z| * (ε * lap z * (p z * |u' z|⁻¹)) := by ring

/-- **Erratum witness**: omitting `ε` fails whenever `ε ≠ 1`. -/
theorem condExp_analytic_unclosed_missing_eps_witness {ε : ℝ} (hε : ε ≠ 1) :
    let P : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let ξ : ℝ → ℝ := id; let u : ℝ → ℝ := id; let lap : ℝ → ℝ := fun _ ↦ 1
    P[fun ω ↦ ε * lap (ξ ω) | MeasurableSpace.comap (fun ω ↦ u (ξ ω)) inferInstance] 0 ≠
      lap (Function.invFun u (u (ξ 0))) := by
  intro P ξ u lap
  have hvol : volume (Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]
  have hP : IsProbabilityMeasure P := ⟨by simp [P, hvol]⟩
  have hint : Integrable (fun ω ↦ ε * lap (ξ ω)) P := by
    dsimp only [lap]; exact integrableOn_univ.mp (integrableOn_const (C := ε * 1)
      (hs := measure_ne_top P univ))
  have hce := @condExp_analytic_unclosed_eq_of_strictMono ℝ _ P hP ξ measurable_id u
    continuous_id strictMono_id ε lap measurable_const hint
  rw [hce]; simpa [ξ, u, lap] using hε

end ParametricDistribution

/-! ### 2. Parabolic Monotonicity Theorem -/

section ParabolicMonotonicity

private lemma laplacian_eq_sum_fderiv_single {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ f x = ∑ i : Fin d, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

/-- Equivalence between divergence of a state-dependent flux $\nabla_x \cdot (g \circ u)$ and
the directional derivative $\mathrm{D}u(x)(g'(u(x)))$. -/
theorem spatialDiv_comp_eq_fderiv_deriv {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hg : DifferentiableAt ℝ g (u x)) :
    ∑ i : Fin d, fderiv ℝ (fun y ↦ ⟪g (u y), EuclideanSpace.single i 1⟫) x
      (EuclideanSpace.single i 1) = fderiv ℝ u x (deriv g (u x)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hterm : ∀ i : Fin d, fderiv ℝ (fun y ↦ ⟪g (u y), EuclideanSpace.single i 1⟫) x
      (EuclideanSpace.single i 1) = ⟪b i, deriv g (u x)⟫ * fderiv ℝ u x (b i) := fun i ↦ by
    let φ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (b i)
    have hc := (φ.hasFDerivAt.comp (u x) hg.hasDerivAt.hasFDerivAt).comp x hu.hasFDerivAt
    have h1 : (fun y ↦ ⟪g (u y), EuclideanSpace.single i 1⟫) = (φ ∘ g) ∘ u := funext fun y ↦ by
      simp [φ, b, EuclideanSpace.basisFun_apply, real_inner_comm]
    rw [h1, hc.fderiv]; simp [φ, innerSL_apply_apply, b, EuclideanSpace.basisFun_apply, mul_comm]
  simp_rw [hterm]
  rw [show ∑ i : Fin d, ⟪b i, deriv g (u x)⟫ * fderiv ℝ u x (b i) =
      fderiv ℝ u x (∑ i : Fin d, ⟪b i, deriv g (u x)⟫ • b i) by
    rw [map_sum]; simp only [map_smul, smul_eq_mul], b.sum_repr' (deriv g (u x))]

private lemma hasDerivAt_fderiv_param {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} {ξ : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry fun η y ↦ u t y η) (ξ, x)) :
    HasDerivAt (fun η ↦ fderiv ℝ (fun y ↦ u t y η) x)
      (fderiv ℝ (fun y ↦ deriv (fun η ↦ u t y η) ξ) x) ξ := by
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := Function.uncurry fun η y ↦ u t y η
  have hu' : ContDiffAt ℝ (minSmoothness ℝ 2) F (ξ, x) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using hu
  have h0 := hasDerivAt_spatialFDeriv hu'
  obtain ⟨w, hw, hFw⟩ := hu.contDiffOn le_rfl (by simp)
  obtain ⟨w₀, hw₀_sub, hw₀_open, hx₀⟩ := mem_nhds_iff.mp hw
  have hnear : ∀ᶠ η in 𝓝 ξ, DifferentiableAt ℝ F (η, x) :=
    Filter.Eventually.mono ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hw₀_open.mem_nhds hx₀)) fun _ hη ↦ ((hFw.mono hw₀_sub).differentiableOn
        (by norm_num) _ hη).differentiableAt (hw₀_open.mem_nhds hη)
  rw [(hu.of_le one_le_two).deriv_parameterCurve_eventuallyEq_timeFDeriv.symm.fderiv_eq] at h0
  exact h0.congr_of_eventuallyEq (Filter.Eventually.mono hnear fun _ hη ↦ fderiv_timeSlice hη)

private lemma hasDerivAt_laplacian_param {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} {ξ : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry fun η y ↦ u t y η) (ξ, x)) :
    HasDerivAt (fun η ↦ Δ (fun y ↦ u t y η) x)
      (Δ (fun y ↦ deriv (fun η ↦ u t y η) ξ) x) ξ := by
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := Function.uncurry fun η y ↦ u t y η
  rw [show (fun η ↦ Δ (fun y ↦ u t y η) x) = fun η ↦ ∑ i : Fin d,
    fderiv ℝ (fderiv ℝ (fun y ↦ u t y η)) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) from funext fun η ↦ laplacian_eq_sum_fderiv_single _ x,
    laplacian_eq_sum_fderiv_single (fun y ↦ deriv (fun η ↦ u t y η) ξ) x]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ fderiv ℝ F p (0, ei)
  have hG_cd : ContDiffAt ℝ 2 G (ξ, x) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  obtain ⟨w, hw, hFw⟩ := hu.contDiffOn le_rfl (by simp)
  obtain ⟨w₀, hw₀_sub, hw₀_open, hx₀⟩ := mem_nhds_iff.mp hw
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hw₀_open.mem_nhds hx₀)
  have hcd2 : ∀ η ∈ U, ∀ y ∈ V, ContDiffAt ℝ 2 F (η, y) := fun η hη y hy ↦
    (((hFw.mono hw₀_sub) _ (hUV ⟨hη, hy⟩)).contDiffAt
      (hw₀_open.mem_nhds (hUV ⟨hη, hy⟩))).of_le (by norm_num)
  have hG_eq : ∀ η ∈ U, ∀ y ∈ V, G (η, y) = fderiv ℝ (fun y' ↦ u t y' η) y ei := fun η hη y hy ↦ by
    have hts := congrArg (· ei) (fderiv_timeSlice ((hcd2 η hη y hy).differentiableAt (by norm_num)))
    rw [spatialFDeriv_apply] at hts
    exact hts.symm
  have hleft : (fun η ↦ fderiv ℝ (fderiv ℝ (fun y' ↦ u t y' η)) x ei ei) =ᶠ[𝓝 ξ]
      fun η ↦ fderiv ℝ (fun y ↦ G (η, y)) x ei := by
    filter_upwards [hU] with η hη
    have hcd_η : ContDiffAt ℝ 2 (fun y' ↦ u t y' η) x :=
      (hcd2 η hη x (mem_of_mem_nhds hV)).comp x (contDiffAt_const.prodMk contDiffAt_id)
    have hfeq : (fun y ↦ fderiv ℝ (fun y' ↦ u t y' η) y ei) =ᶠ[𝓝 x] fun y ↦ G (η, y) :=
      Filter.Eventually.mono hV fun y hy ↦ (hG_eq η hη y hy).symm
    rw [hfeq.fderiv_eq.symm, (((hcd_η.fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const ei x)).fderiv]; simp
  have hG_dt := (hasDerivAt_fderiv_param (u := fun _ y η ↦ G (η, y)) (t := t) hG_cd).clm_apply
    (hasDerivAt_const ξ ei)
  have hderiv_G : (fun y ↦ deriv (fun η ↦ G (η, y)) ξ) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun y' ↦ deriv (fun η ↦ u t y' η) ξ) y ei := by
    filter_upwards [hV] with y hyV
    have heq_y : (fun η ↦ G (η, y)) =ᶠ[𝓝 ξ] fun η ↦ fderiv ℝ (fun y' ↦ u t y' η) y ei :=
      Filter.Eventually.mono hU fun η hη ↦ hG_eq η hη y hyV
    rw [heq_y.deriv_eq, ((hasDerivAt_fderiv_param (hcd2 ξ (mem_of_mem_nhds hU) y hyV)).clm_apply
      (hasDerivAt_const ξ ei)).deriv]; simp
  have hz_cd : ContDiffAt ℝ 2 (fun y ↦ deriv (fun η ↦ u t y η) ξ) x :=
    TauCeti.contDiffAt_deriv_slice_left (hu.of_le (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3))
  rw [hderiv_G.fderiv_eq, (((hz_cd.fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const ei x)).fderiv] at hG_dt
  simpa using hG_dt.congr_of_eventuallyEq hleft

/-- **Linearized viscous balance PDE**: differentiating
$\partial_t u - \varepsilon \Delta_x u + \mathrm{D}_x u(g'(u)) = 0$ with respect to `ξ`. -/
theorem linearized_balance_pde {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {ε t : ℝ} {x : EuclideanSpace ℝ (Fin d)} {ξ : ℝ}
    (hu_t : ContDiffAt ℝ 2 (Function.uncurry fun s η ↦ u s x η) (t, ξ))
    (hu_x : ContDiffAt ℝ 3 (Function.uncurry fun η y ↦ u t y η) (ξ, x))
    (hg : ContDiffAt ℝ 2 g (u t x ξ))
    (hpde : ∀ᶠ η in 𝓝 ξ, deriv (fun s ↦ u s x η) t - ε * Δ (fun y ↦ u t y η) x +
      fderiv ℝ (fun y ↦ u t y η) x (deriv g (u t x η)) = 0) :
    let z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ deriv (fun η ↦ u s y η) ξ
    deriv (fun s ↦ z s x) t - ε * Δ (z t) x + fderiv ℝ (z t) x (deriv g (u t x ξ)) +
      fderiv ℝ (fun y ↦ u t y ξ) x (deriv (deriv g) (u t x ξ)) * z t x = 0 := by
  intro z
  have hdt : HasDerivAt (fun η ↦ deriv (fun s ↦ u s x η) t) (deriv (fun s ↦ z s x) t) ξ := by
    have hswap : ContDiffAt ℝ 2 (Function.uncurry fun η s ↦ u s x η) (ξ, t) :=
      hu_t.comp (ξ, t) (contDiffAt_snd.prodMk contDiffAt_fst)
    have hswap' : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry fun η s ↦ u s x η) (ξ, t) :=
      by simpa only [minSmoothness_of_isRCLikeNormedField] using hswap
    have hcomm := deriv_deriv_comm hswap'
    dsimp only [Function.uncurry] at hcomm
    rw [← hcomm]; exact hswap.differentiableAt_deriv_snd.hasDerivAt
  have hlap := (hasDerivAt_laplacian_param hu_x).const_mul ε
  have hu_ξ : HasDerivAt (fun η ↦ u t x η) (z t x) ξ :=
    ((hu_t.differentiableAt (by norm_num)).comp ξ
      (differentiableAt_const t |>.prodMk differentiableAt_id)).hasDerivAt
  have hdg : HasDerivAt (fun η ↦ deriv g (u t x η)) (z t x • deriv (deriv g) (u t x ξ)) ξ := by
    have hd1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y 1) (u t x ξ) :=
      ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const (1 : ℝ))
    exact ((hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
      fderiv_apply_one_eq_deriv.symm)).hasDerivAt).scomp ξ hu_ξ
  have hadv := (hasDerivAt_fderiv_param (hu_x.of_le (by norm_num))).clm_apply hdg
  have hzero := Filter.EventuallyEq.deriv_eq hpde
  rw [((hdt.fun_sub hlap).fun_add hadv).deriv, deriv_const] at hzero
  dsimp only [z]; simp only [map_smul, smul_eq_mul] at hzero; linarith

private lemma sum_mul_fderiv_fderiv_smul_one {d : ℕ} (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ∑ j : Fin d, (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) i j *
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
    ε * Δ f x := by
  rw [laplacian_eq_sum_fderiv_single, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.one_apply]

private lemma isotropic_quadForm_nonneg {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (ε • (1 : Matrix (Fin d) (Fin d) ℝ)).toQuadraticForm' ξ := by
  rw [Matrix.toQuadraticForm'_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [← mul_assoc, mul_comm (ξ.ofLp i) ε, mul_assoc]
    exact mul_nonneg hε (mul_self_nonneg _)

private lemma isotropic_trace_le {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    (ε • (1 : Matrix (Fin d) (Fin d) ℝ)).trace ≤ (ε * d) * (1 + ‖x‖ ^ 2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
    smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖x‖] : 1 ≤ 1 + ‖x‖ ^ 2)
    (mul_nonneg hε (Nat.cast_nonneg d))]

private lemma balanceLaw_comparison {d : ℕ} {ε M_b M_c T : ℝ}
    (hε : 0 < ε) (hMb : 0 ≤ M_b)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (huv_bdd : BddAbove (Function.uncurry (u - v) '' Icc 0 T ×ˢ univ))
    (hu_c2 : ∀ t ∈ Ioo 0 T, ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hv_c2 : ∀ t ∈ Ioo 0 T, ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hu_dt : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hv_dt : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hb : ∀ t ∈ Ioo 0 T, ∀ x, ‖b t x‖ ≤ M_b) (hc : ∀ t ∈ Ioo 0 T, ∀ x, |c t x| ≤ M_c)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x,
      deriv (fun s ↦ u s x) t - ε * Δ (u t) x + fderiv ℝ (u t) x (b t x) + c t x * u t x ≤
      deriv (fun s ↦ v s x) t - ε * Δ (v t) x + fderiv ℝ (v t) x (b t x) + c t x * v t x)
    (hinit : ∀ x, u 0 x ≤ v 0 x) : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ v t x :=
  fun _ ht x ↦ TauCeti.PDE.le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial
    (ι := Fin d) (a := fun _ _ ↦ ε • (1 : Matrix (Fin d) (Fin d) ℝ))
    (b := fun t x ↦ -b t x) (c := fun t x ↦ -c t x) (u := u) (v := v) (T := T)
    (Lam := ε * d) (β := M_b) (γ := M_c)
    (fun _ _ _ ξ ↦ isotropic_quadForm_nonneg hε.le ξ) (fun _ _ x ↦ isotropic_trace_le hε.le x)
    (fun t ht x ↦ by
      rw [norm_neg]; exact (hb t ht x).trans (le_mul_of_one_le_right hMb
        (by linarith [norm_nonneg x] : (1 : ℝ) ≤ 1 + ‖x‖)))
    (fun t ht x ↦ by linarith [(abs_le.mp (hc t ht x)).1])
    hu_cont hv_cont huv_bdd hu_c2 hv_c2 hu_dt hv_dt
    (fun t ht x ↦ by
      simp only [sum_mul_fderiv_fderiv_smul_one, map_neg, neg_mul]; linarith [hpde t ht x])
    hinit ht x

section Bounded
variable {d : ℕ} {ε M_b M_c T : ℝ}
  {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {c z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  (hε : 0 < ε) (hMb : 0 ≤ M_b) (hMc : 0 ≤ M_c)
  (hz_cont : ContinuousOn (Function.uncurry z) (Icc 0 T ×ˢ univ))
  (hz_bdd_below : BddBelow (Function.uncurry z '' Icc 0 T ×ˢ univ))
  (hz_dt : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ z s x) t)
  (hz_c2 : ∀ t ∈ Ioo 0 T, ∀ x, ContDiffAt ℝ 2 (z t) x)
  (hb : ∀ t ∈ Ioo 0 T, ∀ x, ‖b t x‖ ≤ M_b) (hc : ∀ t ∈ Ioo 0 T, ∀ x, |c t x| ≤ M_c)
  (hpde : ∀ t ∈ Ioo 0 T, ∀ x,
    deriv (fun s ↦ z s x) t - ε * Δ (z t) x + fderiv ℝ (z t) x (b t x) + c t x * z t x = 0)
include hε hMb hMc hz_cont hz_bdd_below hz_dt hz_c2 hb hc hpde

omit hMc in
/-- Weak nonnegativity of `∂_ξ u` from boundedness and initial nonnegativity. -/
theorem balanceLaw_paramDeriv_nonneg_of_bounded (hinit : ∀ x, 0 ≤ z 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ z t x :=
  balanceLaw_comparison hε hMb (u := fun _ _ ↦ 0) (v := z) continuousOn_const hz_cont
    (by obtain ⟨m, hm⟩ := hz_bdd_below; refine ⟨-m, ?_⟩; rintro _ ⟨⟨t, x⟩, hp, rfl⟩
        have hm' : m ≤ z t x := hm ⟨(t, x), hp, rfl⟩
        dsimp only [Function.uncurry, Pi.sub_apply, Pi.zero_apply]; linarith)
    (fun _ _ _ ↦ contDiffAt_const) hz_c2 (fun _ _ _ ↦ differentiableAt_const 0) hz_dt hb hc
    (fun t ht x ↦ by
      have hlap : Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
        simp [laplacian_eq_sum_fderiv_single]
      simp only [deriv_const, hlap, fderiv_const_apply, zero_apply, mul_zero, add_zero, sub_zero]
      exact (hpde t ht x).symm.le) hinit

/-- Strong positivity of `∂_ξ u` (, Part 1). -/
theorem balanceLaw_paramDeriv_strictPos_of_bounded (hT : 0 < T)
    (hinit : ∀ x, 0 ≤ z 0 x) (hx₀ : ∃ x₀, 0 < z 0 x₀) : ∀ t ∈ Ioc 0 T, ∀ x, 0 < z t x := by
  have hnn := balanceLaw_paramDeriv_nonneg_of_bounded hε hMb hz_cont hz_bdd_below hz_dt hz_c2
    hb hc hpde hinit
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hpos := PDE.parabolic_strict_pos_of_nonneg_supersol (U := univ) isOpen_univ
    isPreconnected_univ hε hMb hMc hT (fun t ht x _ ↦ hb t ht x)
    (fun t ht x _ ↦ (abs_le.mp (hc t ht x)).2) hz_cont (fun t ht x _ ↦ hnn t ht x)
    (fun t ht x _ ↦ hz_dt t ht x) (fun t ht x _ ↦ hz_c2 t ht x)
    (fun t ht x _ ↦ le_of_eq (hpde t ht x).symm) ⟨x₀, mem_univ x₀, hx₀⟩
  exact fun t ht x ↦ hpos t ht x (mem_univ x)

/-- Exponential lower bound for `∂_ξ u` (, Part 2):
`lam * exp (-M_c * t) ≤ z t x` on `[0, T]`. -/
theorem balanceLaw_paramDeriv_lower_bound_of_bounded {lam : ℝ} (hlam : 0 < lam)
    (hinit : ∀ x, lam ≤ z 0 x) : ∀ t ∈ Icc 0 T, ∀ x, lam * Real.exp (-M_c * t) ≤ z t x :=
  balanceLaw_comparison hε hMb (u := fun t _ ↦ lam * Real.exp (-M_c * t)) (v := z)
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).continuousOn
    hz_cont
    (by
      obtain ⟨m, hm⟩ := hz_bdd_below; refine ⟨lam - m, ?_⟩; rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
      have hm' : m ≤ z t x := hm ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩
      have h2 := mul_le_of_le_one_right hlam.le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hMc) ht.1))
      dsimp only [Function.uncurry, Pi.sub_apply]; linarith)
    (fun _ _ _ ↦ contDiffAt_const) hz_c2
    (fun t _ _ ↦ ((differentiableAt_id.const_mul (-M_c)).exp).const_mul lam) hz_dt hb hc
    (fun t ht x ↦ by
      have h1 := ((Real.hasDerivAt_exp (-M_c * t)).comp t
        ((hasDerivAt_id t).const_mul (-M_c))).const_mul lam
      dsimp only [Function.comp_def, id_eq] at h1
      have hlap : Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ lam * Real.exp (-M_c * t)) x = 0 := by
        simp [laplacian_eq_sum_fderiv_single]
      rw [show deriv (fun s ↦ lam * Real.exp (-M_c * s)) t =
          -M_c * (lam * Real.exp (-M_c * t)) by rw [h1.deriv]; ring,
        hlap, fderiv_const_apply, zero_apply, mul_zero, sub_zero, add_zero, hpde t ht x]
      have hpos : 0 < lam * Real.exp (-M_c * t) := mul_pos hlam (Real.exp_pos _)
      linarith [mul_le_mul_of_nonneg_right (abs_le.mp (hc t ht x)).2 hpos.le])
    (fun x ↦ by simpa using hinit x)

end Bounded

private lemma periodic_continuousOn_bounded {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) {T : ℝ}
    (hT : 0 ≤ T) {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ))
    (hf_per : ∀ t ∈ Icc 0 T, ∀ x (i : Fin d), f t (x + L i • EuclideanSpace.single i 1) = f t x) :
    ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ x, |f t x| ≤ M := by
  let box : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, y i ∈ Icc 0 (L i)}
  have hbox_cpt : IsCompact box := by
    rw [show box = (WithLp.equiv 2 (Fin d → ℝ)).symm '' (univ.pi fun i ↦ Icc 0 (L i)) from by
      ext y; exact ⟨fun hy ↦ ⟨WithLp.equiv 2 (Fin d → ℝ) y, fun i _ ↦ hy i, rfl⟩,
        fun ⟨g, hg, he⟩ i ↦ he ▸ hg i (mem_univ i)⟩]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.continuous_of_finiteDimensional
  obtain ⟨⟨t₁, x₁⟩, _, hmax⟩ := (isCompact_Icc.prod hbox_cpt).exists_isMaxOn
    ⟨(0, 0), ⟨⟨le_rfl, hT⟩, fun i ↦ ⟨le_rfl, (hL i).le⟩⟩⟩
    (hf_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨⟨t₀, x₀⟩, _, hmin⟩ := (isCompact_Icc.prod hbox_cpt).exists_isMinOn
    ⟨(0, 0), ⟨⟨le_rfl, hT⟩, fun i ↦ ⟨le_rfl, (hL i).le⟩⟩⟩
    (hf_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨max |f t₀ x₀| |f t₁ x₁|, le_trans (abs_nonneg _) (le_max_left _ _), fun t ht x ↦ ?_⟩
  have hz_shift : ∀ i (k : ℤ) y, f t (y + ((k : ℝ) * L i) • EuclideanSpace.single i 1) = f t y := by
    intro i k y
    induction k using Int.induction_on generalizing y with
    | zero => simp
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, add_smul, ← add_assoc, hf_per t ht _ i, ih]
    | pred n ih =>
      have hback : ∀ z, f t (z - L i • EuclideanSpace.single i 1) = f t z := fun z ↦ by
        rw [← hf_per t ht (z - L i • EuclideanSpace.single i 1) i, sub_add_cancel]
      have hstep : y + ((↑(-↑n - 1 : ℤ) : ℝ) * L i) • EuclideanSpace.single i 1 =
          (y - L i • EuclideanSpace.single i 1) +
            ((↑(-↑n : ℤ) : ℝ) * L i) • EuclideanSpace.single i 1 := by push_cast; module
      rw [hstep, ih, hback]
  have hred : ∀ s : Finset (Fin d), ∃ y, (∀ j ∈ s, y j ∈ Icc 0 (L j)) ∧ f t y = f t x := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨x, by simp, rfl⟩
    | @insert i s his ih =>
      obtain ⟨y, hy_s, hfy⟩ := ih
      let k : ℤ := ⌊y i / L i⌋
      refine ⟨y + (((-k : ℤ) : ℝ) * L i) • EuclideanSpace.single i 1, fun j hj ↦ ?_,
        by rw [hz_shift, hfy]⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul,
          mul_one]
        have hlt : y j < ((k : ℝ) + 1) * L j := (div_lt_iff₀ (hL j)).mp (Int.lt_floor_add_one _)
        have hle : (k : ℝ) * L j ≤ y j := (le_div_iff₀ (hL j)).mp (Int.floor_le _)
        push_cast; exact ⟨by linarith, by linarith⟩
      · have hne : j ≠ i := fun h ↦ his (h ▸ hjs)
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.ofLp_single, Pi.single_eq_of_ne hne, smul_eq_mul,
          mul_zero, add_zero]
        exact hy_s j hjs
  obtain ⟨y, hy_box, hfy⟩ := hred Finset.univ
  have hy_mem : (t, y) ∈ Icc 0 T ×ˢ box := ⟨ht, fun i ↦ hy_box i (Finset.mem_univ i)⟩
  have hlo : f t₀ x₀ ≤ f t y := hmin hy_mem
  have hhi : f t y ≤ f t₁ x₁ := hmax hy_mem
  rw [← hfy]; exact abs_le.mpr ⟨by linarith [neg_abs_le (f t₀ x₀), le_max_left |f t₀ x₀| |f t₁ x₁|],
    by linarith [le_abs_self (f t₁ x₁), le_max_right |f t₀ x₀| |f t₁ x₁|]⟩

section Periodic
variable {d : ℕ} {L : Fin d → ℝ} {ε T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  {g : ℝ → EuclideanSpace ℝ (Fin d)}
  (hL : ∀ i, 0 < L i) (hε : 0 < ε) (hT : 0 < T)
  (hu_per : ∀ t ∈ Icc 0 T, ∀ x ξ (i : Fin d),
    u t (x + L i • EuclideanSpace.single i 1) ξ = u t x ξ)
  (hu_cont : ∀ ξ, ContinuousOn (Function.uncurry fun t x ↦ u t x ξ) (Icc 0 T ×ˢ univ))
  (hu_grad_cont : ∀ ξ, ContinuousOn
    (Function.uncurry fun t x ↦ fderiv ℝ (fun y ↦ u t y ξ) x) (Icc 0 T ×ˢ univ))
  (hu_t : ∀ t ∈ Ioo 0 T, ∀ x ξ, ContDiffAt ℝ 2 (Function.uncurry fun s η ↦ u s x η) (t, ξ))
  (hu_x : ∀ t ∈ Ioo 0 T, ∀ x ξ, ContDiffAt ℝ 3 (Function.uncurry fun η y ↦ u t y η) (ξ, x))
  (hg : ContDiff ℝ 2 g)
  (hz_cont : ∀ ξ, ContinuousOn (Function.uncurry fun t x ↦ deriv (fun η ↦ u t x η) ξ)
    (Icc 0 T ×ˢ univ))
  (hz_c2 : ∀ t ∈ Ioo 0 T, ∀ ξ x, ContDiffAt ℝ 2 (fun y ↦ deriv (fun η ↦ u t y η) ξ) x)
  (hpde : ∀ t ∈ Ioo 0 T, ∀ x ξ,
    deriv (fun s ↦ u s x ξ) t - ε * Δ (fun y ↦ u t y ξ) x +
      fderiv ℝ (fun y ↦ u t y ξ) x (deriv g (u t x ξ)) = 0)

private lemma periodic_balance_data (ξ : ℝ)
    (hL' : ∀ i, 0 < L i) (hT' : 0 < T)
    (hu_per' : ∀ t ∈ Icc 0 T, ∀ x ξ (i : Fin d),
      u t (x + L i • EuclideanSpace.single i 1) ξ = u t x ξ)
    (hu_cont' : ∀ ξ, ContinuousOn (Function.uncurry fun t x ↦ u t x ξ) (Icc 0 T ×ˢ univ))
    (hu_grad_cont' : ∀ ξ, ContinuousOn
      (Function.uncurry fun t x ↦ fderiv ℝ (fun y ↦ u t y ξ) x) (Icc 0 T ×ˢ univ))
    (hu_t' : ∀ t ∈ Ioo 0 T, ∀ x ξ, ContDiffAt ℝ 2 (Function.uncurry fun s η ↦ u s x η) (t, ξ))
    (hu_x' : ∀ t ∈ Ioo 0 T, ∀ x ξ, ContDiffAt ℝ 3 (Function.uncurry fun η y ↦ u t y η) (ξ, x))
    (hg' : ContDiff ℝ 2 g)
    (hz_cont' : ∀ ξ, ContinuousOn (Function.uncurry fun t x ↦ deriv (fun η ↦ u t x η) ξ)
      (Icc 0 T ×ˢ univ))
    (hpde' : ∀ t ∈ Ioo 0 T, ∀ x ξ,
      deriv (fun s ↦ u s x ξ) t - ε * Δ (fun y ↦ u t y ξ) x +
        fderiv ℝ (fun y ↦ u t y ξ) x (deriv g (u t x ξ)) = 0) :
    let z : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ deriv (fun η ↦ u s y η) ξ
    let b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun s y ↦ deriv g (u s y ξ)
    let c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun s y ↦ fderiv ℝ (fun y' ↦ u s y' ξ) y (deriv (deriv g) (u s y ξ))
    BddBelow (Function.uncurry z '' Icc 0 T ×ˢ univ) ∧
      (∃ M_b ≥ 0, ∀ s ∈ Ioo 0 T, ∀ y, ‖b s y‖ ≤ M_b) ∧
      (∃ M_c ≥ 0, ∀ s ∈ Ioo 0 T, ∀ y, |c s y| ≤ M_c) ∧
      (∀ s ∈ Ioo 0 T, ∀ y, DifferentiableAt ℝ (fun r ↦ z r y) s) ∧
      (∀ s ∈ Ioo 0 T, ∀ y,
        deriv (fun r ↦ z r y) s - ε * Δ (z s) y + fderiv ℝ (z s) y (b s y) +
          c s y * z s y = 0) := by
  intro z b c
  obtain ⟨Mz, -, hMz⟩ := periodic_continuousOn_bounded hL' hT'.le (hz_cont' ξ) fun s hs y i ↦ by
    congr 1; ext η; exact hu_per' s hs y η i
  obtain ⟨Mb, hMb, hMb_bd⟩ := periodic_continuousOn_bounded hL' hT'.le
    (f := fun s y ↦ ‖b s y‖) (continuous_norm.continuousOn.comp
      ((hg'.continuous_deriv (by norm_num)).continuousOn.comp (hu_cont' ξ) (mapsTo_univ _ _))
      (mapsTo_univ _ _))
    fun s hs y i ↦ by
      change ‖deriv g (u s (y + _) ξ)‖ = ‖deriv g (u s y ξ)‖; rw [hu_per' s hs y ξ i]
  have hgd2 : Continuous (deriv (deriv g)) := by
    have hg1 : ContDiff ℝ 1 (deriv g) := by
      rw [show deriv g = fun r ↦ fderiv ℝ g r 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv]
      exact (hg'.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact hg1.continuous_deriv le_rfl
  obtain ⟨Mc, hMc, hMc_bd⟩ := periodic_continuousOn_bounded hL' hT'.le (f := c)
    ((hu_grad_cont' ξ).clm_apply (hgd2.continuousOn.comp (hu_cont' ξ) (mapsTo_univ _ _)))
    fun s hs y i ↦ by
      have hfd : fderiv ℝ (fun y' ↦ u s y' ξ) (y + L i • EuclideanSpace.single i 1) =
          fderiv ℝ (fun y' ↦ u s y' ξ) y := by
        rw [← fderiv_comp_add_right (L i • EuclideanSpace.single i 1)]
        congr 1; ext y'; exact hu_per' s hs y' ξ i
      change fderiv ℝ (fun y' ↦ u s y' ξ) (y + _) (deriv (deriv g) (u s (y + _) ξ)) = _
      rw [hu_per' s hs y ξ i, hfd]
  exact ⟨⟨-Mz, by rintro _ ⟨⟨s, y⟩, hsy, rfl⟩; exact neg_le_of_abs_le (hMz s hsy.1 y)⟩,
    ⟨Mb, hMb, fun s hs y ↦ by simpa [abs_norm] using hMb_bd s (Ioo_subset_Icc_self hs) y⟩,
    ⟨Mc, hMc, fun s hs y ↦ hMc_bd s (Ioo_subset_Icc_self hs) y⟩,
    fun s hs y ↦ (hu_t' s hs y ξ).differentiableAt_deriv_snd,
    fun s hs y ↦ linearized_balance_pde (hu_t' s hs y ξ) (hu_x' s hs y ξ) hg'.contDiffAt
      (Filter.Eventually.of_forall fun η ↦ hpde' s hs y η)⟩

include hL hε hT hu_per hu_cont hu_grad_cont hu_t hu_x hg hz_cont hz_c2 hpde

/-- **Parabolic Monotonicity Theorem (, increasing case)**. -/
theorem balanceLaw_strictMono_periodic
    (hinit : ∀ x ξ, 0 ≤ deriv (fun η ↦ u 0 x η) ξ)
    (hnontriv : ∀ ξ, ∃ x₀, deriv (fun η ↦ u 0 x₀ η) ξ ≠ 0) :
    (∀ t ∈ Ioc 0 T, ∀ x ξ, 0 < deriv (fun η ↦ u t x η) ξ) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, StrictMono (fun ξ ↦ u t x ξ)) := by
  have hpos : ∀ t ∈ Ioc 0 T, ∀ x ξ, 0 < deriv (fun η ↦ u t x η) ξ := fun t ht x ξ ↦ by
    obtain ⟨hbdd, ⟨Mb, hMb, hMb_bd⟩, ⟨Mc, hMc, hMc_bd⟩, hdt, hpde'⟩ :=
      periodic_balance_data ξ hL hT hu_per hu_cont hu_grad_cont hu_t hu_x hg hz_cont hpde
    obtain ⟨x₀, hx₀⟩ := hnontriv ξ
    exact balanceLaw_paramDeriv_strictPos_of_bounded hε hMb hMc (hz_cont ξ) hbdd hdt
      (fun s hs y ↦ hz_c2 s hs ξ y) hMb_bd hMc_bd hpde' hT (fun y ↦ hinit y ξ)
      ⟨x₀, lt_of_le_of_ne (hinit x₀ ξ) hx₀.symm⟩ t ht x
  exact ⟨hpos, fun t ht x ↦ strictMono_of_deriv_pos fun ξ ↦ hpos t ht x ξ⟩

/-- **Parabolic Monotonicity Theorem (, decreasing case)**. -/
theorem balanceLaw_strictAnti_periodic
    (hinit : ∀ x ξ, deriv (fun η ↦ u 0 x η) ξ ≤ 0)
    (hnontriv : ∀ ξ, ∃ x₀, deriv (fun η ↦ u 0 x₀ η) ξ ≠ 0) :
    (∀ t ∈ Ioc 0 T, ∀ x ξ, deriv (fun η ↦ u t x η) ξ < 0) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, StrictAnti (fun ξ ↦ u t x ξ)) := by
  let v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun t x ξ ↦ u t x (-ξ)
  have hdv : ∀ t x ξ, deriv (fun η ↦ v t x η) ξ = -deriv (fun η ↦ u t x η) (-ξ) := fun t x ξ ↦ by
    simpa [v] using (deriv_comp_neg (fun η ↦ u t x η) ξ)
  have hv_mono := balanceLaw_strictMono_periodic hL hε hT (u := v) (g := g)
    (fun t ht x ξ i ↦ hu_per t ht x (-ξ) i) (fun ξ ↦ hu_cont (-ξ)) (fun ξ ↦ hu_grad_cont (-ξ))
    (fun t ht x ξ ↦ (hu_t t ht x (-ξ)).comp (t, ξ) (contDiffAt_fst.prodMk contDiffAt_snd.neg))
    (fun t ht x ξ ↦ (hu_x t ht x (-ξ)).comp (ξ, x) (contDiffAt_fst.neg.prodMk contDiffAt_snd))
    hg (fun ξ ↦ (hz_cont (-ξ)).neg.congr fun ⟨s, y⟩ _ ↦ by
      dsimp only [Function.uncurry, Pi.neg_apply]; exact hdv s y ξ)
    (fun t ht ξ x ↦ (hz_c2 t ht (-ξ) x).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun y ↦ by dsimp only [Pi.neg_apply]; exact hdv t y ξ))
    (fun t ht x ξ ↦ hpde t ht x (-ξ))
    (fun x ξ ↦ by rw [hdv]; exact neg_nonneg.mpr (hinit x (-ξ)))
    (fun ξ ↦ by
      obtain ⟨x₀, hx₀⟩ := hnontriv (-ξ); exact ⟨x₀, by rw [hdv]; exact neg_ne_zero.mpr hx₀⟩)
  exact ⟨fun t ht x ξ ↦ by have h := hv_mono.1 t ht x (-ξ); rw [hdv, neg_neg] at h; linarith,
    fun t ht x a b hab ↦ by simpa [v] using hv_mono.2 t ht x (neg_lt_neg hab)⟩

/-- **Parabolic Monotonicity Theorem (, exponential lower bound)**. -/
theorem balanceLaw_paramDeriv_lower_bound_periodic {lam ξ : ℝ} (hlam : 0 < lam)
    (hinit : ∀ x, lam ≤ deriv (fun η ↦ u 0 x η) ξ) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ x, lam * Real.exp (K * t) ≤ deriv (fun η ↦ u t x η) ξ := by
  obtain ⟨hbdd, ⟨Mb, hMb, hMb_bd⟩, ⟨Mc, hMc, hMc_bd⟩, hdt, hpde'⟩ :=
    periodic_balance_data ξ hL hT hu_per hu_cont hu_grad_cont hu_t hu_x hg hz_cont hpde
  exact ⟨-Mc, balanceLaw_paramDeriv_lower_bound_of_bounded hε hMb hMc (hz_cont ξ) hbdd hdt
    (fun s hs y ↦ hz_c2 s hs ξ y) hMb_bd hMc_bd hpde' hlam hinit⟩

end Periodic

private abbrev coord1D : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ

private lemma laplacian_comp_coord1D (f : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    Δ (f ∘ coord1D) z = deriv (deriv f) (coord1D z) := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ coord1D)
    (EuclideanSpace.basisFun (Fin 1) ℝ)) z]
  simp [iteratedFDeriv_two_apply, coord1D.fderiv_fderiv_comp_right_apply]

private lemma fderiv_comp_coord1D (f : ℝ → ℝ) (B : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (f ∘ coord1D) z (EuclideanSpace.single 0 B) = B * deriv f (coord1D z) := by
  rw [coord1D.comp_right_fderiv]; simp [smul_eq_mul]

private lemma lift1D_G_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun r ↦ EuclideanSpace.single (0 : Fin 1) (g r)) := by
  have heq : (fun r ↦ EuclideanSpace.single (0 : Fin 1) (g r)) =
      fun r ↦ g r • EuclideanSpace.single 0 (1 : ℝ) := funext fun r ↦ by
    ext i; fin_cases i; simp [PiLp.smul_apply]
  rw [heq]; exact hg.smul contDiff_const

private lemma lift1D_deriv_G {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (r : ℝ) :
    deriv (fun y ↦ EuclideanSpace.single (0 : Fin 1) (g y)) r =
      EuclideanSpace.single 0 (deriv g r) := by
  have heq : (fun y ↦ EuclideanSpace.single (0 : Fin 1) (g y)) =
      fun y ↦ g y • EuclideanSpace.single 0 (1 : ℝ) := funext fun y ↦ by
    ext i; fin_cases i; simp [PiLp.smul_apply]
  rw [heq, ((hg.differentiable (by norm_num) r).hasDerivAt.smul_const _).deriv]
  ext i; fin_cases i; simp [PiLp.smul_apply]

section Periodic1D
variable {p ε T : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}
  (hp : 0 < p) (hε : 0 < ε) (hT : 0 < T)
  (hu_per : ∀ t ∈ Icc 0 T, ∀ x ξ, u t (x + p) ξ = u t x ξ)
  (hu_cont : ∀ ξ, ContinuousOn (Function.uncurry fun t x ↦ u t x ξ) (Icc 0 T ×ˢ univ))
  (hu_dx_cont : ∀ ξ, ContinuousOn
    (Function.uncurry fun t x ↦ deriv (fun y ↦ u t y ξ) x) (Icc 0 T ×ˢ univ))
  (hu_t : ∀ t ∈ Ioo 0 T, ∀ x ξ, ContDiffAt ℝ 2 (Function.uncurry fun s η ↦ u s x η) (t, ξ))
  (hu_x : ∀ t ∈ Ioo 0 T, ∀ x ξ, ContDiffAt ℝ 3 (Function.uncurry fun η y ↦ u t y η) (ξ, x))
  (hg : ContDiff ℝ 2 g)
  (hz_cont : ∀ ξ, ContinuousOn (Function.uncurry fun t x ↦ deriv (fun η ↦ u t x η) ξ)
    (Icc 0 T ×ˢ univ))
  (hz_c2 : ∀ t ∈ Ioo 0 T, ∀ ξ x, ContDiffAt ℝ 2 (fun y ↦ deriv (fun η ↦ u t y η) ξ) x)
  (hpde : ∀ t ∈ Ioo 0 T, ∀ x ξ,
    deriv (fun s ↦ u s x ξ) t - ε * deriv (deriv (fun y ↦ u t y ξ)) x +
      deriv g (u t x ξ) * deriv (fun y ↦ u t y ξ) x = 0)

private lemma lift1D_grad_cont (ξ : ℝ)
    (hu_dx_cont' : ContinuousOn
      (Function.uncurry fun t x ↦ deriv (fun y ↦ u t y ξ) x) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (Function.uncurry fun t z ↦
      fderiv ℝ (fun y ↦ u t (coord1D y) ξ) z) (Icc 0 T ×ˢ univ) := by
  have heq : (fun (q : ℝ × EuclideanSpace ℝ (Fin 1)) ↦ fderiv ℝ (fun y ↦ u q.1 (coord1D y) ξ) q.2) =
      fun q ↦ (deriv (fun y ↦ u q.1 y ξ) (coord1D q.2)) •
        (coord1D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := funext fun ⟨t, z⟩ ↦ by
    ext w; rw [show (fun y ↦ u t (coord1D y) ξ) = (fun y ↦ u t y ξ) ∘ coord1D from rfl,
      coord1D.comp_right_fderiv]; simp [smul_eq_mul, mul_comm]
  change ContinuousOn (fun (q : ℝ × EuclideanSpace ℝ (Fin 1)) ↦
    fderiv ℝ (fun y ↦ u q.1 (coord1D y) ξ) q.2) (Icc 0 T ×ˢ univ)
  rw [heq]
  have hmaps : MapsTo (Prod.map id (⇑coord1D)) (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) :=
    fun _ h ↦ ⟨h.1, mem_univ _⟩
  exact (hu_dx_cont'.comp (continuous_id.prodMap coord1D.continuous).continuousOn
    hmaps).smul continuousOn_const

include hp hε hT hu_per hu_cont hu_dx_cont hu_t hu_x hg hz_cont hz_c2 hpde

omit hp hε hT in
private lemma lift1D_periodic_hyps :
    let u₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun t z ξ ↦ u t (coord1D z) ξ
    let G : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ EuclideanSpace.single 0 (g r)
    (∀ t ∈ Icc 0 T, ∀ z ξ (i : Fin 1), u₁ t (z + p • EuclideanSpace.single i 1) ξ = u₁ t z ξ) ∧
    (∀ ξ, ContinuousOn (Function.uncurry fun t z ↦ u₁ t z ξ) (Icc 0 T ×ˢ univ)) ∧
    (∀ ξ, ContinuousOn (Function.uncurry fun t z ↦ fderiv ℝ (fun y ↦ u₁ t y ξ) z)
      (Icc 0 T ×ˢ univ)) ∧
    (∀ t ∈ Ioo 0 T, ∀ z ξ, ContDiffAt ℝ 2 (Function.uncurry fun s η ↦ u₁ s z η) (t, ξ)) ∧
    (∀ t ∈ Ioo 0 T, ∀ z ξ, ContDiffAt ℝ 3 (Function.uncurry fun η y ↦ u₁ t y η) (ξ, z)) ∧
    ContDiff ℝ 2 G ∧
    (∀ ξ, ContinuousOn (Function.uncurry fun t z ↦ deriv (fun η ↦ u₁ t z η) ξ) (Icc 0 T ×ˢ univ)) ∧
    (∀ t ∈ Ioo 0 T, ∀ ξ z, ContDiffAt ℝ 2 (fun y ↦ deriv (fun η ↦ u₁ t y η) ξ) z) ∧
    (∀ t ∈ Ioo 0 T, ∀ z ξ, deriv (fun s ↦ u₁ s z ξ) t - ε * Δ (fun y ↦ u₁ t y ξ) z +
      fderiv ℝ (fun y ↦ u₁ t y ξ) z (deriv G (u₁ t z ξ)) = 0) :=
  have hmaps : MapsTo (Prod.map id (⇑coord1D)) (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) :=
    fun _ h ↦ ⟨h.1, mem_univ _⟩
  ⟨fun t ht z ξ i ↦ by
    fin_cases i; dsimp only; rw [map_add, coord1D.map_smul, smul_eq_mul]
    simpa [coord1D, PiLp.equivOfUnique] using hu_per t ht (coord1D z) ξ,
   fun ξ ↦ (hu_cont ξ).comp (continuous_id.prodMap coord1D.continuous).continuousOn hmaps,
   fun ξ ↦ lift1D_grad_cont ξ (hu_dx_cont ξ),
   fun t ht z ξ ↦ hu_t t ht (coord1D z) ξ,
   fun t ht z ξ ↦ (hu_x t ht (coord1D z) ξ).comp (ξ, z)
    (contDiffAt_fst.prodMk (coord1D.contDiff.contDiffAt.comp (x := (ξ, z)) contDiffAt_snd)),
   lift1D_G_contDiff hg,
   fun ξ ↦ (hz_cont ξ).comp (continuous_id.prodMap coord1D.continuous).continuousOn hmaps,
   fun t ht ξ z ↦ (hz_c2 t ht ξ (coord1D z)).comp z coord1D.contDiff.contDiffAt,
   fun t ht z ξ ↦ by
    dsimp only; rw [show (fun y ↦ u t (coord1D y) ξ) = (fun y ↦ u t y ξ) ∘ coord1D from rfl,
      laplacian_comp_coord1D, lift1D_deriv_G hg, fderiv_comp_coord1D]
    exact hpde t ht (coord1D z) ξ⟩

/-- **1D Parabolic Monotonicity (, increasing case)**. -/
theorem balanceLaw1D_strictMono_periodic
    (hinit : ∀ x ξ, 0 ≤ deriv (fun η ↦ u 0 x η) ξ)
    (hnontriv : ∀ ξ, ∃ x₀, deriv (fun η ↦ u 0 x₀ η) ξ ≠ 0) :
    (∀ t ∈ Ioc 0 T, ∀ x ξ, 0 < deriv (fun η ↦ u t x η) ξ) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, StrictMono (fun ξ ↦ u t x ξ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    lift1D_periodic_hyps hu_per hu_cont hu_dx_cont hu_t hu_x hg hz_cont hz_c2 hpde
  have hres := balanceLaw_strictMono_periodic (d := 1) (L := fun _ ↦ p) (fun _ ↦ hp) hε hT
    h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun z ξ ↦ hinit (coord1D z) ξ)
    (fun ξ ↦ by obtain ⟨x₀, hx₀⟩ := hnontriv ξ; exact ⟨coord1D.symm x₀, by simpa using hx₀⟩)
  exact ⟨fun t ht x ξ ↦ by simpa using hres.1 t ht (coord1D.symm x) ξ,
    fun t ht x ↦ by simpa using hres.2 t ht (coord1D.symm x)⟩

/-- **1D Parabolic Monotonicity (, decreasing case)**. -/
theorem balanceLaw1D_strictAnti_periodic
    (hinit : ∀ x ξ, deriv (fun η ↦ u 0 x η) ξ ≤ 0)
    (hnontriv : ∀ ξ, ∃ x₀, deriv (fun η ↦ u 0 x₀ η) ξ ≠ 0) :
    (∀ t ∈ Ioc 0 T, ∀ x ξ, deriv (fun η ↦ u t x η) ξ < 0) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, StrictAnti (fun ξ ↦ u t x ξ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    lift1D_periodic_hyps hu_per hu_cont hu_dx_cont hu_t hu_x hg hz_cont hz_c2 hpde
  have hres := balanceLaw_strictAnti_periodic (d := 1) (L := fun _ ↦ p) (fun _ ↦ hp) hε hT
    h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun z ξ ↦ hinit (coord1D z) ξ)
    (fun ξ ↦ by obtain ⟨x₀, hx₀⟩ := hnontriv ξ; exact ⟨coord1D.symm x₀, by simpa using hx₀⟩)
  exact ⟨fun t ht x ξ ↦ by simpa using hres.1 t ht (coord1D.symm x) ξ,
    fun t ht x ↦ by simpa using hres.2 t ht (coord1D.symm x)⟩

/-- **1D Parabolic Monotonicity (, exponential lower bound)**. -/
theorem balanceLaw1D_paramDeriv_lower_bound_periodic {lam ξ : ℝ} (hlam : 0 < lam)
    (hinit : ∀ x, lam ≤ deriv (fun η ↦ u 0 x η) ξ) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ x, lam * Real.exp (K * t) ≤ deriv (fun η ↦ u t x η) ξ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    lift1D_periodic_hyps hu_per hu_cont hu_dx_cont hu_t hu_x hg hz_cont hz_c2 hpde
  obtain ⟨K, hK⟩ := balanceLaw_paramDeriv_lower_bound_periodic (d := 1) (L := fun _ ↦ p)
    (fun _ ↦ hp) hε hT h1 h2 h3 h4 h5 h6 h7 h8 h9 hlam (fun z ↦ hinit (coord1D z))
  exact ⟨K, fun t ht x ↦ by simpa using hK t ht (coord1D.symm x)⟩

end Periodic1D

/-- **Erratum counterexample (, line 550)**:
$u(t, x, \xi) = (\max \xi 0)^3$ satisfies the viscous balance law (`g = 0`),
$\partial_\xi u_0 \ge 0$, and global $\partial_\xi u_0 \not\equiv 0$
($\partial_\xi u_0(0, 1) = 3 \ne 0$), yet is not strictly increasing in $\xi$. -/
theorem monotonicity_global_nonvanishing_counterexample {d : ℕ} {ε T : ℝ} :
    let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ _ ξ ↦ (max ξ 0) ^ 3
    let g : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
    (∀ t x ξ, deriv (fun s ↦ u s x ξ) t - ε * Δ (fun y ↦ u t y ξ) x +
        fderiv ℝ (fun y ↦ u t y ξ) x (deriv g (u t x ξ)) = 0) ∧
      (∀ t x ξ, HasDerivAt (fun η ↦ u t x η) (3 * (max ξ 0) ^ 2) ξ) ∧
      (∀ x ξ, 0 ≤ deriv (fun η ↦ u 0 x η) ξ) ∧
      (deriv (fun η ↦ u 0 0 η) 1 ≠ 0) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, ¬ StrictMono (fun ξ ↦ u t x ξ)) := by
  intro u g
  have hderiv : ∀ t x ξ, HasDerivAt (fun η ↦ u t x η) (3 * (max ξ 0) ^ 2) ξ := fun t x ξ ↦ by
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · rw [max_eq_right hlt.le]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]
      exact (hasDerivAt_const ξ 0).congr_of_eventuallyEq (Filter.Eventually.mono
        (Iio_mem_nhds hlt) fun η (hη : η < 0) ↦ by simp [u, max_eq_right hη.le])
    · simp only [le_refl, max_eq_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have ht0 : Tendsto (fun η : ℝ ↦ η ^ 2) (𝓝[≠] 0) (𝓝 0) :=
        (((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).trans_eq (by norm_num)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun η ↦ ?_) ht0)
      dsimp only [u]; rw [max_eq_right le_rfl]; simp only [zero_pow (by decide : 3 ≠ 0), sub_zero,
        zero_add, smul_eq_mul]
      rcases le_or_gt η 0 with hη | hη
      · rw [max_eq_right hη]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, norm_zero]
        positivity
      · rw [max_eq_left hη.le, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_of_pos hη,
          pow_succ', ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]
    · rw [max_eq_left hgt.le]
      exact ((hasDerivAt_pow 3 ξ).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun η (hη : 0 < η) ↦ by
          simp [u, max_eq_left hη.le])
  refine ⟨fun t x ξ ↦ ?_, hderiv, fun x ξ ↦ ?_, fun h ↦ ?_, fun t _ x hsm ↦ ?_⟩
  · have hlap : Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (max ξ 0) ^ 3) x = 0 := by
      simp [laplacian_eq_sum_fderiv_single]
    change deriv (fun _ ↦ (max ξ 0) ^ 3) t -
        ε * Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (max ξ 0) ^ 3) x +
        fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (max ξ 0) ^ 3) x (deriv g ((max ξ 0) ^ 3)) = 0
    rw [deriv_const, hlap, fderiv_const_apply, zero_apply]; ring
  · rw [(hderiv 0 x ξ).deriv]; positivity
  · rw [(hderiv 0 0 1).deriv] at h; norm_num at h
  · have hlt := hsm (by norm_num : (-1 : ℝ) < 0); simp [u] at hlt

/-- **1D erratum counterexample (, line 550)**:
$u(t, x, \xi) = (\max \xi 0)^3$ in 1D (`g = 0`). -/
theorem monotonicity_global_nonvanishing_counterexample_1D {ε T : ℝ} :
    let u : ℝ → ℝ → ℝ → ℝ := fun _ _ ξ ↦ (max ξ 0) ^ 3
    (∀ t x ξ, deriv (fun s ↦ u s x ξ) t - ε * deriv (deriv (fun y ↦ u t y ξ)) x = 0) ∧
      (∀ x ξ, 0 ≤ deriv (fun η ↦ u 0 x η) ξ) ∧ (deriv (fun η ↦ u 0 0 η) 1 ≠ 0) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, ¬ StrictMono (fun ξ ↦ u t x ξ)) := by
  have h := monotonicity_global_nonvanishing_counterexample (d := 1) (ε := ε) (T := T)
  exact ⟨fun t x ξ ↦ by simp, fun x ξ ↦ h.2.2.1 (coord1D.symm x) ξ, h.2.2.2.1,
    fun t ht x ↦ h.2.2.2.2 t ht (coord1D.symm x)⟩

end ParabolicMonotonicity

/-! ### 3. Case I: Separable 1D Viscous Burgers (`eq:burgers`, `eq:uburgers`, `prop:unc_case_1`) -/

section CaseIBurgers

/-- Galilean-shifted Burgers field `u₀(x - ξ * t, t) + ξ` (`(x, t)` order matching
`TauCeti.PDE.IsClassicalViscousBurgersOn`). -/
@[expose] def galileanShift (u₀ : ℝ → ℝ → ℝ) (ξ x t : ℝ) : ℝ :=
  u₀ (x - ξ * t) t + ξ

lemma galileanShift_def (u₀ : ℝ → ℝ → ℝ) (ξ : ℝ) :
    galileanShift u₀ ξ = fun x t ↦ u₀ (x - ξ * t) t + ξ := rfl

@[simp]
lemma galileanShift_apply (u₀ : ℝ → ℝ → ℝ) (ξ x t : ℝ) :
    galileanShift u₀ ξ x t = u₀ (x - ξ * t) t + ξ := rfl

private lemma hasDerivAt_galileanShift_space {u₀ : ℝ → ℝ → ℝ} {ξ x t : ℝ}
    (hdx : DifferentiableAt ℝ (fun y ↦ u₀ y t) (x - ξ * t)) :
    HasDerivAt (fun y ↦ galileanShift u₀ ξ y t) (deriv (fun y ↦ u₀ y t) (x - ξ * t)) x := by
  have h1 : HasDerivAt (fun y ↦ y - ξ * t) 1 x := by simpa using (hasDerivAt_id x).sub_const (ξ * t)
  have hc := (hdx.hasDerivAt.comp x h1).add_const ξ
  dsimp only [Function.comp_def] at hc; simpa [galileanShift] using hc

private lemma hasDerivAt_uncurry_comp {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hp : γ t = p) :
    HasDerivAt (fun s ↦ F (γ s)) (fderiv ℝ F p γ') t := by
  subst hp; exact hF.hasFDerivAt.comp_hasDerivAt t hγ

/-- **Galilean invariance of 1D viscous Burgers**:
if `u₀` is a jointly differentiable classical solution on `univ ×ˢ Ioo 0 T`, then so is
`galileanShift u₀ ξ`. -/
theorem isClassicalViscousBurgersOn_galileanShift {ε T : ℝ} {u₀ : ℝ → ℝ → ℝ} (ξ : ℝ)
    (hu₀ : TauCeti.PDE.IsClassicalViscousBurgersOn ε u₀ Set.univ (Ioo 0 T))
    (hjoint : ∀ y, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (Function.uncurry u₀) (y, t)) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ε (galileanShift u₀ ξ) Set.univ (Ioo 0 T) := by
  refine ⟨hu₀.1, fun x _ t ht ↦ ?_⟩
  obtain ⟨hdx, hdxx, hdt, hres⟩ := hu₀.2 (x - ξ * t) (mem_univ _) t ht
  have hx_shift := hasDerivAt_galileanShift_space (ξ := ξ) hdx
  have hdx_eq : deriv (fun y ↦ galileanShift u₀ ξ y t) =
      fun y ↦ deriv (fun z ↦ u₀ z t) (y - ξ * t) := funext fun y ↦
    (hasDerivAt_galileanShift_space (ξ := ξ) (hu₀.2 (y - ξ * t) (mem_univ _) t ht).1).deriv
  have hdxx_shift : HasDerivAt (deriv (fun y ↦ galileanShift u₀ ξ y t))
      (deriv (deriv (fun z ↦ u₀ z t)) (x - ξ * t)) x := by
    rw [hdx_eq]
    have h1 : HasDerivAt (fun z ↦ z - ξ * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (ξ * t)
    have hc := hdxx.hasDerivAt.comp x h1
    dsimp only [Function.comp_def] at hc; simpa using hc
  have hcurve : HasDerivAt (fun s ↦ galileanShift u₀ ξ x s)
      (-ξ * deriv (fun z ↦ u₀ z t) (x - ξ * t) + deriv (fun s ↦ u₀ (x - ξ * t) s) t) t := by
    have hj := hjoint (x - ξ * t) t ht
    have hγ : HasDerivAt (fun s ↦ (x - ξ * s, s)) (-ξ, 1) t :=
      (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul ξ)).congr_deriv
        (by ring)).prodMk (hasDerivAt_id t)
    have hγ1 : HasDerivAt (fun z : ℝ ↦ (z, t)) (1, 0) (x - ξ * t) :=
      (hasDerivAt_id (x - ξ * t)).prodMk (hasDerivAt_const (x - ξ * t) t)
    have hγ2 : HasDerivAt (fun s : ℝ ↦ (x - ξ * t, s)) (0, 1) t :=
      (hasDerivAt_const t (x - ξ * t)).prodMk (hasDerivAt_id t)
    have hf := hasDerivAt_uncurry_comp hj hγ rfl
    have h1 : fderiv ℝ (Function.uncurry u₀) (x - ξ * t, t) (1, 0) =
        deriv (fun z ↦ u₀ z t) (x - ξ * t) := (hasDerivAt_uncurry_comp hj hγ1 rfl).deriv.symm
    have h2 : fderiv ℝ (Function.uncurry u₀) (x - ξ * t, t) (0, 1) =
        deriv (fun s ↦ u₀ (x - ξ * t) s) t := (hasDerivAt_uncurry_comp hj hγ2 rfl).deriv.symm
    have hsplit : ((-ξ, (1 : ℝ)) : ℝ × ℝ) = (-ξ) • (1, 0) + (0, 1) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul, h1, h2] at hf
    exact hf.add_const ξ
  refine ⟨hx_shift.differentiableAt, hdxx_shift.differentiableAt, hcurve.differentiableAt, ?_⟩
  rw [TauCeti.PDE.viscousBurgersResidual_apply, hcurve.deriv, hx_shift.deriv, hdxx_shift.deriv,
    galileanShift_apply]
  rw [TauCeti.PDE.viscousBurgersResidual_apply] at hres; linarith

/-- **Whole-space uniqueness for bounded classical 1D viscous Burgers solutions** via
`TauCeti.PDE.eqOn_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_eq_of_eqOn_initial`. -/
theorem eqOn_galileanShift_of_isClassicalViscousBurgersOn {ε T : ℝ} {u₀ u₁ : ℝ → ℝ → ℝ}
    (hu₀ : TauCeti.PDE.IsClassicalViscousBurgersOn ε u₀ Set.univ (Ioo 0 T))
    (hu₁ : TauCeti.PDE.IsClassicalViscousBurgersOn ε u₁ Set.univ (Ioo 0 T))
    (hu₀_cont : ContinuousOn (Function.uncurry u₀) (Set.univ ×ˢ Icc 0 T))
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Set.univ ×ˢ Icc 0 T))
    (hu₀_c2 : ∀ x, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y ↦ u₀ y t) x)
    (hu₁_c2 : ∀ x, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y ↦ u₁ y t) x)
    (hu₀_bdd : Bornology.IsBounded (Function.uncurry u₀ '' (Set.univ ×ˢ Icc 0 T)))
    (hu₁_bdd : Bornology.IsBounded (Function.uncurry u₁ '' (Set.univ ×ˢ Icc 0 T)))
    (hu₀_dx_bdd : ∃ M_x, ∀ x, ∀ t ∈ Ioo 0 T, |deriv (fun y ↦ u₀ y t) x| ≤ M_x)
    (hinit : ∀ x, u₁ x 0 = u₀ x 0) : ∀ x, ∀ t ∈ Icc 0 T, u₁ x t = u₀ x t := by
  let w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t z ↦ u₁ (coord1D z) t - u₀ (coord1D z) t
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hu₀_bdd
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp hu₁_bdd
  obtain ⟨Mx, hMx⟩ := hu₀_dx_bdd
  have hmaps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (coord1D p.2, p.1))
      (Icc 0 T ×ˢ univ) (univ ×ˢ Icc 0 T) := fun _ h ↦ ⟨mem_univ _, h.1⟩
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ) := by
    have hswap : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (coord1D p.2, p.1)) :=
      (coord1D.continuous.comp continuous_snd).prodMk continuous_fst
    exact (hu₁_cont.comp hswap.continuousOn hmaps).sub (hu₀_cont.comp hswap.continuousOn hmaps)
  have heq :=
    TauCeti.PDE.eqOn_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_eq_of_eqOn_initial
      (ι := Fin 1) (a := fun _ _ ↦ ε • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (b := fun t z ↦ EuclideanSpace.single 0 (-u₁ (coord1D z) t))
      (c := fun t z ↦ -deriv (fun y ↦ u₀ y t) (coord1D z))
      (u := w) (v := fun _ _ ↦ 0) (T := T) (Lam := ε) (β := M₁) (γ := Mx)
      (fun _ _ _ ξ ↦ isotropic_quadForm_nonneg hu₀.1.le ξ)
      (fun _ _ x ↦ by simpa using isotropic_trace_le hu₀.1.le x)
      (fun t ht z ↦ by
        rw [PiLp.norm_single, Real.norm_eq_abs, abs_neg]
        have hb1 := hM₁ (u₁ (coord1D z) t)
          ⟨(coord1D z, t), ⟨mem_univ _, Ioo_subset_Icc_self ht⟩, rfl⟩
        rw [Real.norm_eq_abs] at hb1
        exact hb1.trans (le_mul_of_one_le_right (le_trans (abs_nonneg _) hb1)
          (by linarith [norm_nonneg z])))
      (fun t ht z ↦ by linarith [(abs_le.mp (hMx (coord1D z) t ht)).1])
      hw_cont continuousOn_const
      (isBounded_iff_forall_norm_le.mpr ⟨M₁ + M₀, by
        rintro _ ⟨⟨t, z⟩, ⟨ht, -⟩, rfl⟩
        have ha1 := hM₁ (u₁ (coord1D z) t) ⟨(coord1D z, t), ⟨mem_univ _, ht⟩, rfl⟩
        have ha0 := hM₀ (u₀ (coord1D z) t) ⟨(coord1D z, t), ⟨mem_univ _, ht⟩, rfl⟩
        rw [Real.norm_eq_abs] at ha1 ha0
        dsimp only [Function.uncurry, Pi.sub_apply, Pi.zero_apply, w]
        rw [sub_zero, Real.norm_eq_abs]; exact (abs_sub _ _).trans (add_le_add ha1 ha0)⟩)
      (fun t ht z ↦ ((hu₁_c2 (coord1D z) t ht).comp z coord1D.contDiff.contDiffAt).sub
        ((hu₀_c2 (coord1D z) t ht).comp z coord1D.contDiff.contDiffAt))
      (fun _ _ _ ↦ contDiffAt_const)
      (fun t ht z ↦ (hu₁.2 (coord1D z) (mem_univ _) t ht).2.2.1.sub
        (hu₀.2 (coord1D z) (mem_univ _) t ht).2.2.1)
      (fun _ _ _ ↦ differentiableAt_const 0)
      (fun t ht z ↦ by
        have hlap0 : Δ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) z = 0 := by
          simp [laplacian_eq_sum_fderiv_single]
        rw [sum_mul_fderiv_fderiv_smul_one, sum_mul_fderiv_fderiv_smul_one, hlap0]
        simp only [deriv_const, fderiv_const_apply, zero_apply, mul_zero, add_zero]
        have h1 := hu₁.2 (coord1D z) (mem_univ _) t ht
        have h0 := hu₀.2 (coord1D z) (mem_univ _) t ht
        have hdx1 : deriv (fun y ↦ u₁ y t - u₀ y t) = fun y ↦
            deriv (fun y' ↦ u₁ y' t) y - deriv (fun y' ↦ u₀ y' t) y := funext fun y ↦
          deriv_fun_sub (hu₁.2 y (mem_univ _) t ht).1 (hu₀.2 y (mem_univ _) t ht).1
        have hlap_w : Δ (w t) z = deriv (deriv (fun y ↦ u₁ y t)) (coord1D z) -
            deriv (deriv (fun y ↦ u₀ y t)) (coord1D z) := by
          rw [show w t = (fun y ↦ u₁ y t - u₀ y t) ∘ coord1D from rfl, laplacian_comp_coord1D,
            hdx1]
          exact deriv_fun_sub h1.2.1 h0.2.1
        have hfd_w : fderiv ℝ (w t) z (EuclideanSpace.single 0 (-u₁ (coord1D z) t)) =
            -u₁ (coord1D z) t * (deriv (fun y ↦ u₁ y t) (coord1D z) -
              deriv (fun y ↦ u₀ y t) (coord1D z)) := by
          rw [show w t = (fun y ↦ u₁ y t - u₀ y t) ∘ coord1D from rfl, fderiv_comp_coord1D,
            deriv_fun_sub h1.1 h0.1]
        rw [deriv_fun_sub h1.2.2.1 h0.2.2.1, hlap_w, hfd_w]
        have hr1 := h1.2.2.2; have hr0 := h0.2.2.2
        rw [TauCeti.PDE.viscousBurgersResidual_apply] at hr1 hr0; dsimp only [w]; linarith)
      (fun z _ ↦ by dsimp only [w]; exact sub_eq_zero.mpr (hinit (coord1D z)))
  intro x t ht
  have hz0 : w t (coord1D.symm x) = 0 :=
    heq (⟨ht, mem_univ _⟩ : (t, coord1D.symm x) ∈ Icc 0 T ×ˢ univ)
  simpa [w] using sub_eq_zero.mp hz0

/-- **Exact Galilean representation**: every bounded classical solution
`u(t, x, ξ)` of Case I viscous Burgers (`u 0 x ξ = u 0 x 0 + ξ`) satisfies
`u t x ξ = u t (x - ξ * t) 0 + ξ`. -/
theorem case1_burgers_galilean_formula {ε T : ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    (hu_sol : ∀ ξ, TauCeti.PDE.IsClassicalViscousBurgersOn ε (fun y s ↦ u s y ξ)
      Set.univ (Ioo 0 T))
    (hu_cont : ∀ ξ, ContinuousOn (Function.uncurry fun y s ↦ u s y ξ) (Set.univ ×ˢ Icc 0 T))
    (hu_c2 : ∀ ξ x, ∀ t ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun y ↦ u t y ξ) x)
    (hu_bdd : ∀ ξ, Bornology.IsBounded (Function.uncurry (fun y s ↦ u s y ξ) ''
      (Set.univ ×ˢ Icc 0 T)))
    (hu₀_joint : ∀ y, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (Function.uncurry fun y' s ↦ u s y' 0) (y, t))
    (hu₀_dx_bdd : ∃ M_x, ∀ x, ∀ t ∈ Ioo 0 T, |deriv (fun y ↦ u t y 0) x| ≤ M_x)
    (hinit : ∀ x ξ, u 0 x ξ = u 0 x 0 + ξ) :
    ∀ ξ x, ∀ t ∈ Icc 0 T, u t x ξ = u t (x - ξ * t) 0 + ξ := by
  intro ξ x t ht
  let u₀ : ℝ → ℝ → ℝ := fun y s ↦ u s y 0
  have hshift_sol := isClassicalViscousBurgersOn_galileanShift ξ (hu_sol 0) hu₀_joint
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1 - ξ * p.2, p.2))
      (univ ×ˢ Icc 0 T) (univ ×ˢ Icc 0 T) := fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  have hshift_cont : ContinuousOn (Function.uncurry (galileanShift u₀ ξ)) (Set.univ ×ˢ Icc 0 T) :=
    ((hu_cont 0).comp ((continuous_fst.sub
      (continuous_const.mul continuous_snd)).prodMk continuous_snd).continuousOn hmaps).add
      continuousOn_const
  have hshift_c2 : ∀ y, ∀ s ∈ Ioo 0 T, ContDiffAt ℝ 2 (fun z ↦ galileanShift u₀ ξ z s) y :=
    fun y s hs ↦ ((hu_c2 0 (y - ξ * s) s hs).comp y (contDiffAt_id.sub contDiffAt_const)).add
      contDiffAt_const
  have hshift_bdd : Bornology.IsBounded
      (Function.uncurry (galileanShift u₀ ξ) '' (Set.univ ×ˢ Icc 0 T)) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hu_bdd 0)
    refine isBounded_iff_forall_norm_le.mpr ⟨M + |ξ|, ?_⟩
    rintro _ ⟨⟨y, s⟩, ⟨_, hs⟩, rfl⟩
    have hm := hM (u₀ (y - ξ * s) s) ⟨(y - ξ * s, s), ⟨mem_univ _, hs⟩, rfl⟩
    rw [Real.norm_eq_abs] at hm
    simpa only [Function.uncurry_apply_pair, galileanShift_apply, Real.norm_eq_abs] using
      (abs_add_le (u₀ (y - ξ * s) s) ξ).trans (add_le_add_left hm |ξ|)
  have hshift_dx_bdd : ∃ M_x, ∀ y, ∀ s ∈ Ioo 0 T,
      |deriv (fun z ↦ galileanShift u₀ ξ z s) y| ≤ M_x := by
    obtain ⟨Mx, hMx⟩ := hu₀_dx_bdd
    refine ⟨Mx, fun y s hs ↦ ?_⟩
    rw [(hasDerivAt_galileanShift_space (ξ := ξ)
      ((hu_sol 0).2 (y - ξ * s) (mem_univ _) s hs).1).deriv]
    exact hMx (y - ξ * s) s hs
  exact eqOn_galileanShift_of_isClassicalViscousBurgersOn hshift_sol (hu_sol ξ) hshift_cont
    (hu_cont ξ) hshift_c2 (hu_c2 ξ) hshift_bdd (hu_bdd ξ) hshift_dx_bdd
    (fun y ↦ by simp [galileanShift, hinit y ξ]) x t ht

/-- **Parameter derivative in Case I Burgers**:
$\partial_\xi u(t, x, \xi) = 1 - t \, \partial_x u(t, x - \xi t, 0)$. -/
theorem deriv_param_case1_burgers {u : ℝ → ℝ → ℝ → ℝ} {t x ξ : ℝ}
    (hgal : ∀ η, u t x η = u t (x - η * t) 0 + η)
    (hdiff : DifferentiableAt ℝ (fun y ↦ u t y 0) (x - ξ * t)) :
    HasDerivAt (fun η ↦ u t x η) (1 - t * deriv (fun y ↦ u t y 0) (x - ξ * t)) ξ ∧
      deriv (fun η ↦ u t x η) ξ = 1 - t * deriv (fun y ↦ u t y 0) (x - ξ * t) := by
  have hlin : HasDerivAt (fun η ↦ x - η * t) (-t) ξ :=
    ((hasDerivAt_const ξ x).sub ((hasDerivAt_id ξ).mul_const t)).congr_deriv (by ring)
  have hc := (hdiff.hasDerivAt.comp ξ hlin).fun_add (hasDerivAt_id ξ)
  dsimp only [Function.comp_def, id_eq] at hc
  have hd : HasDerivAt (fun η ↦ u t (x - η * t) 0 + η)
      (1 - t * deriv (fun y ↦ u t y 0) (x - ξ * t)) ξ := hc.congr_deriv (by ring)
  have hd' := hd.congr_of_eventuallyEq (f₁ := fun η ↦ u t x η)
    (Filter.Eventually.of_forall hgal)
  exact ⟨hd', hd'.deriv⟩

/-- **Case I global monotonicity & bijectivity** from bounded `u(t, ·, 0)` and `∂_ξ u > 0`. -/
theorem case1_burgers_strictMono_and_bijective {u : ℝ → ℝ → ℝ → ℝ} {t x : ℝ}
    (hgal : ∀ η, u t x η = u t (x - η * t) 0 + η) (hcont : Continuous (fun y ↦ u t y 0))
    (hpos : ∀ η, 0 < deriv (fun η' ↦ u t x η') η) (hbdd : ∃ B, ∀ y, |u t y 0| ≤ B) :
    StrictMono (fun ξ ↦ u t x ξ) ∧ Function.Bijective (fun ξ ↦ u t x ξ) := by
  have hsm : StrictMono (fun ξ ↦ u t x ξ) := strictMono_of_deriv_pos hpos
  refine ⟨hsm, hsm.injective, fun v ↦ ?_⟩
  obtain ⟨B, hB⟩ := hbdd
  have hc_u : Continuous (fun η ↦ u t x η) := by
    rw [show (fun η ↦ u t x η) = fun η ↦ u t (x - η * t) 0 + η from funext hgal]
    exact (hcont.comp (continuous_const.sub (continuous_id.mul continuous_const))).add continuous_id
  have hlo : u t x (v - B - 1) ≤ v := by
    rw [hgal]; linarith [(abs_le.mp (hB (x - (v - B - 1) * t))).2]
  have hhi : v ≤ u t x (v + B + 1) := by
    rw [hgal]; linarith [(abs_le.mp (hB (x - (v + B + 1) * t))).1]
  obtain ⟨ξ, -, hξ⟩ := intermediate_value_Icc
    (by linarith [abs_nonneg (u t 0 0), hB 0] : v - B - 1 ≤ v + B + 1)
    hc_u.continuousOn (⟨hlo, hhi⟩ : v ∈ Icc _ _)
  exact ⟨ξ, hξ⟩

/-- Unclosed Case I Burgers conditional drift (, restoring `ε`):
$m(t, x, v) = \varepsilon \, \partial_x^2 u(t, x, \Xi_{t,x}^{-1}(v))$. -/
@[expose] def case1BurgersDrift (ε : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ :=
  ε * deriv (deriv (fun y ↦ u t y (Function.invFun (fun ξ ↦ u t x ξ) v))) x

lemma case1BurgersDrift_def (ε : ℝ) (u : ℝ → ℝ → ℝ → ℝ) :
    case1BurgersDrift ε u = fun t x v ↦
      ε * deriv (deriv (fun y ↦ u t y (Function.invFun (fun ξ ↦ u t x ξ) v))) x := rfl

/-- **Equation**:
`m(t, x, v) = ε * ∂_x^2 u(t, x - Ξ_{t,x}^{-1}(v) t, 0)`. -/
theorem case1BurgersDrift_eq_zero_slice {ε : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {t x v : ℝ}
    (hgal : ∀ y ξ, u t y ξ = u t (y - ξ * t) 0 + ξ)
    (hdiff1 : ∀ y, DifferentiableAt ℝ (fun z ↦ u t z 0)
      (y - Function.invFun (fun ξ ↦ u t x ξ) v * t))
    (hdiff2 : DifferentiableAt ℝ (deriv (fun z ↦ u t z 0))
      (x - Function.invFun (fun ξ ↦ u t x ξ) v * t)) :
    case1BurgersDrift ε u t x v =
      ε * deriv (deriv (fun z ↦ u t z 0)) (x - Function.invFun (fun ξ ↦ u t x ξ) v * t) := by
  let ξ := Function.invFun (fun η ↦ u t x η) v
  have hdx : deriv (fun y ↦ u t y ξ) = fun y ↦ deriv (fun z ↦ u t z 0) (y - ξ * t) := by
    ext y
    rw [show (fun z ↦ u t z ξ) = fun z ↦ u t (z - ξ * t) 0 + ξ from funext fun z ↦ hgal z ξ]
    have h1 : HasDerivAt (fun z ↦ z - ξ * t) 1 y := by
      simpa using (hasDerivAt_id y).sub_const (ξ * t)
    have hc := ((hdiff1 y).hasDerivAt.comp y h1).add_const ξ
    dsimp only [Function.comp_def] at hc; simpa using hc.deriv
  have hd2 : deriv (deriv (fun y ↦ u t y ξ)) x = deriv (deriv (fun z ↦ u t z 0)) (x - ξ * t) := by
    rw [hdx]
    have h1 : HasDerivAt (fun z ↦ z - ξ * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (ξ * t)
    have hc := hdiff2.hasDerivAt.comp x h1
    dsimp only [Function.comp_def] at hc; simpa using hc.deriv
  rw [case1BurgersDrift, hd2]

/-- **Proposition (, periodicity in `v`)**:
`m(t, x, v + 2π / t) = m(t, x, v)` for `t > 0`. -/
theorem case1BurgersDrift_periodic {ε : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {t x v : ℝ} (ht : 0 < t)
    (hgal : ∀ y ξ, u t y ξ = u t (y - ξ * t) 0 + ξ)
    (hper : ∀ y, u t (y + 2 * Real.pi) 0 = u t y 0)
    (hbij : Function.Bijective (fun ξ ↦ u t x ξ))
    (hdiff1 : ∀ y ξ, DifferentiableAt ℝ (fun z ↦ u t z 0) (y - ξ * t))
    (hdiff2 : ∀ ξ, DifferentiableAt ℝ (deriv (fun z ↦ u t z 0)) (x - ξ * t)) :
    case1BurgersDrift ε u t x (v + 2 * Real.pi / t) = case1BurgersDrift ε u t x v := by
  have hper_sub : ∀ y, u t (y - 2 * Real.pi) 0 = u t y 0 := fun y ↦ by
    rw [← hper (y - 2 * Real.pi), sub_add_cancel]
  have hshift : ∀ ξ, u t x (ξ + 2 * Real.pi / t) = u t x ξ + 2 * Real.pi / t := fun ξ ↦ by
    rw [hgal x (ξ + 2 * Real.pi / t), hgal x ξ,
      show x - (ξ + 2 * Real.pi / t) * t = (x - ξ * t) - 2 * Real.pi by
        field_simp [ht.ne']; ring, hper_sub]; ring
  have hinv_shift : Function.invFun (fun ξ ↦ u t x ξ) (v + 2 * Real.pi / t) =
      Function.invFun (fun ξ ↦ u t x ξ) v + 2 * Real.pi / t := by
    apply hbij.injective
    change (fun ξ ↦ u t x ξ) (Function.invFun (fun ξ ↦ u t x ξ) (v + 2 * Real.pi / t)) =
      u t x (Function.invFun (fun ξ ↦ u t x ξ) v + 2 * Real.pi / t)
    rw [Function.rightInverse_invFun hbij.surjective, hshift]
    change v + 2 * Real.pi / t =
      (fun ξ ↦ u t x ξ) (Function.invFun (fun ξ ↦ u t x ξ) v) + 2 * Real.pi / t
    rw [Function.rightInverse_invFun hbij.surjective]
  rw [case1BurgersDrift_eq_zero_slice hgal (fun y ↦ hdiff1 y _) (hdiff2 _),
    case1BurgersDrift_eq_zero_slice hgal (fun y ↦ hdiff1 y _) (hdiff2 _), hinv_shift]
  let ξ₀ := Function.invFun (fun ξ ↦ u t x ξ) v
  have hsh : x - (ξ₀ + 2 * Real.pi / t) * t = (x - ξ₀ * t) - 2 * Real.pi := by
    field_simp [ht.ne']; ring
  have hdx_per : (fun w ↦ deriv (fun z ↦ u t z 0) (w + 2 * Real.pi)) =
      deriv (fun w ↦ u t w 0) := funext fun w ↦ by
    have hd1 : HasDerivAt (fun z ↦ u t z 0) (deriv (fun z ↦ u t z 0) (w + 2 * Real.pi))
        (w + 2 * Real.pi) := by simpa using (hdiff1 (w + 2 * Real.pi) 0).hasDerivAt
    have h1 : HasDerivAt (fun y ↦ y + 2 * Real.pi) 1 w := by
      simpa using (hasDerivAt_id w).add_const (2 * Real.pi)
    have hd2 := hd1.comp w h1
    dsimp only [Function.comp_def] at hd2; simp only [hper, mul_one] at hd2; exact hd2.deriv.symm
  have hd2_sh : HasDerivAt (deriv (fun z ↦ u t z 0))
      (deriv (deriv (fun z ↦ u t z 0)) (x - ξ₀ * t)) (x - ξ₀ * t - 2 * Real.pi + 2 * Real.pi) := by
    rw [sub_add_cancel]; exact (hdiff2 ξ₀).hasDerivAt
  have h1 : HasDerivAt (fun y ↦ y + 2 * Real.pi) 1 (x - ξ₀ * t - 2 * Real.pi) := by
    simpa using (hasDerivAt_id (x - ξ₀ * t - 2 * Real.pi)).add_const (2 * Real.pi)
  have hd2_at := hd2_sh.comp (x - ξ₀ * t - 2 * Real.pi) h1
  dsimp only [Function.comp_def] at hd2_at; rw [hdx_per, mul_one] at hd2_at
  rw [hsh, hd2_at.deriv]

/-- **Proposition (, spatial translation)**:
`m(t, x, v) = m(t, 0, v - x / t)` for `t > 0`. -/
theorem case1BurgersDrift_translation {ε : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {t x v : ℝ} (ht : 0 < t)
    (hgal : ∀ y ξ, u t y ξ = u t (y - ξ * t) 0 + ξ)
    (hbij0 : Function.Bijective (fun ξ ↦ u t 0 ξ)) (hbijx : Function.Bijective (fun ξ ↦ u t x ξ))
    (hdiff1 : ∀ y ξ, DifferentiableAt ℝ (fun z ↦ u t z 0) (y - ξ * t))
    (hdiff2 : ∀ y ξ, DifferentiableAt ℝ (deriv (fun z ↦ u t z 0)) (y - ξ * t)) :
    case1BurgersDrift ε u t x v = case1BurgersDrift ε u t 0 (v - x / t) := by
  let ξ := Function.invFun (fun η ↦ u t 0 η) (v - x / t)
  have hξ : u t 0 ξ = v - x / t := Function.rightInverse_invFun hbij0.surjective _
  have hinv_eq : Function.invFun (fun η ↦ u t x η) v = ξ + x / t := by
    apply hbijx.injective
    conv_lhs => rw [Function.rightInverse_invFun hbijx.surjective]
    change v = u t x (ξ + x / t)
    rw [hgal x (ξ + x / t), show x - (ξ + x / t) * t = 0 - ξ * t by field_simp [ht.ne']; ring]
    have h0 := hgal 0 ξ; linarith
  rw [case1BurgersDrift_eq_zero_slice hgal (fun y ↦ hdiff1 y _) (hdiff2 x _),
    case1BurgersDrift_eq_zero_slice hgal (fun y ↦ hdiff1 y _) (hdiff2 0 _), hinv_eq,
    show x - (ξ + x / t) * t = 0 - ξ * t by field_simp [ht.ne']; ring]

/-- **Concrete Case I non-vacuity witness** built from `TauCeti.PDE.woodBurgersSol 2 ε`. -/
theorem woodBurgersCase1Witness {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    let v₀ : ℝ → ℝ → ℝ := fun x t ↦
      (1 / Real.pi) * TauCeti.PDE.woodBurgersSol 2 ε (x / Real.pi) (t / Real.pi ^ 2)
    let u : ℝ → ℝ → ℝ → ℝ := fun t x ξ ↦ v₀ (x - ξ * t) t + ξ
    T / 2 ∈ Ioo 0 T ∧
      (∀ ξ, TauCeti.PDE.IsClassicalViscousBurgersOn ε (fun x t ↦ u t x ξ) Set.univ (Ioo 0 T)) ∧
      (∀ t x, v₀ (x + 2 * Real.pi) t = v₀ x t) ∧
      (u 0 (Real.pi / 2) 0 = ε) ∧
      (case1BurgersDrift ε u 0 (Real.pi / 2) ε = -(ε ^ 2) / 2) := by
  intro v₀ u
  have hpi := Real.pi_ne_zero
  have hv₀_sol : TauCeti.PDE.IsClassicalViscousBurgersOn ε v₀ Set.univ (Ioo 0 T) := by
    have hw := TauCeti.PDE.isClassicalViscousBurgersOn_woodBurgersSol one_lt_two hε
      (I := Ioo (0 : ℝ) (T / Real.pi ^ 2)) (fun _ h ↦ h.1.le)
    refine ⟨hε, fun x _ t ht ↦ ?_⟩
    have ht' : t / Real.pi ^ 2 ∈ Ioo (0 : ℝ) (T / Real.pi ^ 2) :=
      ⟨div_pos ht.1 (sq_pos_of_pos Real.pi_pos),
        div_lt_div_of_pos_right ht.2 (sq_pos_of_pos Real.pi_pos)⟩
    obtain ⟨hdx, hdxx, hdt, hres⟩ := hw.2 (x / Real.pi) (mem_univ _) (t / Real.pi ^ 2) ht'
    have hd1 : HasDerivAt (fun y ↦ v₀ y t) ((1 / Real.pi ^ 2) *
        deriv (fun y ↦ TauCeti.PDE.woodBurgersSol 2 ε y (t / Real.pi ^ 2)) (x / Real.pi)) x := by
      simpa [v₀] using ((hdx.hasDerivAt.comp x ((hasDerivAt_id x).div_const Real.pi)).const_mul
        (1 / Real.pi)).congr_deriv (by field_simp [hpi])
    have hdx_eq : deriv (fun y ↦ v₀ y t) = fun y ↦ (1 / Real.pi ^ 2) *
        deriv (fun z ↦ TauCeti.PDE.woodBurgersSol 2 ε z (t / Real.pi ^ 2)) (y / Real.pi) :=
      funext fun y ↦ (((((hw.2 (y / Real.pi) (mem_univ _) (t / Real.pi ^ 2) ht').1.hasDerivAt.comp
        y ((hasDerivAt_id y).div_const Real.pi)).const_mul (1 / Real.pi)).congr_deriv
        (by field_simp [hpi]))).deriv
    have hd2 : HasDerivAt (deriv (fun y ↦ v₀ y t)) ((1 / Real.pi ^ 3) * deriv (deriv
        (fun z ↦ TauCeti.PDE.woodBurgersSol 2 ε z (t / Real.pi ^ 2))) (x / Real.pi)) x := by
      rw [hdx_eq]; exact ((hdxx.hasDerivAt.comp x ((hasDerivAt_id x).div_const Real.pi)).const_mul
        (1 / Real.pi ^ 2)).congr_deriv (by field_simp [hpi])
    have hdt1 : HasDerivAt (fun s ↦ v₀ x s) ((1 / Real.pi ^ 3) *
        deriv (fun s ↦ TauCeti.PDE.woodBurgersSol 2 ε (x / Real.pi) s) (t / Real.pi ^ 2)) t := by
      simpa [v₀] using
        ((hdt.hasDerivAt.comp t ((hasDerivAt_id t).div_const (Real.pi ^ 2))).const_mul
          (1 / Real.pi)).congr_deriv (by field_simp [hpi])
    refine ⟨hd1.differentiableAt, hd2.differentiableAt, hdt1.differentiableAt, ?_⟩
    rw [TauCeti.PDE.viscousBurgersResidual_apply, hdt1.deriv, hd1.deriv, hd2.deriv]
    rw [TauCeti.PDE.viscousBurgersResidual_apply] at hres; dsimp only [v₀]; field_simp [hpi]
    linear_combination hres
  have hv₀_joint : ∀ y, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (Function.uncurry v₀) (y, t) := by
    intro y t ht
    have heq : Function.uncurry v₀ = fun p : ℝ × ℝ ↦ (1 / Real.pi) *
        ((2 * ε * Real.pi * Real.exp (-ε * Real.pi ^ 2 * (p.2 / Real.pi ^ 2)) *
          Real.sin (Real.pi * (p.1 / Real.pi))) /
          TauCeti.PDE.woodHeatPotential 2 ε (p.1 / Real.pi) (p.2 / Real.pi ^ 2)) := by
      ext ⟨a, b⟩; exact congrArg ((1 / Real.pi) * ·) (TauCeti.PDE.woodBurgersSol_eq 2 ε _ _)
    have hpot : TauCeti.PDE.woodHeatPotential 2 ε (y / Real.pi) (t / Real.pi ^ 2) ≠ 0 :=
      TauCeti.PDE.woodHeatPotential_ne_zero one_lt_two hε.le
        (div_pos ht.1 (sq_pos_of_pos Real.pi_pos)).le
    have hid : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p) (y, t) := differentiableAt_id
    have hf1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) (y, t) := hid.fst
    have hs1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) (y, t) := hid.snd
    have hfst : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 / Real.pi) (y, t) :=
      hf1.mul_const Real.pi⁻¹
    have hsnd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 / Real.pi ^ 2) (y, t) :=
      hs1.mul_const (Real.pi ^ 2)⁻¹
    have hpot_d : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦
        TauCeti.PDE.woodHeatPotential 2 ε (p.1 / Real.pi) (p.2 / Real.pi ^ 2)) (y, t) :=
      ((TauCeti.PDE.contDiff_woodHeatPotential 2 ε).differentiable (by simp) _).comp (y, t)
        (hfst.prodMk hsnd)
    have hnum_d : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦
        2 * ε * Real.pi * Real.exp (-ε * Real.pi ^ 2 * (p.2 / Real.pi ^ 2)) *
          Real.sin (Real.pi * (p.1 / Real.pi))) (y, t) :=
      ((differentiableAt_const _).mul ((hsnd.const_mul _).exp)).mul ((hfst.const_mul _).sin)
    rw [heq]
    exact (differentiableAt_const _).mul (hnum_d.mul (hpot_d.inv hpot))
  refine ⟨⟨half_pos hT, half_lt_self hT⟩,
    fun ξ ↦ isClassicalViscousBurgersOn_galileanShift ξ hv₀_sol hv₀_joint,
    fun t x ↦ ?_, ?_, ?_⟩
  · simp only [v₀, TauCeti.PDE.woodBurgersSol_eq, TauCeti.PDE.woodHeatPotential_apply]
    rw [show Real.pi * ((x + 2 * Real.pi) / Real.pi) = Real.pi * (x / Real.pi) + 2 * Real.pi by
      field_simp [hpi], Real.sin_add_two_pi, Real.cos_add_two_pi]
  · have hhalf := TauCeti.PDE.woodBurgersSol_half_zero 2 ε
    simp only [u, v₀, sub_zero, zero_mul, zero_div, show (Real.pi / 2) / Real.pi = 1 / 2 by
      field_simp [hpi], hhalf]; field_simp [hpi]; simp
  · have hzero : ∀ y, v₀ y 0 = 2 * ε * Real.sin y / (2 + Real.cos y) := fun y ↦ by
      simp only [v₀, zero_div, TauCeti.PDE.woodBurgersSol_eq, TauCeti.PDE.woodHeatPotential_apply,
        mul_zero, Real.exp_zero, one_mul, mul_div_cancel₀ _ hpi]; field_simp [hpi]
    have hinv0 : Function.invFun (fun ξ ↦ u 0 (Real.pi / 2) ξ) ε = 0 := by
      have hinj : Function.Injective (fun ξ ↦ u 0 (Real.pi / 2) ξ) := fun a b h ↦ by
        simp only [u, mul_zero, sub_zero] at h; linarith
      have h0 : (fun ξ ↦ u 0 (Real.pi / 2) ξ) 0 = ε := by
        simp only [u, mul_zero, sub_zero, hzero, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
      rw [← h0, Function.leftInverse_invFun hinj]
    rw [case1BurgersDrift, hinv0]
    have hd1 : deriv (fun y ↦ u 0 y 0) = fun y ↦
        2 * ε * (2 * Real.cos y + 1) / (2 + Real.cos y) ^ 2 := by
      ext y; simp only [u, mul_zero, sub_zero, hzero, add_zero]
      have hne : 2 + Real.cos y ≠ 0 := by linarith [Real.neg_one_le_cos y]
      have hd := ((Real.hasDerivAt_sin y).const_mul (2 * ε)).fun_div
        ((hasDerivAt_const y 2).fun_add (Real.hasDerivAt_cos y)) hne
      rw [hd.deriv]; congr 1; linear_combination (2 * ε) * Real.sin_sq_add_cos_sq y
    rw [hd1]
    have hd2 := ((((Real.hasDerivAt_cos (Real.pi / 2)).const_mul 2).add_const 1).const_mul
      (2 * ε)).fun_div (((hasDerivAt_const (Real.pi / 2) 2).fun_add
        (Real.hasDerivAt_cos (Real.pi / 2))).pow 2) (by simp)
    have hd2_eq : deriv (fun y ↦ 2 * ε * (2 * Real.cos y + 1) / (2 + Real.cos y) ^ 2)
        (Real.pi / 2) = _ := hd2.deriv
    rw [hd2_eq]; norm_num; ring

end CaseIBurgers

end Papers.arxiv_2509_05039
end
