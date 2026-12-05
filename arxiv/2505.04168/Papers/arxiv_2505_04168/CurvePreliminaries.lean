module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.EMetricSpace.RectifiableCurve
public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UnitInterval
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
public import TauCeti.Topology.MetricSpace.Length
import TauCeti.Analysis.SpecialFunctions.CantorFunction
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.EMetricSpace.CurveLength

/-! # Preliminaries on Curves in Metric Spaces
Curve, length, constant-speed, PPC defs & Appendix A (`arXiv:2505.04168`, `main.tex:524-585`,
`1991-2350`). Errata: `reparam_ac_counterexample`, `≤` in `arzela_ascoli_modulus`. -/

public section
namespace Papers.arxiv_2505_04168
open MeasureTheory Set Filter Function TauCeti
open scoped NNReal ENNReal unitInterval Topology
local notation "ext₀" => IccExtend zero_le_one
private lemma u01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
private lemma ext_mem {X : Type*} (γ : I → X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ext₀ γ t = γ ⟨t, ht⟩ := IccExtend_of_mem zero_le_one γ ht
private lemma surj_of_endpoints {φ : C(I, I)} (h0 : φ 0 = 0) (h1 : φ 1 = 1) : Surjective φ :=
  fun s ↦ (intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) φ.continuous.continuousOn <| by
    rw [h0, h1]; exact s.2).imp fun _ h ↦ h.2

section CoreDefs
variable {X : Type*}
theorem eVariationOn_IccExtend [PseudoEMetricSpace X] (γ : I → X) :
    eVariationOn (IccExtend zero_le_one γ) (Icc 0 1) = curveLength γ := by
  rw [← curveLength_domRestrict]; exact curveLength_congr fun t ↦ ext_mem γ t.2
variable [PseudoMetricSpace X]
/-- A curve `γ : C(I, X)` is AC if `IccExtend zero_le_one γ` is AC on `[0, 1]`. -/
def IsACCurve (γ : C(I, X)) : Prop := AbsolutelyContinuousOnInterval (IccExtend zero_le_one γ) 0 1
theorem isACCurve_def (γ : C(I, X)) :
    IsACCurve γ = AbsolutelyContinuousOnInterval (IccExtend zero_le_one γ) 0 1 := by rfl
theorem isACCurve_iff (γ : C(I, X)) :
    IsACCurve γ ↔ AbsolutelyContinuousOnInterval (IccExtend zero_le_one γ) 0 1 := by rfl
theorem IsACCurve.continuousOn {γ : C(I, X)} (hγ : IsACCurve γ) :
    ContinuousOn (IccExtend zero_le_one γ) (Icc 0 1) := u01 ▸ hγ.continuousOn'
theorem IsACCurve.boundedVariationOn {γ : C(I, X)} (hγ : IsACCurve γ) :
    BoundedVariationOn (IccExtend zero_le_one γ) (Icc 0 1) := u01 ▸ hγ.boundedVariationOn'
theorem IsACCurve.curveLength_lt_top {γ : C(I, X)} (hγ : IsACCurve γ) : curveLength ⇑γ < ⊤ :=
  eVariationOn_IccExtend (γ : I → X) ▸ lt_top_iff_ne_top.mpr hγ.boundedVariationOn
theorem isACCurve_of_lipschitzWith {K : ℝ≥0} {γ : C(I, X)} (hγ : LipschitzWith K γ) :
    IsACCurve γ := (hγ.comp (.projIcc zero_le_one)).lipschitzOnWith.absolutelyContinuousOnInterval
@[simp] theorem isACCurve_const (x : X) : IsACCurve (ContinuousMap.const I x) :=
  isACCurve_of_lipschitzWith (K := 0) fun _ _ ↦ by simp
/-- Real-valued total arc length of `γ : C(I, X)`. -/
noncomputable def curveLen (γ : C(I, X)) : ℝ := (curveLength (γ : I → X)).toReal
theorem curveLen_def (γ : C(I, X)) : curveLen γ = (curveLength (γ : I → X)).toReal := by rfl
theorem curveLen_nonneg (γ : C(I, X)) : 0 ≤ curveLen γ := ENNReal.toReal_nonneg
private lemma eVar_toReal (γ : C(I, X)) : (eVariationOn (ext₀ γ) (Icc 0 1)).toReal = curveLen γ :=
  congrArg ENNReal.toReal (eVariationOn_IccExtend (γ : I → X))
@[simp] theorem curveLen_const (x : X) : curveLen (ContinuousMap.const I x) = 0 := by
  simp [curveLen_def, show (⇑(ContinuousMap.const I x)) = fun _ : I ↦ x from rfl]
theorem ofReal_curveLen_eq_curveLength {γ : C(I, X)} (hγ : IsACCurve γ) :
    ENNReal.ofReal (curveLen γ) = curveLength (γ : I → X) :=
  curveLen_def γ ▸ ENNReal.ofReal_toReal hγ.curveLength_lt_top.ne
theorem curveLen_le_lipschitz {K : ℝ≥0} {γ : C(I, X)} (hγ : LipschitzWith K γ) : curveLen γ ≤ K :=
  curveLen_def γ ▸ curveLength_def (γ : I → X) ▸ ENNReal.toReal_le_of_le_ofReal K.coe_nonneg
    (by simpa using hγ.eVariationOn_unitInterval_le)
theorem dist_le_curveLen {γ : C(I, X)} (hγ : IsACCurve γ) (s t : I) :
    dist (γ s) (γ t) ≤ curveLen γ := (ENNReal.ofReal_le_ofReal_iff (curveLen_nonneg γ)).mp <| by
  rw [ofReal_curveLen_eq_curveLength hγ, ← edist_dist]
  exact eVariationOn.edist_le γ trivial trivial
theorem curveLen_eq_lintegral_metricDerivative {γ : C(I, X)} (hγ : IsACCurve γ) :
    ENNReal.ofReal (curveLen γ) =
      ∫⁻ t in Ioc 0 1, metricDerivative (IccExtend zero_le_one γ) t := by
  rw [ofReal_curveLen_eq_curveLength hγ, ← eVariationOn_IccExtend]
  simpa [u01, uIoc_of_le zero_le_one] using hγ.eVariationOn_eq_lintegral_metricDerivative
/-- `γ : C(I, X)` has constant speed if variation on `[x, y] ⊆ [0, 1]` is `L * (y - x)`. -/
def HasConstSpeed (γ : C(I, X)) : Prop :=
  HasConstantSpeedOnWith (IccExtend zero_le_one γ) (Icc 0 1) (curveLen γ).toNNReal
theorem hasConstSpeed_def (γ : C(I, X)) : HasConstSpeed γ =
    HasConstantSpeedOnWith (IccExtend zero_le_one γ) (Icc 0 1) (curveLen γ).toNNReal := by rfl
theorem hasConstSpeed_iff (γ : C(I, X)) : HasConstSpeed γ ↔
    HasConstantSpeedOnWith (IccExtend zero_le_one γ) (Icc 0 1) (curveLen γ).toNNReal := by rfl
@[simp] theorem hasConstSpeed_const (x : X) : HasConstSpeed (ContinuousMap.const I x) := by
  rw [hasConstSpeed_iff, curveLen_const, Real.toNNReal_zero, hasConstantSpeedOnWith_zero_iff]
  exact fun _ hs _ ht ↦ by simp [ext_mem, hs, ht]
theorem HasConstSpeed.lipschitzWith {γ : C(I, X)} (hγ : HasConstSpeed γ) :
    LipschitzWith (curveLen γ).toNNReal γ := fun s t ↦ by
  simpa [Subtype.edist_eq, ext_mem, s.2, t.2] using hγ.lipschitzOnWith s.2 t.2
theorem HasConstSpeed.isACCurve {γ : C(I, X)} (hγ : HasConstSpeed γ) : IsACCurve γ :=
  isACCurve_of_lipschitzWith hγ.lipschitzWith
theorem HasConstSpeed.ae_metricDerivative_eq {γ : C(I, X)} (hγ : HasConstSpeed γ) : ∀ᵐ t,
    t ∈ Icc (0 : ℝ) 1 → metricDerivative (IccExtend zero_le_one γ) t =
      ENNReal.ofReal (curveLen γ) := by
  have hae := (u01 ▸ (hasConstSpeed_iff γ).mp hγ).ae_metricDerivative_eq
  rw [EventuallyEq, u01, ae_restrict_iff' measurableSet_Icc] at hae; exact hae.mono fun t ht hm ↦
    by rw [ht hm, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (curveLen_nonneg γ)]
theorem hasConstSpeed_of_lipschitzWith_curveLen {γ : C(I, X)}
    (hγ : LipschitzWith (curveLen γ).toNNReal γ) : HasConstSpeed γ := by
  let L := (curveLen γ).toNNReal; have hac := isACCurve_of_lipschitzWith hγ
  have hLip : LipschitzWith L (ext₀ γ) := mul_one L ▸ hγ.comp (.projIcc zero_le_one)
  have hint : ∫⁻ t in Ioc (0 : ℝ) 1, metricDerivative (ext₀ γ) t = L := by
    rw [← curveLen_eq_lintegral_metricDerivative hac, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (curveLen_nonneg γ)]
  have hae := ae_eq_of_ae_le_of_lintegral_le ((ae_restrict_iff' measurableSet_Ioc).mpr <|
    (volume.ae_ne 1).mono fun _ h1 ht ↦ hLip.lipschitzOnWith.metricDerivative_le (Icc_mem_nhds
      ht.1 (lt_of_le_of_ne ht.2 h1))) (hint ▸ ENNReal.coe_ne_top) aemeasurable_const (by
        simp [hint])
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc, ← u01] at hae; exact (hasConstSpeed_iff γ).mpr <|
    u01 ▸ ((isACCurve_iff γ).mp hac).hasConstantSpeedOnWith_of_ae_metricDerivative_eq hae
section PPC
variable [MeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) (γ : C(I, X))
/-- Expected squared distance term of `PPC`. -/
noncomputable def ppcFit : ℝ := ∫ x, (Metric.infDist x (Set.range γ)) ^ 2 ∂(Λ : Measure X)
theorem ppcFit_def :
    ppcFit Λ γ = ∫ x, (Metric.infDist x (Set.range γ)) ^ 2 ∂(Λ : Measure X) := by rfl
/-- Penalized principal curve functional `PPC(Λ; β)(γ)`. -/
noncomputable def ppc : ℝ := ppcFit Λ γ + β * curveLen γ
theorem ppc_def : ppc Λ β γ = ppcFit Λ γ + β * curveLen γ := by rfl
/-- Minimizer of `PPC(Λ; β)` over AC curves. -/
def IsPPCMinimizer : Prop := IsACCurve γ ∧ ∀ η : C(I, X), IsACCurve η → ppc Λ β γ ≤ ppc Λ β η
theorem isPPCMinimizer_def : IsPPCMinimizer Λ β γ =
    (IsACCurve γ ∧ ∀ η : C(I, X), IsACCurve η → ppc Λ β γ ≤ ppc Λ β η) := by rfl
theorem isPPCMinimizer_iff : IsPPCMinimizer Λ β γ ↔
    IsACCurve γ ∧ ∀ η : C(I, X), IsACCurve η → ppc Λ β γ ≤ ppc Λ β η := by rfl
end PPC
/-- Time-reversal `t ↦ γ (1 - t)` of `γ : C(I, X)`. -/
def reverseCurve (γ : C(I, X)) : C(I, X) := γ.comp ⟨σ, unitInterval.continuous_symm⟩
theorem reverseCurve_def (γ : C(I, X)) :
    reverseCurve γ = γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ := by rfl
@[simp] theorem reverseCurve_apply (γ : C(I, X)) (t : I) : reverseCurve γ t = γ (σ t) := by rfl
@[simp] theorem reverseCurve_reverseCurve (γ : C(I, X)) :
    reverseCurve (reverseCurve γ) = γ := by ext t; simp
@[simp] theorem range_reverseCurve (γ : C(I, X)) : Set.range (reverseCurve γ) = Set.range γ := by
  rw [show (⇑(reverseCurve γ)) = γ ∘ σ from rfl, range_comp,
    unitInterval.symm_bijective.surjective.range_eq, image_univ]
@[simp] theorem isACCurve_reverseCurve_iff (γ : C(I, X)) :
    IsACCurve (reverseCurve γ) ↔ IsACCurve γ := by
  have h (η : C(I, X)) (hη : IsACCurve η) : IsACCurve (reverseCurve η) := (hη.comp_affine (-1) 1
    fun _ ht ↦ by rw [u01] at ht ⊢; constructor <;> linarith [ht.1, ht.2]).congr fun _ ht ↦ by
    rw [u01] at ht; rw [comp_apply, ext_mem _ ht, ext_mem _ ⟨by linarith [ht.2],
      by linarith [ht.1]⟩, reverseCurve_apply]; exact congrArg η (Subtype.ext (by simp; ring))
  exact ⟨fun hr ↦ reverseCurve_reverseCurve γ ▸ h (reverseCurve γ) hr, h γ⟩
@[simp] theorem curveLen_reverseCurve (γ : C(I, X)) :
    curveLen (reverseCurve γ) = curveLen γ := by
  rw [curveLen_def, curveLen_def, curveLength_def, curveLength_def, show (⇑(reverseCurve γ)) =
    γ ∘ σ from rfl, eVariationOn.comp_eq_of_antitoneOn _ _ fun _ _ _ _ h ↦
    unitInterval.strictAnti_symm.antitone h, image_univ,
    unitInterval.symm_bijective.surjective.range_eq]
@[simp] theorem hasConstSpeed_reverseCurve_iff (γ : C(I, X)) :
    HasConstSpeed (reverseCurve γ) ↔ HasConstSpeed γ := by
  have h (η : C(I, X)) (hη : HasConstSpeed η) : HasConstSpeed (reverseCurve η) :=
    hasConstSpeed_of_lipschitzWith_curveLen fun s t ↦ by
      have hed : edist (σ s) (σ t) = edist s t := by simp only [edist_dist, Subtype.dist_eq,
        Real.dist_eq, unitInterval.coe_symm_eq, sub_sub_sub_cancel_left, abs_sub_comm]
      simpa [reverseCurve_apply, curveLen_reverseCurve, hed] using hη.lipschitzWith (σ s) (σ t)
  exact ⟨fun hr ↦ reverseCurve_reverseCurve γ ▸ h (reverseCurve γ) hr, h γ⟩
@[simp] theorem ppcFit_reverseCurve [MeasurableSpace X] (Λ : ProbabilityMeasure X) (γ : C(I, X)) :
    ppcFit Λ (reverseCurve γ) = ppcFit Λ γ := by simp [ppcFit_def]
@[simp] theorem ppc_reverseCurve [MeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ)
    (γ : C(I, X)) : ppc Λ β (reverseCurve γ) = ppc Λ β γ := by simp [ppc_def]
end CoreDefs

section ConstSpeedReparam
variable {X : Type*} [MetricSpace X]
private lemma naturalParam_lipschitz {γ : C(I, X)} (h : 0 < curveLen γ) : LipschitzWith (curveLen
    γ).toNNReal (fun s : I ↦ naturalParameterization (ext₀ γ) (Icc 0 1) 0 (curveLen γ * s)) := by
  have hBV : BoundedVariationOn (ext₀ γ) (Icc 0 1) := fun ht ↦ by
    rw [eVariationOn_IccExtend] at ht; simp [curveLen_def, ht] at h
  have hus := hBV.hasUnitSpeedOn_naturalParameterization (γ.continuous.comp
    continuous_projIcc).continuousOn zero_le_one; rw [eVar_toReal] at hus; intro s t
  simpa [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ h.le, ← ENNReal.ofReal_mul
    h.le, Subtype.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg h.le] using
    hus.lipschitzOnWith ⟨mul_nonneg h.le s.2.1, mul_le_of_le_one_right h.le s.2.2⟩
      ⟨mul_nonneg h.le t.2.1, mul_le_of_le_one_right h.le t.2.2⟩
private lemma eq_const_of_curveLen_nonpos {γ : C(I, X)} (hγ : IsACCurve γ) (h : ¬ 0 < curveLen γ)
    (t : I) : γ t = γ 0 := dist_eq_zero.mp <| le_antisymm ((le_antisymm (not_lt.mp h)
  (curveLen_nonneg γ)) ▸ dist_le_curveLen hγ t 0) dist_nonneg
private lemma range_eq_of_endpoints {γ γ_hat : C(I, X)} {φ : C(I, I)} (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hcomp : ∀ t, γ t = γ_hat (φ t)) : range γ_hat = range γ := Subset.antisymm (fun _ ⟨s, hs⟩ ↦
  let ⟨t, ht⟩ := surj_of_endpoints h0 h1 s; ⟨t, (hcomp t).trans (ht ▸ hs)⟩) fun _ ⟨t, ht⟩ ↦ ⟨φ t,
  ht ▸ (hcomp t).symm⟩
/-- Canonical constant-speed reparametrization of `γ : C(I, X)`. -/
noncomputable def constSpeedReparam (γ : C(I, X)) : C(I, X) :=
  let _ : Decidable (0 < curveLen γ) := Classical.propDecidable _
  if h : 0 < curveLen γ then ⟨_, (naturalParam_lipschitz h).continuous⟩ else .const I (γ 0)
private lemma constSpeedReparam_pos {γ : C(I, X)} (h : 0 < curveLen γ) (s : I) :
    constSpeedReparam γ s = naturalParameterization (ext₀ γ) (Icc 0 1) 0 (curveLen γ * s) := by
  dsimp only [constSpeedReparam]; split_ifs; rfl
private lemma constSpeedReparam_nonpos {γ : C(I, X)} (h : ¬ 0 < curveLen γ) :
    constSpeedReparam γ = .const I (γ 0) := by dsimp only [constSpeedReparam]; split_ifs; rfl
theorem constSpeedReparam_curveLen {γ : C(I, X)} (hγ : IsACCurve γ) :
    curveLen (constSpeedReparam γ) = curveLen γ := by
  by_cases h : 0 < curveLen γ
  · have hc : EqOn (ext₀ (constSpeedReparam γ)) (naturalParameterization (ext₀ γ) (Icc 0 1) 0 ∘
        (curveLen γ * ·)) (Icc 0 1) := fun t ht ↦ (ext_mem _ ht).trans (constSpeedReparam_pos h _)
    have hvar := hγ.boundedVariationOn.eVariationOn_naturalParameterization hγ.continuousOn
      zero_le_one; rw [eVar_toReal] at hvar
    have hm : MonotoneOn (curveLen γ * ·) (Icc 0 1) :=
      fun _ _ _ _ s ↦ mul_le_mul_of_nonneg_left s h.le
    rw [curveLen_def, ← eVariationOn_IccExtend, eVariationOn.congr hc,
      eVariationOn.comp_eq_of_monotoneOn _ _ hm, ContinuousOn.image_Icc_of_monotoneOn zero_le_one
        (by fun_prop) hm, mul_zero, mul_one, hvar, eVariationOn_IccExtend,
      ← ofReal_curveLen_eq_curveLength hγ, ENNReal.toReal_ofReal h.le]
  · rw [constSpeedReparam_nonpos h, curveLen_const]
    exact (le_antisymm (not_lt.mp h) (curveLen_nonneg γ)).symm
theorem constSpeedReparam_hasConstSpeed {γ : C(I, X)} (hγ : IsACCurve γ) :
    HasConstSpeed (constSpeedReparam γ) := by
  by_cases h : 0 < curveLen γ
  · exact hasConstSpeed_of_lipschitzWith_curveLen fun s t ↦ by
      simpa only [constSpeedReparam_curveLen hγ, constSpeedReparam_pos h] using
        naturalParam_lipschitz h s t
  · rw [constSpeedReparam_nonpos h]; exact hasConstSpeed_const _
/-- Existence of constant-speed reparametrization (`lem:const-speed-reparam`). -/
theorem const_speed_reparam {γ : C(I, X)} (hγ : IsACCurve γ) :
    ∃ (φ : C(I, I)) (γ_hat : C(I, X)), Monotone φ ∧ IsACCurve φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      HasConstSpeed γ_hat ∧ curveLen γ_hat = curveLen γ ∧ (∀ t, γ t = γ_hat (φ t)) ∧
      γ_hat = constSpeedReparam γ := by
  by_cases h : 0 < curveLen γ
  · let L := curveLen γ; have hBV := hγ.boundedVariationOn
    have himg := eVar_toReal γ ▸ hBV.image_variationOnFromTo_Icc hγ.continuousOn zero_le_one
    let v (t : ℝ) := variationOnFromTo (ext₀ γ) (Icc 0 1) 0 t / L
    have hv_ac : AbsolutelyContinuousOnInterval v 0 1 := by simpa [v, div_eq_mul_inv, mul_comm,
      u01] using hγ.absolutelyContinuousOnInterval_variationOnFromTo.const_mul L⁻¹
    refine ⟨⟨fun t ↦ ⟨v t, have hv := himg ▸ mem_image_of_mem _ t.2; ⟨div_nonneg hv.1 h.le,
      div_le_one_of_le₀ hv.2 h.le⟩⟩, Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict
        |>.mp (by simpa [u01] using hv_ac.continuousOn)) _⟩, constSpeedReparam γ, fun s t hst ↦
      div_le_div_of_nonneg_right (variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn
        (left_mem_Icc.mpr zero_le_one) s.2 t.2 hst) h.le, (isACCurve_iff _).mpr <|
      isometry_subtype_coe.absolutelyContinuousOnInterval_comp_iff.mp (hv_ac.congr fun t ht ↦ by
        rw [u01] at ht; rw [comp_apply, ext_mem _ ht]; rfl), Subtype.ext (show v ((0 : I) : ℝ) = 0
      by dsimp [v]; rw [variationOnFromTo.self, zero_div]), Subtype.ext (show v ((1 : I) : ℝ) = 1
      by dsimp [v]; rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self, eVar_toReal,
        div_self h.ne']), constSpeedReparam_hasConstSpeed hγ, constSpeedReparam_curveLen hγ,
      fun t ↦ ?_, rfl⟩; rw [constSpeedReparam_pos h _, ← ext_mem (γ : I → X) t.2]
    exact (show variationOnFromTo (ext₀ γ) (Icc 0 1) 0 t = L * v t from (mul_div_cancel₀ _
      h.ne').symm) ▸ (hBV.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr zero_le_one) t.2).symm
  · exact ⟨.id I, constSpeedReparam γ, monotone_id, isACCurve_of_lipschitzWith .id, rfl, rfl,
      constSpeedReparam_hasConstSpeed hγ, constSpeedReparam_curveLen hγ, fun t ↦ by
        simp [constSpeedReparam_nonpos h, eq_const_of_curveLen_nonpos hγ h t], rfl⟩
theorem constSpeedReparam_range {γ : C(I, X)} (hγ : IsACCurve γ) :
    Set.range (constSpeedReparam γ) = Set.range γ :=
  let ⟨_, _, _, _, h0, h1, _, _, hcomp, he⟩ := const_speed_reparam hγ
  he ▸ range_eq_of_endpoints h0 h1 hcomp
theorem constSpeedReparam_unique {γ η : C(I, X)} (hγ : IsACCurve γ) (hη : HasConstSpeed η)
    {φ : C(I, I)} (hmono : Monotone φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (hcomp : ∀ t, γ t = η (φ t)) : η = constSpeedReparam γ := by
  by_cases hpos : 0 < curveLen γ
  · let ψ : ℝ → ℝ := ext₀ (fun t : I ↦ (φ t : ℝ))
    have hψm : MonotoneOn ψ (Icc 0 1) :=
      fun _ hs _ ht h ↦ by simpa [ψ, ext_mem, hs, ht] using hmono h
    have himg : ψ '' Icc 0 1 = Icc 0 1 := (ContinuousOn.image_Icc_of_monotoneOn zero_le_one
      (by dsimp [ψ]; fun_prop) hψm).trans (by simp [ψ, h0, h1])
    have hf_eq : EqOn (ext₀ η ∘ ψ) (ext₀ γ) (Icc 0 1) :=
      fun t ht ↦ by simpa [ψ, ext_mem, ht] using (hcomp ⟨t, ht⟩).symm
    have hlen_η : curveLen η = curveLen γ := by rw [curveLen_def, curveLen_def,
      ← eVariationOn_IccExtend, ← eVariationOn_IccExtend, ← eVariationOn.congr hf_eq,
      eVariationOn.comp_eq_of_monotoneOn (ext₀ η) _ hψm, himg]
    have hη_cs := hlen_η ▸ hasConstantSpeedOnWith_iff_variationOnFromTo_eq.mp
      ((hasConstSpeed_iff η).mp hη)
    have hnat := hγ.boundedVariationOn.eqOn_naturalParameterization hγ.continuousOn zero_le_one
      (g := fun u ↦ ext₀ η (u / curveLen γ)) fun t ht ↦ by
        rw [comp_apply, ← variationOnFromTo.eq_of_eqOn hf_eq,
          variationOnFromTo.comp_eq_of_monotoneOn (ext₀ η) _ hψm (left_mem_Icc.mpr zero_le_one) ht,
          himg, show ψ 0 = 0 by simp [ψ, h0], hη_cs.2 (left_mem_Icc.mpr zero_le_one) (himg ▸
            mem_image_of_mem ψ ht), Real.coe_toNNReal _ hpos.le, sub_zero,
          mul_div_cancel_left₀ _ hpos.ne']; exact hf_eq ht
    rw [eVar_toReal] at hnat; ext s; rw [constSpeedReparam_pos hpos s]
    simpa [ext_mem _ s.2, mul_div_cancel_left₀ _ hpos.ne'] using
      hnat ⟨mul_nonneg hpos.le s.2.1, mul_le_of_le_one_right hpos.le s.2.2⟩
  · ext s; obtain ⟨t, ht⟩ := surj_of_endpoints h0 h1 s; rw [constSpeedReparam_nonpos hpos,
      ContinuousMap.const_apply, ← ht, ← hcomp t]; exact eq_const_of_curveLen_nonpos hγ hpos t
theorem ppc_reparam_invariant [MeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) {γ γ_hat :
    C(I, X)} {φ : C(I, I)} (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hcomp : ∀ t, γ t = γ_hat (φ t))
    (hlen : curveLen γ_hat = curveLen γ) : ppc Λ β γ_hat = ppc Λ β γ := by
  simp only [ppc_def, ppcFit_def, range_eq_of_endpoints h0 h1 hcomp, hlen]
theorem ppc_constSpeedReparam [MeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) {γ : C(I, X)}
    (hγ : IsACCurve γ) : ppc Λ β (constSpeedReparam γ) = ppc Λ β γ := by
  simp only [ppc_def, ppcFit_def, constSpeedReparam_range hγ, constSpeedReparam_curveLen hγ]
end ConstSpeedReparam

section ArzelaAscoliLSC
private lemma tendsto_eval_of_tendsto {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℕ → C(X, Y)} {f₀ : C(X, Y)} (h : Tendsto f atTop (𝓝 f₀)) (x : X) :
    Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)) := (continuous_eval_const x).tendsto f₀ |>.comp h
/-- Arzela-Ascoli with explicit modulus of uniform continuity (`thm:arzela-ascoli`). -/
theorem arzela_ascoli_modulus {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    [CompactSpace Y] (f : ℕ → C(X, Y)) (ζ : ℝ → ℝ) (hζ : ∀ ε > 0, 0 < ζ ε)
    (hmod : ∀ ε > 0, ∀ n x x', dist x x' < ζ ε → dist (f n x) (f n x') < ε) :
    ∃ (φ : ℕ → ℕ) (f₀ : C(X, Y)), StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 f₀) ∧
      ∀ ε > 0, ∀ x x', dist x x' < ζ ε → dist (f₀ x) (f₀ x') ≤ ε := by
  obtain ⟨f₀, _, φ, hm, hlim⟩ := (ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ⟨ζ ε, hζ ε hε, fun x y hxy n ↦
      hmod ε hε n x y hxy⟩).equicontinuous fun _ ↦ ⟨univ, isCompact_univ, fun _ ↦ trivial⟩
    ).isSeqCompact fun n ↦ subset_closure ⟨n, rfl⟩
  exact ⟨φ, f₀, hm, hlim, fun ε hε x x' hxx' ↦ le_of_tendsto ((tendsto_eval_of_tendsto hlim
    x).dist (tendsto_eval_of_tendsto hlim x')) (Eventually.of_forall fun k ↦ (hmod ε hε (φ k) x x'
      hxx').le)⟩
/-- Counterexample showing strict `<` in `thm:arzela-ascoli` need not pass to the limit. -/
theorem arzela_ascoli_strict_modulus_counterexample :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (f : ℕ → C(X, I)) (ζ : ℝ → ℝ),
      (∀ ε > 0, 0 < ζ ε) ∧ (∀ ε > 0, ∀ n x x', dist x x' < ζ ε → dist (f n x) (f n x') < ε) ∧
      ∀ (φ : ℕ → ℕ) (f₀ : C(X, I)), StrictMono φ → Tendsto (f ∘ φ) atTop (𝓝 f₀) →
        ∃ ε > 0, ∃ x x', dist x x' < ζ ε ∧ ¬ dist (f₀ x) (f₀ x') < ε := by
  let c (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)
  have hc (n : ℕ) : 0 ≤ c n ∧ c n < 1 :=
    ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)),
     sub_lt_self 1 (by positivity)⟩
  let f (n : ℕ) : C(I, I) := ⟨fun x ↦ ⟨c n * x, mul_nonneg (hc n).1 x.2.1,
    (mul_le_of_le_one_left x.2.1 (hc n).2.le).trans x.2.2⟩, by fun_prop⟩
  have hdist (n : ℕ) (a b : I) : dist (f n a) (f n b) = c n * dist a b := by
    simp [f, Subtype.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (hc n).1]
  let ζ (ε : ℝ) : ℝ := if ε < 1 then ε else 2
  refine ⟨I, inferInstance, inferInstance, f, ζ, fun _ hε ↦ by dsimp [ζ]; split_ifs <;> linarith,
    fun ε hε n a b hd ↦ ?_, fun φ f₀ hm hlim ↦ ⟨1, one_pos, 0, 1, by simp [ζ, Subtype.dist_eq],
      ?_⟩⟩
  · dsimp [ζ] at hd; rw [hdist]; split_ifs at hd with hlt
    · exact (mul_le_of_le_one_left dist_nonneg (hc n).2.le).trans_lt hd
    · exact (mul_le_of_le_one_right (hc n).1 ((Real.dist_le_of_mem_Icc a.2 b.2).trans_eq
        (sub_zero 1))).trans_lt ((hc n).2.trans_le (not_lt.mp hlt))
  · simp [tendsto_nhds_unique ((tendsto_eval_of_tendsto hlim 0).dist
      (tendsto_eval_of_tendsto hlim 1)) (by
        simpa [hdist, Subtype.dist_eq, c] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm.tendsto_atTop))]
/-- Compactness of length-bounded constant-speed curves (`lem:length is lsc` (i)). -/
theorem curveLen_compact_of_constSpeed_bdd {X : Type*} [MetricSpace X] [CompactSpace X]
    (γ : ℕ → C(I, X)) (hcs : ∀ n, HasConstSpeed (γ n))
    (hbdd : BddAbove (Set.range (curveLen ∘ γ))) :
    ∃ (φ : ℕ → ℕ) (γ_star : C(I, X)), StrictMono φ ∧ IsACCurve γ_star ∧
      Tendsto (γ ∘ φ) atTop (𝓝 γ_star) ∧ curveLen γ_star ≤ sSup (Set.range (curveLen ∘ γ)) := by
  let L := sSup (range (curveLen ∘ γ))
  have hL : 0 ≤ L := (curveLen_nonneg (γ 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hLip (n : ℕ) : LipschitzWith L.toNNReal (γ n) := (hcs n).lipschitzWith.weaken
    (Real.toNNReal_le_toNNReal (le_csSup hbdd ⟨n, rfl⟩))
  obtain ⟨φ, γ_star, hm, hlim, _⟩ := arzela_ascoli_modulus γ (fun ε ↦ ε / (L + 1))
    (fun _ hε ↦ div_pos hε (by linarith)) fun ε _ n x x' hxx' ↦
      ((hLip n).dist_le_mul x x').trans_lt <| by
        rw [Real.coe_toNNReal L hL, lt_div_iff₀ (by linarith)] at *
        nlinarith [dist_nonneg (x := x) (y := x')]
  have hLip_star : LipschitzWith L.toNNReal γ_star := fun s t ↦ le_of_tendsto
    ((tendsto_eval_of_tendsto hlim s).edist (tendsto_eval_of_tendsto hlim t))
    (Eventually.of_forall fun k ↦ hLip (φ k) s t)
  exact ⟨φ, γ_star, hm, isACCurve_of_lipschitzWith hLip_star, hlim,
    (curveLen_le_lipschitz hLip_star).trans (Real.coe_toNNReal L hL).le⟩
section PseudoMetricLSC
variable {X : Type*} [PseudoMetricSpace X] (γ : ℕ → C(I, X)) (γ_star : C(I, X))
theorem ofReal_curveLen_le_liminf (hac : ∀ n, IsACCurve (γ n))
    (hγ : ∀ t, Tendsto (fun n ↦ γ n t) atTop (𝓝 (γ_star t))) : curveLength (γ_star : I → X) ≤
      liminf (fun n ↦ ENNReal.ofReal (curveLen (γ n))) atTop :=
  curveLength_le_liminf_of_eventually_le (Eventually.of_forall fun n ↦
    (ofReal_curveLen_eq_curveLength (hac n)).symm.le) hγ
/-- Lower semicontinuity of `curveLen` under uniform convergence (`lem:length is lsc` (ii)). -/
theorem curveLen_lsc (hac : ∀ n, IsACCurve (γ n)) (hac_star : IsACCurve γ_star)
    (hlim : Tendsto γ atTop (𝓝 γ_star))
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ curveLen (γ n))) :
    curveLen γ_star ≤ liminf (fun n ↦ curveLen (γ n)) atTop := by
  have hinf := (ofReal_curveLen_eq_curveLength hac_star).symm ▸
    ofReal_curveLen_le_liminf γ γ_star hac (tendsto_eval_of_tendsto hlim)
  by_contra! hlt; obtain ⟨a, ha1, ha2⟩ := exists_between hlt
  have hpos : 0 < curveLen γ_star := lt_of_le_of_lt
    (le_liminf_of_le hcobdd (Eventually.of_forall fun n ↦ curveLen_nonneg (γ n))) hlt
  exact (le_liminf_of_le hcobdd (by
    filter_upwards [eventually_lt_of_lt_liminf
      (((ENNReal.ofReal_lt_ofReal_iff hpos).mpr ha2).trans_le hinf)] with n hn
    by_contra! hna; exact (ENNReal.ofReal_le_ofReal hna.le).not_gt hn)).not_gt ha1
theorem curveLen_le_of_tendsto_of_eventually_le {C : ℝ} (hC : 0 ≤ C)
    (hac : ∀ᶠ n in atTop, IsACCurve (γ n)) (hu : ∀ᶠ n in atTop, curveLen (γ n) ≤ C)
    (hγ : ∀ t, Tendsto (fun n ↦ γ n t) atTop (𝓝 (γ_star t))) : curveLen γ_star ≤ C :=
  (curveLen_def γ_star).symm ▸ ENNReal.toReal_le_of_le_ofReal hC
    (curveLength_le_of_tendsto_of_eventually_curveLength_le (by
      filter_upwards [hac, hu] with n hn hle
      rw [← ofReal_curveLen_eq_curveLength hn]; exact ENNReal.ofReal_le_ofReal hle) hγ)
theorem hasConstSpeed_of_tendsto_of_tendsto_curveLen (hcs : ∀ n, HasConstSpeed (γ n))
    (hlim : ∀ t, Tendsto (fun n ↦ γ n t) atTop (𝓝 (γ_star t)))
    (hlen : Tendsto (fun n ↦ curveLen (γ n)) atTop (𝓝 (curveLen γ_star))) :
    HasConstSpeed γ_star := hasConstSpeed_of_lipschitzWith_curveLen fun s t ↦ by
  have hle : dist (γ_star s) (γ_star t) ≤ curveLen γ_star * dist s t :=
    le_of_tendsto_of_tendsto ((hlim s).dist (hlim t)) (hlen.mul_const _) (Eventually.of_forall
      fun n ↦ by simpa [Real.coe_toNNReal _ (curveLen_nonneg _)] using
        (hcs n).lipschitzWith.dist_le_mul s t)
  simpa [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (curveLen_nonneg γ_star),
    ENNReal.ofReal_mul (curveLen_nonneg γ_star)] using ENNReal.ofReal_le_ofReal hle
end PseudoMetricLSC
end ArzelaAscoliLSC

private noncomputable abbrev cell (N k : ℕ) : Set ℝ :=
  Icc ((k : ℝ) / ((N : ℝ) + 1)) (((k : ℝ) + 1) / ((N : ℝ) + 1))
private noncomputable abbrev pgIdx (N : ℕ) (t : ℝ) : ℕ := min ⌊((N : ℝ) + 1) * t⌋₊ N
private lemma pos1 (N : ℕ) : (0 : ℝ) < (N : ℝ) + 1 := by positivity
/-- Canonical subdivision time `k / K` in `I`. -/
noncomputable def knotTime {K : ℕ} (k : Fin (K + 1)) : I := ⟨(k : ℝ) / K, by
  rcases eq_or_ne K 0 with rfl | _; · simp [Fin.eq_zero k]
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_of_lt_succ k.2)) (Nat.cast_nonneg K)⟩⟩
private lemma cell_u_mem_I {N k : ℕ} {t : ℝ} (ht : t ∈ cell N k) : ((N : ℝ) + 1) * t - k ∈ I :=
  ⟨sub_nonneg.mpr ((div_le_iff₀' (pos1 N)).mp ht.1),
   sub_le_iff_le_add'.mpr ((le_div_iff₀' (pos1 N)).mp ht.2)⟩
private lemma mem_cell_of_mem_Icc {N : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ cell N (pgIdx N t) := by
  refine ⟨(div_le_iff₀' (pos1 N)).mpr ((Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le
    (mul_nonneg (pos1 N).le ht.1))), (le_div_iff₀' (pos1 N)).mpr ?_⟩
  rcases le_total ⌊((N : ℝ) + 1) * t⌋₊ N with h | h
  · rw [pgIdx, min_eq_left h]; exact (Nat.lt_floor_add_one _).le
  · rw [pgIdx, min_eq_right h]; exact mul_le_of_le_one_right (pos1 N).le ht.2
section WithGeodesicSpace
variable {X : Type*} [MetricSpace X] [IsGeodesicSpace X]
private noncomputable def chosenGeo {K : ℕ} (knots : Fin (K + 1) → X) (k : Fin K) : ℝ → X :=
  Classical.choose (IsGeodesicSpace.exists_isGeodesicSegment (knots k.castSucc) (knots k.succ))
private lemma chosenGeo_spec {K : ℕ} (knots : Fin (K + 1) → X) (k : Fin K) :
    IsGeodesicSegment (chosenGeo knots k) (knots k.castSucc) (knots k.succ) :=
  Classical.choose_spec (IsGeodesicSpace.exists_isGeodesicSegment _ _)
private noncomputable def pgSuccFun {N : ℕ} (knots : Fin (N + 2) → X) (t : ℝ) : X := chosenGeo
  knots ⟨pgIdx N t, Nat.lt_succ_of_le (min_le_right _ _)⟩ (((N : ℝ) + 1) * t - pgIdx N t)
private lemma pgSuccFun_eqOn_cell {N : ℕ} (knots : Fin (N + 2) → X) (k : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ cell N k) : pgSuccFun knots t = chosenGeo knots k (((N : ℝ) + 1) * t - k) := by
  have hk := (div_le_iff₀' (pos1 N)).mp ht.1; have hkt := (le_div_iff₀' (pos1 N)).mp ht.2
  dsimp only [pgSuccFun, pgIdx]; rcases hkt.eq_or_lt with heq | hlt
  · have hfl : ⌊((N : ℝ) + 1) * t⌋₊ = k + 1 := by
      rw [heq, ← Nat.cast_add_one, Nat.floor_natCast]
    by_cases hlast : k.1 = N
    · simp only [show min ⌊((N : ℝ) + 1) * t⌋₊ N = k by rw [hfl, hlast]; omega, Fin.eta]
    · have hm : min ⌊((N : ℝ) + 1) * t⌋₊ N = k + 1 := by rw [hfl]; omega
      rw [show (⟨min ⌊((N : ℝ) + 1) * t⌋₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
        Fin (N + 1)) = ⟨k + 1, by omega⟩ from Fin.ext hm, hm, heq]
      simp only [Nat.cast_add, Nat.cast_one, sub_self, add_sub_cancel_left,
        (chosenGeo_spec knots ⟨k + 1, by omega⟩).source, (chosenGeo_spec knots k).target]; rfl
  · have hfl : ⌊((N : ℝ) + 1) * t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _)
      hk)).mpr ⟨hk, Nat.cast_add_one (R := ℝ) (k : ℕ) ▸ hlt⟩
    simp only [show min ⌊((N : ℝ) + 1) * t⌋₊ N = k by rw [hfl]; omega, Fin.eta]
/-- Piecewise-geodesic interpolation through `K + 1` knots `knots : Fin (K + 1) → X`. -/
noncomputable def piecewiseGeodesic : ∀ {K : ℕ}, (Fin (K + 1) → X) → C(I, X)
  | 0, knots => .const I (knots 0)
  | N + 1, knots => ⟨fun t ↦ pgSuccFun knots t, continuousOn_iff_continuous_domRestrict.mp <|
      ((locallyFinite_of_finite _).continuousOn_iUnion (fun _ ↦ isClosed_Icc) fun k ↦
        ((chosenGeo_spec knots k).continuousOn.comp (by fun_prop) fun _ ht ↦
          cell_u_mem_I ht).congr fun _ ht ↦ pgSuccFun_eqOn_cell knots k ht).mono fun _ ht ↦
      mem_iUnion.mpr ⟨⟨_, Nat.lt_succ_of_le (min_le_right _ _)⟩, mem_cell_of_mem_Icc ht⟩⟩
private lemma piecewiseGeodesic_eqOn_cell {N : ℕ} (knots : Fin (N + 2) → X) (k : Fin (N + 1)) :
    EqOn (ext₀ (piecewiseGeodesic knots)) (fun t ↦ chosenGeo knots k (((N : ℝ) + 1) * t - k))
      (cell N k) := fun t ht ↦ by
  rw [ext_mem _ ⟨le_trans (by positivity) ht.1, le_trans ht.2 (div_le_one_of_le₀
    (by have := k.2; norm_cast) (pos1 N).le)⟩]; exact pgSuccFun_eqOn_cell knots k ht
theorem piecewiseGeodesic_isGeodesicSegment {K : ℕ} (hK : 0 < K) (knots : Fin (K + 1) → X)
    (k : Fin K) : IsGeodesicSegment (fun u ↦ IccExtend zero_le_one (piecewiseGeodesic knots)
      (((k : ℝ) + u) / K)) (knots k.castSucc) (knots k.succ) := by
  cases K with | zero => exact (lt_irrefl 0 hK).elim | succ N =>
    refine (chosenGeo_spec knots k).congr fun u hu ↦ ?_
    rw [Nat.cast_add_one, piecewiseGeodesic_eqOn_cell knots k ⟨div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hu.1) (pos1 N).le, div_le_div_of_nonneg_right (add_le_add le_rfl
      hu.2) (pos1 N).le⟩]; dsimp only; rw [mul_div_cancel₀ _ (pos1 N).ne', add_sub_cancel_left]
theorem piecewiseGeodesic_knot {K : ℕ} (knots : Fin (K + 1) → X) (k : Fin (K + 1)) :
    piecewiseGeodesic knots (knotTime k) = knots k := by
  cases K with | zero => simp [piecewiseGeodesic, Fin.eq_zero k] | succ N =>
    by_cases hlast : k.1 = N + 1
    · have ht := (piecewiseGeodesic_isGeodesicSegment (Nat.succ_pos N) knots (Fin.last N)).target
      rw [Fin.val_last, show ((N : ℝ) + 1) / (N + 1 : ℕ) = knotTime k by simp [knotTime, hlast],
        ext_mem _ (knotTime k).2] at ht; exact ht.trans (congrArg knots (Fin.ext hlast.symm))
    · have hs := (piecewiseGeodesic_isGeodesicSegment (Nat.succ_pos N) knots
        ⟨k.1, lt_of_le_of_ne (Nat.le_of_lt_succ k.2) hlast⟩).source
      rwa [add_zero, show (k.1 : ℝ) / (N + 1 : ℕ) = (knotTime k : ℝ) from rfl,
        ext_mem _ (knotTime k).2] at hs
theorem piecewiseGeodesic_isACCurve {K : ℕ} (knots : Fin (K + 1) → X) :
    IsACCurve (piecewiseGeodesic knots) := by
  cases K with | zero => exact isACCurve_const _ | succ N =>
    let s : Fin (N + 2) → ℝ := fun k ↦ (k : ℝ) / ((N : ℝ) + 1)
    have hsub := AbsolutelyContinuousOnInterval.of_subdivision (s := s)
      (γ := ext₀ (piecewiseGeodesic knots)) fun k ↦ by
      have hle : s k.castSucc ≤ s k.succ := div_le_div_of_nonneg_right (by simp) (pos1 N).le
      refine (((u01.symm ▸ (chosenGeo_spec knots k).lipschitzOnWith
        ).absolutelyContinuousOnInterval).comp_affine ((N : ℝ) + 1) (-(k : ℝ)) fun t ht ↦
          ?_).congr ((piecewiseGeodesic_eqOn_cell knots k).mono (by
        rw [uIcc_of_le hle]; dsimp [s, cell]; simp)).symm
      rw [uIcc_of_le hle] at ht; rw [u01]; exact cell_u_mem_I (by simpa [s, cell] using ht)
    rwa [show s 0 = 0 by simp [s], show s (Fin.last (N + 1)) = 1 by
      dsimp [s]; rw [Nat.cast_add_one, div_self (pos1 N).ne']] at hsub
theorem piecewiseGeodesic_curveLen {K : ℕ} (knots : Fin (K + 1) → X) :
    curveLen (piecewiseGeodesic knots) = ∑ k : Fin K, dist (knots k.castSucc) (knots k.succ) := by
  cases K with | zero => simp [piecewiseGeodesic] | succ N =>
    let u : ℕ → ℝ := fun k ↦ (k : ℝ) / ((N : ℝ) + 1)
    have hu : Monotone u := fun _ _ h ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (pos1 N).le
    have hsum := eVariationOn.sum' (ext₀ (piecewiseGeodesic knots)) hu (n := N + 1)
    rw [show u 0 = 0 by simp [u], show u (N + 1) = 1 by dsimp [u]; rw [Nat.cast_add_one,
      div_self (pos1 N).ne'], eVariationOn_IccExtend] at hsum
    have hcell (k : Fin (N + 1)) : eVariationOn (ext₀ (piecewiseGeodesic knots))
        (Icc (u k) (u (k + 1))) = edist (knots k.castSucc) (knots k.succ) := by
      have hm : MonotoneOn (fun v : ℝ ↦ ((k : ℝ) + v) / ((N + 1 : ℕ) : ℝ)) (Icc 0 1) :=
        fun _ _ _ _ h ↦ div_le_div_of_nonneg_right (add_le_add le_rfl h) (by positivity)
      rw [show Icc (u k) (u (k + 1)) = (fun v : ℝ ↦ ((k : ℝ) + v) / ((N + 1 : ℕ) : ℝ)) '' Icc 0 1
          by rw [ContinuousOn.image_Icc_of_monotoneOn zero_le_one (by fun_prop) hm]
             simp [u, add_zero, Nat.cast_add_one], ← eVariationOn.comp_eq_of_monotoneOn _ _ hm]
      exact (piecewiseGeodesic_isGeodesicSegment (Nat.succ_pos N) knots k).eVariationOn_eq
    rw [curveLen_def, ← hsum, ← Fin.sum_univ_eq_sum_range]; simp_rw [hcell, edist_dist,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)]
/-- Constant-speed piecewise-geodesic curve through `knots : Fin (K + 1) → X`. -/
noncomputable def piecewiseGeodesicConstSpeed {K : ℕ} (knots : Fin (K + 1) → X) : C(I, X) :=
  constSpeedReparam (piecewiseGeodesic knots)
theorem piecewiseGeodesicConstSpeed_hasConstSpeed {K : ℕ} (knots : Fin (K + 1) → X) :
    HasConstSpeed (piecewiseGeodesicConstSpeed knots) :=
  constSpeedReparam_hasConstSpeed (piecewiseGeodesic_isACCurve knots)
theorem piecewiseGeodesicConstSpeed_curveLen {K : ℕ} (knots : Fin (K + 1) → X) :
    curveLen (piecewiseGeodesicConstSpeed knots) =
      ∑ k : Fin K, dist (knots k.castSucc) (knots k.succ) := by
  rw [piecewiseGeodesicConstSpeed, constSpeedReparam_curveLen (piecewiseGeodesic_isACCurve knots),
    piecewiseGeodesic_curveLen]
theorem knot_mem_range_piecewiseGeodesicConstSpeed {K : ℕ} (knots : Fin (K + 1) → X)
    (k : Fin (K + 1)) : knots k ∈ Set.range (piecewiseGeodesicConstSpeed knots) := by
  rw [piecewiseGeodesicConstSpeed, constSpeedReparam_range (piecewiseGeodesic_isACCurve knots)]
  exact ⟨knotTime k, piecewiseGeodesic_knot knots k⟩
end WithGeodesicSpace
/-- Uniform convergence of piecewise-geodesic approximations (`lem:piecewise-geodesic`). -/
theorem piecewise_geodesic_approx_tendsto {X : Type*} [MetricSpace X] {γ : C(I, X)}
    (hγ : HasConstSpeed γ) (γ_K : ℕ → C(I, X)) (hgeo : ∀ K : ℕ, 0 < K → ∀ k : Fin K,
      IsGeodesicSegment (fun u ↦ IccExtend zero_le_one (γ_K K) (((k : ℝ) + u) / K))
        (γ (knotTime k.castSucc)) (γ (knotTime k.succ))) : Tendsto γ_K atTop (𝓝 γ) := by
  rw [Metric.tendsto_nhds]; intro ε hε; let L := curveLen γ
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * L / ε)
  filter_upwards [eventually_ge_atTop (max K₀ 1)] with K hK
  have hK1 : 0 < K := lt_of_lt_of_le one_pos ((le_max_right K₀ 1).trans hK)
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK1.ne'; let M : ℝ := (N : ℝ) + 1
  rw [dist_comm, ContinuousMap.dist_lt_iff hε]; intro t
  let k : Fin (N + 1) := ⟨pgIdx N t, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hkm := mem_cell_of_mem_Icc (N := N) t.2; let u : ℝ := M * t - k
  have hu : u ∈ Icc (0 : ℝ) 1 := cell_u_mem_I hkm; let a := knotTime k.castSucc
  have hL (x y : I) (hd : dist x y ≤ 1 / M) : dist (γ x) (γ y) ≤ L / M := (Real.coe_toNNReal _
    (curveLen_nonneg γ) ▸ hγ.lipschitzWith.dist_le_mul x y).trans ((mul_le_mul_of_nonneg_left hd
    (curveLen_nonneg γ)).trans_eq (mul_one_div _ _))
  have h1 : dist (γ t) (γ a) ≤ L / M := hL _ _ (by
    rw [Subtype.dist_eq, Real.dist_eq, show (a : ℝ) = k / M by simp [a, knotTime, M],
      abs_of_nonneg (sub_nonneg.mpr hkm.1)]; linarith [hkm.2, add_div (k : ℝ) 1 M])
  have h2 : dist (γ a) (γ_K (N + 1) t) ≤ L / M := by
    have hseg := (hgeo (N + 1) hK1 k).dist_source_apply hu
    rw [show ((k : ℝ) + u) / (N + 1 : ℕ) = t by simp [u, M]; field_simp, ext_mem _ t.2] at hseg
    rw [hseg]; refine (mul_le_of_le_one_left dist_nonneg hu.2).trans (hL _ _ ?_)
    rw [Subtype.dist_eq, Real.dist_eq, show (a : ℝ) - knotTime k.succ = -(1 / M) by
      simp [a, knotTime, M]; ring, abs_neg, abs_of_nonneg (by positivity)]
  linarith [dist_triangle (γ t) (γ a) (γ_K (N + 1) t), (div_lt_iff₀ (pos1 N)).mpr
    ((div_lt_iff₀' hε).mp (hK₀.trans_le (Nat.cast_le.mpr ((le_max_left K₀ 1).trans hK) |>.trans_eq
      (Nat.cast_add_one N)))), show L / M + L / M = 2 * L / M by ring]
theorem piecewiseGeodesic_sample_tendsto {X : Type*} [MetricSpace X] [IsGeodesicSpace X]
    {γ : C(I, X)} (hγ : HasConstSpeed γ) :
    Tendsto (fun K ↦ piecewiseGeodesic (fun k : Fin (K + 1) ↦ γ (knotTime k))) atTop (𝓝 γ) :=
  piecewise_geodesic_approx_tendsto hγ _ fun _ hK k ↦ piecewiseGeodesic_isGeodesicSegment hK _ k

variable {X : Type*}
private lemma isACCurve_val {φ : C(I, I)} (hφ : IsACCurve φ) :
    AbsolutelyContinuousOnInterval (ext₀ (fun t : I ↦ (φ t : ℝ))) 0 1 :=
  LipschitzWith.comp_absolutelyContinuousOnInterval (K := 1) (f := (Subtype.val : I → ℝ))
    (fun _ _ ↦ by simp [Subtype.edist_eq]) ((isACCurve_iff φ).mp hφ)
theorem hausdorffMeasure_range_le_curveLen [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {γ : C(I, X)} (hγ : IsACCurve γ) : μH[1] (Set.range γ) ≤ ENNReal.ofReal (curveLen γ) := by
  rw [ofReal_curveLen_eq_curveLength hγ, curveLength_def, ← image_univ]
  exact eVariationOn.hausdorffMeasure_image_le (γ : I → X) univ
/-- `1`-Hausdorff measure equals length of injective AC curve (`lem:hausdorff equals length`). -/
theorem hausdorffMeasure_range_eq_curveLen [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {γ : C(I, X)} (hγ : IsACCurve γ) (hinj : Injective γ) : μH[1] (Set.range γ) =
    ENNReal.ofReal (curveLen γ) := (ofReal_curveLen_eq_curveLength hγ).symm ▸
  (curveLength_Icc_eq_hausdorffMeasure γ.continuous hinj.injOn).symm
section CompactHomeo
variable {A B : Type*} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [T2Space B]
  {f : A → B} (hf_cont : Continuous f) (hf_inj : Injective f)
/-- Canonical homeomorphism onto the range of a compact-to-T2 injection (`prop:inv-cont`). -/
noncomputable def homeomorphRangeOfCompactT2 : A ≃ₜ Set.range f :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hf_inj)
    (hf_cont.subtype_mk mem_range_self)
@[simp] theorem homeomorphRangeOfCompactT2_apply (x : A) :
    ((homeomorphRangeOfCompactT2 hf_cont hf_inj x : Set.range f) : B) = f x := by rfl
include hf_cont in theorem continuous_inv_of_compact_t2 :
    Continuous (Equiv.ofInjective f hf_inj).symm :=
  (homeomorphRangeOfCompactT2 hf_cont hf_inj).continuous_symm
end CompactHomeo
theorem strictMono_or_strictAnti_of_continuous_inj {φ : I → I} (hcont : Continuous φ)
    (hinj : Injective φ) : StrictMono φ ∨ StrictAnti φ :=
  hcont.strictMono_of_inj_boundedOrder' hinj
/-- Counterexample showing `lem:reparam` Part 1 (`main.tex:2177`) fails without `IsACCurve φ`. -/
theorem reparam_ac_counterexample :
    ∃ (f φ : C(I, I)), IsACCurve f ∧ Bijective φ ∧ ¬ IsACCurve (f.comp φ) := by
  let φ : C(I, I) := ⟨fun t ↦ ⟨((t : ℝ) + cantorFunction t) / 2,
    ⟨div_nonneg (add_nonneg t.2.1 (cantorFunction_nonneg _)) two_pos.le, div_le_one_of_le₀
      ((add_le_add t.2.2 (cantorFunction_le_one _)).trans_eq one_add_one_eq_two) two_pos.le⟩⟩,
    by fun_prop⟩
  refine ⟨.id I, φ, isACCurve_of_lipschitzWith .id, ⟨StrictMono.injective fun _ _ h ↦
    Subtype.mk_lt_mk.mpr (div_lt_div_of_pos_right (add_lt_add_of_lt_of_le h
      (monotone_cantorFunction h.le)) two_pos), surj_of_endpoints (Subtype.ext (by simp [φ]))
    (Subtype.ext (by simp [φ]))⟩, fun hac ↦ not_absolutelyContinuousOnInterval_cantorFunction <|
    (((isACCurve_val hac).const_mul 2).sub
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).congr fun t ht ↦ by
      rw [u01] at ht; simp [ext_mem _ ht, φ]; ring⟩
theorem isACCurve_comp_of_isACCurve_of_inj [PseudoMetricSpace X] {f : C(I, X)} (hf : IsACCurve f)
    {φ : C(I, I)} (hφ : IsACCurve φ) (hinj : Injective φ) : IsACCurve (f.comp φ) := by
  let ψ : ℝ → ℝ := ext₀ (fun t : I ↦ (φ t : ℝ))
  have hm : MapsTo ψ (uIcc 0 1) (uIcc 0 1) := u01.symm ▸ fun _ ht ↦ by simp [ψ, ext_mem, ht]
  have hc : EqOn (ext₀ (f.comp φ)) (ext₀ f ∘ ψ) (uIcc 0 1) :=
    u01.symm ▸ fun _ ht ↦ by simp [ψ, ext_mem, ht]
  rcases strictMono_or_strictAnti_of_continuous_inj φ.continuous hinj with h | h
  · exact (((isACCurve_iff f).mp hf).comp_monotoneOn (isACCurve_val hφ) (fun _ hs _ ht e ↦ by
      rw [u01] at hs ht; simpa [ψ, ext_mem, hs, ht] using h.monotone e) hm).congr hc.symm
  · exact (((isACCurve_iff f).mp hf).comp_antitoneOn (isACCurve_val hφ) (fun _ hs _ ht e ↦ by
      rw [u01] at hs ht; simpa [ψ, ext_mem, hs, ht] using h.antitone e) hm).congr hc.symm
theorem curveLen_comp_eq [PseudoMetricSpace X] {f : C(I, X)} {φ : C(I, I)} (hbij : Bijective φ) :
    curveLen (f.comp φ) = curveLen f := by
  rw [curveLen_def, curveLen_def, curveLength_def, curveLength_def, show ⇑(f.comp φ) = f ∘ φ from
    rfl]; rcases strictMono_or_strictAnti_of_continuous_inj φ.continuous hbij.1 with h | h
  · rw [eVariationOn.comp_eq_of_monotoneOn _ _ (h.monotone.monotoneOn _)]; simp [hbij.2.range_eq]
  · rw [eVariationOn.comp_eq_of_antitoneOn _ _ (h.antitone.antitoneOn _)]; simp [hbij.2.range_eq]
private lemma endpoints_of_monotone_surj {φ : I → I} (hm : Monotone φ) (hs : Surjective φ) :
    φ 0 = 0 ∧ φ 1 = 1 :=
  ⟨Subtype.ext <| le_antisymm (let ⟨t, ht⟩ := hs 0; ht ▸ hm (a := 0) t.2.1) (φ 0).2.1,
   Subtype.ext <| le_antisymm (φ 1).2.2 (let ⟨t, ht⟩ := hs 1; ht ▸ hm (b := 1) t.2.2)⟩
private noncomputable def rangeLift [MetricSpace X] {a b : C(I, X)} (ha : Injective a)
    (hab : range b ⊆ range a) : C(I, I) :=
  ⟨fun t ↦ (homeomorphRangeOfCompactT2 a.continuous ha).symm ⟨b t, hab (mem_range_self t)⟩,
   (continuous_inv_of_compact_t2 a.continuous ha).comp (b.continuous.subtype_mk _)⟩
private lemma rangeLift_apply [MetricSpace X] {a b : C(I, X)} (ha : Injective a)
    (hab : range b ⊆ range a) (t : I) : a (rangeLift ha hab t) = b t := congrArg Subtype.val
  ((homeomorphRangeOfCompactT2 a.continuous ha).apply_symm_apply ⟨b t, hab (mem_range_self t)⟩)
/-- Arc-length efficiency of injective constant-speed curves (`lem:arclen-most-efficient`). -/
theorem arclen_most_efficient [MetricSpace X] {f : C(I, X)} (hf : IsACCurve f)
    (hf_inj : Injective f) {g : C(I, X)} (hg : HasConstSpeed g)
    (hrange : Set.range g = Set.range f) : curveLen f ≤ curveLen g ∧
    (curveLen g = curveLen f ↔ Injective g) ∧ (curveLen g = curveLen f →
      g = constSpeedReparam f ∨ g = reverseCurve (constSpeedReparam f)) := by
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  have hμf := hausdorffMeasure_range_eq_curveLen hf hf_inj
  have hinj_rev (hg_inj : Injective g) :
      g = constSpeedReparam f ∨ g = reverseCurve (constSpeedReparam f) := by
    let φ := rangeLift hg_inj hrange.symm.subset
    have hc (t : I) : f t = g (φ t) := (rangeLift_apply hg_inj hrange.symm.subset t).symm
    have hφs : Surjective φ := fun s ↦
      let ⟨t, ht⟩ := hrange ▸ mem_range_self s; ⟨t, hg_inj ((hc t).symm.trans ht)⟩
    rcases strictMono_or_strictAnti_of_continuous_inj φ.continuous
        (fun _ _ h ↦ hf_inj (by simp only [hc, h])) with hm | ha
    · have ⟨h0, h1⟩ := endpoints_of_monotone_surj hm.monotone hφs
      exact .inl (constSpeedReparam_unique hf hg hm.monotone h0 h1 hc)
    · let ψ := (reverseCurve (.id I)).comp φ
      have hψm : Monotone ψ := fun _ _ h ↦ unitInterval.strictAnti_symm.antitone (ha.antitone h)
      have ⟨h0, h1⟩ := endpoints_of_monotone_surj hψm fun s ↦
        let ⟨t, ht⟩ := hφs (σ s); ⟨t, by simp [ψ, ht]⟩
      exact .inr (reverseCurve_reverseCurve g ▸ congrArg reverseCurve (constSpeedReparam_unique hf
        ((hasConstSpeed_reverseCurve_iff g).mpr hg) hψm h0 h1 fun t ↦ by simp [ψ, hc]))
  have hlen : curveLen f ≤ curveLen g := (ENNReal.ofReal_le_ofReal_iff (curveLen_nonneg g)).mp <|
    hμf ▸ hrange ▸ hausdorffMeasure_range_le_curveLen hg.isACCurve
  have hinj_of_eq (heq : curveLen g = curveLen f) : Injective g := by
    by_contra hnot; obtain ⟨s₁, s₂, hgs, hne⟩ := not_injective_iff.mp hnot
    wlog hs : s₁ < s₂ generalizing s₁ s₂
    · exact this s₂ s₁ hgs.symm hne.symm (hne.symm.lt_of_le (not_lt.mp hs))
    have hgp : 0 < curveLen g :=
      heq ▸ (dist_pos.mpr (hf_inj.ne zero_ne_one)).trans_le (dist_le_curveLen hf 0 1)
    obtain ⟨t, hst1, hst2, hgt⟩ : ∃ t : I, s₁ < t ∧ t < s₂ ∧ g t ≠ g s₁ := by
      by_contra! hall; have hc {r : ℝ} (hr : r ∈ Icc (s₁ : ℝ) s₂) : ext₀ g r = g s₁ := by
        have hm : r ∈ Icc (0 : ℝ) 1 := ⟨s₁.2.1.trans hr.1, hr.2.trans s₂.2.2⟩
        rw [ext_mem _ hm]; exact hr.1.eq_or_lt.elim (fun e ↦ congrArg g (Subtype.ext e.symm))
          fun h1 ↦ hr.2.eq_or_lt.elim (fun e ↦ (congrArg g (Subtype.ext e)).trans hgs.symm)
            (hall ⟨r, hm⟩ h1)
      have hev := (hasConstantSpeedOnWith_iff_ordered.mp ((hasConstSpeed_iff g).mp hg))
        s₁.2 s₂.2 hs.le
      rw [inter_eq_right.mpr (Icc_subset_Icc s₁.2.1 s₂.2.2), (eVariationOn.eq_zero_iff _).mpr
        fun _ x _ y ↦ edist_eq_zero.mpr ((hc x).trans (hc y).symm), Real.coe_toNNReal _
        (curveLen_nonneg g), eq_comm, ENNReal.ofReal_eq_zero] at hev
      linarith [mul_pos hgp (sub_pos.mpr (Subtype.coe_lt_coe.mpr hs))]
    let h := rangeLift hf_inj hrange.subset
    have hef (u : I) : f (h u) = g u := rangeLift_apply hf_inj hrange.subset u
    have hhs2 : h s₂ = h s₁ := hf_inj ((hef s₂).trans (hgs.symm.trans (hef s₁).symm))
    let u₀ := min (h s₁) (h t); let v₀ := max (h s₁) (h t)
    have huv : u₀ < v₀ := min_lt_max.mpr fun e ↦ hgt (by rw [← hef t, ← hef s₁, e])
    let S₁ := g '' Icc 0 s₁; let S₂ := g '' Icc s₁ t
    let S₃ := g '' Icc t s₂; let S₄ := g '' Icc s₂ 1
    have hcov : range f ⊆ S₁ ∪ (S₂ ∪ S₃) ∪ S₄ := fun _ hy ↦ let ⟨u, hu⟩ := hrange ▸ hy; hu ▸
      (le_or_gt u s₁).elim (fun h1 ↦ .inl (.inl ⟨u, ⟨u.2.1, h1⟩, rfl⟩)) fun h1 ↦
      (le_or_gt u t).elim (fun h2 ↦ .inl (.inr (.inl ⟨u, ⟨h1.le, h2⟩, rfl⟩))) fun h2 ↦
      (le_or_gt u s₂).elim (fun h3 ↦ .inl (.inr (.inr ⟨u, ⟨h2.le, h3⟩, rfl⟩))) fun h3 ↦
      .inr ⟨u, ⟨h3.le, u.2.2⟩, rfl⟩
    have hB_sub : f '' Icc u₀ v₀ ⊆ S₂ ∩ S₃ := fun _ ⟨c, hc, e⟩ ↦ e ▸
      let iv {a b : I} (hab : a ≤ b) (hcb : c ∈ uIcc (h a) (h b)) : f c ∈ g '' Icc a b :=
        let ⟨w, hw, e⟩ := intermediate_value_uIcc h.continuous.continuousOn hcb
        ⟨w, uIcc_of_le hab ▸ hw, (hef w).symm.trans (congrArg f e)⟩
      ⟨iv hst1.le hc, iv hst2.le (by rw [hhs2, uIcc_comm]; exact hc)⟩
    have hadd {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) : eVariationOn (g : I → X) (Icc a b) +
        eVariationOn (g : I → X) (Icc b c) = eVariationOn (g : I → X) (Icc a c) := by
      simpa using eVariationOn.Icc_add_Icc (g : I → X) (s := univ) hab hbc trivial
    have hlen_eq : eVariationOn (g : I → X) (Icc (0 : I) 1) = μH[1] (range f) := by
      rw [show Icc (0 : I) 1 = univ from eq_univ_iff_forall.mpr fun x ↦ x.2, ← curveLength_def,
        ← ofReal_curveLen_eq_curveLength hg.isACCurve, heq, hμf]
    have hsum_le : μH[1] (range f) + μH[1] (f '' Icc u₀ v₀) ≤ μH[1] (range f) := by
      refine ((add_le_add (measure_mono hcov) (measure_mono hB_sub)).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)).trans ?_
      rw [show μH[1] S₁ + μH[1] (S₂ ∪ S₃) + μH[1] S₄ + μH[1] (S₂ ∩ S₃) = μH[1] S₁ + (μH[1]
        (S₂ ∪ S₃) + μH[1] (S₂ ∩ S₃)) + μH[1] S₄ by abel, measure_union_add_inter S₂
        (isCompact_Icc.image g.continuous).isClosed.measurableSet]
      refine (add_le_add (add_le_add (eVariationOn.hausdorffMeasure_image_le _ _) (add_le_add
        (eVariationOn.hausdorffMeasure_image_le _ _) (eVariationOn.hausdorffMeasure_image_le _ _)))
        (eVariationOn.hausdorffMeasure_image_le _ _)).trans_eq ?_
      rw [hadd hst1.le hst2.le, hadd s₁.2.1 hs.le, hadd (s₁.2.1.trans hs.le) s₂.2.2, hlen_eq]
    have hBz : μH[1] (f '' Icc u₀ v₀) = 0 := le_antisymm ((ENNReal.add_le_add_iff_left
      (hμf ▸ ENNReal.ofReal_ne_top)).mp (hsum_le.trans_eq (add_zero _).symm)) zero_le
    exact huv.ne (hf_inj (edist_eq_zero.mp <| le_antisymm (hBz ▸ (isPreconnected_Icc.image f
      f.continuous.continuousOn).edist_le_hausdorffMeasure (mem_image_of_mem f
      (left_mem_Icc.mpr huv.le)) (mem_image_of_mem f (right_mem_Icc.mpr huv.le))) zero_le))
  exact ⟨hlen, ⟨hinj_of_eq, fun hgi ↦ (hinj_rev hgi).elim (fun e ↦ e ▸ constSpeedReparam_curveLen
    hf) fun e ↦ e ▸ (curveLen_reverseCurve _).trans (constSpeedReparam_curveLen hf)⟩,
    fun heq ↦ hinj_rev (hinj_of_eq heq)⟩
end Papers.arxiv_2505_04168
