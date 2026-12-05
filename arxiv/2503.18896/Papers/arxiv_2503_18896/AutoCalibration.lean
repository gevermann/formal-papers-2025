module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Delong, Selim Gatti, Mario V.
   Wüthrich, "Calibration Bands for Mean Estimates within the Exponential Dispersion Family",
   arXiv:2503.18896, https://arxiv.org/abs/2503.18896. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18896.RegressionBands

/-!
# Auto-Calibration, Denuit–Trufin Equivalence, and Pearson Dispersion Estimation

This module formalizes calibration and auto-calibration of regression functions within conditional
Exponential Dispersion Family (EDF) models, proves that calibration implies auto-calibration and
that both notions (as well as `ε`-miscalibration) coincide under self-ranking monotonicity,
establishes strict monotonicity of EDF variance in the dispersion parameter along with Pearson's
dispersion estimator and its calibrated unbiasedness, and defines nearest-neighbour and
estimate-distance ordered pair families for `arXiv:2503.18896` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.IsCalibrated`,
  `Papers.«arxiv-2503.18896».IsAutoCalibrated`, `isAutoCalibrated_iff_forall_setIntegral_eq`,
  `ExponentialDispersionFamily.isAutoCalibrated_of_isCalibrated`: calibration and auto-calibration
  of regression functions, level-set unbiasedness, and the implication from calibration to
  auto-calibration.
* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.IsCalibrated.isRankingVersion_self`,
  `condExp_ae_eq_rankingVersion`, `condExp_ae_eq_trueMeanFun_of_isRankingVersion`,
  `isAutoCalibrated_iff_isCalibrated`, `IsMisCalibratedBy`,
  `Papers.«arxiv-2503.18896».IsAutoMisCalibratedBy`,
  `ExponentialDispersionFamily.isAutoMisCalibratedBy_iff_isMisCalibratedBy`: self-ranking nesting
  and the Denuit–Trufin equivalences for calibration and `ε`-miscalibration.
* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.strictMonoOn_variance_edfMeasure_phi`,
  `pearsonDispersionEstimate`, `pearsonDispersionEstimate_nonneg`,
  `integral_pearsonDispersionEstimate_fixed`,
  `integral_pearsonDispersionEstimate_hasCondEDFLaw`: strict monotonicity of EDF variance in `φ`
  and Pearson's dispersion estimator with calibrated unbiasedness.
* `Papers.«arxiv-2503.18896».nearestNeighbourPairs`, `estimateDistPairs`: restricted ordered pair
  families.

## Source correspondence

* Section 7.1, `\label{cond calibration}`, `\label{def auto calibration}`,
  `\label{cal implies auto-cal}` (`Manuscript_ArXiv.tex`, lines 774–797): `IsCalibrated`,
  `IsAutoCalibrated`, `isAutoCalibrated_iff_forall_setIntegral_eq`,
  `isAutoCalibrated_of_isCalibrated`.
* Section 7.2–7.3, `\label{ranking mu hat}`, `\label{opposite test}`,
  `\label{Statistical tests for auto-calibration}` (`Manuscript_ArXiv.tex`, lines 802–805,
  835–852, 865–884): `isCalibrated_iff_ae_eq_rankingVersion`, `IsCalibrated.isRankingVersion_self`,
  `condExp_ae_eq_rankingVersion`, `condExp_ae_eq_trueMeanFun_of_isRankingVersion`,
  `isAutoCalibrated_iff_isCalibrated`, `IsMisCalibratedBy`, `IsAutoMisCalibratedBy`,
  `isAutoMisCalibratedBy_iff_isMisCalibratedBy`.
* Section 7.4, `\label{sec dispersion}` (`Manuscript_ArXiv.tex`, lines 886–906):
  `strictMonoOn_variance_edfMeasure_phi`, `pearsonDispersionEstimate`,
  `pearsonDispersionEstimate_eq_sum_mul`, `pearsonDispersionEstimate_nonneg`,
  `integral_pearsonDispersionEstimate_fixed`,
  `integral_pearsonDispersionEstimate_hasCondEDFLaw`.
* Section 8.1.2, `\label{sec set ordered pairs}`, `\label{J dist}` (`Manuscript_ArXiv.tex`, lines
  958–989): `nearestNeighbourPairs`, `isOrderedPairSet_nearestNeighbourPairs`, `estimateDistPairs`,
  `isOrderedPairSet_estimateDistPairs`.

-/

public section

namespace Papers.arxiv_2503_18896

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory

private lemma ae_comp_of_ae_map {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {f : Ω → X} (hf : AEMeasurable f P) {p : X → Prop}
    (hp : ∀ᵐ u ∂(P.map f), p u) : ∀ᵐ ω ∂P, p (f ω) := by
  let N : Set X := toMeasurable (P.map f) {u | ¬ p u}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable (P.map f) {u | ¬ p u}
  have hN_zero : (P.map f) N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hp
  rw [Measure.map_apply_of_aemeasurable hf hN_meas] at hN_zero
  exact ae_iff.mpr
    (measure_mono_null (fun _ hω ↦ subset_toMeasurable (P.map f) {u | ¬ p u} hω) hN_zero)

private lemma ae_eq_comp_of_ae_eq_map {Ω X β : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {f : Ω → X} (hf : AEMeasurable f P) {g₁ g₂ : X → β}
    (hg : g₁ =ᵐ[P.map f] g₂) : (fun ω ↦ g₁ (f ω)) =ᵐ[P] fun ω ↦ g₂ (f ω) :=
  ae_comp_of_ae_map hf hg

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι)
    {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    (∫ ω, ∑ i ∈ s, g i ω ∂P) = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  suffices Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P ∧
      (∫ ω, ∑ i ∈ s, g i ω ∂P) = ∑ i ∈ s, ∫ ω, g i ω ∂P from this.2
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have ha : Integrable (g a) P := hg a (Finset.mem_cons_self a t)
    obtain ⟨ht, iht⟩ := ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    exact ⟨ha.add ht, by rw [integral_add ha ht, iht]⟩

/-! ### Calibration and Auto-Calibration of Regression Functions -/

namespace ExponentialDispersionFamily

section CalibrationDefs

variable (F : ExponentialDispersionFamily) {X : Type*} [MeasurableSpace X]

/-- A regression function `μ_hat : X → ℝ` is calibrated for `F.trueMeanFun θ` under the feature
measure `μX` if `μ_hat =ᵐ[μX] F.trueMeanFun θ`. -/
def IsCalibrated (θ μ_hat : X → ℝ) (μX : Measure X) : Prop :=
  μ_hat =ᵐ[μX] F.trueMeanFun θ

@[simp, grind =]
lemma isCalibrated_iff {θ μ_hat : X → ℝ} {μX : Measure X} :
    F.IsCalibrated θ μ_hat μX ↔ μ_hat =ᵐ[μX] F.trueMeanFun θ := by rfl

/-- For any ranking version `(π, μ_ver)` satisfying `F.IsRankingVersion θ π μ_ver μX`, calibration
of `μ_hat` under `μX` is equivalent to `μ_hat =ᵐ[μX] μ_ver`. -/
theorem isCalibrated_iff_ae_eq_rankingVersion {θ π μ_ver μ_hat : X → ℝ} {μX : Measure X}
    (hrank : F.IsRankingVersion θ π μ_ver μX) :
    F.IsCalibrated θ μ_hat μX ↔ μ_hat =ᵐ[μX] μ_ver := by
  have hr := F.isRankingVersion_iff.mp hrank
  exact ⟨fun h ↦ h.trans hr.2.1.symm, fun h ↦ h.trans hr.2.1⟩

/-- Equivalence between `F.IsCalibrated θ μ_hat (P.map feat)` and `P`-almost sure equality
`(fun ω ↦ μ_hat (feat ω)) =ᵐ[P] fun ω ↦ F.trueMeanFun θ (feat ω)` when `μ_hat` and `θ` are
measurable into `interior F.domain`. -/
theorem isCalibrated_map_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ μ_hat : X → ℝ}
    {feat : Ω → X} (hfeat : AEMeasurable feat P) (hμ_hat : Measurable μ_hat)
    (hθ_m : Measurable θ) (hθ : ∀ u, θ u ∈ interior F.domain) :
    F.IsCalibrated θ μ_hat (P.map feat) ↔
      (fun ω ↦ μ_hat (feat ω)) =ᵐ[P] fun ω ↦ F.trueMeanFun θ (feat ω) :=
  ae_map_iff hfeat (measurableSet_eq_fun hμ_hat (F.measurable_trueMeanFun hθ_m hθ))

end CalibrationDefs

/-- Nesting of the self-ranking condition inside calibration: every measurable calibrated
regression function `μ_hat` satisfies `F.IsRankingVersion θ μ_hat μ_hat μX`. -/
theorem IsCalibrated.isRankingVersion_self {F : ExponentialDispersionFamily} {X : Type*}
    [MeasurableSpace X] {θ μ_hat : X → ℝ} {μX : Measure X} (hcal : F.IsCalibrated θ μ_hat μX)
    (hμ_hat : Measurable μ_hat) :
    F.IsRankingVersion θ μ_hat μ_hat μX :=
  F.isRankingVersion_iff.mpr ⟨hμ_hat, hcal, fun _ _ h ↦ h⟩

end ExponentialDispersionFamily

/-- A regression function `μ_hat : X → ℝ` is auto-calibrated for `(resp, feat)` under `P` if
`μ_hat ∘ feat` agrees `P`-almost surely with the conditional expectation of `resp` given the
`σ`-algebra generated by `μ_hat ∘ feat`. -/
def IsAutoCalibrated {X Ω : Type*} [MeasurableSpace Ω] (μ_hat : X → ℝ) (feat : Ω → X)
    (resp : Ω → ℝ) (P : Measure Ω) : Prop :=
  (fun ω ↦ μ_hat (feat ω)) =ᵐ[P]
    P[resp | MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance]

@[simp, grind =]
lemma isAutoCalibrated_iff {X Ω : Type*} [MeasurableSpace Ω] {μ_hat : X → ℝ} {feat : Ω → X}
    {resp : Ω → ℝ} {P : Measure Ω} :
    IsAutoCalibrated μ_hat feat resp P ↔
      (fun ω ↦ μ_hat (feat ω)) =ᵐ[P]
        P[resp | MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance] := by rfl

/-- Level-set unbiasedness characterization of auto-calibration: when `μ_hat ∘ feat` is measurable
and `resp` and `μ_hat ∘ feat` are `P`-integrable, `IsAutoCalibrated μ_hat feat resp P` holds if and
only if `∫ ω in (μ_hat ∘ feat) ⁻¹' B, μ_hat (feat ω) ∂P = ∫ ω in (μ_hat ∘ feat) ⁻¹' B, resp ω ∂P`
for every Borel measurable subset `B ⊆ ℝ`. -/
theorem isAutoCalibrated_iff_forall_setIntegral_eq {X Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ_hat : X → ℝ} {feat : Ω → X} {resp : Ω → ℝ}
    (hcomp : Measurable fun ω ↦ μ_hat (feat ω)) (hresp : Integrable resp P)
    (hμ_int : Integrable (fun ω ↦ μ_hat (feat ω)) P) :
    IsAutoCalibrated μ_hat feat resp P ↔
      ∀ B : Set ℝ, MeasurableSet B →
        ∫ ω in (fun ω ↦ μ_hat (feat ω)) ⁻¹' B, μ_hat (feat ω) ∂P =
          ∫ ω in (fun ω ↦ μ_hat (feat ω)) ⁻¹' B, resp ω ∂P := by
  have hm₁ : MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance ≤ mΩ := hcomp.comap_le
  have : IsFiniteMeasure (P.trim hm₁) := isFiniteMeasure_trim hm₁
  rw [isAutoCalibrated_iff]
  constructor
  · intro hauto B hB
    have hs_m₁ :
        MeasurableSet[MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance]
          ((fun ω ↦ μ_hat (feat ω)) ⁻¹' B) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩
    have hs : MeasurableSet ((fun ω ↦ μ_hat (feat ω)) ⁻¹' B) := hcomp hB
    exact (setIntegral_congr_ae hs (hauto.mono fun _ h _ ↦ h)).trans
      (setIntegral_condExp hm₁ hresp hs_m₁)
  · intro hB_eq
    have hsm :
        StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance]
          (fun ω ↦ μ_hat (feat ω)) :=
      (comap_measurable (fun ω ↦ μ_hat (feat ω))).stronglyMeasurable
    refine ae_eq_condExp_of_forall_setIntegral_eq hm₁ hresp
      (fun _ _ _ ↦ hμ_int.integrableOn) (fun s hs _ ↦ ?_) hsm.aestronglyMeasurable
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact hB_eq B hB

namespace ExponentialDispersionFamily

section CalibrationVsAutoCalibration

variable (F : ExponentialDispersionFamily) {X Ω : Type*} [mX : MeasurableSpace X]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {θ μ_hat μ_ver : X → ℝ}
  {v φ : ℝ} {feat : Ω → X} {resp : Ω → ℝ}

/-- Calibration implies auto-calibration: if `(feat, resp)` has conditional EDF law
`F.HasCondEDFLaw θ v φ feat resp P` with `Integrable resp P`, and `μ_hat` is measurable and
calibrated under `P.map feat`, then `μ_hat` is auto-calibrated for `(resp, feat)` under `P`. -/
theorem isAutoCalibrated_of_isCalibrated (hfeat : Measurable feat) (hμ_hat : Measurable μ_hat)
    (hcond : F.HasCondEDFLaw θ v φ feat resp P) (hresp : Integrable resp P)
    (hcal : F.IsCalibrated θ μ_hat (P.map feat)) :
    IsAutoCalibrated μ_hat feat resp P := by
  have hm₂ : MeasurableSpace.comap feat mX ≤ mΩ := hfeat.comap_le
  have hm₁₂ : MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance ≤
      MeasurableSpace.comap feat mX := by
    change MeasurableSpace.comap (μ_hat ∘ feat) inferInstance ≤ MeasurableSpace.comap feat mX
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hμ_hat.comap_le
  have hm₁ : MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance ≤ mΩ := hm₁₂.trans hm₂
  have : IsFiniteMeasure (P.trim hm₂) := isFiniteMeasure_trim hm₂
  have : IsFiniteMeasure (P.trim hm₁) := isFiniteMeasure_trim hm₁
  have htrue_ce := F.trueMeanFun_ae_eq_condExp hfeat hcond hresp
  have hcal_P : (fun ω ↦ μ_hat (feat ω)) =ᵐ[P] fun ω ↦ F.trueMeanFun θ (feat ω) :=
    ae_eq_comp_of_ae_eq_map hfeat.aemeasurable hcal
  have hμ_ce : (fun ω ↦ μ_hat (feat ω)) =ᵐ[P] P[resp | MeasurableSpace.comap feat mX] :=
    hcal_P.trans htrue_ce
  have hμ_int : Integrable (fun ω ↦ μ_hat (feat ω)) P := integrable_condExp.congr hμ_ce.symm
  have hsm :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance]
        (fun ω ↦ μ_hat (feat ω)) :=
    (comap_measurable (fun ω ↦ μ_hat (feat ω))).stronglyMeasurable
  have htower := condExp_condExp_of_le (μ := P) (f := resp) hm₁₂ hm₂
  have hproj :
      P[fun ω ↦ μ_hat (feat ω) | MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance] =
        fun ω ↦ μ_hat (feat ω) :=
    condExp_of_stronglyMeasurable hm₁ hsm hμ_int
  rw [isAutoCalibrated_iff]
  exact (EventuallyEq.of_eq hproj.symm).trans ((condExp_congr_ae hμ_ce).trans htower)

/-- Under the self-ranking condition `F.IsRankingVersion θ μ_hat μ_ver (P.map feat)`, the
conditional expectation `P[resp | σ(μ_hat ∘ feat)]` agrees `P`-almost surely with
`μ_ver ∘ feat`. -/
theorem condExp_ae_eq_rankingVersion (hfeat : Measurable feat)
    (hcond : F.HasCondEDFLaw θ v φ feat resp P) (hresp : Integrable resp P)
    (hrank : F.IsRankingVersion θ μ_hat μ_ver (P.map feat)) :
    P[resp | MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance] =ᵐ[P]
      fun ω ↦ μ_ver (feat ω) := by
  obtain ⟨hμ_hat_m, hver_ae, _⟩ := F.isRankingVersion_iff.mp hrank
  have hm₂ : MeasurableSpace.comap feat mX ≤ mΩ := hfeat.comap_le
  have hm₁₂ : MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance ≤
      MeasurableSpace.comap feat mX := by
    change MeasurableSpace.comap (μ_hat ∘ feat) inferInstance ≤ MeasurableSpace.comap feat mX
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hμ_hat_m.comap_le
  have hm₁ : MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance ≤ mΩ := hm₁₂.trans hm₂
  have : IsFiniteMeasure (P.trim hm₂) := isFiniteMeasure_trim hm₂
  have : IsFiniteMeasure (P.trim hm₁) := isFiniteMeasure_trim hm₁
  have htrue_ce := F.trueMeanFun_ae_eq_condExp hfeat hcond hresp
  have hver_P : (fun ω ↦ μ_ver (feat ω)) =ᵐ[P] fun ω ↦ F.trueMeanFun θ (feat ω) :=
    ae_eq_comp_of_ae_eq_map hfeat.aemeasurable hver_ae
  have hver_ce : (fun ω ↦ μ_ver (feat ω)) =ᵐ[P] P[resp | MeasurableSpace.comap feat mX] :=
    hver_P.trans htrue_ce
  have hver_int : Integrable (fun ω ↦ μ_ver (feat ω)) P := integrable_condExp.congr hver_ce.symm
  have hver_m₁ :
      Measurable[MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance]
        (fun ω ↦ μ_ver (feat ω)) := fun B hB ↦ by
    obtain ⟨C, hC, hpre⟩ :=
      MeasurableSpace.measurableSet_comap.mp (IsRankingVersion.measurable_comap F hrank hB)
    exact MeasurableSpace.measurableSet_comap.mpr ⟨C, hC, by
      ext ω; exact Set.ext_iff.mp hpre (feat ω)⟩
  have hproj :
      P[fun ω ↦ μ_ver (feat ω) | MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance] =
        fun ω ↦ μ_ver (feat ω) :=
    condExp_of_stronglyMeasurable hm₁ hver_m₁.stronglyMeasurable hver_int
  exact (condExp_condExp_of_le hm₁₂ hm₂).symm.trans ((condExp_congr_ae hver_ce.symm).trans
    (EventuallyEq.of_eq hproj))

/-- Under the self-ranking condition `F.IsRankingVersion θ μ_hat μ_ver (P.map feat)`, the
conditional expectation `P[resp | σ(μ_hat ∘ feat)]` agrees `P`-almost surely with
`F.trueMeanFun θ ∘ feat`. -/
theorem condExp_ae_eq_trueMeanFun_of_isRankingVersion (hfeat : Measurable feat)
    (hcond : F.HasCondEDFLaw θ v φ feat resp P) (hresp : Integrable resp P)
    (hrank : F.IsRankingVersion θ μ_hat μ_ver (P.map feat)) :
    P[resp | MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance] =ᵐ[P]
      fun ω ↦ F.trueMeanFun θ (feat ω) :=
  (F.condExp_ae_eq_rankingVersion hfeat hcond hresp hrank).trans
    (ae_eq_comp_of_ae_eq_map hfeat.aemeasurable (F.isRankingVersion_iff.mp hrank).2.1)

/-- Denuit–Trufin equivalence: under the self-ranking condition
`F.IsRankingVersion θ μ_hat μ_ver (P.map feat)`, `μ_hat` is auto-calibrated for `(resp, feat)`
under `P` if and only if `μ_hat` is calibrated under `P.map feat`. -/
theorem isAutoCalibrated_iff_isCalibrated (hfeat : Measurable feat)
    (hcond : F.HasCondEDFLaw θ v φ feat resp P) (hresp : Integrable resp P)
    (hrank : F.IsRankingVersion θ μ_hat μ_ver (P.map feat)) :
    IsAutoCalibrated μ_hat feat resp P ↔ F.IsCalibrated θ μ_hat (P.map feat) := by
  obtain ⟨_, _, hθ_m, hθ, _, _⟩ := F.hasCondEDFLaw_iff.mp hcond
  have hμ_hat_m := (F.isRankingVersion_iff.mp hrank).1
  rw [isAutoCalibrated_iff, F.isCalibrated_map_iff hfeat.aemeasurable hμ_hat_m hθ_m hθ]
  have hce := F.condExp_ae_eq_trueMeanFun_of_isRankingVersion hfeat hcond hresp hrank
  exact ⟨fun h ↦ h.trans hce, fun h ↦ h.trans hce.symm⟩

end CalibrationVsAutoCalibration

end ExponentialDispersionFamily

/-- Deviation null hypothesis for auto-calibration: `P`-almost surely,
`|P[resp | σ(μ_hat ∘ feat)] - μ_hat ∘ feat| > ε`. -/
def IsAutoMisCalibratedBy {X Ω : Type*} [MeasurableSpace Ω] (μ_hat : X → ℝ) (feat : Ω → X)
    (resp : Ω → ℝ) (ε : ℝ) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P,
    ε < |P[resp | MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance] ω -
      μ_hat (feat ω)|

@[simp, grind =]
lemma isAutoMisCalibratedBy_iff {X Ω : Type*} [MeasurableSpace Ω] {μ_hat : X → ℝ}
    {feat : Ω → X} {resp : Ω → ℝ} {ε : ℝ} {P : Measure Ω} :
    IsAutoMisCalibratedBy μ_hat feat resp ε P ↔
      ∀ᵐ ω ∂P,
        ε < |P[resp | MeasurableSpace.comap (fun ω ↦ μ_hat (feat ω)) inferInstance] ω -
          μ_hat (feat ω)| := by rfl

namespace ExponentialDispersionFamily

section MisCalibrationDefs

variable (F : ExponentialDispersionFamily) {X : Type*} [MeasurableSpace X]

/-- Deviation null hypothesis for calibration: `μX`-almost everywhere,
`|μ_hat(u) - F.trueMeanFun θ u| > ε`. -/
def IsMisCalibratedBy (θ μ_hat : X → ℝ) (ε : ℝ) (μX : Measure X) : Prop :=
  ∀ᵐ u ∂μX, ε < |μ_hat u - F.trueMeanFun θ u|

@[simp, grind =]
lemma isMisCalibratedBy_iff {θ μ_hat : X → ℝ} {ε : ℝ} {μX : Measure X} :
    F.IsMisCalibratedBy θ μ_hat ε μX ↔ ∀ᵐ u ∂μX, ε < |μ_hat u - F.trueMeanFun θ u| := by rfl

/-- Under the self-ranking condition `F.IsRankingVersion θ μ_hat μ_ver (P.map feat)`, the
`ε`-auto-miscalibration hypothesis `IsAutoMisCalibratedBy μ_hat feat resp ε P` is equivalent to
`F.IsMisCalibratedBy θ μ_hat ε (P.map feat)`. -/
theorem isAutoMisCalibratedBy_iff_isMisCalibratedBy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ μ_hat μ_ver : X → ℝ} {v φ ε : ℝ}
    {feat : Ω → X} {resp : Ω → ℝ} (hfeat : Measurable feat)
    (hcond : F.HasCondEDFLaw θ v φ feat resp P) (hresp : Integrable resp P)
    (hrank : F.IsRankingVersion θ μ_hat μ_ver (P.map feat)) :
    IsAutoMisCalibratedBy μ_hat feat resp ε P ↔ F.IsMisCalibratedBy θ μ_hat ε (P.map feat) := by
  obtain ⟨_, _, hθ_m, hθ, _, _⟩ := F.hasCondEDFLaw_iff.mp hcond
  have hμ_hat_m := (F.isRankingVersion_iff.mp hrank).1
  have hmeas_set : MeasurableSet {u : X | ε < |μ_hat u - F.trueMeanFun θ u|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hμ_hat_m.sub (F.measurable_trueMeanFun hθ_m hθ)))
  rw [isMisCalibratedBy_iff, ae_map_iff hfeat.aemeasurable hmeas_set, isAutoMisCalibratedBy_iff]
  have hce := F.condExp_ae_eq_trueMeanFun_of_isRankingVersion hfeat hcond hresp hrank
  constructor
  · intro h
    filter_upwards [h, hce] with ω hω hce_ω
    rwa [hce_ω, abs_sub_comm] at hω
  · intro h
    filter_upwards [h, hce] with ω hω hce_ω
    rwa [hce_ω, abs_sub_comm]

end MisCalibrationDefs

/-! ### Impact of the Dispersion Parameter and Pearson's Dispersion Estimator -/

section DispersionEstimation

variable (F : ExponentialDispersionFamily)

/-- For fixed `θ ∈ interior F.domain` and `v > 0` under `F.IsNondegenerate`, the EDF variance
`φ ↦ variance id (F.edfMeasure θ v φ)` is strictly increasing on `{φ : ℝ | v / φ ∈ F.indexSet}`. -/
theorem strictMonoOn_variance_edfMeasure_phi (hnd : F.IsNondegenerate) {θ v : ℝ} (hv : 0 < v)
    (hθ : θ ∈ interior F.domain) :
    StrictMonoOn (fun φ ↦ variance id (F.edfMeasure θ v φ)) {φ : ℝ | v / φ ∈ F.indexSet} := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  dsimp only
  rw [F.variance_id_edfMeasure hφ₁ hθ, F.variance_id_edfMeasure hφ₂ hθ]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt hv)
    (F.iteratedDeriv_two_cumulant_pos hnd hθ)

/-- Pearson's dispersion estimator
`φ̂^P = (1 / (n - q)) * ∑ i, (y_i - μ_hat(x_i))^2 / (V(μ_hat(x_i)) / v_i)`
for `q` estimated regression parameters. -/
noncomputable def pearsonDispersionEstimate {n : ℕ} {X : Type*} (q : ℕ) (μ_hat : X → ℝ)
    (v : Fin n → ℝ) (x : Fin n → X) (y : Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) - (q : ℝ))) *
    ∑ i : Fin n, (y i - μ_hat (x i)) ^ 2 / (F.varianceFun (μ_hat (x i)) / v i)

lemma pearsonDispersionEstimate_def {n : ℕ} {X : Type*} (q : ℕ) (μ_hat : X → ℝ) (v : Fin n → ℝ)
    (x : Fin n → X) (y : Fin n → ℝ) :
    F.pearsonDispersionEstimate q μ_hat v x y =
      (1 / ((n : ℝ) - (q : ℝ))) *
        ∑ i : Fin n, (y i - μ_hat (x i)) ^ 2 / (F.varianceFun (μ_hat (x i)) / v i) := by rfl

/-- Equivalent volume-multiplied form of `pearsonDispersionEstimate` when `v i ≠ 0`. -/
theorem pearsonDispersionEstimate_eq_sum_mul {n : ℕ} {X : Type*} (q : ℕ) (μ_hat : X → ℝ)
    {v : Fin n → ℝ} (hv : ∀ i, v i ≠ 0) (x : Fin n → X) (y : Fin n → ℝ) :
    F.pearsonDispersionEstimate q μ_hat v x y =
      (1 / ((n : ℝ) - (q : ℝ))) *
        ∑ i : Fin n, v i * (y i - μ_hat (x i)) ^ 2 / F.varianceFun (μ_hat (x i)) := by
  rw [pearsonDispersionEstimate_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv_i := hv i
  field_simp [hv_i]

/-- Nonnegativity of `pearsonDispersionEstimate` when `q ≤ n`, `0 ≤ v i`, and
`μ_hat (x i) ∈ F.meanSpace` under `F.IsNondegenerate`. -/
theorem pearsonDispersionEstimate_nonneg (hnd : F.IsNondegenerate) {n q : ℕ} {X : Type*}
    (hq : q ≤ n) {μ_hat : X → ℝ} {v : Fin n → ℝ} {x : Fin n → X} (hv : ∀ i, 0 ≤ v i)
    (hμ : ∀ i, μ_hat (x i) ∈ F.meanSpace) (y : Fin n → ℝ) :
    0 ≤ F.pearsonDispersionEstimate q μ_hat v x y := by
  rw [pearsonDispersionEstimate_def]
  refine mul_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr (Nat.cast_le.mpr hq)))
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _)
      (div_nonneg (F.varianceFun_pos hnd (hμ i)).le (hv i)))

private lemma integral_sq_sub_edfMeasure {θ v φ : ℝ} (hw : v / φ ∈ F.indexSet)
    (hθ : θ ∈ interior F.domain) :
    Integrable (fun y ↦ (y - deriv F.cumulant θ) ^ 2) (F.edfMeasure θ v φ) ∧
      (∫ y, (y - deriv F.cumulant θ) ^ 2 ∂(F.edfMeasure θ v φ)) =
        (φ / v) * iteratedDeriv 2 F.cumulant θ := by
  have := F.isProbabilityMeasure_edfMeasure hw (interior_subset hθ)
  have hmem2 : MemLp (fun y : ℝ ↦ y - deriv F.cumulant θ) 2 (F.edfMeasure θ v φ) :=
    (F.memLp_id_edfMeasure hw hθ 2).sub (memLp_const (deriv F.cumulant θ))
  have hint : Integrable (fun y ↦ (y - deriv F.cumulant θ) ^ 2) (F.edfMeasure θ v φ) :=
    hmem2.integrable_sq
  have hvar := variance_eq_integral (μ := F.edfMeasure θ v φ) aemeasurable_id
  dsimp only [id_eq] at hvar
  rw [F.integral_id_edfMeasure hw hθ, F.variance_id_edfMeasure hw hθ] at hvar
  exact ⟨hint, hvar.symm⟩

/-- Exact calibrated unbiasedness (`q = 0`, `n ≥ 1`) of Pearson's dispersion estimator at fixed
features `x : Fin n → X` when each response `Y i` has law `EDF(θ(x i), v i, φ, κ)`. -/
theorem integral_pearsonDispersionEstimate_fixed (hnd : F.IsNondegenerate) {n : ℕ} [NeZero n]
    {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ : X → ℝ} {v : Fin n → ℝ} {φ : ℝ}
    (hφ : 0 < φ) {x : Fin n → X} {Y : Fin n → Ω → ℝ} (hw : ∀ i, v i / φ ∈ F.indexSet)
    (hθ : ∀ i, θ (x i) ∈ interior F.domain)
    (hlaw : ∀ i, HasLaw (Y i) (F.edfMeasure (θ (x i)) (v i) φ) P) :
    (∫ ω, F.pearsonDispersionEstimate 0 (F.trueMeanFun θ) v x (fun i ↦ Y i ω) ∂P) = φ := by
  let g : Fin n → ℝ → ℝ := fun i y ↦
    (y - F.trueMeanFun θ (x i)) ^ 2 / (F.varianceFun (F.trueMeanFun θ (x i)) / v i)
  have hterm : ∀ i : Fin n,
      Integrable (fun ω ↦ g i (Y i ω)) P ∧ (∫ ω, g i (Y i ω) ∂P) = φ := fun i ↦ by
    obtain ⟨hint_sq, hval_sq⟩ := F.integral_sq_sub_edfMeasure (hw i) (hθ i)
    set d := F.varianceFun (F.trueMeanFun θ (x i)) / v i
    have hvar_eq :
        F.varianceFun (F.trueMeanFun θ (x i)) = iteratedDeriv 2 F.cumulant (θ (x i)) := by
      rw [varianceFun_def, trueMeanFun_def, F.canonicalLink_deriv_cumulant hnd (hθ i)]
    have hv_pos : 0 < v i := F.pos_of_div_mem_indexSet hφ (hw i)
    have hV_pos : 0 < iteratedDeriv 2 F.cumulant (θ (x i)) :=
      F.iteratedDeriv_two_cumulant_pos hnd (hθ i)
    have hge : g i = fun y ↦ (y - deriv F.cumulant (θ (x i))) ^ 2 / d := by
      ext y; simp only [g, trueMeanFun_def, d]
    have hint_g : Integrable (g i) (F.edfMeasure (θ (x i)) (v i) φ) := by
      rw [hge]; exact hint_sq.div_const d
    have hmap_eq := (hlaw i).map_eq
    have hint_P : Integrable (fun ω ↦ g i (Y i ω)) P := by
      change Integrable (g i ∘ Y i) P
      exact (integrable_map_measure (hmap_eq.symm ▸ hint_g.aestronglyMeasurable)
        (hlaw i).aemeasurable).mp (hmap_eq.symm ▸ hint_g)
    have hval_P : (∫ ω, g i (Y i ω) ∂P) = φ := by
      rw [← integral_map (hlaw i).aemeasurable (hmap_eq.symm ▸ hint_g.aestronglyMeasurable),
        hmap_eq, hge, integral_div, hval_sq]
      simp only [d, hvar_eq]
      field_simp [hv_pos.ne', hV_pos.ne']
    exact ⟨hint_P, hval_P⟩
  simp only [pearsonDispersionEstimate_def, Nat.cast_zero, sub_zero]
  change (∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n, g i (Y i ω) ∂P) = φ
  rw [integral_const_mul, integral_sum_finset Finset.univ fun i _ ↦ (hterm i).1]
  simp_rw [(hterm _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn0]

/-- Unconditional calibrated unbiasedness (`q = 0`, `n ≥ 1`) of Pearson's dispersion estimator
under `F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P`. -/
theorem integral_pearsonDispersionEstimate_hasCondEDFLaw (hnd : F.IsNondegenerate) {n : ℕ}
    [NeZero n] {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : X → ℝ} {v : Fin n → ℝ} {φ : ℝ} (hφ : 0 < φ)
    {feat : Fin n → Ω → X} {resp : Fin n → Ω → ℝ}
    (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P) :
    (∫ ω, F.pearsonDispersionEstimate 0 (F.trueMeanFun θ) v
      (fun i ↦ feat i ω) (fun i ↦ resp i ω) ∂P) = φ := by
  let g : Fin n → X × ℝ → ℝ := fun i p ↦
    (p.2 - F.trueMeanFun θ p.1) ^ 2 / (F.varianceFun (F.trueMeanFun θ p.1) / v i)
  have hterm : ∀ i : Fin n, Integrable (fun ω ↦ g i (feat i ω, resp i ω)) P ∧
      (∫ ω, g i (feat i ω, resp i ω) ∂P) = φ := fun i ↦ by
    obtain ⟨hfeat_i, hresp_i, hθ_m, hθ, hw_i, hmap_i⟩ := F.hasCondEDFLaw_iff.mp (hcond i)
    have : IsProbabilityMeasure (P.map (feat i)) :=
      (Measure.isProbabilityMeasure_map_iff hfeat_i).mpr inferInstance
    set κ := F.edfKernel θ (v i) φ hθ_m hθ hw_i
    have hv_pos : 0 < v i := F.pos_of_div_mem_indexSet hφ hw_i
    have hμ_m : Measurable (F.trueMeanFun θ) := F.measurable_trueMeanFun hθ_m hθ
    have hg_eq : g i = fun p : X × ℝ ↦
        (p.2 - F.trueMeanFun θ p.1) ^ 2 / (iteratedDeriv 2 F.cumulant (θ p.1) / v i) := by
      ext ⟨u, y⟩
      simp only [g, varianceFun_def, trueMeanFun_def, F.canonicalLink_deriv_cumulant hnd (hθ u)]
    have hV_m : Measurable fun u : X ↦ iteratedDeriv 2 F.cumulant (θ u) := by
      classical
      have hcont : ContinuousOn (iteratedDeriv 2 F.cumulant) (interior F.domain) := by
        rw [iteratedDeriv_eq_iterate]
        exact (F.analyticOnNhd_cumulant.iterated_deriv 2).continuousOn
      have hpw_eq : (fun u : X ↦ iteratedDeriv 2 F.cumulant (θ u)) =
          (interior F.domain).piecewise (iteratedDeriv 2 F.cumulant) 0 ∘ θ :=
        funext fun u ↦ (Set.piecewise_eq_of_mem _ _ _ (hθ u)).symm
      rw [hpw_eq]
      exact (hcont.measurable_piecewise continuousOn_const isOpen_interior.measurableSet).comp hθ_m
    have hg_meas : Measurable (g i) := by
      rw [hg_eq]
      exact ((measurable_snd.sub (hμ_m.comp measurable_fst)).pow_const 2).div
        ((hV_m.comp measurable_fst).div_const (v i))
    have hfiber : ∀ u : X, Integrable (fun y ↦ g i (u, y)) (κ u) ∧
        (∫ y, g i (u, y) ∂(κ u)) = φ ∧ (∫ y, ‖g i (u, y)‖ ∂(κ u)) = φ := fun u ↦ by
      obtain ⟨hint_sq, hval_sq⟩ := F.integral_sq_sub_edfMeasure hw_i (hθ u)
      have hV_pos : 0 < iteratedDeriv 2 F.cumulant (θ u) :=
        F.iteratedDeriv_two_cumulant_pos hnd (hθ u)
      have hvar_eq : F.varianceFun (F.trueMeanFun θ u) = iteratedDeriv 2 F.cumulant (θ u) := by
        rw [varianceFun_def, trueMeanFun_def, F.canonicalLink_deriv_cumulant hnd (hθ u)]
      set d := F.varianceFun (F.trueMeanFun θ u) / v i
      have hge : (fun y ↦ g i (u, y)) = fun y ↦ (y - deriv F.cumulant (θ u)) ^ 2 / d := by
        ext y; simp only [g, trueMeanFun_def, d]
      have hnonneg : ∀ y : ℝ, 0 ≤ g i (u, y) := fun y ↦
        div_nonneg (sq_nonneg _) (div_nonneg (hvar_eq ▸ hV_pos.le) hv_pos.le)
      have hint_u : Integrable (fun y ↦ g i (u, y)) (κ u) := by
        rw [edfKernel_apply, hge]; exact hint_sq.div_const d
      have hval_u : (∫ y, g i (u, y) ∂(κ u)) = φ := by
        rw [edfKernel_apply, hge, integral_div, hval_sq]
        simp only [d, hvar_eq]
        field_simp [hv_pos.ne', hV_pos.ne']
      have hnorm_u : (∫ y, ‖g i (u, y)‖ ∂(κ u)) = φ := by
        simpa only [Real.norm_of_nonneg (hnonneg _)] using hval_u
      exact ⟨hint_u, hval_u, hnorm_u⟩
    have hcomp_int : Integrable (g i) ((P.map (feat i)) ⊗ₘ κ) :=
      (Measure.integrable_compProd_iff hg_meas.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun u ↦ (hfiber u).1, by simp_rw [(hfiber _).2.2]; exact integrable_const φ⟩
    have hpair : AEMeasurable (fun ω ↦ (feat i ω, resp i ω)) P := hfeat_i.prodMk hresp_i
    have hint_P : Integrable (fun ω ↦ g i (feat i ω, resp i ω)) P := by
      change Integrable (g i ∘ fun ω ↦ (feat i ω, resp i ω)) P
      exact (integrable_map_measure (hmap_i.symm ▸ hg_meas.aestronglyMeasurable) hpair).mp
        (hmap_i.symm ▸ hcomp_int)
    have hval_P : (∫ ω, g i (feat i ω, resp i ω) ∂P) = φ := by
      rw [← integral_map hpair (hmap_i.symm ▸ hg_meas.aestronglyMeasurable), hmap_i,
        Measure.integral_compProd hcomp_int]
      simp_rw [(hfiber _).2.1]
      simp [probReal_univ]
    exact ⟨hint_P, hval_P⟩
  simp only [pearsonDispersionEstimate_def, Nat.cast_zero, sub_zero]
  change (∫ ω, (1 / (n : ℝ)) * ∑ i : Fin n, g i (feat i ω, resp i ω) ∂P) = φ
  rw [integral_const_mul, integral_sum_finset Finset.univ fun i _ ↦ (hterm i).1]
  simp_rw [(hterm _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn0]

end DispersionEstimation

end ExponentialDispersionFamily

/-! ### Restricted Ordered Pair Sets -/

/-- Nearest-neighbour ordered pair set `J^{nbh}_s = {(j, k) ∈ J^{full} | k - j ≤ s}`. -/
def nearestNeighbourPairs (n s : ℕ) : Finset (Fin n × Fin n) :=
  (fullOrderedPairs n).filter fun p ↦ p.2.1 - p.1.1 ≤ s

@[simp, grind =]
lemma mem_nearestNeighbourPairs_iff {n s : ℕ} {p : Fin n × Fin n} :
    p ∈ nearestNeighbourPairs n s ↔ p.1 ≤ p.2 ∧ p.2.1 - p.1.1 ≤ s := by
  simp [nearestNeighbourPairs, mem_fullOrderedPairs_iff]

/-- `nearestNeighbourPairs n s` is an ordered pair set (`j ≤ k` for every `(j, k)`). -/
theorem isOrderedPairSet_nearestNeighbourPairs (n s : ℕ) :
    IsOrderedPairSet (nearestNeighbourPairs n s) :=
  isOrderedPairSet_iff.mpr fun _ hp ↦ (mem_nearestNeighbourPairs_iff.mp hp).1

/-- Estimate-distance ordered pair set
`J^{dist}_d = {(j, k) ∈ J^{full} | |μ_hat k - μ_hat j| ≤ d}`. -/
noncomputable def estimateDistPairs {n : ℕ} (μ_hat : Fin n → ℝ) (d : ℝ) :
    Finset (Fin n × Fin n) :=
  (fullOrderedPairs n).filter fun p ↦ |μ_hat p.2 - μ_hat p.1| ≤ d

@[simp, grind =]
lemma mem_estimateDistPairs_iff {n : ℕ} {μ_hat : Fin n → ℝ} {d : ℝ} {p : Fin n × Fin n} :
    p ∈ estimateDistPairs μ_hat d ↔ p.1 ≤ p.2 ∧ |μ_hat p.2 - μ_hat p.1| ≤ d := by
  simp [estimateDistPairs, mem_fullOrderedPairs_iff]

/-- `estimateDistPairs μ_hat d` is an ordered pair set (`j ≤ k` for every `(j, k)`). -/
theorem isOrderedPairSet_estimateDistPairs {n : ℕ} (μ_hat : Fin n → ℝ) (d : ℝ) :
    IsOrderedPairSet (estimateDistPairs μ_hat d) :=
  isOrderedPairSet_iff.mpr fun _ hp ↦ (mem_estimateDistPairs_iff.mp hp).1

end Papers.arxiv_2503_18896
