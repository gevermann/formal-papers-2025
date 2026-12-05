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

public import Papers.arxiv_2503_18896.AutoCalibration
public import Papers.arxiv_2503_18896.ContinuousBands

/-!
# Finite-Sample Statistical Hypothesis Tests for Calibration and Auto-Calibration

This module formalizes the four finite-sample level-`α` statistical hypothesis tests for
calibration and auto-calibration (both with calibration/auto-calibration in the null hypothesis and
with `ε`-miscalibration in the null hypothesis, conditionally on observed features and
unconditionally), proves the self-ranked calibration test without external ranking assumptions,
establishes the algebraic reduction from regression modeling on `X = Fin n` to the non-regression
calibration bands of Section 4 together with finite-index tests, and constructs a non-degenerate
intended-domain joint satisfiability witness for `arXiv:2503.18896` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.calibrationOutSet`, `calibrationInSet`,
  `mem_calibrationInSet_iff_le_of_le`, `calibrationOutSet_measure_eq_zero_of_forall_mem`:
  rejection regions `X^{out}` and `X^{in}_ε` on the feature space `X`.
* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.calibrationTest_condNonRejection_ge`,
  `calibrationTest_nonRejection_ge`, `calibrationTest_condTypeIError_le`,
  `calibrationTest_typeIError_le`, `selfRankingCalibrationTest_typeIError_le`: classical and
  self-ranked level-`α` calibration tests.
* `Papers.«arxiv-2503.18896».ExponentialDispersionFamily.oppositeCalibrationTest_condTypeIError_le`,
  `oppositeCalibrationTest_typeIError_le`, `autoCalibrationTest_condTypeIError_le`,
  `autoCalibrationTest_typeIError_le`, `autoCalibrationTest_typeIError_le_sample`,
  `oppositeAutoCalibrationTest_condTypeIError_le`, `oppositeAutoCalibrationTest_typeIError_le`,
  `oppositeAutoCalibrationTest_typeIError_le_sample`: opposite calibration tests and both
  auto-calibration tests under self-ranking monotonicity.
* `Papers.«arxiv-2503.18896».sortingPerm_fin_cast_id`,
  `ExponentialDispersionFamily.regressionLowerBand_fin_id_eq_calibrationLowerBand`,
  `regressionUpperBand_fin_id_eq_calibrationUpperBand`,
  `noRegressionCalibrationTest_typeIError_le`,
  `noRegressionOppositeCalibrationTest_typeIError_le`: finite-index reduction and tests on `Fin n`.
* `Papers.«arxiv-2503.18896».normalEDF_regression_testing_joint_witness`: concrete non-degenerate
  intended-domain joint satisfiability witness.

## Source correspondence

* Section 7.2, `\label{stat tests for calibration}`, `\label{classical test}`,
  `\label{condition test 1}`, `\label{ranking mu hat}`, `\label{opposite test}`,
  `\label{condition test 2}` (`Manuscript_ArXiv.tex`, lines 798–860): `calibrationOutSet`,
  `calibrationOutSet_measure_eq_zero_of_forall_mem`, `calibrationTest_condNonRejection_ge`,
  `calibrationTest_nonRejection_ge`, `calibrationTest_condTypeIError_le`,
  `calibrationTest_typeIError_le`, `selfRankingCalibrationTest_typeIError_le`, `calibrationInSet`,
  `mem_calibrationInSet_iff_le_of_le`, `oppositeCalibrationTest_condNonRejection_ge`,
  `oppositeCalibrationTest_nonRejection_ge`, `oppositeCalibrationTest_condTypeIError_le`,
  `oppositeCalibrationTest_typeIError_le`.
* Section 7.3, `\label{Statistical tests for auto-calibration}` (`Manuscript_ArXiv.tex`, lines
  861–885): `autoCalibrationTest_condTypeIError_le`, `autoCalibrationTest_typeIError_le`,
  `autoCalibrationTest_typeIError_le_sample`, `oppositeAutoCalibrationTest_condTypeIError_le`,
  `oppositeAutoCalibrationTest_typeIError_le`, `oppositeAutoCalibrationTest_typeIError_le_sample`,
  `sortingPerm_fin_cast_id`, `regressionLowerBand_fin_id_eq_calibrationLowerBand`,
  `regressionUpperBand_fin_id_eq_calibrationUpperBand`,
  `noRegressionCalibrationTest_typeIError_le`,
  `noRegressionOppositeCalibrationTest_typeIError_le`.

-/

public section

namespace Papers.arxiv_2503_18896

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory

private lemma measurable_toEReal : Measurable Real.toEReal :=
  Monotone.measurable fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h

private lemma measureReal_le_sub_of_measurable_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G G' R : Set Ω} {α : ℝ} (hG' : MeasurableSet G')
    (hGG' : ∀ᵐ ω ∂P, ω ∈ G ↔ ω ∈ G') (hcov : 1 - α ≤ P.real G)
    (hdisj : ∀ ω, ω ∈ G → ω ∉ R) : P.real R ≤ α := by
  have heq : P.real G = P.real G' := measureReal_congr (Filter.eventuallyEqSet_iff.mpr hGG')
  have hcompl : P.real G'ᶜ = 1 - P.real G' := probReal_compl_eq_one_sub hG'
  have hsub : P.real R ≤ P.real G'ᶜ := by
    classical
    refine ENNReal.toReal_mono (measure_ne_top P G'ᶜ) ((measure_mono fun ω hR ↦ ?_).trans
      ((measure_union_le G'ᶜ {ω | ¬ (ω ∈ G ↔ ω ∈ G')}).trans_eq
        (by rw [ae_iff.mp hGG', add_zero])))
    by_cases hω : ω ∈ G ↔ ω ∈ G'
    · exact Or.inl fun hωG' ↦ hdisj ω (hω.mpr hωG') hR
    · exact Or.inr hω
  linarith

private lemma isRegularCondProb_ae_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {Q : Kernel α Ω} {Z : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : IsRegularCondProb Q Z P) {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∀ᵐ z ∂(P.map Z), ∀ᵐ ω ∂(Q z), p ω := by
  have h := hQ.measure_eq_lintegral (measurableSet_toMeasurable P {ω | ¬ p ω})
  rw [measure_toMeasurable, ae_iff.mp hp, eq_comm,
    lintegral_eq_zero_iff (Kernel.measurable_coe Q (measurableSet_toMeasurable P _))] at h
  exact h.mono fun _ hz ↦ ae_iff.mpr (measure_mono_null (subset_toMeasurable P _) hz)

/-! ### Rejection Regions and Finite-Sample Level-`α` Regression Tests -/

namespace ExponentialDispersionFamily

section CalibrationTestsDefs

variable (F : ExponentialDispersionFamily) {n : ℕ} {X : Type*}

/-- Outlier feature set `X^{out}` where `μ_hat(u)` falls outside the regression calibration band
`[L^α_{π, (y, x)}(u), U^α_{π, (y, x)}(u)]`. -/
def calibrationOutSet (J : Finset (Fin n × Fin n)) (π μ_hat : X → ℝ) (v : Fin n → ℝ)
    (x : Fin n → X) (y : Fin n → ℝ) (φ α : ℝ) : Set X :=
  {u : X | ¬ (F.regressionLowerBand J π v x y φ α u ≤ (μ_hat u : EReal) ∧
    (μ_hat u : EReal) ≤ F.regressionUpperBand J π v x y φ α u)}

@[simp, grind =]
lemma mem_calibrationOutSet_iff {J : Finset (Fin n × Fin n)} {π μ_hat : X → ℝ} {v : Fin n → ℝ}
    {x : Fin n → X} {y : Fin n → ℝ} {φ α : ℝ} {u : X} :
    u ∈ F.calibrationOutSet J π μ_hat v x y φ α ↔
      ¬ (F.regressionLowerBand J π v x y φ α u ≤ (μ_hat u : EReal) ∧
        (μ_hat u : EReal) ≤ F.regressionUpperBand J π v x y φ α u) := by rfl

/-- Inclusion feature set `X^{in}_ε` where the regression calibration band interval
`[L^α_{π, (y, x)}(u), U^α_{π, (y, x)}(u)]` is contained in `[μ_hat(u) - ε, μ_hat(u) + ε]`. -/
def calibrationInSet (J : Finset (Fin n × Fin n)) (π μ_hat : X → ℝ) (ε : ℝ) (v : Fin n → ℝ)
    (x : Fin n → X) (y : Fin n → ℝ) (φ α : ℝ) : Set X :=
  {u : X | Set.Icc (F.regressionLowerBand J π v x y φ α u)
      (F.regressionUpperBand J π v x y φ α u) ⊆
    Set.Icc ((μ_hat u - ε : ℝ) : EReal) ((μ_hat u + ε : ℝ) : EReal)}

@[simp, grind =]
lemma mem_calibrationInSet_iff {J : Finset (Fin n × Fin n)} {π μ_hat : X → ℝ} {ε : ℝ}
    {v : Fin n → ℝ} {x : Fin n → X} {y : Fin n → ℝ} {φ α : ℝ} {u : X} :
    u ∈ F.calibrationInSet J π μ_hat ε v x y φ α ↔
      Set.Icc (F.regressionLowerBand J π v x y φ α u) (F.regressionUpperBand J π v x y φ α u) ⊆
        Set.Icc ((μ_hat u - ε : ℝ) : EReal) ((μ_hat u + ε : ℝ) : EReal) := by rfl

/-- Whenever the band is non-crossing at `u`, membership in `calibrationInSet` is equivalent to the
two endpoint inequalities `μ_hat(u) - ε ≤ L^α(u)` and `U^α(u) ≤ μ_hat(u) + ε`. -/
theorem mem_calibrationInSet_iff_le_of_le {J : Finset (Fin n × Fin n)} {π μ_hat : X → ℝ} {ε : ℝ}
    {v : Fin n → ℝ} {x : Fin n → X} {y : Fin n → ℝ} {φ α : ℝ} {u : X}
    (hle : F.regressionLowerBand J π v x y φ α u ≤ F.regressionUpperBand J π v x y φ α u) :
    u ∈ F.calibrationInSet J π μ_hat ε v x y φ α ↔
      ((μ_hat u - ε : ℝ) : EReal) ≤ F.regressionLowerBand J π v x y φ α u ∧
        F.regressionUpperBand J π v x y φ α u ≤ ((μ_hat u + ε : ℝ) : EReal) :=
  Set.Icc_subset_Icc_iff hle

/-- Inclusion of simultaneous coverage of `μ_ver` on `X` into `μX`-nullity of `calibrationOutSet`
whenever `μ_hat` is calibrated. -/
theorem calibrationOutSet_measure_eq_zero_of_forall_mem [MeasurableSpace X]
    {J : Finset (Fin n × Fin n)} {θ π μ_ver μ_hat : X → ℝ} {v : Fin n → ℝ} {x : Fin n → X}
    {y : Fin n → ℝ} {φ α : ℝ} {μX : Measure X} (hrank : F.IsRankingVersion θ π μ_ver μX)
    (hcal : F.IsCalibrated θ μ_hat μX)
    (hband : ∀ u : X, F.regressionLowerBand J π v x y φ α u ≤ (μ_ver u : EReal) ∧
      (μ_ver u : EReal) ≤ F.regressionUpperBand J π v x y φ α u) :
    μX (F.calibrationOutSet J π μ_hat v x y φ α) = 0 := by
  have hae : μ_hat =ᵐ[μX] μ_ver := (F.isCalibrated_iff_ae_eq_rankingVersion hrank).mp hcal
  rw [calibrationOutSet]
  exact ae_iff.mp (hae.mono fun u hu ↦ by rw [hu]; exact hband u)

end CalibrationTestsDefs

section CalibrationTestsCoverage

variable (F : ExponentialDispersionFamily) {n : ℕ} {X Ω : Type*} [MeasurableSpace X]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {J : Finset (Fin n × Fin n)} {θ π μ_ver μ_hat : X → ℝ} {v : Fin n → ℝ} {φ α ε : ℝ}
  {feat : Fin n → Ω → X} {resp : Fin n → Ω → ℝ} {μX : Measure X}
  {Q : Kernel (Fin n → X) Ω}

private def AeTrueMeanBandEvent : Set Ω :=
  {ω | ∀ᵐ u ∂μX,
    F.regressionLowerBand J π v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α u ≤
      (F.trueMeanFun θ u : EReal) ∧
    (F.trueMeanFun θ u : EReal) ≤
      F.regressionUpperBand J π v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α u}

private lemma exists_measurable_aeTrueMeanBandEvent (hJ : IsOrderedPairSet J) (hπ : Measurable π)
    (hX_law : ∀ i, P.map (feat i) = μX) (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P)
    (hθ_m : Measurable θ) (hθ : ∀ u, θ u ∈ interior F.domain) :
    ∃ G' : Set Ω, MeasurableSet G' ∧
      ∀ᵐ ω ∂P, (ω ∈ F.AeTrueMeanBandEvent (J := J) (θ := θ) (π := π) (v := v) (φ := φ) (α := α)
        (feat := feat) (resp := resp) (μX := μX) ↔ ω ∈ G') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Set.univ, MeasurableSet.univ, ae_of_all P fun ω ↦ ?_⟩
    have hJ0 : J = ∅ := Finset.eq_empty_of_isEmpty J
    subst hJ0
    simp only [AeTrueMeanBandEvent, mem_ofPred_eq, mem_univ, iff_true]
    exact ae_of_all μX fun u ↦ by
      simpa [regressionLowerBand_def, regressionUpperBand_def, regressionLowerBandOfPerm_def,
        regressionUpperBandOfPerm_def] using
        ⟨F.meanInf_le_coe (F.trueMeanFun_mem_meanSpace (hθ u)),
          F.coe_le_meanSup (F.trueMeanFun_mem_meanSpace (hθ u))⟩
  · let i₀ : Fin n := ⟨0, hn⟩
    have hc : ∀ i, AEMeasurable (feat i) P ∧ AEMeasurable (resp i) P ∧
        ∃ (hθ_m' : Measurable θ) (hθ' : ∀ x, θ x ∈ interior F.domain)
          (hw' : v i / φ ∈ F.indexSet),
          P.map (fun ω ↦ (feat i ω, resp i ω)) =
            (P.map (feat i)) ⊗ₘ F.edfKernel θ (v i) φ hθ_m' hθ' hw' :=
      fun i ↦ F.hasCondEDFLaw_iff.mp (hcond i)
    have : IsProbabilityMeasure μX :=
      hX_law i₀ ▸ (Measure.isProbabilityMeasure_map_iff (hc i₀).1).mpr inferInstance
    have hw : ∀ i, v i / φ ∈ F.indexSet := fun i ↦ (hc i).2.2.choose_spec.choose_spec.choose
    let feat' : Fin n → Ω → X := fun i ↦ ((hc i).1).mk (feat i)
    let resp' : Fin n → Ω → ℝ := fun i ↦ ((hc i).2.1).mk (resp i)
    have hfm : ∀ i, Measurable (feat' i) := fun i ↦ ((hc i).1).measurable_mk
    have hrm : ∀ i, Measurable (resp' i) := fun i ↦ ((hc i).2.1).measurable_mk
    have hmod : ∀ᵐ ω ∂P, ∀ i, feat i ω = feat' i ω ∧ resp i ω = resp' i ω :=
      ae_all_iff.mpr fun i ↦ (((hc i).1).ae_eq_mk).and (((hc i).2.1).ae_eq_mk)
    let S' : Set (Ω × X) := {q |
      ¬ (F.regressionLowerBand J π v (fun i ↦ feat' i q.1) (fun i ↦ resp' i q.1) φ α q.2 ≤
          (F.trueMeanFun θ q.2 : EReal) ∧
        (F.trueMeanFun θ q.2 : EReal) ≤
          F.regressionUpperBand J π v (fun i ↦ feat' i q.1) (fun i ↦ resp' i q.1) φ α q.2)}
    have htr : Measurable fun q : Ω × X ↦
        ((fun i ↦ feat' i q.1), (fun i ↦ resp' i q.1), q.2) :=
      ((Measurable.of_eval hfm).comp measurable_fst).prodMk
        (((Measurable.of_eval hrm).comp measurable_fst).prodMk measurable_snd)
    have hL0 : Measurable fun q : (Fin n → X) × (Fin n → ℝ) × X ↦
        F.regressionLowerBandOfPerm J π (Tuple.sort (fun i ↦ π (q.1 i))) v q.1 q.2.1 φ α q.2.2 :=
      F.measurable_regressionLowerBandOfPerm hJ hπ (τ := Tuple.sort) measurableSet_tupleSort_eq hw α
    have hL : Measurable fun q : Ω × X ↦
        F.regressionLowerBand J π v (fun i ↦ feat' i q.1) (fun i ↦ resp' i q.1) φ α q.2 := by
      have hcomp := hL0.comp htr
      convert hcomp using 1
      ext q
      simp only [Function.comp_apply, regressionLowerBand_def, sortingPerm_def]
    have hU0 : Measurable fun q : (Fin n → X) × (Fin n → ℝ) × X ↦
        F.regressionUpperBandOfPerm J π (Tuple.sort (fun i ↦ π (q.1 i))) v q.1 q.2.1 φ α q.2.2 :=
      F.measurable_regressionUpperBandOfPerm J hπ (τ := Tuple.sort) measurableSet_tupleSort_eq v φ α
    have hU : Measurable fun q : Ω × X ↦
        F.regressionUpperBand J π v (fun i ↦ feat' i q.1) (fun i ↦ resp' i q.1) φ α q.2 := by
      have hcomp := hU0.comp htr
      convert hcomp using 1
      ext q
      simp only [Function.comp_apply, regressionUpperBand_def, sortingPerm_def]
    have hM : Measurable fun q : Ω × X ↦ (F.trueMeanFun θ q.2 : EReal) :=
      measurable_toEReal.comp ((F.measurable_trueMeanFun hθ_m hθ).comp measurable_snd)
    have hS'_meas : MeasurableSet S' :=
      ((measurableSet_le hL hM).inter (measurableSet_le hM hU)).compl
    have hlin_m : Measurable fun ω : Ω ↦ ∫⁻ u, S'.indicator (1 : Ω × X → ℝ≥0∞) (ω, u) ∂μX :=
      (measurable_const.indicator hS'_meas).lintegral_prod_right'
    refine ⟨{ω | (∫⁻ u, S'.indicator (1 : Ω × X → ℝ≥0∞) (ω, u) ∂μX) = 0},
      hlin_m (measurableSet_singleton 0), hmod.mono fun ω hω ↦ ?_⟩
    have hfeq : (fun i ↦ feat i ω) = fun i ↦ feat' i ω := funext fun i ↦ (hω i).1
    have hreq : (fun i ↦ resp i ω) = fun i ↦ resp' i ω := funext fun i ↦ (hω i).2
    have hslice_meas : MeasurableSet {u : X | (ω, u) ∈ S'} :=
      hS'_meas.preimage (measurable_const.prodMk measurable_id)
    have hind_eq :
        (∫⁻ u, S'.indicator (1 : Ω × X → ℝ≥0∞) (ω, u) ∂μX) = μX {u : X | (ω, u) ∈ S'} := by
      have hfun : (fun u : X ↦ S'.indicator (1 : Ω × X → ℝ≥0∞) (ω, u)) =
          {u : X | (ω, u) ∈ S'}.indicator (1 : X → ℝ≥0∞) := by
        ext u; by_cases hu : (ω, u) ∈ S' <;> simp [hu]
      rw [hfun, lintegral_indicator hslice_meas]
      simp
    simp only [AeTrueMeanBandEvent, mem_ofPred_eq, hfeq, hreq, hind_eq, ae_iff]
    rfl

private lemma calibrationOutSet_eq_zero_of_ae_band (hcal : F.IsCalibrated θ μ_hat μX)
    {x : Fin n → X} {y : Fin n → ℝ}
    (hband : ∀ᵐ u ∂μX, F.regressionLowerBand J π v x y φ α u ≤ (F.trueMeanFun θ u : EReal) ∧
      (F.trueMeanFun θ u : EReal) ≤ F.regressionUpperBand J π v x y φ α u) :
    μX (F.calibrationOutSet J π μ_hat v x y φ α) = 0 := by
  rw [calibrationOutSet]
  exact ae_iff.mp (by
    filter_upwards [hband, F.isCalibrated_iff.mp hcal] with u hu hcal_u
    rw [hcal_u]
    exact hu)

private lemma calibrationInSet_eq_zero_of_ae_band (hmis : F.IsMisCalibratedBy θ μ_hat ε μX)
    {x : Fin n → X} {y : Fin n → ℝ}
    (hband : ∀ᵐ u ∂μX, F.regressionLowerBand J π v x y φ α u ≤ (F.trueMeanFun θ u : EReal) ∧
      (F.trueMeanFun θ u : EReal) ≤ F.regressionUpperBand J π v x y φ α u) :
    μX (F.calibrationInSet J π μ_hat ε v x y φ α) = 0 := by
  refine measure_mono_null (fun u (hu : u ∈ F.calibrationInSet J π μ_hat ε v x y φ α) ↦
    not_not.mpr hu) (ae_iff.mp ?_)
  filter_upwards [hband, F.isMisCalibratedBy_iff.mp hmis] with u hu hmis_u
  rw [mem_calibrationInSet_iff]
  intro hin
  have hmem : (F.trueMeanFun θ u : EReal) ∈
      Set.Icc ((μ_hat u - ε : ℝ) : EReal) ((μ_hat u + ε : ℝ) : EReal) := hin hu
  have hle₁ : μ_hat u - ε ≤ F.trueMeanFun θ u := EReal.coe_le_coe_iff.mp hmem.1
  have hle₂ : F.trueMeanFun θ u ≤ μ_hat u + ε := EReal.coe_le_coe_iff.mp hmem.2
  have habs : |μ_hat u - F.trueMeanFun θ u| ≤ ε := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  linarith

section WithTheta

variable (hnd : F.IsNondegenerate) (hJ : IsOrderedPairSet J) (hφ : 0 < φ) (hα : 1 - α ∈ Ioo 0 1)
  (hX_law : ∀ i, P.map (feat i) = μX) (hrank : F.IsRankingVersion θ π μ_ver μX)
  (hindep : iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P)
  (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P)
  (hQ : IsRegularCondProb Q (fun ω i ↦ feat i ω) P)
  (hθ_m : Measurable θ) (hθ : ∀ u, θ u ∈ interior F.domain)

include hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m hθ

/-- Conditional non-rejection bound (`≥ 1 - α`) for the classical calibration test under
calibration `F.IsCalibrated θ μ_hat μX`. -/
theorem calibrationTest_condNonRejection_ge (hcal : F.IsCalibrated θ μ_hat μX) :
    ∀ᵐ x ∂(P.map fun ω i ↦ feat i ω),
      1 - α ≤ (Q x).real {ω |
        μX (F.calibrationOutSet J π μ_hat v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α) = 0} := by
  have := (isRegularCondProb_iff.mp hQ).1
  refine (F.regressionBand_ae_trueMean_condCoverage hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m
    hθ).mono fun x hx ↦ hx.trans (measureReal_mono fun ω hω ↦ ?_)
  exact F.calibrationOutSet_eq_zero_of_ae_band hcal hω

/-- Unconditional non-rejection bound (`≥ 1 - α`) for the classical calibration test under
calibration `F.IsCalibrated θ μ_hat μX`. -/
theorem calibrationTest_nonRejection_ge (hcal : F.IsCalibrated θ μ_hat μX) :
    1 - α ≤ P.real {ω |
      μX (F.calibrationOutSet J π μ_hat v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α) = 0} :=
  (F.regressionBand_ae_trueMean_coverage hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m hθ).trans
    (measureReal_mono fun _ hω ↦ F.calibrationOutSet_eq_zero_of_ae_band hcal hω)

/-- Conditional Type-I error bound (`≤ α`) for the classical calibration test rejecting
`F.IsCalibrated θ μ_hat μX` whenever `0 < μX (calibrationOutSet ...)`. -/
theorem calibrationTest_condTypeIError_le (hcal : F.IsCalibrated θ μ_hat μX) :
    ∀ᵐ x ∂(P.map fun ω i ↦ feat i ω),
      (Q x).real {ω |
        0 < μX (F.calibrationOutSet J π μ_hat v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α)} ≤
          α := by
  have := (isRegularCondProb_iff.mp hQ).1
  obtain ⟨G', hG', hGG'⟩ := F.exists_measurable_aeTrueMeanBandEvent hJ
    (F.isRankingVersion_iff.mp hrank).1 hX_law hcond hθ_m hθ
  filter_upwards [F.regressionBand_ae_trueMean_condCoverage hnd hJ hφ hα hX_law hrank hindep hcond
    hQ hθ_m hθ, isRegularCondProb_ae_ae hQ hGG'] with x hcov_x hGG'_x
  refine measureReal_le_sub_of_measurable_disjoint hG' hGG'_x hcov_x fun ω hω hpos ↦ ?_
  exact ne_of_gt hpos (F.calibrationOutSet_eq_zero_of_ae_band hcal hω)

/-- Unconditional Type-I error bound (`≤ α`) for the classical calibration test rejecting
`F.IsCalibrated θ μ_hat μX` whenever `0 < μX (calibrationOutSet ...)`. -/
theorem calibrationTest_typeIError_le (hcal : F.IsCalibrated θ μ_hat μX) :
    P.real {ω |
      0 < μX (F.calibrationOutSet J π μ_hat v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α)} ≤ α := by
  obtain ⟨G', hG', hGG'⟩ := F.exists_measurable_aeTrueMeanBandEvent hJ
    (F.isRankingVersion_iff.mp hrank).1 hX_law hcond hθ_m hθ
  refine measureReal_le_sub_of_measurable_disjoint hG' hGG'
    (F.regressionBand_ae_trueMean_coverage hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m hθ)
    fun ω hω hpos ↦ ?_
  exact ne_of_gt hpos (F.calibrationOutSet_eq_zero_of_ae_band hcal hω)

/-- Conditional non-rejection bound (`≥ 1 - α`) for the opposite calibration test under
`F.IsMisCalibratedBy θ μ_hat ε μX`. -/
theorem oppositeCalibrationTest_condNonRejection_ge (hmis : F.IsMisCalibratedBy θ μ_hat ε μX) :
    ∀ᵐ x ∂(P.map fun ω i ↦ feat i ω),
      1 - α ≤ (Q x).real {ω |
        μX (F.calibrationInSet J π μ_hat ε v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α) = 0} := by
  have := (isRegularCondProb_iff.mp hQ).1
  refine (F.regressionBand_ae_trueMean_condCoverage hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m
    hθ).mono fun x hx ↦ hx.trans (measureReal_mono fun ω hω ↦ ?_)
  exact F.calibrationInSet_eq_zero_of_ae_band hmis hω

/-- Unconditional non-rejection bound (`≥ 1 - α`) for the opposite calibration test under
`F.IsMisCalibratedBy θ μ_hat ε μX`. -/
theorem oppositeCalibrationTest_nonRejection_ge (hmis : F.IsMisCalibratedBy θ μ_hat ε μX) :
    1 - α ≤ P.real {ω |
      μX (F.calibrationInSet J π μ_hat ε v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α) = 0} :=
  (F.regressionBand_ae_trueMean_coverage hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m hθ).trans
    (measureReal_mono fun _ hω ↦ F.calibrationInSet_eq_zero_of_ae_band hmis hω)

/-- Conditional Type-I error bound (`≤ α`) for the opposite calibration test rejecting
`F.IsMisCalibratedBy θ μ_hat ε μX` whenever `0 < μX (calibrationInSet ...)`. -/
theorem oppositeCalibrationTest_condTypeIError_le (hmis : F.IsMisCalibratedBy θ μ_hat ε μX) :
    ∀ᵐ x ∂(P.map fun ω i ↦ feat i ω),
      (Q x).real {ω |
        0 < μX (F.calibrationInSet J π μ_hat ε v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α)} ≤
          α := by
  have := (isRegularCondProb_iff.mp hQ).1
  obtain ⟨G', hG', hGG'⟩ := F.exists_measurable_aeTrueMeanBandEvent hJ
    (F.isRankingVersion_iff.mp hrank).1 hX_law hcond hθ_m hθ
  filter_upwards [F.regressionBand_ae_trueMean_condCoverage hnd hJ hφ hα hX_law hrank hindep hcond
    hQ hθ_m hθ, isRegularCondProb_ae_ae hQ hGG'] with x hcov_x hGG'_x
  refine measureReal_le_sub_of_measurable_disjoint hG' hGG'_x hcov_x fun ω hω hpos ↦ ?_
  exact ne_of_gt hpos (F.calibrationInSet_eq_zero_of_ae_band hmis hω)

/-- Unconditional Type-I error bound (`≤ α`) for the opposite calibration test rejecting
`F.IsMisCalibratedBy θ μ_hat ε μX` whenever `0 < μX (calibrationInSet ...)`. -/
theorem oppositeCalibrationTest_typeIError_le (hmis : F.IsMisCalibratedBy θ μ_hat ε μX) :
    P.real {ω |
      0 < μX (F.calibrationInSet J π μ_hat ε v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α)} ≤
        α := by
  obtain ⟨G', hG', hGG'⟩ := F.exists_measurable_aeTrueMeanBandEvent hJ
    (F.isRankingVersion_iff.mp hrank).1 hX_law hcond hθ_m hθ
  refine measureReal_le_sub_of_measurable_disjoint hG' hGG'
    (F.regressionBand_ae_trueMean_coverage hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m hθ)
    fun ω hω hpos ↦ ?_
  exact ne_of_gt hpos (F.calibrationInSet_eq_zero_of_ae_band hmis hω)

end WithTheta

/-- Self-ranked calibration test Type-I error bound (`≤ α`): taking `π = μ_hat` requires no
external ranking assumption because `IsRankingVersion θ μ_hat μ_hat μX` holds automatically under
calibration `F.IsCalibrated θ μ_hat μX` and `Measurable μ_hat`. -/
theorem selfRankingCalibrationTest_typeIError_le (hnd : F.IsNondegenerate)
    (hJ : IsOrderedPairSet J) (hφ : 0 < φ) (hα : 1 - α ∈ Ioo 0 1)
    (hX_law : ∀ i, P.map (feat i) = μX) (hμ_hat : Measurable μ_hat)
    (hindep : iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P)
    (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P)
    (hQ : IsRegularCondProb Q (fun ω i ↦ feat i ω) P)
    (hθ_m : Measurable θ) (hθ : ∀ u, θ u ∈ interior F.domain)
    (hcal : F.IsCalibrated θ μ_hat μX) :
    P.real {ω |
      0 < μX (F.calibrationOutSet J μ_hat μ_hat v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α)} ≤
        α :=
  F.calibrationTest_typeIError_le hnd hJ hφ hα hX_law (hcal.isRankingVersion_self hμ_hat) hindep
    hcond hQ hθ_m hθ hcal

/-- Conditional Type-I error bound (`≤ α`) for the auto-calibration test rejecting
`IsAutoCalibrated μ_hat feat₀ resp₀ P₀` when `0 < μX (calibrationOutSet J μ_hat μ_hat ...)` under
the self-ranking condition `F.IsRankingVersion θ μ_hat μ_ver μX`. -/
theorem autoCalibrationTest_condTypeIError_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {feat₀ : Ω₀ → X} {resp₀ : Ω₀ → ℝ} {v₀ : ℝ}
    (hnd : F.IsNondegenerate) (hJ : IsOrderedPairSet J) (hφ : 0 < φ) (hα : 1 - α ∈ Ioo 0 1)
    (hX_law : ∀ i, P.map (feat i) = μX) (hX₀ : P₀.map feat₀ = μX)
    (hfeat₀ : Measurable feat₀) (hcond₀ : F.HasCondEDFLaw θ v₀ φ feat₀ resp₀ P₀)
    (hresp₀ : Integrable resp₀ P₀) (hrank : F.IsRankingVersion θ μ_hat μ_ver μX)
    (hindep : iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P)
    (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P)
    (hQ : IsRegularCondProb Q (fun ω i ↦ feat i ω) P)
    (hauto : IsAutoCalibrated μ_hat feat₀ resp₀ P₀) :
    ∀ᵐ x ∂(P.map fun ω i ↦ feat i ω),
      (Q x).real {ω |
        0 < μX (F.calibrationOutSet J μ_hat μ_hat v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α)} ≤
          α := by
  obtain ⟨_, _, hθ_m, hθ, _, _⟩ := F.hasCondEDFLaw_iff.mp hcond₀
  have hcal : F.IsCalibrated θ μ_hat μX :=
    hX₀ ▸ (F.isAutoCalibrated_iff_isCalibrated hfeat₀ hcond₀ hresp₀ (hX₀.symm ▸ hrank)).mp hauto
  exact F.calibrationTest_condTypeIError_le hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m hθ hcal

/-- Unconditional Type-I error bound (`≤ α`) for the auto-calibration test rejecting
`IsAutoCalibrated μ_hat feat₀ resp₀ P₀` when `0 < μX (calibrationOutSet J μ_hat μ_hat ...)` under
the self-ranking condition `F.IsRankingVersion θ μ_hat μ_ver μX`. -/
theorem autoCalibrationTest_typeIError_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {feat₀ : Ω₀ → X} {resp₀ : Ω₀ → ℝ} {v₀ : ℝ}
    (hnd : F.IsNondegenerate) (hJ : IsOrderedPairSet J) (hφ : 0 < φ) (hα : 1 - α ∈ Ioo 0 1)
    (hX_law : ∀ i, P.map (feat i) = μX) (hX₀ : P₀.map feat₀ = μX)
    (hfeat₀ : Measurable feat₀) (hcond₀ : F.HasCondEDFLaw θ v₀ φ feat₀ resp₀ P₀)
    (hresp₀ : Integrable resp₀ P₀) (hrank : F.IsRankingVersion θ μ_hat μ_ver μX)
    (hindep : iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P)
    (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P)
    (hQ : IsRegularCondProb Q (fun ω i ↦ feat i ω) P)
    (hauto : IsAutoCalibrated μ_hat feat₀ resp₀ P₀) :
    P.real {ω |
      0 < μX (F.calibrationOutSet J μ_hat μ_hat v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α)} ≤
        α := by
  obtain ⟨_, _, hθ_m, hθ, _, _⟩ := F.hasCondEDFLaw_iff.mp hcond₀
  have hcal : F.IsCalibrated θ μ_hat μX :=
    hX₀ ▸ (F.isAutoCalibrated_iff_isCalibrated hfeat₀ hcond₀ hresp₀ (hX₀.symm ▸ hrank)).mp hauto
  exact F.calibrationTest_typeIError_le hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m hθ hcal

/-- Single-sample specialization (`n ≥ 1`) of `autoCalibrationTest_typeIError_le` using
`(feat 0, resp 0)`. -/
theorem autoCalibrationTest_typeIError_le_sample [NeZero n] (hnd : F.IsNondegenerate)
    (hJ : IsOrderedPairSet J) (hφ : 0 < φ) (hα : 1 - α ∈ Ioo 0 1)
    (hident : ∀ i, IdentDistrib (feat i) (feat 0) P P) (hfeat₀ : Measurable (feat 0))
    (hresp₀ : Integrable (resp 0) P)
    (hrank : F.IsRankingVersion θ μ_hat μ_ver (P.map (feat 0)))
    (hindep : iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P)
    (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P)
    (hQ : IsRegularCondProb Q (fun ω i ↦ feat i ω) P)
    (hauto : IsAutoCalibrated μ_hat (feat 0) (resp 0) P) :
    P.real {ω | 0 < (P.map (feat 0))
      (F.calibrationOutSet J μ_hat μ_hat v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α)} ≤ α :=
  F.autoCalibrationTest_typeIError_le hnd hJ hφ hα (fun i ↦ (hident i).map_eq) rfl hfeat₀
    (hcond 0) hresp₀ hrank hindep hcond hQ hauto

/-- Conditional Type-I error bound (`≤ α`) for the opposite auto-calibration test rejecting
`IsAutoMisCalibratedBy μ_hat feat₀ resp₀ ε P₀` when
`0 < μX (calibrationInSet J μ_hat μ_hat ε ...)` under `F.IsRankingVersion θ μ_hat μ_ver μX`. -/
theorem oppositeAutoCalibrationTest_condTypeIError_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {feat₀ : Ω₀ → X} {resp₀ : Ω₀ → ℝ} {v₀ : ℝ}
    (hnd : F.IsNondegenerate) (hJ : IsOrderedPairSet J) (hφ : 0 < φ) (hα : 1 - α ∈ Ioo 0 1)
    (hX_law : ∀ i, P.map (feat i) = μX) (hX₀ : P₀.map feat₀ = μX)
    (hfeat₀ : Measurable feat₀) (hcond₀ : F.HasCondEDFLaw θ v₀ φ feat₀ resp₀ P₀)
    (hresp₀ : Integrable resp₀ P₀) (hrank : F.IsRankingVersion θ μ_hat μ_ver μX)
    (hindep : iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P)
    (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P)
    (hQ : IsRegularCondProb Q (fun ω i ↦ feat i ω) P)
    (hamis : IsAutoMisCalibratedBy μ_hat feat₀ resp₀ ε P₀) :
    ∀ᵐ x ∂(P.map fun ω i ↦ feat i ω),
      (Q x).real {ω | 0 < μX
        (F.calibrationInSet J μ_hat μ_hat ε v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α)} ≤
          α := by
  obtain ⟨_, _, hθ_m, hθ, _, _⟩ := F.hasCondEDFLaw_iff.mp hcond₀
  have hmis : F.IsMisCalibratedBy θ μ_hat ε μX :=
    hX₀ ▸ (F.isAutoMisCalibratedBy_iff_isMisCalibratedBy hfeat₀ hcond₀ hresp₀
      (hX₀.symm ▸ hrank)).mp hamis
  exact F.oppositeCalibrationTest_condTypeIError_le hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m
    hθ hmis

/-- Unconditional Type-I error bound (`≤ α`) for the opposite auto-calibration test rejecting
`IsAutoMisCalibratedBy μ_hat feat₀ resp₀ ε P₀` when
`0 < μX (calibrationInSet J μ_hat μ_hat ε ...)` under `F.IsRankingVersion θ μ_hat μ_ver μX`. -/
theorem oppositeAutoCalibrationTest_typeIError_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {feat₀ : Ω₀ → X} {resp₀ : Ω₀ → ℝ} {v₀ : ℝ}
    (hnd : F.IsNondegenerate) (hJ : IsOrderedPairSet J) (hφ : 0 < φ) (hα : 1 - α ∈ Ioo 0 1)
    (hX_law : ∀ i, P.map (feat i) = μX) (hX₀ : P₀.map feat₀ = μX)
    (hfeat₀ : Measurable feat₀) (hcond₀ : F.HasCondEDFLaw θ v₀ φ feat₀ resp₀ P₀)
    (hresp₀ : Integrable resp₀ P₀) (hrank : F.IsRankingVersion θ μ_hat μ_ver μX)
    (hindep : iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P)
    (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P)
    (hQ : IsRegularCondProb Q (fun ω i ↦ feat i ω) P)
    (hamis : IsAutoMisCalibratedBy μ_hat feat₀ resp₀ ε P₀) :
    P.real {ω | 0 < μX
      (F.calibrationInSet J μ_hat μ_hat ε v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α)} ≤ α := by
  obtain ⟨_, _, hθ_m, hθ, _, _⟩ := F.hasCondEDFLaw_iff.mp hcond₀
  have hmis : F.IsMisCalibratedBy θ μ_hat ε μX :=
    hX₀ ▸ (F.isAutoMisCalibratedBy_iff_isMisCalibratedBy hfeat₀ hcond₀ hresp₀
      (hX₀.symm ▸ hrank)).mp hamis
  exact F.oppositeCalibrationTest_typeIError_le hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m hθ
    hmis

/-- Single-sample specialization (`n ≥ 1`) of `oppositeAutoCalibrationTest_typeIError_le` using
`(feat 0, resp 0)`. -/
theorem oppositeAutoCalibrationTest_typeIError_le_sample [NeZero n] (hnd : F.IsNondegenerate)
    (hJ : IsOrderedPairSet J) (hφ : 0 < φ) (hα : 1 - α ∈ Ioo 0 1)
    (hident : ∀ i, IdentDistrib (feat i) (feat 0) P P) (hfeat₀ : Measurable (feat 0))
    (hresp₀ : Integrable (resp 0) P)
    (hrank : F.IsRankingVersion θ μ_hat μ_ver (P.map (feat 0)))
    (hindep : iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P)
    (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P)
    (hQ : IsRegularCondProb Q (fun ω i ↦ feat i ω) P)
    (hamis : IsAutoMisCalibratedBy μ_hat (feat 0) (resp 0) ε P) :
    P.real {ω | 0 < (P.map (feat 0))
      (F.calibrationInSet J μ_hat μ_hat ε v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α)} ≤ α :=
  F.oppositeAutoCalibrationTest_typeIError_le hnd hJ hφ hα (fun i ↦ (hident i).map_eq) rfl hfeat₀
    (hcond 0) hresp₀ hrank hindep hcond hQ hamis

end CalibrationTestsCoverage

end ExponentialDispersionFamily

/-! ### Specialization to the Finite-Index Non-Regression Framework (`X = Fin n`) -/

/-- On `X = Fin n` with canonical index ranking `i ↦ (i : ℝ)` and `x = id`, `sortingPerm` is the
identity permutation `Equiv.refl (Fin n)`. -/
theorem sortingPerm_fin_cast_id (n : ℕ) :
    sortingPerm (fun i : Fin n ↦ (i : ℝ)) id = Equiv.refl (Fin n) := by
  rw [sortingPerm_def]
  dsimp only [id_eq]
  exact ((Tuple.eq_sort_iff).mpr ⟨fun a b hab ↦ Nat.cast_le.mpr (Fin.le_def.mp hab),
    fun _ _ hab _ ↦ hab⟩).symm

namespace ExponentialDispersionFamily

section NoRegressionTests

variable (F : ExponentialDispersionFamily) {n : ℕ}

/-- Algebraic reduction of `regressionLowerBand` on `X = Fin n` (`x = id`, `π i = (i : ℝ)`) to
`calibrationLowerBand`. -/
theorem regressionLowerBand_fin_id_eq_calibrationLowerBand (J : Finset (Fin n × Fin n))
    (v y : Fin n → ℝ) (φ α : ℝ) (i : Fin n) :
    F.regressionLowerBand J (fun k : Fin n ↦ (k : ℝ)) v id y φ α i =
      F.calibrationLowerBand J (fun k : Fin n ↦ (k : ℝ)) v y φ α i := by
  rw [regressionLowerBand_def, sortingPerm_fin_cast_id]
  simpa using F.regressionLowerBandOfPerm_eq_calibrationLowerBand J (fun k : Fin n ↦ (k : ℝ))
    (Equiv.refl (Fin n)) v id y φ α i

/-- Algebraic reduction of `regressionUpperBand` on `X = Fin n` (`x = id`, `π i = (i : ℝ)`) to
`calibrationUpperBand`. -/
theorem regressionUpperBand_fin_id_eq_calibrationUpperBand (J : Finset (Fin n × Fin n))
    (v y : Fin n → ℝ) (φ α : ℝ) (i : Fin n) :
    F.regressionUpperBand J (fun k : Fin n ↦ (k : ℝ)) v id y φ α i =
      F.calibrationUpperBand J (fun k : Fin n ↦ (k : ℝ)) v y φ α i := by
  rw [regressionUpperBand_def, sortingPerm_fin_cast_id]
  simpa using F.regressionUpperBandOfPerm_eq_calibrationUpperBand J (fun k : Fin n ↦ (k : ℝ))
    (Equiv.refl (Fin n)) v id y φ α i

/-- Finite-index (`Fin n`) level-`α` calibration test: if `μ_hat i = ∫ ω, Y i ω ∂P` for all `i`,
then the probability that some coordinate `μ_hat i` falls outside
`[calibrationLowerBand ..., calibrationUpperBand ...]` is at most `α`. -/
theorem noRegressionCalibrationTest_typeIError_le (hnd : F.IsNondegenerate) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J)
    {θ r v μ_hat : Fin n → ℝ} {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Ioo 0 1) {Y : Fin n → Ω → ℝ}
    (hw : ∀ i, v i / φ ∈ F.indexSet) (hθ : ∀ i, θ i ∈ interior F.domain) (hmono : Monotone θ)
    (hr : ∀ ⦃a b : Fin n⦄, r a ≤ r b → θ a ≤ θ b) (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P)
    (hcal : ∀ i, μ_hat i = ∫ ω, Y i ω ∂P) :
    P.real {ω | ∃ i : Fin n,
      ¬ (F.calibrationLowerBand J r v (fun m ↦ Y m ω) φ α i ≤ (μ_hat i : EReal) ∧
        (μ_hat i : EReal) ≤ F.calibrationUpperBand J r v (fun m ↦ Y m ω) φ α i)} ≤ α := by
  have := hindep.isProbabilityMeasure
  let Y' : Fin n → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (Y i)
  have hYm : ∀ i, Measurable (Y' i) := fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hYae : ∀ᵐ ω ∂P, ∀ i, Y i ω = Y' i ω := ae_all_iff.mpr fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  let G' : Set Ω := ⋂ i : Fin n, {ω |
    F.calibrationLowerBand J r v (fun m ↦ Y' m ω) φ α i ≤ ((∫ x, Y i x ∂P : ℝ) : EReal) ∧
    ((∫ x, Y i x ∂P : ℝ) : EReal) ≤ F.calibrationUpperBand J r v (fun m ↦ Y' m ω) φ α i}
  have hG' : MeasurableSet G' := MeasurableSet.iInter fun i ↦
    (measurableSet_le ((F.measurable_calibrationLowerBand hJ r hw α i).comp
        (Measurable.of_eval hYm)) measurable_const).inter
      (measurableSet_le measurable_const
        ((F.measurable_calibrationUpperBand J r v φ α i).comp (Measurable.of_eval hYm)))
  refine measureReal_le_sub_of_measurable_disjoint hG'
    (hYae.mono fun ω hω ↦ by
      have hfun : (fun m ↦ Y m ω) = fun m ↦ Y' m ω := funext hω
      simp [G', hfun])
    (F.calibrationBand_coverage_of_ranking hnd hJ hφ hα hw hθ hmono hr hindep hlaw)
    fun ω hω ⟨i, hi⟩ ↦ hi (by simpa [hcal i] using hω i)

/-- Finite-index (`Fin n`) level-`α` opposite calibration test: if
`ε < |μ_hat i - ∫ ω, Y i ω ∂P|` for all `i`, then the probability that some coordinate `i`
satisfies `[L^α_i, U^α_i] ⊆ [μ_hat i - ε, μ_hat i + ε]` is at most `α`. -/
theorem noRegressionOppositeCalibrationTest_typeIError_le (hnd : F.IsNondegenerate) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J)
    {θ r v μ_hat : Fin n → ℝ} {φ α ε : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Ioo 0 1)
    {Y : Fin n → Ω → ℝ} (hw : ∀ i, v i / φ ∈ F.indexSet) (hθ : ∀ i, θ i ∈ interior F.domain)
    (hmono : Monotone θ) (hr : ∀ ⦃a b : Fin n⦄, r a ≤ r b → θ a ≤ θ b) (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (F.edfMeasure (θ i) (v i) φ) P)
    (hmis : ∀ i, ε < |μ_hat i - ∫ ω, Y i ω ∂P|) :
    P.real {ω | ∃ i : Fin n,
      Set.Icc (F.calibrationLowerBand J r v (fun m ↦ Y m ω) φ α i)
          (F.calibrationUpperBand J r v (fun m ↦ Y m ω) φ α i) ⊆
        Set.Icc ((μ_hat i - ε : ℝ) : EReal) ((μ_hat i + ε : ℝ) : EReal)} ≤ α := by
  have := hindep.isProbabilityMeasure
  let Y' : Fin n → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (Y i)
  have hYm : ∀ i, Measurable (Y' i) := fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hYae : ∀ᵐ ω ∂P, ∀ i, Y i ω = Y' i ω := ae_all_iff.mpr fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  let G' : Set Ω := ⋂ i : Fin n, {ω |
    F.calibrationLowerBand J r v (fun m ↦ Y' m ω) φ α i ≤ ((∫ x, Y i x ∂P : ℝ) : EReal) ∧
    ((∫ x, Y i x ∂P : ℝ) : EReal) ≤ F.calibrationUpperBand J r v (fun m ↦ Y' m ω) φ α i}
  have hG' : MeasurableSet G' := MeasurableSet.iInter fun i ↦
    (measurableSet_le ((F.measurable_calibrationLowerBand hJ r hw α i).comp
        (Measurable.of_eval hYm)) measurable_const).inter
      (measurableSet_le measurable_const
        ((F.measurable_calibrationUpperBand J r v φ α i).comp (Measurable.of_eval hYm)))
  refine measureReal_le_sub_of_measurable_disjoint hG'
    (hYae.mono fun ω hω ↦ by
      have hfun : (fun m ↦ Y m ω) = fun m ↦ Y' m ω := funext hω
      simp [G', hfun])
    (F.calibrationBand_coverage_of_ranking hnd hJ hφ hα hw hθ hmono hr hindep hlaw)
    fun ω hω ⟨i, hin⟩ ↦ ?_
  have hmem := hin (hω i)
  have h₁ : μ_hat i - ε ≤ ∫ x, Y i x ∂P := EReal.coe_le_coe_iff.mp hmem.1
  have h₂ : ∫ x, Y i x ∂P ≤ μ_hat i + ε := EReal.coe_le_coe_iff.mp hmem.2
  have habs : |μ_hat i - ∫ x, Y i x ∂P| ≤ ε := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  linarith [hmis i]

end NoRegressionTests

end ExponentialDispersionFamily

/-! ### Joint Intended-Domain Inhabitation Witness -/

/-- Joint intended-domain inhabitation witness for conditional EDF regression and calibration
testing: for any sample size `n ≥ 1`, positive volumes `v : Fin n → ℝ`, dispersion `φ > 0`, and
strictly increasing linear canonical parameter `θ(x) = 2 * x + 1` on `X = ℝ` with continuous
`Unif(0, 1)` features, there exists a probability space `(Ω, P)` with independent sample pairs
`(feat i, resp i)` simultaneously satisfying `normalEDF.IsNondegenerate`,
`IsOrderedPairSet (fullOrderedPairs n)`, `IdentDistrib`, `HasCondEDFLaw`, `IsRegularCondProb`,
`Integrable`, `IsRankingVersion`, `IsCalibrated`, and `IsAutoCalibrated`. -/
theorem normalEDF_regression_testing_joint_witness {n : ℕ} [NeZero n] {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) {φ : ℝ} (hφ : 0 < φ) :
    ∃ (P : Measure (Fin n → ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (feat : Fin n → (Fin n → ℝ × ℝ) → ℝ) (resp : Fin n → (Fin n → ℝ × ℝ) → ℝ)
      (Q : Kernel (Fin n → ℝ) (Fin n → ℝ × ℝ)),
      let θ : ℝ → ℝ := fun x ↦ 2 * x + 1
      let μ_hat : ℝ → ℝ := normalEDF.trueMeanFun θ
      StrictMono θ ∧
      normalEDF.IsNondegenerate ∧
      IsOrderedPairSet (fullOrderedPairs n) ∧
      (∀ i, IdentDistrib (feat i) (feat 0) P P) ∧
      iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P ∧
      (∀ i, normalEDF.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P) ∧
      (∀ i, Integrable (resp i) P) ∧
      IsRegularCondProb Q (fun ω i ↦ feat i ω) P ∧
      normalEDF.IsRankingVersion θ μ_hat μ_hat (P.map (feat 0)) ∧
      normalEDF.IsCalibrated θ μ_hat (P.map (feat 0)) ∧
      IsAutoCalibrated μ_hat (feat 0) (resp 0) P := by
  let θ : ℝ → ℝ := fun x ↦ 2 * x + 1
  have hθ_m : Measurable θ := by fun_prop
  have hθ_int : ∀ x : ℝ, θ x ∈ interior normalEDF.domain := fun _ ↦ by simp
  have hw : ∀ i : Fin n, v i / φ ∈ normalEDF.indexSet :=
    fun i ↦ normalEDF_indexSet.symm ▸ div_pos (hv i) hφ
  let μX : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure μX := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  let μ_pair : Fin n → Measure (ℝ × ℝ) :=
    fun i ↦ μX ⊗ₘ normalEDF.edfKernel θ (v i) φ hθ_m hθ_int (hw i)
  let P : Measure (Fin n → ℝ × ℝ) := Measure.pi μ_pair
  let feat : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).1
  let resp : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
  have hfm : ∀ i, Measurable (feat i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hrm : ∀ i, Measurable (resp i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hmap_pair : ∀ i, P.map (fun ω ↦ (feat i ω, resp i ω)) = μ_pair i := fun i ↦
    (measurePreserving_eval μ_pair i).map_eq
  have hmap_feat : ∀ i, P.map (feat i) = μX := fun i ↦ by
    change P.map (Prod.fst ∘ fun ω ↦ (feat i ω, resp i ω)) = μX
    rw [← Measure.map_map measurable_fst ((hfm i).prodMk (hrm i)), hmap_pair i]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply measurable_fst hs,
      show Prod.fst ⁻¹' s = s ×ˢ univ by ext ⟨a, b⟩; simp,
      Measure.compProd_apply_prod hs .univ]
    have huniv : ∀ a : ℝ, (normalEDF.edfMeasure (θ a) (v i) φ) univ = 1 := fun a ↦ by
      have := normalEDF.isProbabilityMeasure_edfMeasure (hw i)
        (normalEDF_domain.symm ▸ mem_univ (θ a))
      exact measure_univ
    simp_rw [normalEDF.edfKernel_apply, huniv]
    simp
  have hcond : ∀ i, normalEDF.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P := fun i ↦
    normalEDF.hasCondEDFLaw_iff.mpr
      ⟨(hfm i).aemeasurable, (hrm i).aemeasurable, hθ_m, hθ_int, hw i,
        by rw [hmap_pair i, hmap_feat i]⟩
  have hresp_int : ∀ i, Integrable (resp i) P := fun i ↦ by
    refine normalEDF.integrable_resp_of_hasCondEDFLaw (hcond i) ?_
    rw [hmap_feat i]
    let hκ := normalEDF.edfKernel θ (v i) φ hθ_m hθ_int (hw i)
    have hmeas_int : Measurable fun x : ℝ ↦ ∫ y, |y| ∂(normalEDF.edfMeasure (θ x) (v i) φ) := by
      have hlin : Measurable fun x : ℝ ↦ ∫⁻ y, ENNReal.ofReal |y| ∂(hκ x) :=
        (ENNReal.measurable_ofReal.comp measurable_snd.norm).lintegral_kernel_prod_right
          (f := fun _ y ↦ ENNReal.ofReal |y|)
      have hfeq : (fun x : ℝ ↦ ∫ y, |y| ∂(normalEDF.edfMeasure (θ x) (v i) φ)) =
          ENNReal.toReal ∘ fun x ↦ ∫⁻ y, ENNReal.ofReal |y| ∂(hκ x) := funext fun x ↦ by
        have := normalEDF.isProbabilityMeasure_edfMeasure (hw i)
          (normalEDF_domain.symm ▸ mem_univ (θ x))
        have hint_y := (normalEDF.integrable_id_edfMeasure (hw i) (hθ_int x)).abs
        simp only [Function.comp_apply, hκ, normalEDF.edfKernel_apply]
        rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ abs_nonneg y)
          hint_y.aestronglyMeasurable]
      rw [hfeq]
      exact ENNReal.measurable_toReal.comp hlin
    refine (integrable_const (4 + φ / v i)).mono' hmeas_int.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hdom_x : θ x ∈ normalEDF.domain := normalEDF_domain.symm ▸ mem_univ (θ x)
    have := normalEDF.isProbabilityMeasure_edfMeasure (hw i) hdom_x
    have hmem2 : MemLp (fun y : ℝ ↦ y - deriv normalEDF.cumulant (θ x)) 2
        (normalEDF.edfMeasure (θ x) (v i) φ) :=
      (normalEDF.memLp_id_edfMeasure (hw i) (hθ_int x) 2).sub
        (memLp_const (deriv normalEDF.cumulant (θ x)))
    have hint_sq : Integrable (fun y : ℝ ↦ (y - deriv normalEDF.cumulant (θ x)) ^ 2)
        (normalEDF.edfMeasure (θ x) (v i) φ) := hmem2.integrable_sq
    have hvar := variance_eq_integral (μ := normalEDF.edfMeasure (θ x) (v i) φ) aemeasurable_id
    dsimp only [id_eq] at hvar
    rw [normalEDF.integral_id_edfMeasure (hw i) (hθ_int x),
      normalEDF.variance_id_edfMeasure (hw i) (hθ_int x)] at hvar
    have hpw : ∀ y : ℝ, |y| ≤ (y - deriv normalEDF.cumulant (θ x)) ^ 2 + 1 +
        |deriv normalEDF.cumulant (θ x)| := fun y ↦ by
      set d := y - deriv normalEDF.cumulant (θ x)
      have htri : |y| ≤ |d| + |deriv normalEDF.cumulant (θ x)| := by
        simpa [d, sub_add_cancel] using abs_add_le d (deriv normalEDF.cumulant (θ x))
      have hsq : |d| ≤ d ^ 2 + 1 := by nlinarith [sq_nonneg (|d| - 1 / 2), sq_abs d]
      linarith
    have hint_rhs : Integrable (fun y : ℝ ↦
        (y - deriv normalEDF.cumulant (θ x)) ^ 2 + 1 + |deriv normalEDF.cumulant (θ x)|)
        (normalEDF.edfMeasure (θ x) (v i) φ) :=
      (hint_sq.add (integrable_const 1)).add (integrable_const _)
    have hle := integral_mono (normalEDF.integrable_id_edfMeasure (hw i) (hθ_int x)).abs
      hint_rhs hpw
    have hrhs_eq : (∫ y, ((y - deriv normalEDF.cumulant (θ x)) ^ 2 + 1 +
        |deriv normalEDF.cumulant (θ x)|) ∂(normalEDF.edfMeasure (θ x) (v i) φ)) =
        (∫ y, (y - deriv normalEDF.cumulant (θ x)) ^ 2 ∂(normalEDF.edfMeasure (θ x) (v i) φ)) +
        1 + |deriv normalEDF.cumulant (θ x)| := by
      rw [integral_add (f := fun y ↦ (y - deriv normalEDF.cumulant (θ x)) ^ 2 + 1)
          (g := fun _ ↦ |deriv normalEDF.cumulant (θ x)|)
          (hint_sq.add (integrable_const 1)) (integrable_const _),
        integral_add (f := fun y ↦ (y - deriv normalEDF.cumulant (θ x)) ^ 2)
          (g := fun _ ↦ (1 : ℝ)) hint_sq (integrable_const 1),
        integral_const, integral_const]
      simp [probReal_univ]
    rw [hrhs_eq, ← hvar] at hle
    dsimp only [id_eq] at hle
    have hd1 : deriv normalEDF.cumulant (θ x) = θ x := by
      have hc := normalEDF.canonicalLink_deriv_cumulant normalEDF_isNondegenerate (hθ_int x)
      rwa [normalEDF_canonicalLink_apply] at hc
    have hd2 : iteratedDeriv 2 normalEDF.cumulant (θ x) = 1 := by
      have hv1 := normalEDF_varianceFun_apply (deriv normalEDF.cumulant (θ x))
      rwa [normalEDF.varianceFun_def,
        normalEDF.canonicalLink_deriv_cumulant normalEDF_isNondegenerate (hθ_int x)] at hv1
    rw [hd1, hd2, mul_one] at hle
    have hθ_pos : 0 < θ x := by dsimp [θ]; linarith [hx.1]
    have hθ_le : |θ x| ≤ 3 := by rw [abs_of_pos hθ_pos]; dsimp [θ]; linarith [hx.2]
    have hnonneg : 0 ≤ ∫ y, |y| ∂(normalEDF.edfMeasure (θ x) (v i) φ) :=
      integral_nonneg fun _ ↦ abs_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    linarith
  let μ_hat : ℝ → ℝ := normalEDF.trueMeanFun θ
  have hμ_hat_m : Measurable μ_hat := normalEDF.measurable_trueMeanFun hθ_m hθ_int
  have hcal : normalEDF.IsCalibrated θ μ_hat (P.map (feat 0)) :=
    normalEDF.isCalibrated_iff.mpr EventuallyEq.rfl
  refine ⟨P, inferInstance, feat, resp, condDistrib id (fun ω i ↦ feat i ω) P,
    fun a b hab ↦ by dsimp [θ]; linarith,
    normalEDF_isNondegenerate,
    isOrderedPairSet_fullOrderedPairs n,
    fun i ↦ ⟨(hfm i).aemeasurable, (hfm 0).aemeasurable, by rw [hmap_feat i, hmap_feat 0]⟩,
    iIndepFun_pi fun _ ↦ aemeasurable_id,
    hcond,
    hresp_int,
    isRegularCondProb_condDistrib (Measurable.of_eval hfm).aemeasurable,
    hcal.isRankingVersion_self hμ_hat_m,
    hcal,
    normalEDF.isAutoCalibrated_of_isCalibrated (hfm 0) hμ_hat_m (hcond 0) (hresp_int 0) hcal⟩

end Papers.arxiv_2503_18896
