module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulei Wang, Yalin Liu, Yaru Fu, Yuanwei
   Liu, "Uplink Rate Maximization for Pinching Antenna- Assisted Covert Backscatter
   Communication", arXiv:2512.10970 (v1), https://arxiv.org/abs/2512.10970v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10970.Defs

/-!
# Eavesdropper Detection Error Analysis and Worst-Case Uncertainty Bounds

This module formalizes the eavesdropper (Eve) radiometer detection analysis from Section III and
Appendix A of Yulei Wang, Yalin Liu, Yaru Fu, and Yuanwei Liu, *"Uplink Rate Maximization for
Pinching Antenna- Assisted Covert Backscatter Communication"*, `arXiv:2512.10970v1`. All results
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_10970.noiseUncertaintyMeasure_univ`,
  `Papers.arxiv_2512_10970.isProbabilityMeasure_noiseUncertaintyMeasure`: verification that the
  log-uniform noise uncertainty density integrates to `1` and defines a probability measure on `ℝ`.
- `Papers.arxiv_2512_10970.thetaOne`, `Papers.arxiv_2512_10970.thetaTwo`,
  `Papers.arxiv_2512_10970.falseAlarmProb_of_lt`,
  `Papers.arxiv_2512_10970.falseAlarmProb_of_mem_Icc`,
  `Papers.arxiv_2512_10970.falseAlarmProb_of_gt`,
  `Papers.arxiv_2512_10970.missDetectionProb_of_lt`,
  `Papers.arxiv_2512_10970.missDetectionProb_of_mem_Icc`,
  `Papers.arxiv_2512_10970.missDetectionProb_of_gt`,
  `Papers.arxiv_2512_10970.totalDEP_eq_piecewise`: closed-form piecewise expressions for the
  false-alarm, miss-detection, and total detection error probabilities.
- `Papers.arxiv_2512_10970.strictAntiOn_totalDEP_firstRegime`,
  `Papers.arxiv_2512_10970.strictMonoOn_totalDEP_middleRegime`,
  `Papers.arxiv_2512_10970.strictMonoOn_totalDEP_thirdRegime`: regime-wise monotonicity of the
  total detection error probability with respect to the detection threshold.
- `Papers.arxiv_2512_10970.totalDEP_at_optimalThreshold`,
  `Papers.arxiv_2512_10970.isLeast_totalDEP_lemma1`,
  `Papers.arxiv_2512_10970.eq_optimalThreshold_of_totalDEP_eq_min`: optimality of the detection
  threshold `Γ_th^* = x̌ + Δ₂` in the overlapping noise-uncertainty regime, together with a
  high-power counterexample `Papers.arxiv_2512_10970.lemma1_unbounded_power_counterexample` when
  the overlap condition fails.
- `Papers.arxiv_2512_10970.bdToEveLargeScale_le_worstCaseLargeScale`,
  `Papers.arxiv_2512_10970.norm_le_additiveWorstCaseCSI`,
  `Papers.arxiv_2512_10970.csi_multiplicative_vs_additive_counterexample`,
  `Papers.arxiv_2512_10970.worstCaseMinDEP_le_minTotalDEP`: worst-case large-scale and small-scale
  channel bounds and the RPA-perspective lower bound on Eve's minimum detection error probability.

## Source correspondence

- Section III-A and Appendix A (`\label{Sec-Dec}`, equations (13)–(15), lines
  248–273 and 473–507): probability normalization of `f_{σ_e²}`, piecewise formulas for `𝒫_f`,
  `𝒫_m`, `𝒫_total`, regime monotonicity, and Lemma 1.
- Section III-B (`\label{Eq-Pro-total-error}`, equation (9), lines 276–290): closest boundary
  point of the location uncertainty ball `Θ`, additive vs. multiplicative CSI uncertainty bound,
  and worst-case minimum detection error probability `𝒫̌_total^*`.
-/

public section

namespace Papers.arxiv_2512_10970

open MeasureTheory Real Set
open scoped ENNReal

/-! ### Log-Uniform Noise Uncertainty Measure and Piecewise Probabilities -/

private lemma noiseUncertaintyDensity_nonneg {sigma_tilde_sq varrho : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho) (x : ℝ) :
    0 ≤ noiseUncertaintyDensity sigma_tilde_sq varrho x := by
  rw [noiseUncertaintyDensity_def]
  split_ifs with hx
  · have hx_pos : 0 < x := lt_of_lt_of_le (noiseLower_pos hs hv) hx.1
    have hlog_pos : 0 < Real.log varrho := Real.log_pos hv
    positivity
  · exact le_rfl

private lemma setIntegral_noiseUncertaintyDensity {sigma_tilde_sq varrho a b : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (ha : noiseLower sigma_tilde_sq varrho ≤ a) (hab : a ≤ b)
    (hb : b ≤ noiseUpper sigma_tilde_sq varrho) :
    ∫ x in Icc a b, noiseUncertaintyDensity sigma_tilde_sq varrho x =
      1 / (2 * Real.log varrho) * Real.log (b / a) := by
  have hcongr : EqOn (noiseUncertaintyDensity sigma_tilde_sq varrho)
      (fun x ↦ (1 / (2 * Real.log varrho)) * x⁻¹) (Icc a b) := by
    intro x hx
    rw [noiseUncertaintyDensity_def,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨le_trans ha hx.1, le_trans hx.2 hb⟩))]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hcongr,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  have ha_pos : 0 < a := lt_of_lt_of_le (noiseLower_pos hs hv) ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  rw [integral_inv_of_pos ha_pos hb_pos]

private lemma noiseUncertaintyMeasure_eq_of_inter_eq_Icc {sigma_tilde_sq varrho a b : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    {S : Set ℝ} (hS : MeasurableSet S)
    (hinter : S ∩ Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho) =
      Icc a b)
    (ha : noiseLower sigma_tilde_sq varrho ≤ a) (hab : a ≤ b)
    (hb : b ≤ noiseUpper sigma_tilde_sq varrho) :
    noiseUncertaintyMeasure sigma_tilde_sq varrho S =
      ENNReal.ofReal (1 / (2 * Real.log varrho) * Real.log (b / a)) := by
  rw [noiseUncertaintyMeasure_def, MeasureTheory.withDensity_apply _ hS]
  have hcongr : EqOn (noiseUncertaintyDensity sigma_tilde_sq varrho)
      (fun x ↦ (1 / (2 * Real.log varrho)) * x⁻¹) (Icc a b) := by
    intro x hx
    rw [noiseUncertaintyDensity_def,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨le_trans ha hx.1, le_trans hx.2 hb⟩))]
    ring
  have hcont : ContinuousOn (fun x ↦ (1 / (2 * Real.log varrho)) * x⁻¹) (Icc a b) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id ?_)
    intro x hx
    exact (lt_of_lt_of_le (lt_of_lt_of_le (noiseLower_pos hs hv) ha) hx.1).ne'
  have hint_ab : IntegrableOn (noiseUncertaintyDensity sigma_tilde_sq varrho) (Icc a b) :=
    (hcont.integrableOn_Icc).congr_fun hcongr.symm measurableSet_Icc
  have hind :
      S.indicator (fun x ↦ ENNReal.ofReal (noiseUncertaintyDensity sigma_tilde_sq varrho x)) =
      (Icc a b).indicator
        (fun x ↦ ENNReal.ofReal (noiseUncertaintyDensity sigma_tilde_sq varrho x)) := by
    funext x
    by_cases hx_supp :
        x ∈ Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho)
    · have hiff : x ∈ S ↔ x ∈ Icc a b := by
        rw [← hinter]
        exact ⟨fun hxS ↦ ⟨hxS, hx_supp⟩, fun ⟨hxS, _⟩ ↦ hxS⟩
      by_cases hxS : x ∈ S
      · simp [hxS, hiff.mp hxS]
      · simp [hxS, mt hiff.mpr hxS]
    · have hzero : noiseUncertaintyDensity sigma_tilde_sq varrho x = 0 := by
        rw [noiseUncertaintyDensity_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx_supp h))]
      have hx_not_ab : x ∉ Icc a b :=
        fun hxab ↦ hx_supp ⟨le_trans ha hxab.1, le_trans hxab.2 hb⟩
      simp [hzero, hx_not_ab]
  rw [← MeasureTheory.lintegral_indicator hS, hind,
    MeasureTheory.lintegral_indicator measurableSet_Icc,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_ab
      (Filter.Eventually.of_forall (noiseUncertaintyDensity_nonneg hs hv)),
    setIntegral_noiseUncertaintyDensity hs hv ha hab hb]

private lemma noiseUncertaintyMeasure_eq_zero_of_disjoint {sigma_tilde_sq varrho : ℝ}
    {S : Set ℝ} (hS : MeasurableSet S)
    (hdisj : Disjoint S
      (Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho))) :
    noiseUncertaintyMeasure sigma_tilde_sq varrho S = 0 := by
  rw [noiseUncertaintyMeasure_def, MeasureTheory.withDensity_apply _ hS]
  have hzero : ∀ x ∈ S, ENNReal.ofReal (noiseUncertaintyDensity sigma_tilde_sq varrho x) = 0 := by
    intro x hxS
    have hx_not : x ∉ Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho) :=
      Set.disjoint_left.mp hdisj hxS
    rw [noiseUncertaintyDensity_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx_not h)),
      ENNReal.ofReal_zero]
  rw [MeasureTheory.setLIntegral_congr_fun hS hzero, MeasureTheory.lintegral_zero]

private lemma log_ratio_noiseUpper_noiseLower {sigma_tilde_sq varrho : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho) :
    1 / (2 * Real.log varrho) *
      Real.log (noiseUpper sigma_tilde_sq varrho / noiseLower sigma_tilde_sq varrho) = 1 := by
  have hv_pos : 0 < varrho := by linarith
  have hlog_ne : Real.log varrho ≠ 0 := (Real.log_pos hv).ne'
  have hratio : noiseUpper sigma_tilde_sq varrho / noiseLower sigma_tilde_sq varrho =
      varrho ^ 2 := by
    rw [noiseUpper_apply, noiseLower_apply]
    field_simp [hs.ne', hv_pos.ne']
  rw [hratio, Real.log_pow, Nat.cast_ofNat]
  field_simp [hlog_ne]

/-- The log-uniform noise uncertainty measure assigns total mass `1` to `ℝ` whenever
`0 < σ̃_e²` and `1 < ϱ`. -/
theorem noiseUncertaintyMeasure_univ {sigma_tilde_sq varrho : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho) :
    noiseUncertaintyMeasure sigma_tilde_sq varrho Set.univ = 1 := by
  rw [noiseUncertaintyMeasure_eq_of_inter_eq_Icc hs hv MeasurableSet.univ
    (Set.univ_inter _) le_rfl (noiseLower_lt_noiseUpper hs hv).le le_rfl,
    log_ratio_noiseUpper_noiseLower hs hv, ENNReal.ofReal_one]

/-- When `0 < σ̃_e²` and `1 < ϱ`, `noiseUncertaintyMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_noiseUncertaintyMeasure {sigma_tilde_sq varrho : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho) :
    IsProbabilityMeasure (noiseUncertaintyMeasure sigma_tilde_sq varrho) :=
  ⟨noiseUncertaintyMeasure_univ hs hv⟩

/-- Intermediate logarithmic integral `θ₁ = (2 ln ϱ)⁻¹ ln(x̂ / (Γ_th - Δ₁))` appearing in the
closed-form false-alarm probability. -/
noncomputable def thetaOne (sigma_tilde_sq varrho Delta_1 Gamma_th : ℝ) : ℝ :=
  1 / (2 * Real.log varrho) *
    Real.log (noiseUpper sigma_tilde_sq varrho / (Gamma_th - Delta_1))

@[simp]
lemma thetaOne_apply (sigma_tilde_sq varrho Delta_1 Gamma_th : ℝ) :
    thetaOne sigma_tilde_sq varrho Delta_1 Gamma_th =
      1 / (2 * Real.log varrho) *
        Real.log (noiseUpper sigma_tilde_sq varrho / (Gamma_th - Delta_1)) := by rfl

/-- Intermediate logarithmic integral `θ₂ = (2 ln ϱ)⁻¹ ln((Γ_th - Δ₂) / x̌)` appearing in the
closed-form miss-detection probability. -/
noncomputable def thetaTwo (sigma_tilde_sq varrho Delta_2 Gamma_th : ℝ) : ℝ :=
  1 / (2 * Real.log varrho) *
    Real.log ((Gamma_th - Delta_2) / noiseLower sigma_tilde_sq varrho)

@[simp]
lemma thetaTwo_apply (sigma_tilde_sq varrho Delta_2 Gamma_th : ℝ) :
    thetaTwo sigma_tilde_sq varrho Delta_2 Gamma_th =
      1 / (2 * Real.log varrho) *
        Real.log ((Gamma_th - Delta_2) / noiseLower sigma_tilde_sq varrho) := by rfl

/-- When `Γ_th < x̌ + Δ₁`, every noise power in `[x̌, x̂]` exceeds `Γ_th - Δ₁`, so the
false-alarm probability equals `1`. -/
theorem falseAlarmProb_of_lt {sigma_tilde_sq varrho Delta_1 Gamma_th : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hlt : Gamma_th < noiseLower sigma_tilde_sq varrho + Delta_1) :
    falseAlarmProb sigma_tilde_sq varrho Delta_1 Gamma_th = 1 := by
  have hmeas : MeasurableSet {x : ℝ | Gamma_th ≤ Delta_1 + x} :=
    measurableSet_le measurable_const (measurable_const.add measurable_id)
  have hinter : {x : ℝ | Gamma_th ≤ Delta_1 + x} ∩
      Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho) =
      Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, and_iff_right_iff_imp]
    intro hx
    linarith [hx.1]
  rw [falseAlarmProb_def,
    noiseUncertaintyMeasure_eq_of_inter_eq_Icc hs hv hmeas hinter le_rfl
      (noiseLower_lt_noiseUpper hs hv).le le_rfl,
    log_ratio_noiseUpper_noiseLower hs hv, ENNReal.toReal_ofReal zero_le_one]

/-- When `Γ_th ∈ [x̌ + Δ₁, x̂ + Δ₁]`, the false-alarm probability equals `θ₁`. -/
theorem falseAlarmProb_of_mem_Icc {sigma_tilde_sq varrho Delta_1 Gamma_th : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hmem : Gamma_th ∈
      Icc (noiseLower sigma_tilde_sq varrho + Delta_1)
        (noiseUpper sigma_tilde_sq varrho + Delta_1)) :
    falseAlarmProb sigma_tilde_sq varrho Delta_1 Gamma_th =
      thetaOne sigma_tilde_sq varrho Delta_1 Gamma_th := by
  have hmeas : MeasurableSet {x : ℝ | Gamma_th ≤ Delta_1 + x} :=
    measurableSet_le measurable_const (measurable_const.add measurable_id)
  have hinter : {x : ℝ | Gamma_th ≤ Delta_1 + x} ∩
      Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho) =
      Icc (Gamma_th - Delta_1) (noiseUpper sigma_tilde_sq varrho) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨hx1, _, hx3⟩
      exact ⟨by linarith, hx3⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨by linarith, by linarith [hmem.1], hx2⟩
  have ha : noiseLower sigma_tilde_sq varrho ≤ Gamma_th - Delta_1 := by linarith [hmem.1]
  have hab : Gamma_th - Delta_1 ≤ noiseUpper sigma_tilde_sq varrho := by linarith [hmem.2]
  rw [falseAlarmProb_def,
    noiseUncertaintyMeasure_eq_of_inter_eq_Icc hs hv hmeas hinter ha hab le_rfl,
    ENNReal.toReal_ofReal, thetaOne_apply]
  have ha_pos : 0 < Gamma_th - Delta_1 := lt_of_lt_of_le (noiseLower_pos hs hv) ha
  have hratio_ge : 1 ≤ noiseUpper sigma_tilde_sq varrho / (Gamma_th - Delta_1) :=
    (one_le_div ha_pos).mpr hab
  have hlog_nonneg : 0 ≤ Real.log (noiseUpper sigma_tilde_sq varrho / (Gamma_th - Delta_1)) :=
    Real.log_nonneg hratio_ge
  have hlogv : 0 < Real.log varrho := Real.log_pos hv
  positivity

/-- When `x̂ + Δ₁ < Γ_th`, the false-alarm probability equals `0`. -/
theorem falseAlarmProb_of_gt {sigma_tilde_sq varrho Delta_1 Gamma_th : ℝ}
    (hgt : noiseUpper sigma_tilde_sq varrho + Delta_1 < Gamma_th) :
    falseAlarmProb sigma_tilde_sq varrho Delta_1 Gamma_th = 0 := by
  have hmeas : MeasurableSet {x : ℝ | Gamma_th ≤ Delta_1 + x} :=
    measurableSet_le measurable_const (measurable_const.add measurable_id)
  have hdisj : Disjoint {x : ℝ | Gamma_th ≤ Delta_1 + x}
      (Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    change Gamma_th ≤ Delta_1 + x at hx1
    linarith [hx2.2]
  rw [falseAlarmProb_def, noiseUncertaintyMeasure_eq_zero_of_disjoint hmeas hdisj,
    ENNReal.toReal_zero]

/-- When `Γ_th < x̌ + Δ₂`, the miss-detection probability equals `0`. -/
theorem missDetectionProb_of_lt {sigma_tilde_sq varrho Delta_2 Gamma_th : ℝ}
    (hlt : Gamma_th < noiseLower sigma_tilde_sq varrho + Delta_2) :
    missDetectionProb sigma_tilde_sq varrho Delta_2 Gamma_th = 0 := by
  have hmeas : MeasurableSet {x : ℝ | Delta_2 + x ≤ Gamma_th} :=
    measurableSet_le (measurable_const.add measurable_id) measurable_const
  have hdisj : Disjoint {x : ℝ | Delta_2 + x ≤ Gamma_th}
      (Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    change Delta_2 + x ≤ Gamma_th at hx1
    linarith [hx2.1]
  rw [missDetectionProb_def, noiseUncertaintyMeasure_eq_zero_of_disjoint hmeas hdisj,
    ENNReal.toReal_zero]

/-- When `Γ_th ∈ [x̌ + Δ₂, x̂ + Δ₂]`, the miss-detection probability equals `θ₂`. -/
theorem missDetectionProb_of_mem_Icc {sigma_tilde_sq varrho Delta_2 Gamma_th : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hmem : Gamma_th ∈
      Icc (noiseLower sigma_tilde_sq varrho + Delta_2)
        (noiseUpper sigma_tilde_sq varrho + Delta_2)) :
    missDetectionProb sigma_tilde_sq varrho Delta_2 Gamma_th =
      thetaTwo sigma_tilde_sq varrho Delta_2 Gamma_th := by
  have hmeas : MeasurableSet {x : ℝ | Delta_2 + x ≤ Gamma_th} :=
    measurableSet_le (measurable_const.add measurable_id) measurable_const
  have hinter : {x : ℝ | Delta_2 + x ≤ Gamma_th} ∩
      Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho) =
      Icc (noiseLower sigma_tilde_sq varrho) (Gamma_th - Delta_2) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨hx1, hx2, _⟩
      exact ⟨hx2, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨by linarith, hx1, by linarith [hmem.2]⟩
  have hab : noiseLower sigma_tilde_sq varrho ≤ Gamma_th - Delta_2 := by linarith [hmem.1]
  have hb : Gamma_th - Delta_2 ≤ noiseUpper sigma_tilde_sq varrho := by linarith [hmem.2]
  rw [missDetectionProb_def,
    noiseUncertaintyMeasure_eq_of_inter_eq_Icc hs hv hmeas hinter le_rfl hab hb,
    ENNReal.toReal_ofReal, thetaTwo_apply]
  have hlo_pos : 0 < noiseLower sigma_tilde_sq varrho := noiseLower_pos hs hv
  have hratio_ge : 1 ≤ (Gamma_th - Delta_2) / noiseLower sigma_tilde_sq varrho :=
    (one_le_div hlo_pos).mpr hab
  have hlog_nonneg : 0 ≤ Real.log ((Gamma_th - Delta_2) / noiseLower sigma_tilde_sq varrho) :=
    Real.log_nonneg hratio_ge
  have hlogv : 0 < Real.log varrho := Real.log_pos hv
  positivity

/-- When `x̂ + Δ₂ < Γ_th`, the miss-detection probability equals `1`. -/
theorem missDetectionProb_of_gt {sigma_tilde_sq varrho Delta_2 Gamma_th : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hgt : noiseUpper sigma_tilde_sq varrho + Delta_2 < Gamma_th) :
    missDetectionProb sigma_tilde_sq varrho Delta_2 Gamma_th = 1 := by
  have hmeas : MeasurableSet {x : ℝ | Delta_2 + x ≤ Gamma_th} :=
    measurableSet_le (measurable_const.add measurable_id) measurable_const
  have hinter : {x : ℝ | Delta_2 + x ≤ Gamma_th} ∩
      Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho) =
      Icc (noiseLower sigma_tilde_sq varrho) (noiseUpper sigma_tilde_sq varrho) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, and_iff_right_iff_imp]
    intro hx
    linarith [hx.2]
  rw [missDetectionProb_def,
    noiseUncertaintyMeasure_eq_of_inter_eq_Icc hs hv hmeas hinter le_rfl
      (noiseLower_lt_noiseUpper hs hv).le le_rfl,
    log_ratio_noiseUpper_noiseLower hs hv, ENNReal.toReal_ofReal zero_le_one]

/-- Five-regime piecewise formula for the total detection error probability `𝒫_total` when
`Δ₁ ≤ Δ₂` and `Δ₂ - Δ₁ ≤ x̂ - x̌`. -/
theorem totalDEP_eq_piecewise {sigma_tilde_sq varrho Delta_1 Delta_2 : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hDelta : Delta_1 ≤ Delta_2)
    (hoverlap : Delta_2 - Delta_1 ≤
      noiseUpper sigma_tilde_sq varrho - noiseLower sigma_tilde_sq varrho)
    (Gamma_th : ℝ) :
    totalDEP sigma_tilde_sq varrho Delta_1 Delta_2 Gamma_th =
      if Gamma_th < noiseLower sigma_tilde_sq varrho + Delta_1 then 1
      else if Gamma_th < noiseLower sigma_tilde_sq varrho + Delta_2 then
        thetaOne sigma_tilde_sq varrho Delta_1 Gamma_th
      else if Gamma_th ≤ noiseUpper sigma_tilde_sq varrho + Delta_1 then
        thetaOne sigma_tilde_sq varrho Delta_1 Gamma_th +
          thetaTwo sigma_tilde_sq varrho Delta_2 Gamma_th
      else if Gamma_th ≤ noiseUpper sigma_tilde_sq varrho + Delta_2 then
        thetaTwo sigma_tilde_sq varrho Delta_2 Gamma_th
      else 1 := by
  rw [totalDEP_apply]
  split_ifs with h1 h2 h3 h4
  · rw [falseAlarmProb_of_lt hs hv h1,
      missDetectionProb_of_lt (by linarith), add_zero]
  · rw [falseAlarmProb_of_mem_Icc hs hv ⟨by linarith, by linarith⟩,
      missDetectionProb_of_lt h2, add_zero]
  · rw [falseAlarmProb_of_mem_Icc hs hv ⟨by linarith, h3⟩,
      missDetectionProb_of_mem_Icc hs hv ⟨by linarith, by linarith⟩]
  · rw [falseAlarmProb_of_gt (by linarith),
      missDetectionProb_of_mem_Icc hs hv ⟨by linarith, h4⟩, zero_add]
  · rw [falseAlarmProb_of_gt (by linarith),
      missDetectionProb_of_gt hs hv (by linarith), zero_add]

/-- Algebraic log-combination identity for `θ₁ + θ₂` in the overlapping threshold regime. -/
theorem thetaOne_add_thetaTwo {sigma_tilde_sq varrho Delta_1 Delta_2 Gamma_th : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hDelta : Delta_1 ≤ Delta_2) (hgt : Delta_2 < Gamma_th) :
    thetaOne sigma_tilde_sq varrho Delta_1 Gamma_th +
      thetaTwo sigma_tilde_sq varrho Delta_2 Gamma_th =
        1 / (2 * Real.log varrho) *
          Real.log (varrho ^ 2 * (1 - (Delta_2 - Delta_1) / (Gamma_th - Delta_1))) := by
  have hv_pos : 0 < varrho := by linarith
  have hx_lo_pos : 0 < noiseLower sigma_tilde_sq varrho := noiseLower_pos hs hv
  have hx_hi_pos : 0 < noiseUpper sigma_tilde_sq varrho :=
    lt_trans hx_lo_pos (noiseLower_lt_noiseUpper hs hv)
  have hd2_pos : 0 < Gamma_th - Delta_2 := sub_pos.mpr hgt
  have hd1_pos : 0 < Gamma_th - Delta_1 := by linarith
  have h1_ne : noiseUpper sigma_tilde_sq varrho / (Gamma_th - Delta_1) ≠ 0 :=
    (div_pos hx_hi_pos hd1_pos).ne'
  have h2_ne : (Gamma_th - Delta_2) / noiseLower sigma_tilde_sq varrho ≠ 0 :=
    (div_pos hd2_pos hx_lo_pos).ne'
  rw [thetaOne_apply, thetaTwo_apply, ← mul_add, ← Real.log_mul h1_ne h2_ne]
  congr 2
  rw [noiseUpper_apply, noiseLower_apply]
  field_simp [hs.ne', hv_pos.ne', hd1_pos.ne']
  ring

/-- On `[x̌ + Δ₁, x̌ + Δ₂]`, the total detection error probability is antitone in `Γ_th`. -/
theorem antitoneOn_totalDEP_firstRegime {sigma_tilde_sq varrho Delta_1 Delta_2 : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hDelta : Delta_1 ≤ Delta_2)
    (hoverlap : Delta_2 - Delta_1 ≤
      noiseUpper sigma_tilde_sq varrho - noiseLower sigma_tilde_sq varrho) :
    AntitoneOn (totalDEP sigma_tilde_sq varrho Delta_1 Delta_2)
      (Icc (noiseLower sigma_tilde_sq varrho + Delta_1)
        (noiseLower sigma_tilde_sq varrho + Delta_2)) := by
  have h_eq : EqOn (totalDEP sigma_tilde_sq varrho Delta_1 Delta_2)
      (thetaOne sigma_tilde_sq varrho Delta_1)
      (Icc (noiseLower sigma_tilde_sq varrho + Delta_1)
        (noiseLower sigma_tilde_sq varrho + Delta_2)) := by
    intro g hg
    rw [totalDEP_eq_piecewise hs hv hDelta hoverlap g]
    split_ifs with h1 h2 h3 h4
    · exfalso; linarith [hg.1]
    · rfl
    · have hg_eq : g = noiseLower sigma_tilde_sq varrho + Delta_2 :=
        le_antisymm hg.2 (not_lt.mp h2)
      subst hg_eq
      simp [thetaTwo_apply]
    · exfalso; linarith [hg.2]
    · exfalso; linarith [hg.2]
  intro g₁ hg₁ g₂ hg₂ hle
  rw [h_eq hg₁, h_eq hg₂, thetaOne_apply, thetaOne_apply]
  have hx_lo_pos : 0 < noiseLower sigma_tilde_sq varrho := noiseLower_pos hs hv
  have hx_hi_pos : 0 < noiseUpper sigma_tilde_sq varrho :=
    lt_trans hx_lo_pos (noiseLower_lt_noiseUpper hs hv)
  have hd1_pos : 0 < g₁ - Delta_1 := by linarith [hg₁.1]
  have hd2_pos : 0 < g₂ - Delta_1 := by linarith [hg₂.1]
  have hlogv : 0 ≤ 1 / (2 * Real.log varrho) := by
    have := Real.log_pos hv
    positivity
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hx_hi_pos hd2_pos) ?_) hlogv
  exact div_le_div_of_nonneg_left hx_hi_pos.le hd1_pos (by linarith)

/-- When `Δ₁ < Δ₂`, the total detection error probability is strictly antitone on
`[x̌ + Δ₁, x̌ + Δ₂]`. -/
theorem strictAntiOn_totalDEP_firstRegime {sigma_tilde_sq varrho Delta_1 Delta_2 : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hDelta : Delta_1 < Delta_2)
    (hoverlap : Delta_2 - Delta_1 ≤
      noiseUpper sigma_tilde_sq varrho - noiseLower sigma_tilde_sq varrho) :
    StrictAntiOn (totalDEP sigma_tilde_sq varrho Delta_1 Delta_2)
      (Icc (noiseLower sigma_tilde_sq varrho + Delta_1)
        (noiseLower sigma_tilde_sq varrho + Delta_2)) := by
  have h_eq : EqOn (totalDEP sigma_tilde_sq varrho Delta_1 Delta_2)
      (thetaOne sigma_tilde_sq varrho Delta_1)
      (Icc (noiseLower sigma_tilde_sq varrho + Delta_1)
        (noiseLower sigma_tilde_sq varrho + Delta_2)) := by
    intro g hg
    rw [totalDEP_eq_piecewise hs hv hDelta.le hoverlap g]
    split_ifs with h1 h2 h3 h4
    · exfalso; linarith [hg.1]
    · rfl
    · have hg_eq : g = noiseLower sigma_tilde_sq varrho + Delta_2 :=
        le_antisymm hg.2 (not_lt.mp h2)
      subst hg_eq
      simp [thetaTwo_apply]
    · exfalso; linarith [hg.2]
    · exfalso; linarith [hg.2]
  intro g₁ hg₁ g₂ hg₂ hlt
  rw [h_eq hg₁, h_eq hg₂, thetaOne_apply, thetaOne_apply]
  have hx_lo_pos : 0 < noiseLower sigma_tilde_sq varrho := noiseLower_pos hs hv
  have hx_hi_pos : 0 < noiseUpper sigma_tilde_sq varrho :=
    lt_trans hx_lo_pos (noiseLower_lt_noiseUpper hs hv)
  have hd1_pos : 0 < g₁ - Delta_1 := by linarith [hg₁.1]
  have hd2_pos : 0 < g₂ - Delta_1 := by linarith [hg₂.1]
  have hlogv : 0 < 1 / (2 * Real.log varrho) := by
    have := Real.log_pos hv
    positivity
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hx_hi_pos hd2_pos) ?_) hlogv
  exact div_lt_div_of_pos_left hx_hi_pos hd1_pos (by linarith)

/-- When `Δ₁ < Δ₂`, the total detection error probability is strictly monotone on the middle
overlapping regime `[x̌ + Δ₂, x̂ + Δ₁]`. -/
theorem strictMonoOn_totalDEP_middleRegime {sigma_tilde_sq varrho Delta_1 Delta_2 : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hDelta : Delta_1 < Delta_2)
    (hoverlap : Delta_2 - Delta_1 ≤
      noiseUpper sigma_tilde_sq varrho - noiseLower sigma_tilde_sq varrho) :
    StrictMonoOn (totalDEP sigma_tilde_sq varrho Delta_1 Delta_2)
      (Icc (noiseLower sigma_tilde_sq varrho + Delta_2)
        (noiseUpper sigma_tilde_sq varrho + Delta_1)) := by
  have hx_lo_pos : 0 < noiseLower sigma_tilde_sq varrho := noiseLower_pos hs hv
  have hv_pos : 0 < varrho := by linarith
  have hlogv : 0 < 1 / (2 * Real.log varrho) := by
    have := Real.log_pos hv
    positivity
  intro g₁ hg₁ g₂ hg₂ hlt
  have h1_piece : totalDEP sigma_tilde_sq varrho Delta_1 Delta_2 g₁ =
      thetaOne sigma_tilde_sq varrho Delta_1 g₁ +
        thetaTwo sigma_tilde_sq varrho Delta_2 g₁ := by
    rw [totalDEP_eq_piecewise hs hv hDelta.le hoverlap g₁]
    split_ifs <;> linarith [hg₁.1, hg₁.2]
  have h2_piece : totalDEP sigma_tilde_sq varrho Delta_1 Delta_2 g₂ =
      thetaOne sigma_tilde_sq varrho Delta_1 g₂ +
        thetaTwo sigma_tilde_sq varrho Delta_2 g₂ := by
    rw [totalDEP_eq_piecewise hs hv hDelta.le hoverlap g₂]
    split_ifs <;> linarith [hg₂.1, hg₂.2]
  rw [h1_piece, h2_piece,
    thetaOne_add_thetaTwo hs hv hDelta.le (by linarith [hg₁.1]),
    thetaOne_add_thetaTwo hs hv hDelta.le (by linarith [hg₂.1])]
  have hd_pos : 0 < Delta_2 - Delta_1 := sub_pos.mpr hDelta
  have hd1_pos : 0 < g₁ - Delta_1 := by linarith [hg₁.1]
  have hd2_pos : 0 < g₂ - Delta_1 := by linarith [hg₂.1]
  have hfrac_lt : (Delta_2 - Delta_1) / (g₂ - Delta_1) < (Delta_2 - Delta_1) / (g₁ - Delta_1) :=
    div_lt_div_of_pos_left hd_pos hd1_pos (by linarith)
  have harg1_pos : 0 < varrho ^ 2 * (1 - (Delta_2 - Delta_1) / (g₁ - Delta_1)) := by
    have hsub1 : (Delta_2 - Delta_1) / (g₁ - Delta_1) < 1 := by
      rw [div_lt_one hd1_pos]
      linarith [hg₁.1]
    have : 0 < 1 - (Delta_2 - Delta_1) / (g₁ - Delta_1) := sub_pos.mpr hsub1
    positivity
  refine mul_lt_mul_of_pos_left (Real.log_lt_log harg1_pos ?_) hlogv
  exact mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hv_pos)

/-- On `[x̂ + Δ₁, x̂ + Δ₂]`, the total detection error probability is strictly monotone in
`Γ_th`. -/
theorem strictMonoOn_totalDEP_thirdRegime {sigma_tilde_sq varrho Delta_1 Delta_2 : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hDelta : Delta_1 ≤ Delta_2)
    (hoverlap : Delta_2 - Delta_1 ≤
      noiseUpper sigma_tilde_sq varrho - noiseLower sigma_tilde_sq varrho) :
    StrictMonoOn (totalDEP sigma_tilde_sq varrho Delta_1 Delta_2)
      (Icc (noiseUpper sigma_tilde_sq varrho + Delta_1)
        (noiseUpper sigma_tilde_sq varrho + Delta_2)) := by
  have hx_lo_pos : 0 < noiseLower sigma_tilde_sq varrho := noiseLower_pos hs hv
  have h_eq : EqOn (totalDEP sigma_tilde_sq varrho Delta_1 Delta_2)
      (thetaTwo sigma_tilde_sq varrho Delta_2)
      (Icc (noiseUpper sigma_tilde_sq varrho + Delta_1)
        (noiseUpper sigma_tilde_sq varrho + Delta_2)) := by
    intro g hg
    rw [totalDEP_eq_piecewise hs hv hDelta hoverlap g]
    split_ifs with h1 h2 h3 h4
    · exfalso; linarith [hg.1]
    · exfalso; linarith [hg.1]
    · have hg_eq : g = noiseUpper sigma_tilde_sq varrho + Delta_1 := le_antisymm h3 hg.1
      subst hg_eq
      simp [thetaOne_apply]
    · rfl
    · exfalso; linarith [hg.2]
  intro g₁ hg₁ g₂ hg₂ hlt
  rw [h_eq hg₁, h_eq hg₂, thetaTwo_apply, thetaTwo_apply]
  have hd1_pos : 0 < g₁ - Delta_2 := by linarith [hg₁.1]
  have hlogv : 0 < 1 / (2 * Real.log varrho) := by
    have := Real.log_pos hv
    positivity
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hd1_pos hx_lo_pos) ?_) hlogv
  exact div_lt_div_of_pos_right (by linarith) hx_lo_pos

/-! ### Optimal Detection Threshold and High-Power Regime Analysis -/

/-- Evaluation of `totalDEP` at `Γ_th^* = x̌ + Δ₂` in the overlapping noise-uncertainty regime. -/
theorem totalDEP_at_optimalThreshold {sigma_tilde_sq varrho Delta_1 Delta_2 : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hDelta : 0 ≤ Delta_2 - Delta_1)
    (hoverlap : Delta_2 - Delta_1 ≤
      noiseUpper sigma_tilde_sq varrho - noiseLower sigma_tilde_sq varrho) :
    totalDEP sigma_tilde_sq varrho Delta_1 Delta_2
      (noiseLower sigma_tilde_sq varrho + Delta_2) =
        minTotalDEPFormula sigma_tilde_sq varrho (Delta_2 - Delta_1) := by
  have hDelta' : Delta_1 ≤ Delta_2 := sub_nonneg.mp hDelta
  rw [totalDEP_eq_piecewise hs hv hDelta' hoverlap (noiseLower sigma_tilde_sq varrho + Delta_2)]
  split_ifs <;> try linarith
  have hth2 : thetaTwo sigma_tilde_sq varrho Delta_2
      (noiseLower sigma_tilde_sq varrho + Delta_2) = 0 := by
    simp [thetaTwo_apply]
  rw [hth2, add_zero, thetaOne_apply, minTotalDEPFormula_apply]
  congr 3
  ring

/-- Global optimality of `Γ_th^* = x̌ + Δ₂` minimizing Eve's total detection error probability
when `0 ≤ Δ₂ - Δ₁ ≤ x̂ - x̌`. -/
theorem isLeast_totalDEP_lemma1 {sigma_tilde_sq varrho Delta_1 Delta_2 : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hDelta : Delta_1 ≤ Delta_2)
    (hoverlap : Delta_2 - Delta_1 ≤
      noiseUpper sigma_tilde_sq varrho - noiseLower sigma_tilde_sq varrho) :
    IsLeast (Set.range (totalDEP sigma_tilde_sq varrho Delta_1 Delta_2))
      (minTotalDEPFormula sigma_tilde_sq varrho (Delta_2 - Delta_1)) := by
  have hDelta_nonneg : 0 ≤ Delta_2 - Delta_1 := sub_nonneg.mpr hDelta
  refine ⟨⟨noiseLower sigma_tilde_sq varrho + Delta_2,
    totalDEP_at_optimalThreshold hs hv hDelta_nonneg hoverlap⟩, ?_⟩
  rintro _ ⟨Gamma_th, rfl⟩
  have hv_pos : 0 < varrho := by linarith
  have hx_lo_pos : 0 < noiseLower sigma_tilde_sq varrho := noiseLower_pos hs hv
  have hx_hi_pos : 0 < noiseUpper sigma_tilde_sq varrho :=
    lt_trans hx_lo_pos (noiseLower_lt_noiseUpper hs hv)
  have hlogv_pos : 0 < Real.log varrho := Real.log_pos hv
  have hmin_le_one : minTotalDEPFormula sigma_tilde_sq varrho (Delta_2 - Delta_1) ≤ 1 := by
    rw [minTotalDEPFormula_apply]
    have hdiv_le : noiseUpper sigma_tilde_sq varrho /
        (noiseLower sigma_tilde_sq varrho + (Delta_2 - Delta_1)) ≤
        noiseUpper sigma_tilde_sq varrho / noiseLower sigma_tilde_sq varrho :=
      div_le_div_of_nonneg_left hx_hi_pos.le hx_lo_pos (by linarith)
    have hratio : noiseUpper sigma_tilde_sq varrho / noiseLower sigma_tilde_sq varrho =
        varrho ^ 2 := by
      rw [noiseUpper_apply, noiseLower_apply]
      field_simp [hs.ne', hv_pos.ne']
    have hlog_le : Real.log (noiseUpper sigma_tilde_sq varrho /
        (noiseLower sigma_tilde_sq varrho + (Delta_2 - Delta_1))) ≤ 2 * Real.log varrho := by
      calc Real.log (noiseUpper sigma_tilde_sq varrho /
              (noiseLower sigma_tilde_sq varrho + (Delta_2 - Delta_1)))
          ≤ Real.log (noiseUpper sigma_tilde_sq varrho / noiseLower sigma_tilde_sq varrho) :=
            Real.log_le_log (div_pos hx_hi_pos (by linarith)) hdiv_le
        _ = Real.log (varrho ^ 2) := by rw [hratio]
        _ = 2 * Real.log varrho := by rw [Real.log_pow, Nat.cast_ofNat]
    calc 1 / (2 * Real.log varrho) *
            Real.log (noiseUpper sigma_tilde_sq varrho /
              (noiseLower sigma_tilde_sq varrho + (Delta_2 - Delta_1)))
        ≤ 1 / (2 * Real.log varrho) * (2 * Real.log varrho) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 1 := by field_simp [hlogv_pos.ne']
  have h_opt : totalDEP sigma_tilde_sq varrho Delta_1 Delta_2
      (noiseLower sigma_tilde_sq varrho + Delta_2) =
      minTotalDEPFormula sigma_tilde_sq varrho (Delta_2 - Delta_1) :=
    totalDEP_at_optimalThreshold hs hv hDelta_nonneg hoverlap
  by_cases h1 : Gamma_th < noiseLower sigma_tilde_sq varrho + Delta_1
  · rw [totalDEP_eq_piecewise hs hv hDelta hoverlap Gamma_th]
    split_ifs; linarith
  · by_cases h2 : Gamma_th < noiseLower sigma_tilde_sq varrho + Delta_2
    · rw [← h_opt]
      exact antitoneOn_totalDEP_firstRegime hs hv hDelta hoverlap
        ⟨not_lt.mp h1, h2.le⟩ ⟨by linarith, le_rfl⟩ h2.le
    · by_cases h3 : Gamma_th ≤ noiseUpper sigma_tilde_sq varrho + Delta_1
      · rcases eq_or_lt_of_le hDelta with rfl | hDelta_lt
        · have hth_eq : totalDEP sigma_tilde_sq varrho Delta_1 Delta_1 Gamma_th = 1 := by
            rw [totalDEP_eq_piecewise hs hv le_rfl hoverlap Gamma_th]
            split_ifs
            rw [thetaOne_add_thetaTwo hs hv le_rfl (by linarith [not_lt.mp h2])]
            simp only [sub_self, zero_div, sub_zero, mul_one, Real.log_pow, Nat.cast_ofNat]
            field_simp [hlogv_pos.ne']
          rw [hth_eq]
          exact hmin_le_one
        · rw [← h_opt]
          exact (strictMonoOn_totalDEP_middleRegime hs hv hDelta_lt hoverlap).monotoneOn
            ⟨by linarith, by linarith⟩ ⟨not_lt.mp h2, h3⟩ (not_lt.mp h2)
      · have h_mid_top : minTotalDEPFormula sigma_tilde_sq varrho (Delta_2 - Delta_1) ≤
            totalDEP sigma_tilde_sq varrho Delta_1 Delta_2
              (noiseUpper sigma_tilde_sq varrho + Delta_1) := by
          rcases eq_or_lt_of_le hDelta with rfl | hDelta_lt
          · have hth_eq : totalDEP sigma_tilde_sq varrho Delta_1 Delta_1
                (noiseUpper sigma_tilde_sq varrho + Delta_1) = 1 := by
              rw [totalDEP_eq_piecewise hs hv le_rfl hoverlap
                  (noiseUpper sigma_tilde_sq varrho + Delta_1)]
              split_ifs <;> try linarith
              rw [thetaOne_add_thetaTwo hs hv le_rfl (by linarith)]
              simp only [sub_self, zero_div, sub_zero, mul_one, Real.log_pow, Nat.cast_ofNat]
              field_simp [hlogv_pos.ne']
            rw [hth_eq]
            exact hmin_le_one
          · rw [← h_opt]
            exact (strictMonoOn_totalDEP_middleRegime hs hv hDelta_lt hoverlap).monotoneOn
              ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
        by_cases h4 : Gamma_th ≤ noiseUpper sigma_tilde_sq varrho + Delta_2
        · exact le_trans h_mid_top
            ((strictMonoOn_totalDEP_thirdRegime hs hv hDelta hoverlap).monotoneOn
              ⟨le_rfl, by linarith⟩ ⟨(not_le.mp h3).le, h4⟩ (not_le.mp h3).le)
        · rw [totalDEP_eq_piecewise hs hv hDelta hoverlap Gamma_th]
          split_ifs; linarith

/-- Uniqueness of the optimal threshold `Γ_th^* = x̌ + Δ₂` when `Δ₁ < Δ₂` and
`Δ₂ - Δ₁ < x̂ - x̌`. -/
theorem eq_optimalThreshold_of_totalDEP_eq_min
    {sigma_tilde_sq varrho Delta_1 Delta_2 Gamma_th : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hDelta : Delta_1 < Delta_2)
    (hoverlap : Delta_2 - Delta_1 <
      noiseUpper sigma_tilde_sq varrho - noiseLower sigma_tilde_sq varrho)
    (heq : totalDEP sigma_tilde_sq varrho Delta_1 Delta_2 Gamma_th =
      minTotalDEPFormula sigma_tilde_sq varrho (Delta_2 - Delta_1)) :
    Gamma_th = noiseLower sigma_tilde_sq varrho + Delta_2 := by
  have hv_pos : 0 < varrho := by linarith
  have hx_lo_pos : 0 < noiseLower sigma_tilde_sq varrho := noiseLower_pos hs hv
  have hx_hi_pos : 0 < noiseUpper sigma_tilde_sq varrho :=
    lt_trans hx_lo_pos (noiseLower_lt_noiseUpper hs hv)
  have hlogv_pos : 0 < Real.log varrho := Real.log_pos hv
  have hmin_lt_one : minTotalDEPFormula sigma_tilde_sq varrho (Delta_2 - Delta_1) < 1 := by
    rw [minTotalDEPFormula_apply]
    have hdiv_lt : noiseUpper sigma_tilde_sq varrho /
        (noiseLower sigma_tilde_sq varrho + (Delta_2 - Delta_1)) <
        noiseUpper sigma_tilde_sq varrho / noiseLower sigma_tilde_sq varrho :=
      div_lt_div_of_pos_left hx_hi_pos hx_lo_pos (by linarith)
    have hratio : noiseUpper sigma_tilde_sq varrho / noiseLower sigma_tilde_sq varrho =
        varrho ^ 2 := by
      rw [noiseUpper_apply, noiseLower_apply]
      field_simp [hs.ne', hv_pos.ne']
    have hlog_lt : Real.log (noiseUpper sigma_tilde_sq varrho /
        (noiseLower sigma_tilde_sq varrho + (Delta_2 - Delta_1))) < 2 * Real.log varrho := by
      calc Real.log (noiseUpper sigma_tilde_sq varrho /
              (noiseLower sigma_tilde_sq varrho + (Delta_2 - Delta_1)))
          < Real.log (noiseUpper sigma_tilde_sq varrho / noiseLower sigma_tilde_sq varrho) :=
            Real.log_lt_log (div_pos hx_hi_pos (by linarith)) hdiv_lt
        _ = Real.log (varrho ^ 2) := by rw [hratio]
        _ = 2 * Real.log varrho := by rw [Real.log_pow, Nat.cast_ofNat]
    calc 1 / (2 * Real.log varrho) *
            Real.log (noiseUpper sigma_tilde_sq varrho /
              (noiseLower sigma_tilde_sq varrho + (Delta_2 - Delta_1)))
        < 1 / (2 * Real.log varrho) * (2 * Real.log varrho) :=
          mul_lt_mul_of_pos_left hlog_lt (by positivity)
      _ = 1 := by field_simp [hlogv_pos.ne']
  have h_opt : totalDEP sigma_tilde_sq varrho Delta_1 Delta_2
      (noiseLower sigma_tilde_sq varrho + Delta_2) =
      minTotalDEPFormula sigma_tilde_sq varrho (Delta_2 - Delta_1) :=
    totalDEP_at_optimalThreshold hs hv (sub_nonneg.mpr hDelta.le) hoverlap.le
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt_opt | hgt_opt
  · by_cases h1 : Gamma_th < noiseLower sigma_tilde_sq varrho + Delta_1
    · rw [totalDEP_eq_piecewise hs hv hDelta.le hoverlap.le Gamma_th] at heq
      simp only [h1, ↓reduceIte] at heq
      linarith
    · have hlt_val := strictAntiOn_totalDEP_firstRegime hs hv hDelta hoverlap.le
        ⟨not_lt.mp h1, hlt_opt.le⟩ ⟨by linarith, le_rfl⟩ hlt_opt
      linarith
  · by_cases h3 : Gamma_th ≤ noiseUpper sigma_tilde_sq varrho + Delta_1
    · have hlt_val := strictMonoOn_totalDEP_middleRegime hs hv hDelta hoverlap.le
        ⟨by linarith, by linarith⟩ ⟨hgt_opt.le, h3⟩ hgt_opt
      linarith
    · have h_mid_top : minTotalDEPFormula sigma_tilde_sq varrho (Delta_2 - Delta_1) <
          totalDEP sigma_tilde_sq varrho Delta_1 Delta_2
            (noiseUpper sigma_tilde_sq varrho + Delta_1) := by
        rw [← h_opt]
        exact strictMonoOn_totalDEP_middleRegime hs hv hDelta hoverlap.le
          ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      by_cases h4 : Gamma_th ≤ noiseUpper sigma_tilde_sq varrho + Delta_2
      · have hlt_val := strictMonoOn_totalDEP_thirdRegime hs hv hDelta.le hoverlap.le
          ⟨le_rfl, by linarith⟩ ⟨(not_le.mp h3).le, h4⟩ (not_le.mp h3)
        linarith
      · rw [totalDEP_eq_piecewise hs hv hDelta.le hoverlap.le Gamma_th] at heq
        split_ifs at heq <;> linarith

/-- Difference `Δ₂ - Δ₁` between Eve's received signal powers under `ℋ₁` and `ℋ₀`. -/
theorem eveAltSignalPower_sub_eveNullSignalPower
    (P_0 eta d_pTe zeta kappa d_pTb h_be_sq : ℝ) :
    eveAltSignalPower P_0 eta d_pTe zeta kappa d_pTb h_be_sq -
      eveNullSignalPower P_0 eta d_pTe =
        zeta * kappa * P_0 * eta / d_pTb ^ 2 * h_be_sq := by
  rw [eveAltSignalPower_apply]
  ring

/-- Minimum total detection error probability evaluated at Eve's signal powers with general
backscattering efficiency `ζ`. -/
theorem minTotalDEPFormula_eveSignals
    {sigma_tilde_sq varrho P_0 eta d_pTe zeta kappa d_pTb h_be_sq : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hDelta : 0 ≤ zeta * kappa * P_0 * eta / d_pTb ^ 2 * h_be_sq)
    (hoverlap : zeta * kappa * P_0 * eta / d_pTb ^ 2 * h_be_sq ≤
      noiseUpper sigma_tilde_sq varrho - noiseLower sigma_tilde_sq varrho) :
    totalDEP sigma_tilde_sq varrho
      (eveNullSignalPower P_0 eta d_pTe)
      (eveAltSignalPower P_0 eta d_pTe zeta kappa d_pTb h_be_sq)
      (noiseLower sigma_tilde_sq varrho +
        eveAltSignalPower P_0 eta d_pTe zeta kappa d_pTb h_be_sq) =
      minTotalDEPFormula sigma_tilde_sq varrho
        (zeta * kappa * P_0 * eta / d_pTb ^ 2 * h_be_sq) := by
  have hsub := eveAltSignalPower_sub_eveNullSignalPower P_0 eta d_pTe zeta kappa d_pTb h_be_sq
  have hopt := totalDEP_at_optimalThreshold hs hv
    (Delta_1 := eveNullSignalPower P_0 eta d_pTe)
    (Delta_2 := eveAltSignalPower P_0 eta d_pTe zeta kappa d_pTb h_be_sq)
    (by rwa [hsub]) (by rwa [hsub])
  rwa [hsub] at hopt

/-- Specialization of `minTotalDEPFormula_eveSignals` to unit backscattering efficiency `ζ = 1`. -/
theorem minTotalDEPFormula_eveSignals_unit_efficiency
    {sigma_tilde_sq varrho P_0 eta d_pTe kappa d_pTb h_be_sq : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hDelta : 0 ≤ kappa * P_0 * eta / d_pTb ^ 2 * h_be_sq)
    (hoverlap : kappa * P_0 * eta / d_pTb ^ 2 * h_be_sq ≤
      noiseUpper sigma_tilde_sq varrho - noiseLower sigma_tilde_sq varrho) :
    totalDEP sigma_tilde_sq varrho
      (eveNullSignalPower P_0 eta d_pTe)
      (eveAltSignalPower P_0 eta d_pTe 1 kappa d_pTb h_be_sq)
      (noiseLower sigma_tilde_sq varrho +
        eveAltSignalPower P_0 eta d_pTe 1 kappa d_pTb h_be_sq) =
      minTotalDEPFormula sigma_tilde_sq varrho (kappa * P_0 * eta / d_pTb ^ 2 * h_be_sq) := by
  simpa using minTotalDEPFormula_eveSignals (zeta := 1) hs hv (by simpa using hDelta)
    (by simpa using hoverlap)

/-- In the high-power disjoint-support regime `x̂ + Δ₁ < x̌ + Δ₂`, every threshold
`Γ_th ∈ (x̂ + Δ₁, x̌ + Δ₂)` achieves zero total detection error probability. -/
theorem totalDEP_eq_zero_of_disjoint {sigma_tilde_sq varrho Delta_1 Delta_2 Gamma_th : ℝ}
    (hmem : Gamma_th ∈
      Ioo (noiseUpper sigma_tilde_sq varrho + Delta_1)
        (noiseLower sigma_tilde_sq varrho + Delta_2)) :
    totalDEP sigma_tilde_sq varrho Delta_1 Delta_2 Gamma_th = 0 := by
  rw [totalDEP_apply, falseAlarmProb_of_gt hmem.1, missDetectionProb_of_lt hmem.2, add_zero]

/-- When `x̂ + Δ₁ < x̌ + Δ₂`, the closed-form formula `minTotalDEPFormula` is strictly negative. -/
theorem minTotalDEPFormula_neg_of_disjoint {sigma_tilde_sq varrho Delta_1 Delta_2 : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (hdisj : noiseUpper sigma_tilde_sq varrho + Delta_1 <
      noiseLower sigma_tilde_sq varrho + Delta_2) :
    minTotalDEPFormula sigma_tilde_sq varrho (Delta_2 - Delta_1) < 0 := by
  have hx_lo_pos : 0 < noiseLower sigma_tilde_sq varrho := noiseLower_pos hs hv
  have hx_hi_pos : 0 < noiseUpper sigma_tilde_sq varrho :=
    lt_trans hx_lo_pos (noiseLower_lt_noiseUpper hs hv)
  have hlogv : 0 < 1 / (2 * Real.log varrho) := by
    have := Real.log_pos hv
    positivity
  have hden_pos : 0 < noiseLower sigma_tilde_sq varrho + (Delta_2 - Delta_1) := by linarith
  have hratio_lt : noiseUpper sigma_tilde_sq varrho /
      (noiseLower sigma_tilde_sq varrho + (Delta_2 - Delta_1)) < 1 :=
    (div_lt_one hden_pos).mpr (by linarith)
  rw [minTotalDEPFormula_apply]
  exact mul_neg_of_pos_of_neg hlogv
    (Real.log_neg (div_pos hx_hi_pos hden_pos) hratio_lt)

/-- Concrete room-geometry counterexample demonstrating that without the upper bound
`Δ₂ - Δ₁ ≤ x̂ - x̌` on the signal-power gap, `minTotalDEPFormula` becomes strictly negative
whereas `totalDEP` remains nonnegative everywhere, vanishes on `(x̂ + Δ₁, x̌ + Δ₂)`, and equals
`0` (rather than `minTotalDEPFormula`) at `Γ_th^* = x̌ + Δ₂`. -/
theorem lemma1_unbounded_power_counterexample :
    ∃ (room : RoomGeometry) (x_t x_b y_b x_e y_e : ℝ)
      (sigma_tilde_sq varrho eta alpha zeta kappa P_0 : ℝ) (g_be : ℂ),
      IsInRoomFloor room x_b y_b ∧
      IsInRoomFloor room x_e y_e ∧
      0 < sigma_tilde_sq ∧ 1 < varrho ∧
      0 < eta ∧ 0 < alpha ∧ zeta = 1 ∧ kappa = 3 / 8 ∧ 0 < P_0 ∧
      let p_T := tpaPoint room x_t
      let p_b := floorPoint x_b y_b
      let p_e := floorPoint x_e y_e
      let Delta_1 := eveNullSignalPower P_0 eta (dist p_T p_e)
      let Delta_2 := eveAltSignalPower P_0 eta (dist p_T p_e) zeta kappa (dist p_T p_b)
        (‖bdToEveChannel eta alpha p_b p_e g_be‖ ^ 2)
      noiseUpper sigma_tilde_sq varrho + Delta_1 <
        noiseLower sigma_tilde_sq varrho + Delta_2 ∧
      minTotalDEPFormula sigma_tilde_sq varrho (Delta_2 - Delta_1) < 0 ∧
      (∀ Gamma_th : ℝ, 0 ≤ totalDEP sigma_tilde_sq varrho Delta_1 Delta_2 Gamma_th) ∧
      (∀ Gamma_th ∈ Ioo (noiseUpper sigma_tilde_sq varrho + Delta_1)
          (noiseLower sigma_tilde_sq varrho + Delta_2),
        totalDEP sigma_tilde_sq varrho Delta_1 Delta_2 Gamma_th = 0) ∧
      totalDEP sigma_tilde_sq varrho Delta_1 Delta_2
        (noiseLower sigma_tilde_sq varrho + Delta_2) = 0 := by
  let room : RoomGeometry := {
    length := 20
    width := 20
    height := 3
    yTransmit := 0
    yReceive := 0
    length_pos := by norm_num
    width_pos := by norm_num
    height_pos := by norm_num
    yTransmit_mem := ⟨by norm_num, by norm_num⟩
    yReceive_mem := ⟨by norm_num, by norm_num⟩
  }
  set p_T := tpaPoint room 10
  set p_b := floorPoint 10 0
  set p_e := floorPoint 15 0
  have hd_Tb_sq : dist p_T p_b ^ 2 = 9 := by
    have h := dist_sq_tpa_floor room 10 10 0
    dsimp [room] at h
    linarith
  have hd_Te_sq : dist p_T p_e ^ 2 = 34 := by
    have h := dist_sq_tpa_floor room 10 15 0
    dsimp [room] at h
    linarith
  have hbe_ne : p_b ≠ p_e := by
    intro h
    rw [h, hd_Te_sq] at hd_Tb_sq
    norm_num at hd_Tb_sq
  have hd_be_pos : 0 < dist p_b p_e := dist_pos.mpr hbe_ne
  have hch_pos : 0 < ‖bdToEveChannel 1 2 p_b p_e 1‖ ^ 2 := by
    rw [norm_sq_bdToEveChannel zero_le_one hd_be_pos]
    have : 0 < dist p_b p_e ^ (-2 : ℝ) := Real.rpow_pos_of_pos hd_be_pos _
    norm_num at this ⊢
    exact this
  let P_0 : ℝ := 100 / ‖bdToEveChannel 1 2 p_b p_e 1‖ ^ 2
  have hP0_pos : 0 < P_0 := div_pos (by norm_num) hch_pos
  refine ⟨room, 10, 10, 0, 15, 0, 1, 2, 1, 2, 1, 3 / 8, P_0, 1,
    (isInRoomFloor_iff room 10 0).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    (isInRoomFloor_iff room 15 0).mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, rfl, rfl, hP0_pos, ?_⟩
  dsimp only
  set Delta_1 := eveNullSignalPower P_0 1 (dist p_T p_e)
  set Delta_2 := eveAltSignalPower P_0 1 (dist p_T p_e) 1 (3 / 8) (dist p_T p_b)
    (‖bdToEveChannel 1 2 p_b p_e 1‖ ^ 2)
  have hch_ne : ‖bdToEveChannel 1 2 p_b p_e 1‖ ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hch_pos
    exact lt_irrefl 0 hch_pos
  have hgap : Delta_2 - Delta_1 = 25 / 6 := by
    rw [eveAltSignalPower_sub_eveNullSignalPower, hd_Tb_sq]
    dsimp [P_0]
    field_simp [hch_ne]
    norm_num
  have hlo : noiseLower 1 2 = 1 / 2 := by norm_num [noiseLower_apply]
  have hhi : noiseUpper 1 2 = 2 := by norm_num [noiseUpper_apply]
  have hdisj : noiseUpper 1 2 + Delta_1 < noiseLower 1 2 + Delta_2 := by linarith
  refine ⟨hdisj, minTotalDEPFormula_neg_of_disjoint zero_lt_one one_lt_two hdisj, ?_, ?_, ?_⟩
  · intro Gamma_th
    rw [totalDEP_apply, falseAlarmProb_def, missDetectionProb_def]
    exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · intro Gamma_th hmem
    exact totalDEP_eq_zero_of_disjoint hmem
  · rw [totalDEP_apply, falseAlarmProb_of_gt (by linarith),
      missDetectionProb_of_mem_Icc zero_lt_one one_lt_two ⟨le_rfl, by linarith⟩, zero_add]
    simp [thetaTwo_apply]

/-! ### Bounded Location and CSI Uncertainty Bounds (Section III-B) -/

/-- The closest boundary point `e* = ẽ + (χ / ‖b - ẽ‖) (b - ẽ)` lies in the location
uncertainty ball `Θ = {e : dist e ẽ ≤ χ}` whenever `0 ≤ χ` and `b ≠ ẽ`. -/
theorem closestUncertaintyPoint_mem_locationUncertaintySet
    {chi : ℝ} (hchi : 0 ≤ chi) {p_b e_tilde : EuclideanSpace ℝ (Fin 3)}
    (hne : p_b ≠ e_tilde) :
    closestUncertaintyPoint chi p_b e_tilde ∈ locationUncertaintySet e_tilde chi := by
  rw [mem_locationUncertaintySet_iff, closestUncertaintyPoint_def, dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hchi, abs_norm,
    ← dist_eq_norm, div_mul_cancel₀ _ (dist_ne_zero.mpr hne)]

/-- Distance from the backscatter device `b` to the closest uncertainty point `e*` equals
`dist b ẽ - χ` when `0 ≤ χ < dist b ẽ`. -/
theorem dist_closestUncertaintyPoint
    {chi : ℝ} (hchi : 0 ≤ chi) {p_b e_tilde : EuclideanSpace ℝ (Fin 3)}
    (hlt : chi < dist p_b e_tilde) :
    dist p_b (closestUncertaintyPoint chi p_b e_tilde) = dist p_b e_tilde - chi := by
  have hd_pos : 0 < ‖p_b - e_tilde‖ := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt hchi hlt
  have hvec : p_b - closestUncertaintyPoint chi p_b e_tilde =
      (1 - chi / ‖p_b - e_tilde‖) • (p_b - e_tilde) := by
    rw [closestUncertaintyPoint_def]
    module
  have hcoeff_nonneg : 0 ≤ 1 - chi / ‖p_b - e_tilde‖ := by
    rw [sub_nonneg, div_le_one hd_pos, ← dist_eq_norm]
    exact hlt.le
  rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nonneg,
    sub_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne', ← dist_eq_norm]

/-- Over the bounded location uncertainty ball `Θ = {e : dist e ẽ ≤ χ}` with `0 ≤ χ < dist b ẽ`,
every candidate location `e ∈ Θ` has positive distance from `b` and large-scale fading
amplitude bounded above by `worstCaseLargeScale`. -/
theorem bdToEveLargeScale_le_worstCaseLargeScale
    {eta alpha chi : ℝ} (heta : 0 ≤ eta) (halpha : 0 ≤ alpha)
    {p_b e_tilde e : EuclideanSpace ℝ (Fin 3)}
    (hlt : chi < dist p_b e_tilde)
    (he : e ∈ locationUncertaintySet e_tilde chi) :
    0 < dist p_b e ∧
      bdToEveLargeScale eta alpha p_b e ≤ worstCaseLargeScale eta alpha chi p_b e_tilde := by
  rw [mem_locationUncertaintySet_iff] at he
  have htri : dist p_b e_tilde ≤ dist p_b e + dist e e_tilde := dist_triangle p_b e e_tilde
  have hdist_ge : dist p_b e_tilde - chi ≤ dist p_b e := by linarith
  have hdiff_pos : 0 < dist p_b e_tilde - chi := sub_pos.mpr hlt
  have hd_pos : 0 < dist p_b e := lt_of_lt_of_le hdiff_pos hdist_ge
  refine ⟨hd_pos, ?_⟩
  rw [bdToEveLargeScale_apply, worstCaseLargeScale_apply]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ heta)
  exact Real.rpow_le_rpow_of_nonpos hdiff_pos hdist_ge (neg_nonpos.mpr halpha)

/-- The worst-case large-scale fading amplitude `worstCaseLargeScale` is attained at
`closestUncertaintyPoint`. -/
theorem bdToEveLargeScale_closestUncertaintyPoint
    {eta alpha chi : ℝ} (hchi : 0 ≤ chi)
    {p_b e_tilde : EuclideanSpace ℝ (Fin 3)}
    (hlt : chi < dist p_b e_tilde) :
    bdToEveLargeScale eta alpha p_b (closestUncertaintyPoint chi p_b e_tilde) =
      worstCaseLargeScale eta alpha chi p_b e_tilde := by
  rw [bdToEveLargeScale_apply, worstCaseLargeScale_apply, dist_closestUncertaintyPoint hchi hlt]

/-- Triangle-inequality upper bound `‖g‖ ≤ ‖g̃‖ + δ` over the additive CSI uncertainty disk
`{g : ‖g - g̃‖ ≤ δ}`. -/
theorem norm_le_additiveWorstCaseCSI {g g_tilde : ℂ} {delta : ℝ}
    (hg : g ∈ csiUncertaintySet g_tilde delta) :
    ‖g‖ ≤ additiveWorstCaseCSI g_tilde delta := by
  rw [mem_csiUncertaintySet_iff] at hg
  rw [additiveWorstCaseCSI_apply]
  calc ‖g‖ = ‖g_tilde + (g - g_tilde)‖ := by ring_nf
    _ ≤ ‖g_tilde‖ + ‖g - g_tilde‖ := norm_add_le _ _
    _ ≤ ‖g_tilde‖ + delta := by linarith

/-- When `g̃ ≠ 0` and `0 ≤ δ`, the additive CSI upper bound `‖g̃‖ + δ` is attained in
`csiUncertaintySet g̃ δ` at `g̃ + (δ / ‖g̃‖) g̃`. -/
theorem norm_additiveWorstCaseCSI_attained {g_tilde : ℂ} (hne : g_tilde ≠ 0)
    {delta : ℝ} (hdelta : 0 ≤ delta) :
    g_tilde + ((delta / ‖g_tilde‖ : ℝ) : ℂ) * g_tilde ∈ csiUncertaintySet g_tilde delta ∧
      ‖g_tilde + ((delta / ‖g_tilde‖ : ℝ) : ℂ) * g_tilde‖ =
        additiveWorstCaseCSI g_tilde delta := by
  have hnorm_pos : 0 < ‖g_tilde‖ := norm_pos_iff.mpr hne
  refine ⟨?_, ?_⟩
  · rw [mem_csiUncertaintySet_iff, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_nonneg hdelta, abs_norm,
      div_mul_cancel₀ _ hnorm_pos.ne']
  · have hsum : g_tilde + ((delta / ‖g_tilde‖ : ℝ) : ℂ) * g_tilde =
        ((1 + delta / ‖g_tilde‖ : ℝ) : ℂ) * g_tilde := by
      push_cast
      ring
    have hcoeff_nonneg : 0 ≤ 1 + delta / ‖g_tilde‖ := by positivity
    rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoeff_nonneg,
      add_mul, one_mul, div_mul_cancel₀ _ hnorm_pos.ne', additiveWorstCaseCSI_apply]

/-- For `0 < δ`, the norm `‖(1 + δ) g̃‖` of the multiplicative worst-case CSI formula matches the
true additive supremum `‖g̃‖ + δ` if and only if `‖g̃‖ = 1`. -/
theorem norm_sourceWorstCaseCSI_eq_additive_iff (g_tilde : ℂ) {delta : ℝ} (hdelta : 0 < delta) :
    ‖sourceWorstCaseCSI g_tilde delta‖ = additiveWorstCaseCSI g_tilde delta ↔ ‖g_tilde‖ = 1 := by
  rw [sourceWorstCaseCSI_apply, additiveWorstCaseCSI_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + delta)]
  constructor
  · intro h
    have hmul : delta * (‖g_tilde‖ - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdelta.ne')
  · intro h
    rw [h]
    ring

/-- Concrete counterexample showing that for `g̃ = 1/2` and `δ = 1/4 > 0`, the point
`g = 3/4` lies in `csiUncertaintySet g̃ δ` yet has strictly larger modulus than the
multiplicative expression `(1 + δ) g̃ = 5/8`. -/
theorem csi_multiplicative_vs_additive_counterexample :
    let g_tilde : ℂ := (1 / 2 : ℝ)
    let delta : ℝ := 1 / 4
    let g : ℂ := (3 / 4 : ℝ)
    0 < delta ∧
      ‖g_tilde‖ = 1 / 2 ∧
      g ∈ csiUncertaintySet g_tilde delta ∧
      ‖sourceWorstCaseCSI g_tilde delta‖ = 5 / 8 ∧
      ‖g‖ = 3 / 4 ∧
      ‖sourceWorstCaseCSI g_tilde delta‖ < ‖g‖ := by
  dsimp only
  have hg_tilde : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hg : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hmem : ((3 / 4 : ℝ) : ℂ) ∈ csiUncertaintySet ((1 / 2 : ℝ) : ℂ) (1 / 4) := by
    rw [mem_csiUncertaintySet_iff]
    have hsub : ((3 / 4 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
      norm_num
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hsrc : ‖sourceWorstCaseCSI ((1 / 2 : ℝ) : ℂ) (1 / 4)‖ = 5 / 8 := by
    rw [sourceWorstCaseCSI_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, hg_tilde]
    norm_num
  refine ⟨by norm_num, hg_tilde, hmem, hsrc, hg, ?_⟩
  linarith

/-- Lower bound on Eve's minimum total detection error probability over all uncertain locations
`e ∈ Θ` and small-scale fading coefficients `g` with `‖g - g̃‖ ≤ δ`. -/
theorem worstCaseMinDEP_le_minTotalDEP
    {sigma_tilde_sq varrho eta alpha chi delta zeta kappa P_0 h_fTb_sq : ℝ}
    (hs : 0 < sigma_tilde_sq) (hv : 1 < varrho)
    (heta : 0 ≤ eta) (halpha : 0 ≤ alpha)
    {p_b e_tilde e : EuclideanSpace ℝ (Fin 3)}
    (hlt : chi < dist p_b e_tilde)
    (he : e ∈ locationUncertaintySet e_tilde chi)
    {g_tilde g : ℂ} (hg : g ∈ csiUncertaintySet g_tilde delta)
    (hzeta : 0 ≤ zeta) (hkappa : 0 ≤ kappa) (hP : 0 ≤ P_0) (hh : 0 ≤ h_fTb_sq) :
    worstCaseMinDEP sigma_tilde_sq varrho zeta kappa P_0 h_fTb_sq
        (worstCaseChannelSq eta alpha chi p_b e_tilde (additiveWorstCaseCSI g_tilde delta)) ≤
      minTotalDEPFormula sigma_tilde_sq varrho
        (zeta * kappa * P_0 * h_fTb_sq * ‖bdToEveChannel eta alpha p_b e g‖ ^ 2) := by
  have ⟨hd_pos, hl_le⟩ := bdToEveLargeScale_le_worstCaseLargeScale heta halpha hlt he
  have hg_le : ‖g‖ ≤ additiveWorstCaseCSI g_tilde delta := norm_le_additiveWorstCaseCSI hg
  have hl_nonneg : 0 ≤ bdToEveLargeScale eta alpha p_b e := by
    rw [bdToEveLargeScale_apply]
    exact Real.sqrt_nonneg _
  have hch_sq_eq : ‖bdToEveChannel eta alpha p_b e g‖ ^ 2 =
      bdToEveLargeScale eta alpha p_b e ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sq_bdToEveChannel heta hd_pos, bdToEveLargeScale_apply,
      Real.sq_sqrt (mul_nonneg heta (Real.rpow_nonneg hd_pos.le _))]
  have hch_sq_le : ‖bdToEveChannel eta alpha p_b e g‖ ^ 2 ≤
      worstCaseChannelSq eta alpha chi p_b e_tilde (additiveWorstCaseCSI g_tilde delta) := by
    rw [hch_sq_eq, worstCaseChannelSq_apply]
    exact mul_le_mul (sq_le_sq' (by linarith) hl_le)
      (sq_le_sq' (by linarith [norm_nonneg g]) hg_le) (sq_nonneg _) (sq_nonneg _)
  have hcoeff_nonneg : 0 ≤ zeta * kappa * P_0 * h_fTb_sq := by positivity
  have hgap_le : zeta * kappa * P_0 * h_fTb_sq * ‖bdToEveChannel eta alpha p_b e g‖ ^ 2 ≤
      zeta * kappa * P_0 * h_fTb_sq *
        worstCaseChannelSq eta alpha chi p_b e_tilde (additiveWorstCaseCSI g_tilde delta) :=
    mul_le_mul_of_nonneg_left hch_sq_le hcoeff_nonneg
  have hgap_nonneg : 0 ≤ zeta * kappa * P_0 * h_fTb_sq * ‖bdToEveChannel eta alpha p_b e g‖ ^ 2 :=
    mul_nonneg hcoeff_nonneg (sq_nonneg _)
  rw [worstCaseMinDEP_apply, minTotalDEPFormula_apply, minTotalDEPFormula_apply]
  have hx_lo_pos : 0 < noiseLower sigma_tilde_sq varrho := noiseLower_pos hs hv
  have hx_hi_pos : 0 < noiseUpper sigma_tilde_sq varrho :=
    lt_trans hx_lo_pos (noiseLower_lt_noiseUpper hs hv)
  have hlogv : 0 ≤ 1 / (2 * Real.log varrho) := by
    have := Real.log_pos hv
    positivity
  have hden1_pos : 0 < noiseLower sigma_tilde_sq varrho +
      zeta * kappa * P_0 * h_fTb_sq * ‖bdToEveChannel eta alpha p_b e g‖ ^ 2 := by
    linarith
  have hden2_pos : 0 < noiseLower sigma_tilde_sq varrho +
      zeta * kappa * P_0 * h_fTb_sq *
        worstCaseChannelSq eta alpha chi p_b e_tilde (additiveWorstCaseCSI g_tilde delta) := by
    linarith
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hx_hi_pos hden2_pos) ?_) hlogv
  exact div_le_div_of_nonneg_left hx_hi_pos.le hden1_pos (by linarith)

end Papers.arxiv_2512_10970

end
