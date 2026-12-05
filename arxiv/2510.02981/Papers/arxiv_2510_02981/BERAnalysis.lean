module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Li, Guangyue Lu, Yinghui Ye, Zehui
   Xiong, Liqin Shi, "Symbol Timing Synchronization and Signal Detection for Ambient Backscatter
   Communication", arXiv:2510.02981 (v1), https://arxiv.org/abs/2510.02981. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2510_02981.STOEstimation
public import Papers.arxiv_2510_02981.SignalDetection
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.StochasticOrder
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Energy Detection Decision Rule, Exact BER, and Timing-Mismatch Degradation

This module formalizes the energy-detection (ED) decision rule, exact regularized-Gamma BER,
strict optimality of the ML Gamma threshold, stochastic BER degradation under residual STO mismatch,
$N \to \infty$ and $P_0 \to 0^+$ asymptotics, end-to-end integration from the physical OOK
complex-Gaussian signal model through MLE STO compensation to ideal ED BER, and Section IV
benchmark witnesses from *Symbol Timing Synchronization and Signal Detection for Ambient Backscatter
Communication* (`arXiv:2510.02981v1`), under standard Lean axioms.

## Main declarations

* `edDecision`, `edFalseAlarmProb`, `edMissProb`, `edIdealBER` — ED rule and regularized-Gamma
  false-alarm, miss, and equiprobable BER (`TauCeti.regularizedGamma`).
* `measureReal_edDecision_ne_eq_edIdealBER`, `edIdealBER_strict_optimal`, `edIdealBER_optimal` —
  conditional error identity and strict global optimality of `edOptimalThreshold`.
* `edMismatchedFalseAlarmProb`, `edMismatchedMissProb`, `edMismatchedTransitionBER`,
  `edAverageAdjacentBER`, `edAverageAdjacentBER_mono_of_le` — BER monotonicity in mismatch $m$.
* `tendsto_edIdealBER_edThreshold_atTop`, `eventually_edAverageAdjacentBER_ge_atTop`,
  `tendsto_edIdealBER_edThreshold_nhdsGT_zero` — $N \to \infty$, STO floor, and $P_0 \to 0^+$.
* `sectionIV_benchmark_witness`, `ambc_full_pipeline_benchmark` — joint intended-domain witnesses
  ($N = 50, 100$ and end-to-end $L = N_p = 30, N = 50, \tau = \pm 10$ complex-Gaussian pipeline).
* `hasLaw_norm_sq_idealReceivedSample`, `hasLaw_energyStatistic_idealReceivedSample`,
  `average_edDecision_idealReceivedSample_eq_edIdealBER` — physical OOK energy law and ED BER.
* `edSymbolOfSample_edWindowIndex_add`, `stoCompensate_transmittedSignal_eq_residual`,
  `signalWindow_stoCompensate_transmittedSignal_eq_stoWindowSample`,
  `hasLaw_pilotRow_pilotWindowSampleSTO`, `ae_eventually_paperMLEEstimator_ambc_eq`,
  `ae_eventually_compensated_ambc_ber_eq_edIdealBER` — pilot-to-data STO compensation and BER limit.

## Source correspondence (`arXiv:2510.02981v1`)

* **Section II & III-C, Eqs. (1)–(2), (15)–(17)**: `hasLaw_norm_sq_idealReceivedSample`,
  `hasLaw_energyStatistic_idealReceivedSample`,
  `average_edDecision_idealReceivedSample_eq_edIdealBER`, `edDecision`, `edIdealBER`,
  `edIdealBER_eq_regularizedGamma`, `measureReal_edDecision_ne_eq_edIdealBER`, `edIdealBER_optimal`,
  `stoCompensate_transmittedSignal_eq_residual`, `ae_eventually_compensated_ambc_ber_eq_edIdealBER`.
* **Section IV, Figs. 5–7**: `edMismatchedTransitionBER`, `edAverageAdjacentBER`,
  `edAverageAdjacentBER_mono_of_le`, `tendsto_edIdealBER_edThreshold_atTop`,
  `eventually_edAverageAdjacentBER_ge_atTop`, `tendsto_edIdealBER_edThreshold_nhdsGT_zero`,
  `sectionIV_benchmark_witness`, `ambc_full_pipeline_benchmark`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped MeasureTheory Topology Function

namespace Papers.arxiv_2510_02981

/-! ### Private analytic and probability helpers -/

private lemma hasDerivAt_regularizedGamma_div {N : ℕ} (hN : 0 < N) {A x : ℝ}
    (hA : 0 < A) (hx : 0 < x) : HasDerivAt (fun t ↦ TauCeti.regularizedGamma (N : ℝ) (t / A))
      (gammaPDFReal (N : ℝ) A⁻¹ x) x := by
  have houter := TauCeti.hasDerivAt_regularizedGamma (Nat.cast_pos.mpr hN) (div_pos hx hA)
  have hinner : HasDerivAt (fun t : ℝ ↦ t / A) A⁻¹ x := by
    simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' x).mul_const A⁻¹
  refine (houter.comp x hinner).congr_deriv ?_
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  have hpow : (x / A) ^ ((N : ℝ) - 1) = A⁻¹ ^ ((N : ℝ) - 1) * x ^ ((N : ℝ) - 1) := by
    rw [div_eq_mul_inv, mul_comm x A⁻¹, Real.mul_rpow (inv_pos.2 hA).le hx.le]
  have hApow : A⁻¹ ^ ((N : ℝ) - 1) * A⁻¹ = A⁻¹ ^ (N : ℝ) := by simpa [sub_add_cancel,
    Real.rpow_one] using (Real.rpow_add (inv_pos.2 hA) ((N : ℝ) - 1) 1).symm
  rw [hpow, show -(x / A) = -(A⁻¹ * x) by ring, show (A⁻¹ ^ ((N : ℝ) - 1) * x ^ ((N : ℝ) - 1) *
    Real.exp (-(A⁻¹ * x)) / Real.Gamma (N : ℝ)) * A⁻¹ = (A⁻¹ ^ ((N : ℝ) - 1) * A⁻¹) /
    Real.Gamma (N : ℝ) * x ^ ((N : ℝ) - 1) * Real.exp (-(A⁻¹ * x)) by ring, hApow]

private lemma measureReal_le_variance_div_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmem : MemLp id 2 μ) (s : Set ℝ) {c : ℝ} (hc : 0 < c)
    (hsub : s ⊆ {x : ℝ | c ≤ |x - μ[id]|}) : μ.real s ≤ Var[id; μ] / c ^ 2 := by
  have h1 := ENNReal.toReal_mono (ENNReal.ofReal_ne_top : ENNReal.ofReal (Var[id; μ] / c ^ 2) ≠ ⊤)
    ((measure_mono hsub).trans (meas_ge_le_variance_div_sq hmem hc))
  rw [measureReal_def]; rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg id μ)
    (sq_nonneg c))] at h1

private lemma tendsto_chebyshev_tail_zero {μ : ℕ → Measure ℝ} {s : ℕ → Set ℝ} {δ : ℝ} (C : ℝ)
    (hδ : 0 < δ) (hbound : ∀ᶠ N : ℕ in atTop, ∃ (_ : IsProbabilityMeasure (μ N)),
      MemLp id 2 (μ N) ∧ Var[id; μ N] ≤ (N : ℝ) * C ∧ s N ⊆ {x : ℝ | (N : ℝ) * δ ≤
      |x - (μ N)[id]|}) : Tendsto (fun N : ℕ ↦ (μ N).real (s N)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    ((tendsto_const_nhds (x := C)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hδ)))
  filter_upwards [hbound, eventually_gt_atTop 0] with N ⟨_, hmem, hvar, hsub⟩ hNpos
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  refine (measureReal_le_variance_div_sq hmem (s N) (mul_pos hN0 hδ) hsub).trans ?_
  rw [div_le_div_iff₀ (sq_pos_of_pos (mul_pos hN0 hδ)) (mul_pos hN0 (sq_pos_of_pos hδ))]
  calc Var[id; μ N] * ((N : ℝ) * δ ^ 2) ≤ ((N : ℝ) * C) * ((N : ℝ) * δ ^ 2) :=
        mul_le_mul_of_nonneg_right hvar (by positivity)
    _ = C * ((N : ℝ) * δ) ^ 2 := by ring

private lemma nullMeasurableSet_inter_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A E : Set Ω} (hA : MeasurableSet A)
    (hE : NullMeasurableSet E (ProbabilityTheory.cond P A)) : NullMeasurableSet (A ∩ E) P := by
  obtain ⟨s, hs_m, hs_ae⟩ := hE; refine ⟨A ∩ s, hA.inter hs_m, ?_⟩
  have hae : ∀ᵐ a ∂ProbabilityTheory.cond P A, a ∈ E ↔ a ∈ s := by
    filter_upwards [hs_ae] with a ha; simp [ha]
  rw [ProbabilityTheory.cond, Measure.ae_ennreal_smul_measure_iff
    (ENNReal.inv_ne_zero.mpr (measure_ne_top P A))] at hae
  have hnull : P (A ∩ {a | ¬(a ∈ E ↔ a ∈ s)}) = 0 := by
    rw [inter_comm, ← Measure.restrict_apply₀' hA.nullMeasurableSet]; exact ae_iff.1 hae
  have h1 : (A ∩ E) \ (A ∩ s) ⊆ A ∩ {a | ¬(a ∈ E ↔ a ∈ s)} := fun a ⟨⟨hAa, hEa⟩, hnas⟩ ↦
    ⟨hAa, fun hiff ↦ hnas ⟨hAa, hiff.1 hEa⟩⟩
  have h2 : (A ∩ s) \ (A ∩ E) ⊆ A ∩ {a | ¬(a ∈ E ↔ a ∈ s)} := fun a ⟨⟨hAa, hsa⟩, hnaE⟩ ↦
    ⟨hAa, fun hiff ↦ hnaE ⟨hAa, hiff.2 hsa⟩⟩
  exact ae_eq_set.2 ⟨measure_mono_null h1 hnull, measure_mono_null h2 hnull⟩

private lemma measureReal_inter_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A E : Set Ω} (hA : MeasurableSet A) :
    P.real (A ∩ E) = P.real A * (ProbabilityTheory.cond P A).real E := by
  by_cases hPA : P A = 0
  · simp [Measure.real, hPA, measure_mono_null inter_subset_left hPA]
  · rw [measureReal_def, measureReal_def, measureReal_def, ProbabilityTheory.cond_apply hA,
      ENNReal.toReal_mul, ENNReal.toReal_inv, mul_inv_cancel_left₀ (ENNReal.toReal_ne_zero.2 ⟨hPA,
        measure_ne_top P A⟩)]

/-! ### Decision Rule, Exact Closed-Form BER, and Optimality -/

/-- Energy detection decision rule (`true` if `T < γ` when `P₀ ≤ P₁`, or `γ ≤ T` when `P₁ < P₀`). -/
def edDecision (P₀ P₁ T γ : ℝ) : Bool :=
  if P₀ ≤ P₁ then decide (T < γ) else decide (γ ≤ T)
/-- Definitional unfolding of `edDecision`. -/
theorem edDecision_def (P₀ P₁ T γ : ℝ) :
    edDecision P₀ P₁ T γ = if P₀ ≤ P₁ then decide (T < γ) else decide (γ ≤ T) := rfl
@[simp, grind =] theorem edDecision_of_le {P₀ P₁ T γ : ℝ} (hle : P₀ ≤ P₁) :
    edDecision P₀ P₁ T γ = decide (T < γ) := ite_eq_left hle
@[simp, grind =] theorem edDecision_of_lt {P₀ P₁ T γ : ℝ} (hlt : P₁ < P₀) :
    edDecision P₀ P₁ T γ = decide (γ ≤ T) := ite_eq_right (not_le.2 hlt)

/-- Measurability of `edDecision P₀ P₁ T`. -/
@[fun_prop] theorem measurable_edDecision (P₀ P₁ T : ℝ) : Measurable (edDecision P₀ P₁ T) :=
  measurable_to_countable fun x ↦ by
    by_cases hle : P₀ ≤ P₁
    · cases h : edDecision P₀ P₁ T x
      · rw [show edDecision P₀ P₁ T ⁻¹' {false} = Iic T from by ext γ; simp [edDecision_of_le hle]]
        exact measurableSet_Iic
      · rw [show edDecision P₀ P₁ T ⁻¹' {true} = Ioi T from by ext γ; simp [edDecision_of_le hle]]
        exact measurableSet_Ioi
    · have hlt : P₁ < P₀ := lt_of_not_ge hle; cases h : edDecision P₀ P₁ T x
      · rw [show edDecision P₀ P₁ T ⁻¹' {false} = Ioi T from by ext γ; simp [edDecision_of_lt hlt]]
        exact measurableSet_Ioi
      · rw [show edDecision P₀ P₁ T ⁻¹' {true} = Iic T from by ext γ; simp [edDecision_of_lt hlt]]
        exact measurableSet_Iic

/-- False-alarm probability `P(decide 1 | B = 0)` under ideal or compensated synchronization. -/
def edFalseAlarmProb (N : ℕ) (P₀ P₁ T : ℝ) : ℝ :=
  if P₀ ≤ P₁ then (gammaMeasure (N : ℝ) P₀⁻¹).real (Ioi T)
  else (gammaMeasure (N : ℝ) P₀⁻¹).real (Iic T)
/-- Definitional unfolding of `edFalseAlarmProb`. -/
theorem edFalseAlarmProb_def (N : ℕ) (P₀ P₁ T : ℝ) : edFalseAlarmProb N P₀ P₁ T = if P₀ ≤ P₁ then
    (gammaMeasure (N : ℝ) P₀⁻¹).real (Ioi T) else (gammaMeasure (N : ℝ) P₀⁻¹).real (Iic T) := rfl

/-- Miss probability `P(decide 0 | B = 1)` under ideal or compensated synchronization. -/
def edMissProb (N : ℕ) (P₀ P₁ T : ℝ) : ℝ :=
  if P₀ ≤ P₁ then (gammaMeasure (N : ℝ) P₁⁻¹).real (Iic T)
  else (gammaMeasure (N : ℝ) P₁⁻¹).real (Ioi T)
/-- Definitional unfolding of `edMissProb`. -/
theorem edMissProb_def (N : ℕ) (P₀ P₁ T : ℝ) : edMissProb N P₀ P₁ T = if P₀ ≤ P₁ then
    (gammaMeasure (N : ℝ) P₁⁻¹).real (Iic T) else (gammaMeasure (N : ℝ) P₁⁻¹).real (Ioi T) := rfl

/-- Equiprobable bit error rate (BER) under ideal or compensated synchronization. -/
def edIdealBER (N : ℕ) (P₀ P₁ T : ℝ) : ℝ :=
  (edFalseAlarmProb N P₀ P₁ T + edMissProb N P₀ P₁ T) / 2
/-- Definitional unfolding of `edIdealBER`. -/
theorem edIdealBER_def (N : ℕ) (P₀ P₁ T : ℝ) :
    edIdealBER N P₀ P₁ T = (edFalseAlarmProb N P₀ P₁ T + edMissProb N P₀ P₁ T) / 2 := rfl

/-- Closed-form expression for `edFalseAlarmProb` via `TauCeti.regularizedGamma`. -/
theorem edFalseAlarmProb_eq_regularizedGamma {N : ℕ} (hN : 0 < N) {P₀ P₁ : ℝ} (hP₀ : 0 < P₀)
    (T : ℝ) : edFalseAlarmProb N P₀ P₁ T = if P₀ ≤ P₁ then 1 - TauCeti.regularizedGamma (N : ℝ)
      (T / P₀) else TauCeti.regularizedGamma (N : ℝ) (T / P₀) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [edFalseAlarmProb_def]; split_ifs
  · rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure hN0 (inv_pos.2 hP₀) T, inv_mul_eq_div]
  · rw [TauCeti.Probability.measureReal_Iic_gammaMeasure hN0 (inv_pos.2 hP₀) T, inv_mul_eq_div]

/-- Closed-form expression for `edMissProb` via `TauCeti.regularizedGamma`. -/
theorem edMissProb_eq_regularizedGamma {N : ℕ} (hN : 0 < N) {P₀ P₁ : ℝ} (hP₁ : 0 < P₁) (T : ℝ) :
    edMissProb N P₀ P₁ T = if P₀ ≤ P₁ then TauCeti.regularizedGamma (N : ℝ) (T / P₁)
      else 1 - TauCeti.regularizedGamma (N : ℝ) (T / P₁) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [edMissProb_def]; split_ifs
  · rw [TauCeti.Probability.measureReal_Iic_gammaMeasure hN0 (inv_pos.2 hP₁) T, inv_mul_eq_div]
  · rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure hN0 (inv_pos.2 hP₁) T, inv_mul_eq_div]

/-- Closed-form expression for `edIdealBER` via `TauCeti.regularizedGamma` when `P₀ < P₁`. -/
theorem edIdealBER_eq_regularizedGamma {N : ℕ} (hN : 0 < N) {P₀ P₁ : ℝ} (hP₀ : 0 < P₀)
    (hlt : P₀ < P₁) (T : ℝ) : edIdealBER N P₀ P₁ T = (1 - TauCeti.regularizedGamma (N : ℝ)
      (T / P₀) + TauCeti.regularizedGamma (N : ℝ) (T / P₁)) / 2 := by
  rw [edIdealBER_def, edFalseAlarmProb_eq_regularizedGamma hN hP₀,
    edMissProb_eq_regularizedGamma hN (hP₀.trans hlt), ite_eq_left hlt.le, ite_eq_left hlt.le]

/-- Symmetry of `edIdealBER` when `P₀ ≠ P₁`. -/
theorem edIdealBER_symm {N : ℕ} {P₀ P₁ : ℝ} (hne : P₀ ≠ P₁) (T : ℝ) :
    edIdealBER N P₀ P₁ T = edIdealBER N P₁ P₀ T := by
  rw [edIdealBER_def, edIdealBER_def, edFalseAlarmProb_def, edMissProb_def,
    edFalseAlarmProb_def, edMissProb_def]; rcases hne.lt_or_gt with hlt | hgt
  · rw [ite_eq_left hlt.le, ite_eq_left hlt.le, ite_eq_right (not_le.2 hlt),
      ite_eq_right (not_le.2 hlt), add_comm]
  · rw [ite_eq_right (not_le.2 hgt), ite_eq_right (not_le.2 hgt), ite_eq_left hgt.le,
      ite_eq_left hgt.le, add_comm]

/-- For `0 < N`, `0 < P₀`, `0 < P₁`, and `T ≤ 0`, the ideal BER equals `1 / 2`. -/
theorem edIdealBER_of_nonpos {N : ℕ} {P₀ P₁ T : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁)
    (hN : 0 < N) (hT : T ≤ 0) : edIdealBER N P₀ P₁ T = 1 / 2 := by
  rw [edIdealBER_def, edFalseAlarmProb_eq_regularizedGamma hN hP₀,
    edMissProb_eq_regularizedGamma hN hP₁,
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ (div_nonpos_of_nonpos_of_nonneg hT hP₀.le),
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ (div_nonpos_of_nonpos_of_nonneg hT hP₁.le)]
  split_ifs <;> norm_num

/-- For `0 < N`, `0 < P₀`, `0 < P₁`, `P₀ ≠ P₁`, and `0 < T`, `edIdealBER ∈ (0, 1 / 2)`. -/
theorem edIdealBER_mem_Ioo {N : ℕ} (hN : 0 < N) {P₀ P₁ T : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁)
    (hne : P₀ ≠ P₁) (hT : 0 < T) : edIdealBER N P₀ P₁ T ∈ Ioo 0 (1 / 2) := by
  suffices key : ∀ {A B : ℝ}, 0 < A → A < B → edIdealBER N A B T ∈ Ioo 0 (1 / 2) by
    rcases hne.lt_or_gt with hlt | hgt
    · exact key hP₀ hlt
    · rw [edIdealBER_symm hne]; exact key hP₁ hgt
  intro A B hA hlt; have hB : 0 < B := hA.trans hlt; have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [edIdealBER_eq_regularizedGamma hN hA hlt T]
  have hP1 := TauCeti.regularizedGamma_pos hN0 (div_pos hT hB)
  have hP0_lt1 := TauCeti.regularizedGamma_lt_one (N : ℝ) (T / A)
  have hmono := TauCeti.strictMonoOn_regularizedGamma hN0 (div_pos hT hB).le
    (div_pos hT hA).le (div_lt_div_of_pos_left hT hA hlt)
  constructor <;> linarith

/-- End-to-end conditional error probability identity connecting `edDecision` on the random
energy statistic `energyStatistic (fun n ↦ y n ω)` to `edIdealBER`. -/
theorem measureReal_edDecision_ne_eq_edIdealBER {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁)
    {B : Ω → Bool} (hB_meas : Measurable B) (hB0 : P.real {ω | B ω = false} = 1 / 2) (hB1 :
    P.real {ω | B ω = true} = 1 / 2) {y : Fin N → Ω → ℂ} (hindep0 : iIndepFun y
    (ProbabilityTheory.cond P {ω | B ω = false})) (hlaw0 : ∀ n : Fin N, HasLaw (fun ω ↦ ‖y n ω‖ ^
    2) (expMeasure P₀⁻¹) (ProbabilityTheory.cond P {ω | B ω = false})) (hindep1 : iIndepFun y
    (ProbabilityTheory.cond P {ω | B ω = true})) (hlaw1 : ∀ n : Fin N, HasLaw (fun ω ↦ ‖y n ω‖ ^ 2)
    (expMeasure P₁⁻¹) (ProbabilityTheory.cond P {ω | B ω = true})) (T : ℝ) :
    P.real {ω | edDecision P₀ P₁ T (energyStatistic (fun n ↦ y n ω)) ≠ B ω} =
      edIdealBER N P₀ P₁ T := by
  let Γ : Ω → ℝ := fun ω ↦ energyStatistic (fun n ↦ y n ω)
  have hset0 : MeasurableSet {ω | B ω = false} := hB_meas (measurableSet_singleton false)
  have hset1 : MeasurableSet {ω | B ω = true} := hB_meas (measurableSet_singleton true)
  have hlaw_Γ0 := hasLaw_energyStatistic_gammaMeasure hN hP₀ hindep0 hlaw0
  have hlaw_Γ1 := hasLaw_energyStatistic_gammaMeasure hN hP₁ hindep1 hlaw1
  let E0 := {ω | edDecision P₀ P₁ T (Γ ω) = true}; let E1 := {ω | edDecision P₀ P₁ T (Γ ω) = false}
  have hsplit : {ω | edDecision P₀ P₁ T (Γ ω) ≠ B ω} = ({ω | B ω = false} ∩ E0) ∪
      ({ω | B ω = true} ∩ E1) := by
    ext ω; simp only [E0, E1, mem_ofPred_eq, mem_union, mem_inter_iff]
    cases B ω <;> cases edDecision P₀ P₁ T (Γ ω) <;> simp
  have hdisj : Disjoint ({ω | B ω = false} ∩ E0) ({ω | B ω = true} ∩ E1) := by
    rw [Set.disjoint_iff]; intro ω ⟨h0, h1⟩; exact Bool.false_ne_true (h0.1.symm.trans h1.1)
  have hnm1 : NullMeasurableSet ({ω | B ω = true} ∩ E1) P := nullMeasurableSet_inter_cond hset1
    (hlaw_Γ1.aemeasurable.nullMeasurable ((measurable_edDecision P₀ P₁ T)
      (measurableSet_singleton false)))
  have hpart0 : P.real ({ω | B ω = false} ∩ E0) = (1 / 2) * edFalseAlarmProb N P₀ P₁ T := by
    rw [measureReal_inter_cond hset0, hB0, edFalseAlarmProb_def]; congr 1; by_cases hle : P₀ ≤ P₁
    · rw [ite_eq_left hle, show E0 = {ω | Γ ω ∈ Ioi T} from by ext ω; simp [E0,
        edDecision_of_le hle]]; exact hlaw_Γ0.measureReal_eq measurableSet_Ioi
    · rw [ite_eq_right hle, show E0 = {ω | Γ ω ∈ Iic T} from by ext ω; simp [E0,
        edDecision_of_lt (lt_of_not_ge hle)]]; exact hlaw_Γ0.measureReal_eq measurableSet_Iic
  have hpart1 : P.real ({ω | B ω = true} ∩ E1) = (1 / 2) * edMissProb N P₀ P₁ T := by
    rw [measureReal_inter_cond hset1, hB1, edMissProb_def]; congr 1; by_cases hle : P₀ ≤ P₁
    · rw [ite_eq_left hle, show E1 = {ω | Γ ω ∈ Iic T} from by ext ω; simp [E1,
        edDecision_of_le hle]]; exact hlaw_Γ1.measureReal_eq measurableSet_Iic
    · rw [ite_eq_right hle, show E1 = {ω | Γ ω ∈ Ioi T} from by ext ω; simp [E1,
        edDecision_of_lt (lt_of_not_ge hle)]]; exact hlaw_Γ1.measureReal_eq measurableSet_Ioi
  change P.real {ω | edDecision P₀ P₁ T (Γ ω) ≠ B ω} = edIdealBER N P₀ P₁ T
  rw [hsplit, measureReal_union₀ hnm1 hdisj.aedisjoint (measure_ne_top P _) (measure_ne_top P _),
    hpart0, hpart1, edIdealBER_def]; ring

/-- Global strict optimality of `edOptimalThreshold` among all real thresholds `T`. -/
theorem edIdealBER_strict_optimal {N : ℕ} (hN : 0 < N) {P₀ P₁ T : ℝ} (hP₀ : 0 < P₀)
    (hP₁ : 0 < P₁) (hne : P₀ ≠ P₁) (hTne : T ≠ edOptimalThreshold N P₀ P₁) :
    edIdealBER N P₀ P₁ (edOptimalThreshold N P₀ P₁) < edIdealBER N P₀ P₁ T := by
  suffices key : ∀ {A B : ℝ}, 0 < A → A < B → T ≠ edOptimalThreshold N A B →
      edIdealBER N A B (edOptimalThreshold N A B) < edIdealBER N A B T by
    rcases hne.lt_or_gt with hlt | hgt
    · exact key hP₀ hlt hTne
    · rw [edIdealBER_symm hne, edIdealBER_symm hne, edOptimalThreshold_symm]
      exact key hP₁ hgt (by rwa [← edOptimalThreshold_symm])
  intro A B hA hlt hTne'
  have hB : 0 < B := hA.trans hlt; let Tstar := edOptimalThreshold N A B
  have hTstar_pos : 0 < Tstar := edOptimalThreshold_pos hN hA hB
  let g : ℝ → ℝ := fun x ↦ 1 - TauCeti.regularizedGamma (N : ℝ) (x / A) +
    TauCeti.regularizedGamma (N : ℝ) (x / B)
  have hg_eq : ∀ x : ℝ, edIdealBER N A B x = g x / 2 := fun x ↦
    edIdealBER_eq_regularizedGamma hN hA hlt x
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_deriv : ∀ {x : ℝ}, 0 < x → HasDerivAt g (gammaPDFReal (N : ℝ) B⁻¹ x -
      gammaPDFReal (N : ℝ) A⁻¹ x) x := fun {x} hx ↦ (((hasDerivAt_const x 1).sub
    (hasDerivAt_regularizedGamma_div hN hA hx)).add
    (hasDerivAt_regularizedGamma_div hN hB hx)).congr_deriv (by ring)
  have hanti : StrictAntiOn g (Icc 0 Tstar) := strictAntiOn_of_deriv_neg (convex_Icc 0 Tstar)
    hg_cont.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hg_deriv hx.1).deriv]
      exact sub_neg.2 (gammaPDFReal_lt_of_lt_edOptimalThreshold hN hA hlt hx.1 hx.2)
  have hmono : StrictMonoOn g (Ici Tstar) := strictMonoOn_of_deriv_pos (convex_Ici Tstar)
    hg_cont.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hg_deriv (hTstar_pos.trans hx)).deriv]
      exact sub_pos.2 ((gammaPDFReal_lt_gammaPDFReal_iff hN hA hlt (hTstar_pos.trans hx)).2 hx)
  rw [hg_eq, hg_eq]; rcases le_or_gt T 0 with hT0 | hTpos
  · have hmem := edIdealBER_mem_Ioo hN hA hB hlt.ne hTstar_pos
    have hT_ber := edIdealBER_of_nonpos hA hB hN hT0
    rw [hg_eq] at hT_ber; linarith [hmem.2, hg_eq Tstar]
  · rcases lt_or_gt_of_ne hTne' with hlt_T | hgt_T
    · exact div_lt_div_of_pos_right (hanti ⟨hTpos.le, hlt_T.le⟩ ⟨hTstar_pos.le, le_rfl⟩ hlt_T)
        two_pos
    · exact div_lt_div_of_pos_right (hmono le_rfl hgt_T.le hgt_T) two_pos

/-- Non-strict global optimality of `edOptimalThreshold` over all `T : ℝ`. -/
theorem edIdealBER_optimal {N : ℕ} (hN : 0 < N) {P₀ P₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hne : P₀ ≠ P₁) (T : ℝ) :
    edIdealBER N P₀ P₁ (edOptimalThreshold N P₀ P₁) ≤ edIdealBER N P₀ P₁ T :=
  if hT : T = edOptimalThreshold N P₀ P₁ then hT ▸ le_rfl
  else (edIdealBER_strict_optimal hN hP₀ hP₁ hne hT).le

/-! ### Mismatched / Uncompensated STO BER, Stochastic Monotonicity, and Asymptotics -/

/-- False-alarm probability under mismatch of `m` samples from `B_adj = 1` when `B(k) = 0`. -/
def edMismatchedFalseAlarmProb (N m : ℕ) (P₀ P₁ T : ℝ) : ℝ :=
  if P₀ ≤ P₁ then (mixedEnergyLaw N m P₀ P₁).real (Ioi T)
  else (mixedEnergyLaw N m P₀ P₁).real (Iic T)
/-- Definitional unfolding of `edMismatchedFalseAlarmProb`. -/
theorem edMismatchedFalseAlarmProb_def (N m : ℕ) (P₀ P₁ T : ℝ) :
    edMismatchedFalseAlarmProb N m P₀ P₁ T =
      if P₀ ≤ P₁ then (mixedEnergyLaw N m P₀ P₁).real (Ioi T)
      else (mixedEnergyLaw N m P₀ P₁).real (Iic T) := rfl

/-- Miss probability under mismatch of `m` samples from `B_adj = 0` when `B(k) = 1`. -/
def edMismatchedMissProb (N m : ℕ) (P₀ P₁ T : ℝ) : ℝ :=
  if P₀ ≤ P₁ then (mixedEnergyLaw N m P₁ P₀).real (Iic T)
  else (mixedEnergyLaw N m P₁ P₀).real (Ioi T)
/-- Definitional unfolding of `edMismatchedMissProb`. -/
theorem edMismatchedMissProb_def (N m : ℕ) (P₀ P₁ T : ℝ) :
    edMismatchedMissProb N m P₀ P₁ T =
      if P₀ ≤ P₁ then (mixedEnergyLaw N m P₁ P₀).real (Iic T)
      else (mixedEnergyLaw N m P₁ P₀).real (Ioi T) := rfl

/-- When `P₀ ≠ P₁`, `edMismatchedMissProb N m P₀ P₁ T = edMismatchedFalseAlarmProb N m P₁ P₀ T`. -/
theorem edMismatchedMissProb_eq_falseAlarm_swap (N m : ℕ) {P₀ P₁ : ℝ} (hne : P₀ ≠ P₁) (T : ℝ) :
    edMismatchedMissProb N m P₀ P₁ T = edMismatchedFalseAlarmProb N m P₁ P₀ T := by
  rw [edMismatchedMissProb_def, edMismatchedFalseAlarmProb_def]; rcases hne.lt_or_gt with hlt | hgt
  · rw [ite_eq_left hlt.le, ite_eq_right (not_le.2 hlt)]
  · rw [ite_eq_right (not_le.2 hgt), ite_eq_left hgt.le]

/-- Conditional BER on symbol transitions (`B_adj ≠ B(k)`) under timing mismatch `m`. -/
def edMismatchedTransitionBER (N m : ℕ) (P₀ P₁ T : ℝ) : ℝ :=
  (edMismatchedFalseAlarmProb N m P₀ P₁ T + edMismatchedMissProb N m P₀ P₁ T) / 2
/-- Definitional unfolding of `edMismatchedTransitionBER`. -/
theorem edMismatchedTransitionBER_def (N m : ℕ) (P₀ P₁ T : ℝ) :
    edMismatchedTransitionBER N m P₀ P₁ T =
      (edMismatchedFalseAlarmProb N m P₀ P₁ T + edMismatchedMissProb N m P₀ P₁ T) / 2 := rfl

/-- Overall equiprobable-stream BER averaging uncorrupted (`1/2`) and transition (`1/2`) pairs. -/
def edAverageAdjacentBER (N m : ℕ) (P₀ P₁ T : ℝ) : ℝ :=
  (edIdealBER N P₀ P₁ T + edMismatchedTransitionBER N m P₀ P₁ T) / 2
/-- Definitional unfolding of `edAverageAdjacentBER`. -/
theorem edAverageAdjacentBER_def (N m : ℕ) (P₀ P₁ T : ℝ) :
    edAverageAdjacentBER N m P₀ P₁ T =
      (edIdealBER N P₀ P₁ T + edMismatchedTransitionBER N m P₀ P₁ T) / 2 := rfl

@[simp] theorem edMismatchedTransitionBER_zero (N : ℕ) (P₀ P₁ T : ℝ) :
    edMismatchedTransitionBER N 0 P₀ P₁ T = edIdealBER N P₀ P₁ T := by
  simp [edMismatchedTransitionBER_def, edIdealBER_def, edMismatchedFalseAlarmProb_def,
    edMismatchedMissProb_def, edFalseAlarmProb_def, edMissProb_def]

@[simp] theorem edAverageAdjacentBER_zero (N : ℕ) (P₀ P₁ T : ℝ) :
    edAverageAdjacentBER N 0 P₀ P₁ T = edIdealBER N P₀ P₁ T := by
  simp [edAverageAdjacentBER_def]

private lemma cdf_mixedEnergyLaw_step_anti {N m : ℕ} (hmN : m + 1 ≤ N)
    {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hle : P₀ ≤ P₁) (x : ℝ) :
    cdf (mixedEnergyLaw N (m + 1) P₀ P₁) x ≤ cdf (mixedEnergyLaw N m P₀ P₁) x := by
  have hP₁ : 0 < P₁ := hP₀.trans_le hle
  have hstep1 : ∀ y, cdf (gammaMeasure 1 P₁⁻¹) y ≤ cdf (gammaMeasure 1 P₀⁻¹) y :=
    TauCeti.Probability.cdf_gammaMeasure_le_of_rate_le one_pos (inv_pos.2 hP₁) (inv_anti₀ hP₀ hle)
  by_cases hm0 : m = 0
  · subst hm0; rcases eq_or_lt_of_le hmN with rfl | h1N
    · simpa only [Nat.zero_add, mixedEnergyLaw_zero, mixedEnergyLaw_of_le one_ne_zero le_rfl,
        Nat.cast_one] using hstep1 x
    · have hNm : 0 < N - 1 := Nat.sub_pos_of_lt h1N
      let _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hNm) (inv_pos.2 hP₀)
      let _ := isProbabilityMeasure_gammaMeasure one_pos (inv_pos.2 hP₀)
      let _ := isProbabilityMeasure_gammaMeasure one_pos (inv_pos.2 hP₁)
      rw [Nat.zero_add, mixedEnergyLaw_zero, mixedEnergyLaw_of_lt zero_lt_one h1N, Nat.cast_one,
        show gammaMeasure (N : ℝ) P₀⁻¹ = gammaMeasure ((N - 1 : ℕ) : ℝ) P₀⁻¹ ∗ gammaMeasure 1 P₀⁻¹
          by rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure (Nat.cast_pos.mpr hNm) one_pos
            (inv_pos.2 hP₀), ← Nat.cast_add_one, Nat.sub_add_cancel h1N.le]]
      exact Measure.cdf_conv_le_cdf_conv
        (Measure.cdf_le_refl (gammaMeasure ((N - 1 : ℕ) : ℝ) P₀⁻¹)) hstep1 x
  · have hm_pos := Nat.pos_of_ne_zero hm0
    have hm_lt : m < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hmN
    rcases eq_or_lt_of_le hmN with rfl | hm1N
    · let _ := isProbabilityMeasure_gammaMeasure one_pos (inv_pos.2 hP₀)
      let _ := isProbabilityMeasure_gammaMeasure one_pos (inv_pos.2 hP₁)
      let _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm_pos) (inv_pos.2 hP₁)
      rw [mixedEnergyLaw_of_le (Nat.succ_ne_zero m) le_rfl, mixedEnergyLaw_of_lt hm_pos hm_lt,
        Nat.add_sub_cancel_left, Nat.cast_one, show gammaMeasure ((m + 1 : ℕ) : ℝ) P₁⁻¹ =
          gammaMeasure 1 P₁⁻¹ ∗ gammaMeasure (m : ℝ) P₁⁻¹ by rw [
            TauCeti.Probability.gammaMeasure_conv_gammaMeasure one_pos (Nat.cast_pos.mpr hm_pos)
            (inv_pos.2 hP₁), Nat.cast_add, Nat.cast_one, add_comm]]
      exact Measure.cdf_conv_le_cdf_conv hstep1 (Measure.cdf_le_refl (gammaMeasure (m : ℝ) P₁⁻¹)) x
    · have hNm1 : 0 < N - (m + 1) := Nat.sub_pos_of_lt hm1N
      let μ₀ := gammaMeasure ((N - (m + 1) : ℕ) : ℝ) P₀⁻¹; let ν₁ := gammaMeasure 1 P₀⁻¹
      let ν₂ := gammaMeasure 1 P₁⁻¹; let ρ := gammaMeasure (m : ℝ) P₁⁻¹
      let _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hNm1) (inv_pos.2 hP₀)
      let _ := isProbabilityMeasure_gammaMeasure one_pos (inv_pos.2 hP₀)
      let _ := isProbabilityMeasure_gammaMeasure one_pos (inv_pos.2 hP₁)
      let _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm_pos) (inv_pos.2 hP₁)
      rw [mixedEnergyLaw_of_lt (Nat.succ_pos m) hm1N, mixedEnergyLaw_of_lt hm_pos hm_lt]
      have hL : gammaMeasure ((N - m : ℕ) : ℝ) P₀⁻¹ = μ₀ ∗ ν₁ := by
        dsimp [μ₀, ν₁]; rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure
          (Nat.cast_pos.mpr hNm1) one_pos (inv_pos.2 hP₀)]; congr 1
        rw [Nat.cast_sub hm_lt.le, Nat.cast_sub hm1N.le, Nat.cast_add, Nat.cast_one]; ring
      have hR : gammaMeasure ((m + 1 : ℕ) : ℝ) P₁⁻¹ = ν₂ ∗ ρ := by
        dsimp [ν₂, ρ]; rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure one_pos
          (Nat.cast_pos.mpr hm_pos) (inv_pos.2 hP₁)]; congr 1; push_cast; ring
      rw [hL, hR, ← Measure.conv_assoc μ₀ ν₂ ρ]; exact Measure.cdf_conv_le_cdf_conv
        (Measure.cdf_conv_le_cdf_conv (Measure.cdf_le_refl μ₀) hstep1) (Measure.cdf_le_refl ρ) x

private lemma cdf_mixedEnergyLaw_anti_of_le {N m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hmN : m₂ ≤ N)
    {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hle : P₀ ≤ P₁) (x : ℝ) :
    cdf (mixedEnergyLaw N m₂ P₀ P₁) x ≤ cdf (mixedEnergyLaw N m₁ P₀ P₁) x := by
  induction m₂, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (cdf_mixedEnergyLaw_step_anti hmN hP₀ hle x).trans (ih (by omega))

/-- Non-asymptotic stochastic monotonicity of false-alarm error in mismatch `m`. -/
theorem edMismatchedFalseAlarmProb_mono_of_le {N m₁ m₂ : ℕ} (hN : 0 < N) (hm : m₁ ≤ m₂)
    (hmN : m₂ ≤ N) {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (T : ℝ) :
    edMismatchedFalseAlarmProb N m₁ P₀ P₁ T ≤ edMismatchedFalseAlarmProb N m₂ P₀ P₁ T := by
  let _ : IsProbabilityMeasure (mixedEnergyLaw N m₁ P₀ P₁) :=
    isProbabilityMeasure_mixedEnergyLaw hN hP₀ hP₁
  let _ : IsProbabilityMeasure (mixedEnergyLaw N m₂ P₀ P₁) :=
    isProbabilityMeasure_mixedEnergyLaw hN hP₀ hP₁
  rw [edMismatchedFalseAlarmProb_def, edMismatchedFalseAlarmProb_def]
  by_cases hle : P₀ ≤ P₁
  · rw [ite_eq_left hle, ite_eq_left hle,
      Measure.measureReal_Ioi_eq_one_sub_cdf (ν := mixedEnergyLaw N m₁ P₀ P₁),
      Measure.measureReal_Ioi_eq_one_sub_cdf (ν := mixedEnergyLaw N m₂ P₀ P₁)]
    exact sub_le_sub_left (cdf_mixedEnergyLaw_anti_of_le hm hmN hP₀ hle T) 1
  · have hlt : P₁ < P₀ := lt_of_not_ge hle
    rw [ite_eq_right hle, ite_eq_right hle, ← cdf_eq_real, ← cdf_eq_real,
      mixedEnergyLaw_swap hN (hm.trans hmN) hP₀ hP₁, mixedEnergyLaw_swap hN hmN hP₀ hP₁]
    exact cdf_mixedEnergyLaw_anti_of_le (Nat.sub_le_sub_left hm N) (Nat.sub_le N m₁) hP₁ hlt.le T

/-- Non-asymptotic stochastic monotonicity of miss error in mismatch `m`. -/
theorem edMismatchedMissProb_mono_of_le {N m₁ m₂ : ℕ} (hN : 0 < N) (hm : m₁ ≤ m₂)
    (hmN : m₂ ≤ N) {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (T : ℝ) :
    edMismatchedMissProb N m₁ P₀ P₁ T ≤ edMismatchedMissProb N m₂ P₀ P₁ T := by
  by_cases hne : P₀ = P₁
  · subst hne; simp [edMismatchedMissProb_def, mixedEnergyLaw_self N _ hP₀]
  · rw [edMismatchedMissProb_eq_falseAlarm_swap N m₁ hne,
      edMismatchedMissProb_eq_falseAlarm_swap N m₂ hne]
    exact edMismatchedFalseAlarmProb_mono_of_le hN hm hmN hP₁ hP₀ T

/-- Non-asymptotic stochastic monotonicity of transition BER in mismatch `m`. -/
theorem edMismatchedTransitionBER_mono_of_le {N m₁ m₂ : ℕ} (hN : 0 < N) (hm : m₁ ≤ m₂)
    (hmN : m₂ ≤ N) {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (T : ℝ) :
    edMismatchedTransitionBER N m₁ P₀ P₁ T ≤ edMismatchedTransitionBER N m₂ P₀ P₁ T := by
  rw [edMismatchedTransitionBER_def, edMismatchedTransitionBER_def]
  exact div_le_div_of_nonneg_right (add_le_add (edMismatchedFalseAlarmProb_mono_of_le hN hm hmN hP₀
    hP₁ T) (edMismatchedMissProb_mono_of_le hN hm hmN hP₀ hP₁ T)) two_pos.le

/-- Non-asymptotic monotonicity of equiprobable BER in mismatch `m`. -/
theorem edAverageAdjacentBER_mono_of_le {N m₁ m₂ : ℕ} (hN : 0 < N) (hm : m₁ ≤ m₂)
    (hmN : m₂ ≤ N) {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (T : ℝ) :
    edAverageAdjacentBER N m₁ P₀ P₁ T ≤ edAverageAdjacentBER N m₂ P₀ P₁ T := by
  rw [edAverageAdjacentBER_def, edAverageAdjacentBER_def]
  exact div_le_div_of_nonneg_right
    (add_le_add_right (edMismatchedTransitionBER_mono_of_le hN hm hmN hP₀ hP₁ T) _) two_pos.le

/-- Any residual timing mismatch `m ≤ N` degrades BER relative to ideal / exact STO compensation. -/
theorem edIdealBER_le_edAverageAdjacentBER {N m : ℕ} (hN : 0 < N) (hmN : m ≤ N) {P₀ P₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (T : ℝ) :
    edIdealBER N P₀ P₁ T ≤ edAverageAdjacentBER N m P₀ P₁ T := by
  simpa only [edAverageAdjacentBER_zero] using
    edAverageAdjacentBER_mono_of_le hN (Nat.zero_le m) hmN hP₀ hP₁ T

/-- General `N → ∞` vanishing BER theorem for thresholds strictly separated inside `(P₀, P₁)`. -/
theorem tendsto_edIdealBER_atTop_of_separated {P₀ P₁ a b : ℝ} (hP₀ : 0 < P₀) (hlt : P₀ < P₁)
    (ha : P₀ < a) (hb : b < P₁) {T : ℕ → ℝ}
    (hT_lo : ∀ᶠ N : ℕ in atTop, (N : ℝ) * a ≤ T N)
    (hT_hi : ∀ᶠ N : ℕ in atTop, T N ≤ (N : ℝ) * b) :
    Tendsto (fun N : ℕ ↦ edIdealBER N P₀ P₁ (T N)) atTop (𝓝 0) := by
  have hP₁ : 0 < P₁ := hP₀.trans hlt
  have hfa : Tendsto (fun N : ℕ ↦ edFalseAlarmProb N P₀ P₁ (T N)) atTop (𝓝 0) := by
    simp only [edFalseAlarmProb_def, ite_eq_left hlt.le]
    refine tendsto_chebyshev_tail_zero (P₀ ^ 2) (sub_pos.2 ha) ?_
    filter_upwards [hT_lo, eventually_gt_atTop 0] with N hlo hNpos
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hmean : (gammaMeasure (N : ℝ) P₀⁻¹)[id] = (N : ℝ) * P₀ := by
      simpa [div_inv_eq_mul] using TauCeti.Probability.integral_id_gammaMeasure hN0 (inv_pos.2 hP₀)
    have hvar : Var[id; gammaMeasure (N : ℝ) P₀⁻¹] = (N : ℝ) * P₀ ^ 2 := by
      simpa [inv_pow, div_inv_eq_mul] using
        TauCeti.Probability.variance_id_gammaMeasure hN0 (inv_pos.2 hP₀)
    refine ⟨isProbabilityMeasure_gammaMeasure hN0 (inv_pos.2 hP₀),
      TauCeti.Probability.memLp_id_gammaMeasure hN0 (inv_pos.2 hP₀), hvar.le, fun x (hx : T N < x) ↦
        by simp only [mem_ofPred_eq, hmean]; exact (by linarith : (N : ℝ) * (a - P₀) ≤ x -
          (N : ℝ) * P₀).trans (le_abs_self _)⟩
  have hms : Tendsto (fun N : ℕ ↦ edMissProb N P₀ P₁ (T N)) atTop (𝓝 0) := by
    simp only [edMissProb_def, ite_eq_left hlt.le]
    refine tendsto_chebyshev_tail_zero (P₁ ^ 2) (sub_pos.2 hb) ?_
    filter_upwards [hT_hi, eventually_gt_atTop 0] with N hhi hNpos
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hmean : (gammaMeasure (N : ℝ) P₁⁻¹)[id] = (N : ℝ) * P₁ := by
      simpa [div_inv_eq_mul] using TauCeti.Probability.integral_id_gammaMeasure hN0 (inv_pos.2 hP₁)
    have hvar : Var[id; gammaMeasure (N : ℝ) P₁⁻¹] = (N : ℝ) * P₁ ^ 2 := by
      simpa [inv_pow, div_inv_eq_mul] using
        TauCeti.Probability.variance_id_gammaMeasure hN0 (inv_pos.2 hP₁)
    refine ⟨isProbabilityMeasure_gammaMeasure hN0 (inv_pos.2 hP₁),
      TauCeti.Probability.memLp_id_gammaMeasure hN0 (inv_pos.2 hP₁), hvar.le, fun x (hx : x ≤ T N) ↦
        by simp only [mem_ofPred_eq, hmean]; exact (by linarith : (N : ℝ) * (P₁ - b) ≤ -(x -
          (N : ℝ) * P₁)).trans (neg_le_abs _)⟩
  simpa only [edIdealBER_def, add_zero, zero_div] using (hfa.add hms).div_const 2

/-- Under ideal or exact STO compensation with `edThreshold`, BER vanishes as `N → ∞`. -/
theorem tendsto_edIdealBER_edThreshold_atTop {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hlt : P₀ < P₁) :
    Tendsto (fun N : ℕ ↦ edIdealBER N P₀ P₁ (edThreshold N P₀ P₁)) atTop (𝓝 0) := by
  have hP₁ : 0 < P₁ := hP₀.trans hlt
  have hlim := tendsto_edThreshold_div_atTop hP₀ hP₁ hlt.ne
  let H : ℝ := 2 * P₀ * P₁ / (P₀ + P₁)
  have hH_lo : P₀ < H := (lt_div_iff₀ (add_pos hP₀ hP₁)).2 (by nlinarith)
  have hH_hi : H < P₁ := (div_lt_iff₀ (add_pos hP₀ hP₁)).2 (by nlinarith)
  refine tendsto_edIdealBER_atTop_of_separated hP₀ hlt (a := (P₀ + H) / 2) (b := (H + P₁) / 2)
    (by linarith) (by linarith) ?_ ?_
  · filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : (P₀ + H) / 2 < H)),
      eventually_gt_atTop 0] with N hltN hNpos
    linarith [(le_div_iff₀ (Nat.cast_pos.mpr hNpos)).1 hltN.le]
  · filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : H < (H + P₁) / 2)),
      eventually_gt_atTop 0] with N hgtN hNpos
    linarith [(div_le_iff₀ (Nat.cast_pos.mpr hNpos)).1 hgtN.le]

/-- Under ideal or exact STO compensation with `edOptimalThreshold`, BER vanishes as `N → ∞`. -/
theorem tendsto_edIdealBER_edOptimalThreshold_atTop {P₀ P₁ : ℝ} (hP₀ : 0 < P₀) (hlt : P₀ < P₁) :
    Tendsto (fun N : ℕ ↦ edIdealBER N P₀ P₁ (edOptimalThreshold N P₀ P₁)) atTop (𝓝 0) := by
  have hmem := edOptimalThreshold_mem_Ioo one_pos hP₀ hlt
  have hopt_eq : ∀ N : ℕ, edOptimalThreshold N P₀ P₁ = (N : ℝ) * edOptimalThreshold 1 P₀ P₁ :=
    fun N ↦ by rw [edOptimalThreshold_of_ne hlt.ne, edOptimalThreshold_of_ne hlt.ne,
      Nat.cast_one, one_mul]; ring
  refine tendsto_edIdealBER_atTop_of_separated hP₀ hlt (by simpa using hmem.1)
    (by simpa using hmem.2) ?_ ?_ <;> filter_upwards with N <;> rw [hopt_eq N]

/-- Uncompensated STO false-alarm concentration on `B(k) = 0, B_adj = 1` transitions: when
`m N / N ≥ α` eventually and `T N ≤ N * b` for `b < P₀ + α * (P₁ - P₀)`, the false-alarm
probability tends to `1`. -/
theorem tendsto_edMismatchedFalseAlarmProb_one_atTop {P₀ P₁ α b : ℝ} (hP₀ : 0 < P₀)
    (hlt : P₀ < P₁) (hb : b < P₀ + α * (P₁ - P₀))
    {m : ℕ → ℕ} (hm_le : ∀ N, m N ≤ N) (hm_lo : ∀ᶠ N : ℕ in atTop, α * (N : ℝ) ≤ (m N : ℝ))
    {T : ℕ → ℝ} (hT_hi : ∀ᶠ N : ℕ in atTop, T N ≤ (N : ℝ) * b) :
    Tendsto (fun N : ℕ ↦ edMismatchedFalseAlarmProb N (m N) P₀ P₁ (T N)) atTop (𝓝 1) := by
  have hP₁ : 0 < P₁ := hP₀.trans hlt; let δ := P₀ + α * (P₁ - P₀) - b
  have hcompl_zero : Tendsto (fun N : ℕ ↦ (mixedEnergyLaw N (m N) P₀ P₁).real (Iic (T N)))
      atTop (𝓝 0) := by
    refine tendsto_chebyshev_tail_zero (P₁ ^ 2) (sub_pos.2 hb) ?_
    filter_upwards [hm_lo, hT_hi, eventually_gt_atTop 0] with N hmα hTN hNpos
    have hmean := integral_id_mixedEnergyLaw hNpos (hm_le N) hP₀ hP₁
    have hvar := variance_id_mixedEnergyLaw hNpos (hm_le N) hP₀ hP₁
    have hmean_ge : (N : ℝ) * (P₀ + α * (P₁ - P₀)) ≤ (mixedEnergyLaw N (m N) P₀ P₁)[id] := by
      change (N : ℝ) * (P₀ + α * (P₁ - P₀)) ≤ ∫ x, x ∂(mixedEnergyLaw N (m N) P₀ P₁)
      rw [hmean, Nat.cast_sub (hm_le N)]; nlinarith [sub_pos.2 hlt]
    have hvar_le : Var[id; mixedEnergyLaw N (m N) P₀ P₁] ≤ (N : ℝ) * P₁ ^ 2 := by
      rw [hvar, Nat.cast_sub (hm_le N)]
      have hm_nn : (0 : ℝ) ≤ (m N : ℝ) := Nat.cast_nonneg _
      have hdiff_nn : (0 : ℝ) ≤ (N : ℝ) - (m N : ℝ) := sub_nonneg.2 (Nat.cast_le.mpr (hm_le N))
      have hPsq : P₀ ^ 2 ≤ P₁ ^ 2 := sq_le_sq' (by linarith) hlt.le; nlinarith
    have hδ_eq : (N : ℝ) * δ = (N : ℝ) * (P₀ + α * (P₁ - P₀)) - (N : ℝ) * b := by dsimp [δ]; ring
    refine ⟨isProbabilityMeasure_mixedEnergyLaw hNpos hP₀ hP₁,
      memLp_id_mixedEnergyLaw hNpos (hm_le N) hP₀ hP₁, hvar_le, fun x (hx : x ≤ T N) ↦ by
        simp only [mem_ofPred_eq]; exact (by linarith : (N : ℝ) * δ ≤
          -(x - (mixedEnergyLaw N (m N) P₀ P₁)[id])).trans (neg_le_abs _)⟩
  have hsub1 : Tendsto (fun N : ℕ ↦ 1 - (mixedEnergyLaw N (m N) P₀ P₁).real (Iic (T N)))
      atTop (𝓝 1) := by simpa only [sub_zero] using tendsto_const_nhds.sub hcompl_zero
  refine hsub1.congr' ?_; filter_upwards [eventually_gt_atTop 0] with N hNpos
  let _ := isProbabilityMeasure_mixedEnergyLaw hNpos hP₀ hP₁ (m := m N)
  rw [edMismatchedFalseAlarmProb_def, ite_eq_left hlt.le,
    Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_eq_real]

/-- Severe uncompensated STO BER floor with `edThreshold`: when `m N / N ≥ α > 1 / 2`, the
equiprobable average BER stays strictly above `1 / 4 - δ` for every `δ > 0` and large `N`. -/
theorem eventually_edAverageAdjacentBER_ge_atTop {P₀ P₁ α δ : ℝ} (hP₀ : 0 < P₀)
    (hlt : P₀ < P₁) (hα : 1 / 2 < α) (hδ : 0 < δ) {m : ℕ → ℕ} (hm_le : ∀ N, m N ≤ N)
    (hm_lo : ∀ᶠ N : ℕ in atTop, α * (N : ℝ) ≤ (m N : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      1 / 4 - δ < edAverageAdjacentBER N (m N) P₀ P₁ (edThreshold N P₀ P₁) := by
  have hP₁ : 0 < P₁ := hP₀.trans hlt; have hlim := tendsto_edThreshold_div_atTop hP₀ hP₁ hlt.ne
  let H : ℝ := 2 * P₀ * P₁ / (P₀ + P₁)
  have hH_mid : H < (P₀ + P₁) / 2 := (div_lt_div_iff₀ (add_pos hP₀ hP₁) two_pos).2
    (by nlinarith [sq_pos_of_pos (sub_pos.2 hlt)])
  let b := (H + (P₀ + P₁) / 2) / 2
  have hb_lt : b < P₀ + α * (P₁ - P₀) := by dsimp [b]; nlinarith [sub_pos.2 hlt]
  have hT_hi : ∀ᶠ N : ℕ in atTop, edThreshold N P₀ P₁ ≤ (N : ℝ) * b := by
    filter_upwards [hlim.eventually (gt_mem_nhds (by dsimp [b]; linarith : H < b)),
      eventually_gt_atTop 0] with N hgt hNpos
    linarith [(div_le_iff₀ (Nat.cast_pos.mpr hNpos)).1 hgt.le]
  have hfa := tendsto_edMismatchedFalseAlarmProb_one_atTop hP₀ hlt hb_lt hm_le hm_lo hT_hi
  filter_upwards [hfa.eventually (lt_mem_nhds (by linarith : 1 - 4 * δ < 1)),
    eventually_gt_atTop 0] with N hfa_gt hNpos
  let _ := isProbabilityMeasure_mixedEnergyLaw hNpos hP₁ hP₀ (m := m N)
  let _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hNpos) (inv_pos.2 hP₀)
  let _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hNpos) (inv_pos.2 hP₁)
  have hideal_nn : 0 ≤ edIdealBER N P₀ P₁ (edThreshold N P₀ P₁) := by
    rw [edIdealBER_def, edFalseAlarmProb_def, edMissProb_def, ite_eq_left hlt.le,
      ite_eq_left hlt.le]; exact div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)
        two_pos.le
  have hms_nn : 0 ≤ edMismatchedMissProb N (m N) P₀ P₁ (edThreshold N P₀ P₁) := by
    rw [edMismatchedMissProb_def, ite_eq_left hlt.le]; exact measureReal_nonneg
  rw [edAverageAdjacentBER_def, edMismatchedTransitionBER_def]; linarith

/-- Fixed-`N` high-contrast (`P₀ → 0⁺`) vanishing BER under ideal/compensated detection with
`edThreshold`. -/
theorem tendsto_edIdealBER_edThreshold_nhdsGT_zero {N : ℕ} (hN : 0 < N) {P₁ : ℝ} (hP₁ : 0 < P₁) :
    Tendsto (fun P₀ ↦ edIdealBER N P₀ P₁ (edThreshold N P₀ P₁)) (𝓝[>] 0) (𝓝 0) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc_lim : Tendsto (fun P₀ : ℝ ↦ 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀))) (𝓝[>] 0)
      (𝓝 (2 / (N : ℝ))) := by simpa [hP₁.ne', mul_div_mul_right _ _ hP₁.ne'] using
    (by fun_prop (disch := positivity) : ContinuousWithinAt
      (fun P₀ : ℝ ↦ 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀))) (Ioi 0) 0).tendsto
  have hlog_top : Tendsto (fun P₀ : ℝ ↦ Real.log (P₁ / P₀)) (𝓝[>] 0) atTop :=
    (Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop hP₁ tendsto_inv_nhdsGT_zero)).congr
      fun _ ↦ by simp [div_eq_mul_inv]
  have hT_div_P₀ : Tendsto (fun P₀ : ℝ ↦ edThreshold N P₀ P₁ / P₀) (𝓝[>] 0) atTop := by
    have hfac1 : Tendsto (fun P₀ : ℝ ↦ (N : ℝ) * P₁ / (P₀ + P₁)) (𝓝[>] 0) (𝓝 (N : ℝ)) := by
      simpa [hP₁.ne'] using (by fun_prop (disch := positivity) : ContinuousWithinAt
        (fun P₀ : ℝ ↦ (N : ℝ) * P₁ / (P₀ + P₁)) (Ioi 0) 0).tendsto
    have hrad := tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one)
      (hc_lim.pos_mul_atTop (div_pos two_pos hN0) hlog_top)
    have hsqrt : Tendsto (fun P₀ : ℝ ↦
        1 + Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀)))
        (𝓝[>] 0) atTop := tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one)
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hrad).congr
        fun x ↦ by simp [Real.sqrt_eq_rpow])
    refine (hfac1.pos_mul_atTop hN0 hsqrt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with P₀ hP₀; rw [edThreshold_def]; field_simp [hP₀.ne']
  have hT_div_P₁ : Tendsto (fun P₀ : ℝ ↦ edThreshold N P₀ P₁ / P₁) (𝓝[>] 0) (𝓝 0) := by
    have hsq_log : Tendsto (fun P₀ : ℝ ↦ P₀ ^ 2 * Real.log (P₁ / P₀)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun P₀ : ℝ ↦ P₀ ^ 2 * Real.log P₁) (𝓝[>] 0) (𝓝 0) := by
        simpa using (by fun_prop : ContinuousWithinAt
          (fun P₀ : ℝ ↦ P₀ ^ 2 * Real.log P₁) (Ioi 0) 0).tendsto
      refine (by simpa only [sub_zero] using h1.sub (tendsto_log_mul_rpow_nhdsGT_zero two_pos) :
        Tendsto (fun P₀ : ℝ ↦ P₀ ^ 2 * Real.log P₁ - Real.log P₀ * P₀ ^ (2 : ℝ)) (𝓝[>] 0)
          (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with P₀ (hP₀ : 0 < P₀)
      rw [Real.log_div hP₁.ne' hP₀.ne', Real.rpow_two]; ring
    have hlim_sq : Tendsto (fun P₀ : ℝ ↦
        (P₀ * Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀))) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hP₀2 : Tendsto (fun P₀ : ℝ ↦ P₀ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using (by fun_prop : ContinuousWithinAt (fun P₀ : ℝ ↦ P₀ ^ 2) (Ioi 0) 0).tendsto
      refine (by simpa only [add_zero, mul_zero] using hP₀2.add (hc_lim.mul hsq_log) :
        Tendsto (fun P₀ : ℝ ↦ P₀ ^ 2 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) *
          (P₀ ^ 2 * Real.log (P₁ / P₀))) (𝓝[>] 0) (𝓝 0)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hP₁] with P₀ hP₀
      rw [mul_pow, Real.sq_sqrt (zero_le_one.trans
        (one_lt_edThreshold_radicand hN hP₀.1 hP₁ hP₀.2.ne).le)]; ring
    have hP_sqrt : Tendsto (fun P₀ : ℝ ↦
        P₀ * Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀)))
        (𝓝[>] 0) (𝓝 0) := by
      refine (by simpa only [Real.sqrt_zero] using hlim_sq.sqrt : Tendsto (fun P₀ : ℝ ↦ Real.sqrt
        ((P₀ * Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) * Real.log (P₁ / P₀))) ^ 2))
        (𝓝[>] 0) (𝓝 0)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hP₁] with P₀ hP₀
      exact Real.sqrt_sq (mul_nonneg hP₀.1.le (Real.sqrt_nonneg _))
    have hsum : Tendsto (fun P₀ : ℝ ↦ P₀ + P₀ * Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) *
        (P₁ - P₀)) * Real.log (P₁ / P₀))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [add_zero, id_eq] using continuousWithinAt_id.tendsto.add hP_sqrt
    have hfac : Tendsto (fun P₀ : ℝ ↦ (N : ℝ) / (P₀ + P₁)) (𝓝[>] 0) (𝓝 ((N : ℝ) / P₁)) := by
      simpa using (by fun_prop (disch := positivity) : ContinuousWithinAt
        (fun P₀ : ℝ ↦ (N : ℝ) / (P₀ + P₁)) (Ioi 0) 0).tendsto
    refine (by simpa only [mul_zero] using hfac.mul hsum : Tendsto (fun P₀ : ℝ ↦ (N : ℝ) /
      (P₀ + P₁) * (P₀ + P₀ * Real.sqrt (1 + 2 * (P₀ + P₁) / ((N : ℝ) * (P₁ - P₀)) *
        Real.log (P₁ / P₀)))) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with P₀ _; rw [edThreshold_def]; field_simp [hP₁.ne']
  have hfa : Tendsto (fun P₀ : ℝ ↦ 1 - TauCeti.regularizedGamma (N : ℝ) (edThreshold N P₀ P₁ / P₀))
      (𝓝[>] 0) (𝓝 0) := by simpa only [Function.comp_def, sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub ((TauCeti.tendsto_regularizedGamma_atTop hN0).comp
      hT_div_P₀)
  have hms : Tendsto (fun P₀ : ℝ ↦ TauCeti.regularizedGamma (N : ℝ) (edThreshold N P₀ P₁ / P₁))
      (𝓝[>] 0) (𝓝 0) := by simpa only [Function.comp_def,
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl] using
    (TauCeti.continuous_regularizedGamma (N : ℝ)).continuousAt.tendsto.comp hT_div_P₁
  refine (by simpa only [add_zero, zero_div] using (hfa.add hms).div_const 2 : Tendsto (fun P₀ : ℝ ↦
    (1 - TauCeti.regularizedGamma (N : ℝ) (edThreshold N P₀ P₁ / P₀) +
      TauCeti.regularizedGamma (N : ℝ) (edThreshold N P₀ P₁ / P₁)) / 2) (𝓝[>] 0) (𝓝 0)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hP₁] with P₀ hP₀
  exact (edIdealBER_eq_regularizedGamma hN hP₀.1 hP₀.2 _).symm

/-! ### Numerical Benchmark Witness -/

/-- Joint intended-domain inhabitation and numerical benchmark witness at `N = 50, 100`. -/
theorem sectionIV_benchmark_witness :
    let h : ℂ := 1; let ζ : ℂ := 1; let g : ℂ := 1; let σsSq : ℝ := 1; let σwSq : ℝ := 1
    let P₀ : ℝ := ‖h‖ ^ 2 * σsSq + σwSq; let P₁ : ℝ := ‖h + ζ * g‖ ^ 2 * σsSq + σwSq
    (P₀ = 2 ∧ P₁ = 5 ∧ 0 < P₀ ∧ P₀ < P₁) ∧
      ((50 : ℝ) * P₀ < edThreshold 50 P₀ P₁ ∧ edThreshold 50 P₀ P₁ < (50 : ℝ) * P₁) ∧
      ((100 : ℝ) * P₀ < edThreshold 100 P₀ P₁ ∧ edThreshold 100 P₀ P₁ < (100 : ℝ) * P₁) ∧
      edIdealBER 50 P₀ P₁ (edOptimalThreshold 50 P₀ P₁) ≤ edIdealBER 50 P₀ P₁
        (edThreshold 50 P₀ P₁) ∧ edIdealBER 50 P₀ P₁ (edThreshold 50 P₀ P₁) ∈ Ioo 0 (1 / 2) ∧
      edIdealBER 50 P₀ P₁ (edThreshold 50 P₀ P₁) ≤ edAverageAdjacentBER 50 10 P₀ P₁
        (edThreshold 50 P₀ P₁) ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (y : Fin 50 → Ω → ℂ), IsProbabilityMeasure P ∧ iIndepFun y P ∧ (∀ n : Fin 50,
          HasLaw (fun ω ↦ ‖y n ω‖ ^ 2) (expMeasure P₀⁻¹) P) ∧ HasLaw (fun ω ↦ energyStatistic
          (fun n ↦ y n ω)) (gammaMeasure 50 P₀⁻¹) P ∧ ∫ ω, energyStatistic (fun n ↦ y n ω) ∂P =
          100 ∧ Var[fun ω ↦ energyStatistic (fun n ↦ y n ω); P] = 200 := by
  intro h ζ g σsSq σwSq P₀ P₁
  have hP₀ : P₀ = 2 := by dsimp [P₀, h, σsSq, σwSq]; norm_num
  have hP₁ : P₁ = 5 := by dsimp [P₁, h, ζ, g, σsSq, σwSq]; norm_num
  have hP₀_pos : 0 < P₀ := by linarith
  have hP_lt : P₀ < P₁ := by linarith
  have hlog := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 2) (by norm_num)
  have hT50_hi : edThreshold 50 P₀ P₁ < (50 : ℝ) * P₁ := by
    rw [show (50 : ℝ) * P₁ = ((50 : ℕ) : ℝ) * P₁ by norm_num,
      edThreshold_lt_mul_iff (by norm_num) hP₀_pos hP_lt, hP₀, hP₁]; norm_num; linarith
  have hT100_hi : edThreshold 100 P₀ P₁ < (100 : ℝ) * P₁ := by
    rw [show (100 : ℝ) * P₁ = ((100 : ℕ) : ℝ) * P₁ by norm_num,
      edThreshold_lt_mul_iff (by norm_num) hP₀_pos hP_lt, hP₀, hP₁]; norm_num; linarith
  refine ⟨⟨hP₀, hP₁, hP₀_pos, hP_lt⟩, ⟨mul_lt_edThreshold (by norm_num) hP₀_pos hP_lt, hT50_hi⟩,
    ⟨mul_lt_edThreshold (by norm_num) hP₀_pos hP_lt, hT100_hi⟩, edIdealBER_optimal (by norm_num)
    hP₀_pos (by linarith) hP_lt.ne _, edIdealBER_mem_Ioo (by norm_num) hP₀_pos (by linarith)
    hP_lt.ne (edThreshold_pos (by norm_num) hP₀_pos (by linarith)),
    edIdealBER_le_edAverageAdjacentBER (by norm_num) (by norm_num) hP₀_pos (by linarith) _, ?_⟩
  let Ω := Fin 50 → ℝ; let P : Measure Ω := Measure.pi (fun _ : Fin 50 ↦ expMeasure P₀⁻¹)
  let y : Fin 50 → Ω → ℂ := fun n ω ↦ ((Real.sqrt (max (ω n) 0) : ℝ) : ℂ)
  let _ := isProbabilityMeasure_expMeasure (inv_pos.2 hP₀_pos)
  have hindep_y : iIndepFun y P := (ProbabilityTheory.iIndepFun_pi fun _ ↦
    measurable_id.aemeasurable).comp (fun _ r ↦ ((Real.sqrt (max r 0) : ℝ) : ℂ))
    (fun _ ↦ by fun_prop)
  have hlaw_y : ∀ n : Fin 50, HasLaw (fun ω ↦ ‖y n ω‖ ^ 2) (expMeasure P₀⁻¹) P := fun n ↦ by
    have hc := (MeasureTheory.measurePreserving_eval (fun _ : Fin 50 ↦ expMeasure P₀⁻¹) n).hasLaw
    exact hc.congr <| by
      filter_upwards [(hc.ae_iff (measurableSet_Ioi (a := (0 : ℝ))).mem).2
        (TauCeti.Probability.ae_pos_expMeasure P₀⁻¹)] with ω hω
      simp [y, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), max_eq_left hω.le,
        Real.sq_sqrt hω.le]
  exact ⟨Ω, inferInstance, P, y, inferInstance, hindep_y, hlaw_y,
    by simpa using hasLaw_energyStatistic_gammaMeasure (by norm_num) hP₀_pos hindep_y hlaw_y,
    by rw [integral_energyStatistic_eq (by norm_num) hP₀_pos hindep_y hlaw_y, hP₀]; norm_num,
    by rw [variance_energyStatistic_eq (by norm_num) hP₀_pos hindep_y hlaw_y, hP₀]; norm_num⟩

/-! ### End-to-End AmBC Pipeline Integration and Full Benchmark -/

private lemma measurable_argmaxNatOn {α : Type*} [MeasurableSpace α] (S : Finset ℕ)
    {f : α → ℕ → ℝ} (hf : ∀ n ∈ S, Measurable (fun a ↦ f a n)) :
    Measurable (fun a ↦ argmaxNatOn S (f a)) := by
  by_cases hS : S.Nonempty
  · refine measurable_to_countable' fun m ↦ ?_
    by_cases hm : m ∈ S
    · have hpre : (fun a ↦ argmaxNatOn S (f a)) ⁻¹' {m} =
          (⋂ k ∈ S, {a | f a k ≤ f a m}) ∩ ⋂ k ∈ S.filter (· < m), {a | f a k < f a m} := by
        ext a; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter,
          mem_ofPred_eq, Finset.mem_filter]
        have harg : argmaxNatOn S (f a) ∈ S.filter (fun n ↦ f a n = S.sup' hS (f a)) := by
          rw [argmaxNatOn_def, dite_eq_left hS]; exact Finset.min'_mem _ _
        refine ⟨fun heq ↦ ⟨fun k hk ↦ heq ▸ le_apply_argmaxNatOn hS (f a) hk, fun k ⟨hkS, _⟩ ↦
          lt_of_le_of_ne (heq ▸ le_apply_argmaxNatOn hS (f a) hkS) fun hk ↦ by
            have hle : argmaxNatOn S (f a) ≤ k := by
              rw [argmaxNatOn_def, dite_eq_left hS]
              exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨hkS, hk.trans (heq ▸
                (Finset.mem_filter.mp harg).2)⟩)
            omega⟩, fun ⟨hmax, hlt⟩ ↦ ?_⟩
        have hsup := le_antisymm (Finset.le_sup' (f a) hm) (Finset.sup'_le hS (f a) hmax)
        have hle_m : argmaxNatOn S (f a) ≤ m := by
          rw [argmaxNatOn_def, dite_eq_left hS]
          exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨hm, hsup⟩)
        refine le_antisymm hle_m ?_; by_contra hlt_m; push Not at hlt_m
        linarith [hlt _ ⟨argmaxNatOn_mem hS (f a), hlt_m⟩, Finset.le_sup' (f a) hm,
          (Finset.mem_filter.mp harg).2]
      rw [hpre]; exact (MeasurableSet.biInter S.countable_toSet fun k hk ↦ measurableSet_le
        (hf k hk) (hf m hm)).inter (MeasurableSet.biInter (S.filter (· < m)).countable_toSet
        fun k hk ↦ measurableSet_lt (hf k (Finset.mem_filter.mp hk).1) (hf m hm))
    · convert MeasurableSet.empty; exact eq_empty_of_forall_notMem fun a
        (ha : argmaxNatOn S (f a) = m) ↦ hm (ha ▸ argmaxNatOn_mem hS (f a))
  · rw [show (fun a ↦ argmaxNatOn S (f a)) = fun _ ↦ 0 from funext fun a ↦ by
      rw [argmaxNatOn_def, dite_eq_right hS]]; exact measurable_const

private lemma measurable_mle (L Np : ℕ) :
    Measurable (paperMLEEstimator (L := L) (Np := Np)) ∧
      Measurable (fullMLEEstimator (L := L) (Np := Np)) :=
  have hp : ∀ n₀ : ℕ, Measurable (fun Y : Fin L → Fin Np → ℂ ↦ profileLogLikelihood Y n₀) :=
    fun n₀ ↦ by simp only [profileLogLikelihood_apply, varianceMLE1_apply, varianceMLE2_apply,
      preTransitionEnergy_apply, postTransitionEnergy_apply]; fun_prop
  ⟨(measurable_of_countable _).comp (measurable_argmaxNatOn _ fun n₀ _ ↦ hp n₀),
    (measurable_of_countable _).comp (measurable_argmaxNatOn _ fun n₀ _ ↦ hp n₀)⟩

private lemma aemeasurable_compensated_energy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (ch : AmBCChannel) (b : Bool) (k τ : ℤ) {sData wData : ℤ → Ω → ℂ}
    (hs : ∀ m, AEMeasurable (sData m) P) (hw : ∀ m, AEMeasurable (wData m) P)
    {τHat : Ω → ℤ} (hτHat : AEMeasurable τHat P) : AEMeasurable (fun ω ↦ energyStatistic
      (signalWindow (stoCompensate (stoShiftedStream (fun m ↦ idealReceivedSample ch.h ch.ζ ch.g b
        (sData m ω) (wData m ω)) τ) (τHat ω)) k : Fin N → ℂ)) P := by
  have hΦ : Measurable (fun p : (ℤ → ℂ) × (ℤ → ℂ) × ℤ ↦ ∑ n : Fin N, ‖idealReceivedSample ch.h
      ch.ζ ch.g b (p.1 (edWindowIndex N k n - p.2.2 + τ))
      (p.2.1 (edWindowIndex N k n - p.2.2 + τ))‖ ^ 2) := Finset.measurable_sum _ fun n _ ↦ by
    have hev : Measurable (fun q : (ℤ → ℂ) × ℤ ↦ q.1 (edWindowIndex N k n - q.2 + τ)) :=
      measurable_from_prod_countable_left fun z ↦ measurable_pi_apply (edWindowIndex N k n - z + τ)
    exact ((measurable_idealReceivedSample ch.h ch.ζ ch.g b).comp ((hev.comp (measurable_fst.prodMk
      (measurable_snd.comp measurable_snd))).prodMk (hev.comp ((measurable_fst.comp
      measurable_snd).prodMk (measurable_snd.comp measurable_snd))))).norm.pow_const 2
  simpa only [Function.comp_def, energyStatistic_def, signalWindow_apply, stoCompensate_apply,
    stoShiftedStream_apply] using hΦ.comp_aemeasurable ((aemeasurable_pi_iff.2 hs).prodMk
      ((aemeasurable_pi_iff.2 hw).prodMk hτHat))

private lemma tendsto_measureReal_of_ae_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Set Ω} {As : ℕ → Set Ω} (hA : NullMeasurableSet A P) (hAs : ∀ L,
    NullMeasurableSet (As L) P) (hlim : ∀ᵐ ω ∂P, ∀ᶠ L in atTop, ω ∈ As L ↔ ω ∈ A) :
    Tendsto (fun L ↦ P.real (As L)) atTop (𝓝 (P.real A)) := by
  obtain ⟨A', hA'_m, hA'_ae⟩ := hA; choose As' hAs'_m hAs'_ae using hAs
  have hlim' : ∀ᵐ ω ∂P, ∀ᶠ L in atTop, ω ∈ As' L ↔ ω ∈ A' := by
    filter_upwards [hlim, ae_all_iff.mpr hAs'_ae, hA'_ae] with ω hω hωs hωA
    filter_upwards [hω] with L hL; exact (hωs L).symm.trans (hL.trans hωA)
  simpa only [measureReal_def, measure_congr hA'_ae] using ((ENNReal.tendsto_toReal (measure_ne_top
    P A')).comp (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (atTop : Filter ℕ)
    hA'_m hAs'_m hlim')).congr' (Eventually.of_forall fun L ↦ by simp [measure_congr
      (hAs'_ae L).symm])

/-- Squared modulus of an ideal `AmBCChannel` sample follows `expMeasure (ch.power b)⁻¹`. -/
theorem hasLaw_norm_sq_idealReceivedSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : AmBCChannel) (hs0 : 0 ≤ ch.σsSq) (hw0 : 0 < ch.σwSq) (b : Bool) {s w : Ω → ℂ}
    (hsw : IndepFun s w P) (hs : HasLaw s (circularComplexGaussian ch.σsSq) P)
    (hw : HasLaw w (circularComplexGaussian ch.σwSq) P) : HasLaw (fun ω ↦ ‖idealReceivedSample
    ch.h ch.ζ ch.g b (s ω) (w ω)‖ ^ 2) (expMeasure (ch.power b)⁻¹) P :=
  hasLaw_norm_sq_circularComplexGaussian (ookPower_pos ch.h ch.ζ ch.g hs0 hw0 b)
    (hasLaw_idealReceivedSample ch.h ch.ζ ch.g b hs0 hw0.le hsw hs hw)

/-- The `N`-sample energy statistic for bit `b` follows `gammaMeasure N (ch.power b)⁻¹`. -/
theorem hasLaw_energyStatistic_idealReceivedSample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 0 < N) (ch : AmBCChannel) (hs0 : 0 ≤ ch.σsSq)
    (hw0 : 0 < ch.σwSq) (b : Bool) {s w : Fin N → Ω → ℂ} (hindep : iIndepFun (fun n ω ↦ (s n ω,
    w n ω)) P) (hsw : ∀ n : Fin N, IndepFun (s n) (w n) P) (hs : ∀ n : Fin N, HasLaw (s n)
    (circularComplexGaussian ch.σsSq) P) (hw : ∀ n : Fin N, HasLaw (w n)
    (circularComplexGaussian ch.σwSq) P) : HasLaw (fun ω ↦ energyStatistic (fun n ↦
    idealReceivedSample ch.h ch.ζ ch.g b (s n ω) (w n ω))) (gammaMeasure (N : ℝ) (ch.power b)⁻¹)
    P := hasLaw_energyStatistic_gammaMeasure hN (ookPower_pos ch.h ch.ζ ch.g hs0 hw0 b)
  (hindep.comp (fun _ p ↦ idealReceivedSample ch.h ch.ζ ch.g b p.1 p.2)
    (fun _ ↦ measurable_idealReceivedSample ch.h ch.ζ ch.g b))
  fun n ↦ hasLaw_norm_sq_idealReceivedSample ch hs0 hw0 b (hsw n) (hs n) (hw n)

/-- Equiprobable ED error probability over the physical OOK model equals `edIdealBER`. -/
theorem average_edDecision_idealReceivedSample_eq_edIdealBER {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 0 < N) (ch : AmBCChannel) (hs0 : 0 ≤ ch.σsSq)
    (hw0 : 0 < ch.σwSq) {s w : Fin N → Ω → ℂ} (hindep : iIndepFun (fun n ω ↦ (s n ω, w n ω)) P)
    (hsw : ∀ n : Fin N, IndepFun (s n) (w n) P) (hs : ∀ n : Fin N, HasLaw (s n)
    (circularComplexGaussian ch.σsSq) P) (hw : ∀ n : Fin N, HasLaw (w n)
    (circularComplexGaussian ch.σwSq) P) (T : ℝ) :
    let y : Bool → Fin N → Ω → ℂ := fun b n ω ↦ idealReceivedSample ch.h ch.ζ ch.g b (s n ω)
      (w n ω)
    (P.real {ω | edDecision ch.P0 ch.P1 T (energyStatistic (fun n ↦ y false n ω)) ≠ false} +
      P.real {ω | edDecision ch.P0 ch.P1 T (energyStatistic (fun n ↦ y true n ω)) ≠ true}) / 2 =
      edIdealBER N ch.P0 ch.P1 T := by
  intro y; let Γ₀ := fun ω ↦ energyStatistic (fun n ↦ y false n ω)
  let Γ₁ := fun ω ↦ energyStatistic (fun n ↦ y true n ω)
  have hlaw0 := hasLaw_energyStatistic_idealReceivedSample hN ch hs0 hw0 false hindep hsw hs hw
  have hlaw1 := hasLaw_energyStatistic_idealReceivedSample hN ch hs0 hw0 true hindep hsw hs hw
  rw [edIdealBER_def, edFalseAlarmProb_def, edMissProb_def]; by_cases hle : ch.P0 ≤ ch.P1
  · rw [ite_eq_left hle, ite_eq_left hle,
      show {ω | edDecision ch.P0 ch.P1 T (Γ₀ ω) ≠ false} = {ω | Γ₀ ω ∈ Ioi T} from by
        ext ω; rw [mem_ofPred_eq, mem_ofPred_eq, edDecision_of_le hle]; simp,
      show {ω | edDecision ch.P0 ch.P1 T (Γ₁ ω) ≠ true} = {ω | Γ₁ ω ∈ Iic T} from by
        ext ω; rw [mem_ofPred_eq, mem_ofPred_eq, edDecision_of_le hle]; simp]
    congr 2 <;> [exact hlaw0.measureReal_eq measurableSet_Ioi;
      exact hlaw1.measureReal_eq measurableSet_Iic]
  · have hlt := lt_of_not_ge hle
    rw [ite_eq_right hle, ite_eq_right hle,
      show {ω | edDecision ch.P0 ch.P1 T (Γ₀ ω) ≠ false} = {ω | Γ₀ ω ∈ Iic T} from by
        ext ω; rw [mem_ofPred_eq, mem_ofPred_eq, edDecision_of_lt hlt]; simp,
      show {ω | edDecision ch.P0 ch.P1 T (Γ₁ ω) ≠ true} = {ω | Γ₁ ω ∈ Ioi T} from by
        ext ω; rw [mem_ofPred_eq, mem_ofPred_eq, edDecision_of_lt hlt]; simp]
    congr 2 <;> [exact hlaw0.measureReal_eq measurableSet_Iic;
      exact hlaw1.measureReal_eq measurableSet_Ioi]

/-- Exact shift bridge between 1-based `edSymbolOfSample` and 0-based `transmittedSignal`. -/
theorem edSymbolOfSample_edWindowIndex_add (N : ℕ) (k : ℤ) (n : Fin N) (d : ℤ) :
    edSymbolOfSample N (edWindowIndex N k n + d) = (k * (N : ℤ) + (n : ℤ) + d) / (N : ℤ) := by
  simp only [edSymbolOfSample_def, edWindowIndex_def]; congr 1; ring

/-- Compensating an STO-shifted `transmittedSignal` stream leaves residual offset
`stoEstimationError τ τHat`, matching `stoWindowSample` and `edSymbolOfSample`. -/
theorem stoCompensate_transmittedSignal_eq_residual (h ζ g : ℂ) (N : ℕ) (B : ℤ → Bool)
    (s w : ℤ → ℂ) (τ τHat : ℤ) : stoCompensate (stoShiftedStream (transmittedSignal h ζ g N B s w)
      τ) τHat = stoShiftedStream (transmittedSignal h ζ g N B s w) (stoEstimationError τ τHat) ∧
    (∀ (k : ℤ) (j : Fin N), stoWindowSample (stoCompensate (stoShiftedStream (transmittedSignal h ζ
      g N B s w) τ) τHat) N 0 k j = idealReceivedSample h ζ g (B (edSymbolOfSample N (edWindowIndex
      N k j + stoEstimationError τ τHat))) (s (k * (N : ℤ) + (j : ℤ) + stoEstimationError τ τHat))
      (w (k * (N : ℤ) + (j : ℤ) + stoEstimationError τ τHat))) := by
  refine ⟨by rw [stoCompensate_stoShiftedStream, stoEstimationError_apply], fun k j ↦ ?_⟩
  simp only [stoWindowSample_def, stoCompensate_apply, stoShiftedStream_apply,
    transmittedSignal_def, stoEstimationError_apply, add_zero, edSymbolOfSample_edWindowIndex_add]
  rw [show k * (N : ℤ) + (j : ℤ) - τHat + τ = k * (N : ℤ) + (j : ℤ) + (τ - τHat) by ring]

/-- Exact 1-based `signalWindow` to 0-based `stoWindowSample` identity on `transmittedSignal`. -/
theorem signalWindow_stoCompensate_transmittedSignal_eq_stoWindowSample (h ζ g : ℂ) (N : ℕ)
    (B : ℤ → Bool) (s w : ℤ → ℂ) (τ τHat k : ℤ) (n : Fin N) :
    let yIdeal : ℤ → ℂ := fun m ↦ transmittedSignal h ζ g N B s w (m - 1)
    signalWindow (stoCompensate (stoShiftedStream yIdeal τ) τHat) k n = stoWindowSample
      (transmittedSignal h ζ g N B s w) N (stoEstimationError τ τHat) k n := by
  intro yIdeal; simp only [yIdeal, signalWindow_apply, stoCompensate_apply, stoShiftedStream_apply,
    edWindowIndex_def, stoWindowSample_def, stoEstimationError_apply]; congr 1; ring

/-- Single-row marginal law of `pilotWindowSampleSTO`. -/
theorem hasLaw_pilotRow_pilotWindowSampleSTO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Np : ℕ} {s w : Ω → Fin Np → ℂ} (α₁ α₂ : ℂ) (n₀ : ℕ) {σsSq σwSq : ℝ} (hs0 : 0 ≤ σsSq)
    (hw0 : 0 ≤ σwSq) (hs : HasLaw s (Measure.pi fun _ : Fin Np ↦ circularComplexGaussian σsSq) P)
    (hw : HasLaw w (Measure.pi fun _ : Fin Np ↦ circularComplexGaussian σwSq) P)
    (hsw : IndepFun s w P) : HasLaw (fun ω (n : Fin Np) ↦ pilotWindowSampleSTO α₁ α₂ n₀
      (fun (_ : Fin 1) ↦ s ω) (fun (_ : Fin 1) ↦ w ω) 0 n) (Measure.pi fun n : Fin Np ↦
      circularComplexGaussian (if (n : ℕ) < n₀ then segmentVariance α₁ σsSq σwSq else
      segmentVariance α₂ σsSq σwSq)) P := by
  have hm : Measurable (fun (x : Fin Np → ℂ) (_ : Fin 1) ↦ x) := by fun_prop
  have hmp : ∀ (μ : Measure (Fin Np → ℂ)) [IsProbabilityMeasure μ], MeasurePreserving (fun (x : Fin
      Np → ℂ) (_ : Fin 1) ↦ x) μ (Measure.pi fun _ : Fin 1 ↦ μ) := fun μ _ ↦ ⟨hm,
    (Measure.pi_eq fun t ht ↦ by
      rw [Measure.map_apply hm (MeasurableSet.univ_pi ht), show (fun (x : Fin Np → ℂ)
        (_ : Fin 1) ↦ x) ⁻¹' Set.univ.pi t = t 0 from by ext x; simp [Fin.forall_fin_one]]
      simp).symm⟩
  simpa only [pilotMatrixMeasure_def, Function.comp_def] using (measurePreserving_eval (fun _ :
    Fin 1 ↦ Measure.pi fun n : Fin Np ↦ circularComplexGaussian (if (n : ℕ) < n₀ then
    segmentVariance α₁ σsSq σwSq else segmentVariance α₂ σsSq σwSq)) 0).fun_comp_hasLaw
    (hasLaw_pilotMatrixSTO α₁ α₂ n₀ hs0 hw0 ((hmp _).fun_comp_hasLaw hs)
      ((hmp _).fun_comp_hasLaw hw) (hsw.comp hm hm))

/-- End-to-end strong consistency of `paperMLEEstimator` over an `AmBCChannel`. -/
theorem ae_eventually_paperMLEEstimator_ambc_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Np : ℕ} (ch : AmBCChannel) (hs0 : 0 ≤ ch.σsSq) (hw0 : 0 < ch.σwSq) (hsep : ch.P0 ≠ ch.P1)
    {τ : ℤ} (hτ_ne : τ ≠ 0) (hbound : 2 * |τ| < (Np : ℤ)) (hpaper : 2 ≤ |τ| ∨ (0 < τ ∧ 3 ≤ Np))
    (Y : ℕ → Fin Np → Ω → ℂ) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on fun l ω n ↦ Y l n ω))
    (hlaw : ∀ l, HasLaw (fun ω n ↦ Y l n ω) (Measure.pi fun n : Fin Np ↦ circularComplexGaussian
      (if (n : ℕ) < stoTransitionIndex Np τ then segmentVariance (if τ < 0 then ch.h else ch.μ)
        ch.σsSq ch.σwSq else segmentVariance (if τ < 0 then ch.μ else ch.h) ch.σsSq ch.σwSq))
      P) : ∀ᵐ ω ∂P, ∀ᶠ L : ℕ in atTop, estimatedTransitionPaper (fun (l : Fin L) (n : Fin Np) ↦ Y
      l n ω) = stoTransitionIndex Np τ ∧ paperMLEEstimator (fun (l : Fin L) (n : Fin Np) ↦ Y l n
      ω) = τ ∧ stoEstimationError τ (paperMLEEstimator (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω)) =
      0 := by
  obtain ⟨_, hrec_τ, htrue_paper_fn⟩ := stoFromTransition_trueTransitionOfSTO hτ_ne hbound
  have htrue_paper : stoTransitionIndex Np τ ∈ paperCandidateSet Np := by
    simpa only [trueTransitionOfSTO_eq_stoTransitionIndex] using htrue_paper_fn hpaper
  filter_upwards [ae_eventually_fullMLEEstimator_ambc_eq ch hs0 hw0 hsep hτ_ne hbound Y hindep
    hlaw] with ω hω; filter_upwards [hω] with L ⟨hL_full, _⟩
  have hL_paper : estimatedTransitionPaper (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) =
      stoTransitionIndex Np τ := argmaxNatOn_eq_of_subset
    (paperCandidateSet_subset_fullCandidateSet Np) htrue_paper hL_full
  have heq : stoFromTransition Np (stoTransitionIndex Np τ) = τ := by
    simpa only [trueTransitionOfSTO_eq_stoTransitionIndex] using hrec_τ
  exact ⟨hL_paper, by rw [paperMLEEstimator_def, hL_paper, heq],
    by rw [stoEstimationError_apply, paperMLEEstimator_def, hL_paper, heq, sub_self]⟩

private lemma tendsto_compensated_bit_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N Np : ℕ} (ch : AmBCChannel) (b r : Bool) (k τ : ℤ) (T : ℝ)
    {Y : ℕ → Fin Np → Ω → ℂ} (hY : ∀ l, AEMeasurable (fun ω n ↦ Y l n ω) P)
    {sData wData : ℤ → Ω → ℂ} (hs : ∀ m, AEMeasurable (sData m) P) (hw : ∀ m, AEMeasurable
    (wData m) P) (est : ∀ {L : ℕ}, (Fin L → Fin Np → ℂ) → ℤ) (hm : ∀ L, Measurable (@est L))
    (hae : ∀ᵐ ω ∂P, ∀ᶠ L : ℕ in atTop, est (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) = τ) :
    let y : Ω → ℤ → ℂ := fun ω m ↦ idealReceivedSample ch.h ch.ζ ch.g b (sData m ω) (wData m ω)
    Tendsto (fun L : ℕ ↦ P.real {ω | edDecision ch.P0 ch.P1 T (energyStatistic (signalWindow
        (stoCompensate (stoShiftedStream (y ω) τ) (est (fun (l : Fin L) n ↦ Y l n ω))) k :
        Fin N → ℂ)) ≠ r}) atTop (𝓝 (P.real {ω | edDecision ch.P0 ch.P1 T (energyStatistic
        (signalWindow (y ω) k : Fin N → ℂ)) ≠ r})) := by
  intro y
  have hc : (fun ω ↦ energyStatistic (signalWindow (y ω) k : Fin N → ℂ)) = fun ω ↦
      energyStatistic (signalWindow (stoCompensate (stoShiftedStream (y ω) τ)
        ((fun _ : Ω ↦ τ) ω)) k : Fin N → ℂ) := by ext ω; simp only [stoCompensate_exact]
  refine tendsto_measureReal_of_ae_iff (((measurable_edDecision ch.P0 ch.P1 T).comp_aemeasurable
      (hc ▸ aemeasurable_compensated_energy ch b k τ hs hw aemeasurable_const)).nullMeasurable
      (measurableSet_singleton r).compl) (fun L ↦ ((measurable_edDecision ch.P0 ch.P1
      T).comp_aemeasurable (aemeasurable_compensated_energy ch b k τ hs hw ((hm
      L).comp_aemeasurable (aemeasurable_pi_iff.2 fun l : Fin L ↦ hY l)))).nullMeasurable
      (measurableSet_singleton r).compl) ?_
  filter_upwards [hae] with ω hω; filter_upwards [hω] with L hL; simp only [hL, stoCompensate_exact]

/-- End-to-end pilot-to-data AmBC integration theorem: `paperMLEEstimator` and
`fullMLEEstimator` almost surely recover `τ`, yielding exact compensation and BER convergence. -/
theorem ae_eventually_compensated_ambc_ber_eq_edIdealBER {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N Np : ℕ} (hN : 0 < N) (ch : AmBCChannel) (hs0 : 0 ≤ ch.σsSq)
    (hw0 : 0 < ch.σwSq) (hsep : ch.P0 ≠ ch.P1) {τ : ℤ} (hτ_ne : τ ≠ 0) (hbound : 2 * |τ| <
    (Np : ℤ)) (hpaper : 2 ≤ |τ| ∨ (0 < τ ∧ 3 ≤ Np)) (Y : ℕ → Fin Np → Ω → ℂ) (hindep_Y :
    Pairwise ((· ⟂ᵢ[P] ·) on fun l ω n ↦ Y l n ω)) (hlaw_Y : ∀ l, HasLaw (fun ω n ↦ Y l n ω)
    (Measure.pi fun n : Fin Np ↦ circularComplexGaussian (if (n : ℕ) < stoTransitionIndex Np τ
      then segmentVariance (if τ < 0 then ch.h else ch.μ) ch.σsSq ch.σwSq else segmentVariance
      (if τ < 0 then ch.μ else ch.h) ch.σsSq ch.σwSq)) P) (k : ℤ) (sData wData : ℤ → Ω → ℂ)
    (hsw_data : ∀ m : ℤ, IndepFun (sData m) (wData m) P) (hs_data : ∀ m : ℤ, HasLaw (sData m)
    (circularComplexGaussian ch.σsSq) P) (hw_data : ∀ m : ℤ, HasLaw (wData m)
    (circularComplexGaussian ch.σwSq) P) (hindep_win : iIndepFun (fun (n : Fin N) ω ↦
    (sData (edWindowIndex N k n) ω, wData (edWindowIndex N k n) ω)) P) :
    let T := edThreshold N ch.P0 ch.P1
    let yStream : Bool → Ω → ℤ → ℂ := fun b ω m ↦ idealReceivedSample ch.h ch.ζ ch.g b
      (sData m ω) (wData m ω)
    let compBER : (Ω → ℤ) → ℝ := fun τHat ↦ (P.real {ω | edDecision ch.P0 ch.P1 T
      (energyStatistic (signalWindow (stoCompensate (stoShiftedStream (yStream false ω) τ)
        (τHat ω)) k : Fin N → ℂ)) ≠ false} + P.real {ω | edDecision ch.P0 ch.P1 T
      (energyStatistic (signalWindow (stoCompensate (stoShiftedStream (yStream true ω) τ)
        (τHat ω)) k : Fin N → ℂ)) ≠ true}) / 2
    (∀ᵐ ω ∂P, ∀ᶠ L : ℕ in atTop,
      let τP := paperMLEEstimator (fun (l : Fin L) n ↦ Y l n ω)
      let τF := fullMLEEstimator (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω)
      τP = τ ∧ τF = τ ∧ (∀ yIdeal : ℤ → ℂ, stoCompensate (stoShiftedStream yIdeal τ) τP = yIdeal ∧
        stoCompensate (stoShiftedStream yIdeal τ) τF = yIdeal ∧ (∀ k' : ℤ, energyStatistic
          (signalWindow (stoCompensate (stoShiftedStream yIdeal τ) τP) k' : Fin N → ℂ) =
          energyStatistic (signalWindow yIdeal k' : Fin N → ℂ) ∧ energyStatistic (signalWindow
          (stoCompensate (stoShiftedStream yIdeal τ) τF) k' : Fin N → ℂ) =
          energyStatistic (signalWindow yIdeal k' : Fin N → ℂ)))) ∧ ((P.real {ω | edDecision ch.P0
          ch.P1 T (energyStatistic (signalWindow (yStream false ω) k : Fin N → ℂ)) ≠ false} +
        P.real {ω | edDecision ch.P0 ch.P1 T (energyStatistic (signalWindow (yStream true ω) k :
          Fin N → ℂ)) ≠ true}) / 2 = edIdealBER N ch.P0 ch.P1 T) ∧ Tendsto (fun L ↦ compBER
      fun ω ↦ paperMLEEstimator (fun (l : Fin L) n ↦ Y l n ω)) atTop (𝓝 (edIdealBER N ch.P0 ch.P1
      T)) ∧ Tendsto (fun L ↦ compBER fun ω ↦ fullMLEEstimator (fun (l : Fin L) n ↦ Y l n ω)) atTop
      (𝓝 (edIdealBER N ch.P0 ch.P1 T)) := by
  intro T yStream compBER; have _ : IsProbabilityMeasure P := (hs_data 0).isProbabilityMeasure
  have hae : ∀ᵐ ω ∂P, ∀ᶠ L : ℕ in atTop, paperMLEEstimator (fun (l : Fin L) n ↦ Y l n ω) = τ ∧
      fullMLEEstimator (fun (l : Fin L) n ↦ Y l n ω) = τ := by
    filter_upwards [ae_eventually_paperMLEEstimator_ambc_eq ch hs0 hw0 hsep hτ_ne hbound hpaper Y
      hindep_Y hlaw_Y, ae_eventually_fullMLEEstimator_ambc_eq ch hs0 hw0 hsep hτ_ne hbound Y
      hindep_Y hlaw_Y] with ω hp hf; filter_upwards [hp, hf] with L p f; exact ⟨p.2.1, f.2⟩
  have hideal : (P.real {ω | edDecision ch.P0 ch.P1 T (energyStatistic (signalWindow (yStream false
      ω) k : Fin N → ℂ)) ≠ false} + P.real {ω | edDecision ch.P0 ch.P1 T (energyStatistic
      (signalWindow (yStream true ω) k : Fin N → ℂ)) ≠ true}) / 2 = edIdealBER N ch.P0 ch.P1 T := by
    have hw : ∀ b ω, (signalWindow (yStream b ω) k : Fin N → ℂ) = fun n ↦ idealReceivedSample ch.h
        ch.ζ ch.g b (sData (edWindowIndex N k n) ω) (wData (edWindowIndex N k n) ω) :=
      fun b ω ↦ signalWindow_def (yStream b ω) k
    simp_rw [hw]; exact average_edDecision_idealReceivedSample_eq_edIdealBER hN ch hs0 hw0
      hindep_win (fun _ ↦ hsw_data _) (fun _ ↦ hs_data _) (fun _ ↦ hw_data _) T
  have ht (est : ∀ {L : ℕ}, (Fin L → Fin Np → ℂ) → ℤ) (hm : ∀ L, Measurable (@est L))
      (ha : ∀ᵐ ω ∂P, ∀ᶠ L : ℕ in atTop, est (fun (l : Fin L) (n : Fin Np) ↦ Y l n ω) = τ) :
      Tendsto (fun L ↦ compBER fun ω ↦ est (fun (l : Fin L) n ↦ Y l n ω)) atTop (𝓝 (edIdealBER N
        ch.P0 ch.P1 T)) := by
    rw [← hideal]; exact ((tendsto_compensated_bit_aux ch false false k τ T (fun l ↦
      (hlaw_Y l).aemeasurable) (fun m ↦ (hs_data m).aemeasurable) (fun m ↦
      (hw_data m).aemeasurable) est hm ha).add (tendsto_compensated_bit_aux ch true true k τ T
      (fun l ↦ (hlaw_Y l).aemeasurable) (fun m ↦ (hs_data m).aemeasurable) (fun m ↦
      (hw_data m).aemeasurable) est hm ha)).div_const 2
  refine ⟨?_, hideal, ht _ (fun L ↦ (measurable_mle L Np).1) (hae.mono fun _ h ↦ h.mono fun _ p ↦
    p.1), ht _ (fun L ↦ (measurable_mle L Np).2) (hae.mono fun _ h ↦ h.mono fun _ p ↦ p.2)⟩
  filter_upwards [hae] with ω hω; filter_upwards [hω] with L ⟨hp, hf⟩
  exact ⟨hp, hf, fun yIdeal ↦ by simp only [hp, hf, stoCompensate_exact, implies_true, and_self]⟩

private abbrev BenchmarkΩ : Type := (ℕ → (Fin 30 → ℂ) × (Fin 30 → ℂ)) × (ℤ → ℂ × ℂ)
private noncomputable abbrev benchmarkMeas : Measure BenchmarkΩ :=
  (Measure.infinitePi fun _ : ℕ ↦ (Measure.pi fun _ : Fin 30 ↦ circularComplexGaussian 1).prod
    (Measure.pi fun _ : Fin 30 ↦ circularComplexGaussian 1)).prod
    (Measure.infinitePi fun _ : ℤ ↦ (circularComplexGaussian 1).prod (circularComplexGaussian 1))

private lemma benchmarkMeas_core :
    let μR : Measure (Fin 30 → ℂ) := Measure.pi fun _ : Fin 30 ↦ circularComplexGaussian 1
    let s30 : BenchmarkΩ → Fin 30 → Fin 30 → ℂ := fun ω l n ↦ (ω.1 l.1).1 n
    let w30 : BenchmarkΩ → Fin 30 → Fin 30 → ℂ := fun ω l n ↦ (ω.1 l.1).2 n
    IsProbabilityMeasure benchmarkMeas ∧ (∀ l : ℕ, HasLaw (fun ω : BenchmarkΩ ↦ ω.1 l)
      (μR.prod μR) benchmarkMeas) ∧ iIndepFun (fun (l : ℕ) (ω : BenchmarkΩ) ↦ ω.1 l)
      benchmarkMeas ∧ HasLaw s30 (Measure.pi fun _ : Fin 30 ↦ μR) benchmarkMeas ∧ HasLaw w30
      (Measure.pi fun _ : Fin 30 ↦ μR) benchmarkMeas ∧ IndepFun s30 w30 benchmarkMeas ∧ (∀ m : ℤ,
      IndepFun (fun ω : BenchmarkΩ ↦ (ω.2 m).1) (fun ω ↦ (ω.2 m).2) benchmarkMeas ∧ HasLaw (fun ω :
      BenchmarkΩ ↦ (ω.2 m).1) (circularComplexGaussian 1) benchmarkMeas ∧ HasLaw (fun ω : BenchmarkΩ
      ↦ (ω.2 m).2) (circularComplexGaussian 1) benchmarkMeas) ∧ (∀ k : ℤ, iIndepFun (fun (n :
      Fin 50) (ω : BenchmarkΩ) ↦ ((ω.2 (edWindowIndex 50 k n)).1,
      (ω.2 (edWindowIndex 50 k n)).2)) benchmarkMeas) := by
  intro μR s30 w30; let ν := (circularComplexGaussian 1).prod (circularComplexGaussian 1)
  have hrow : ∀ l : ℕ, HasLaw (fun ω : BenchmarkΩ ↦ ω.1 l) (μR.prod μR) benchmarkMeas := fun l ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μR.prod μR) l).comp
      measurePreserving_fst).hasLaw
  have h30 : HasLaw (fun ω : BenchmarkΩ ↦ (s30 ω, w30 ω)) ((Measure.pi fun _ : Fin 30 ↦ μR).prod
      (Measure.pi fun _ : Fin 30 ↦ μR)) benchmarkMeas := (measurePreserving_arrowProdEquivProdArrow
    _ _ (Fin 30) (fun _ ↦ μR) (fun _ ↦ μR)).fun_comp_hasLaw ⟨by fun_prop, by rw [show
      (fun (ω : BenchmarkΩ) (l : Fin 30) ↦ ω.1 l.1) = (fun (f : ℕ → (Fin 30 → ℂ) ×
      (Fin 30 → ℂ)) (l : Fin 30) ↦ f l.1) ∘ Prod.fst from rfl, ← Measure.map_map (by fun_prop)
      measurable_fst, measurePreserving_fst.map_eq, Measure.map_infinitePi_infinitePi_of_inj
      Fin.val_injective, Measure.infinitePi_eq_pi]⟩
  have hdc : ∀ m : ℤ, HasLaw (fun ω : BenchmarkΩ ↦ ω.2 m) ν benchmarkMeas := fun m ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ν) m).comp measurePreserving_snd).hasLaw
  have hs30 := measurePreserving_fst.fun_comp_hasLaw h30
  have hw30 := measurePreserving_snd.fun_comp_hasLaw h30
  have h1 := fun m ↦ measurePreserving_fst.fun_comp_hasLaw (hdc m)
  have h2 := fun m ↦ measurePreserving_snd.fun_comp_hasLaw (hdc m)
  exact ⟨inferInstance, hrow, (iIndepFun_iff_hasLaw_Pi_infinitePi hrow (by fun_prop)).mpr
    measurePreserving_fst.hasLaw, hs30, hw30, (indepFun_iff_hasLaw_prodMk_prod hs30 hw30).mpr h30,
    fun m ↦ ⟨(indepFun_iff_hasLaw_prodMk_prod (h1 m) (h2 m)).mpr (hdc m), h1 m, h2 m⟩, fun k ↦
    ((iIndepFun_iff_hasLaw_Pi_infinitePi hdc (by fun_prop)).mpr
      measurePreserving_snd.hasLaw).precomp fun _ _ h ↦ Fin.ext (by
        simp [edWindowIndex_def] at h; omega)⟩

/-- Joint end-to-end AmBC benchmark witness on a single complex-Gaussian probability space. -/
theorem ambc_full_pipeline_benchmark :
    let ch : AmBCChannel := ⟨1, 1, 1, 1, 1⟩
    let T := edThreshold 50 ch.P0 ch.P1; let B := edIdealBER 50 ch.P0 ch.P1 T
    (ch.P0 = 2 ∧ ch.P1 = 5 ∧ 0 ≤ ch.σsSq ∧ 0 < ch.σwSq ∧ ch.P0 < ch.P1) ∧ (2 * |(10 : ℤ)| <
      (30 : ℤ) ∧ 2 * |(-10 : ℤ)| < (30 : ℤ) ∧ trueTransitionOfSTO 30 10 = 20 ∧
      trueTransitionOfSTO 30 10 ∈ paperCandidateSet 30 ∧ trueTransitionOfSTO 30 (-10) = 10 ∧
      trueTransitionOfSTO 30 (-10) ∈ paperCandidateSet 30) ∧ ((50 : ℝ) * ch.P0 < T ∧ T <
      (50 : ℝ) * ch.P1 ∧ edIdealBER 50 ch.P0 ch.P1 (edOptimalThreshold 50 ch.P0 ch.P1) ≤ B ∧ B ∈
      Ioo 0 (1 / 2) ∧ B ≤ edAverageAdjacentBER 50 10 ch.P0 ch.P1 T) ∧ ∃ (Ω : Type)
      (_ : MeasurableSpace Ω) (P : Measure Ω) (sPilot wPilot : ℕ → Fin 30 → Ω → ℂ)
      (sData wData : ℤ → Ω → ℂ),
      let yStream : Bool → Ω → ℤ → ℂ := fun b ω m ↦
        idealReceivedSample ch.h ch.ζ ch.g b (sData m ω) (wData m ω)
      IsProbabilityMeasure P ∧ (∀ m : ℤ, IndepFun (sData m) (wData m) P ∧ HasLaw (sData m)
        (circularComplexGaussian ch.σsSq) P ∧ HasLaw (wData m) (circularComplexGaussian ch.σwSq)
        P) ∧ (∀ k : ℤ, iIndepFun (fun (n : Fin 50) ω ↦ (sData (edWindowIndex 50 k n) ω,
        wData (edWindowIndex 50 k n) ω)) P ∧ (∀ b : Bool,
          let yWin : Fin 50 → Ω → ℂ := fun n ω ↦ yStream b ω (edWindowIndex 50 k n)
          HasLaw (fun ω ↦ energyStatistic (fun n ↦ yWin n ω)) (gammaMeasure 50 (ch.power b)⁻¹) P ∧
          ∫ ω, energyStatistic (fun n ↦ yWin n ω) ∂P = 50 * ch.power b ∧
          Var[fun ω ↦ energyStatistic (fun n ↦ yWin n ω); P] = 50 * ch.power b ^ 2)) ∧
      (∀ (τ : ℤ), τ = 10 ∨ τ = -10 →
        let α₁ : ℂ := if τ < 0 then ch.h else ch.μ; let α₂ : ℂ := if τ < 0 then ch.μ else ch.h
        let Y30 : Ω → Fin 30 → Fin 30 → ℂ := fun ω l n ↦ pilotWindowSampleSTO α₁ α₂
          (stoTransitionIndex 30 τ) (fun l' n' ↦ sPilot l'.1 n' ω) (fun l' n' ↦ wPilot l'.1 n' ω)
          l n
        let YSeq : ℕ → Fin 30 → Ω → ℂ := fun l n ω ↦ pilotWindowSampleSTO α₁ α₂
          (stoTransitionIndex 30 τ) (fun (_ : Fin 1) n' ↦ sPilot l n' ω) (fun (_ : Fin 1) n' ↦
          wPilot l n' ω) 0 n
        let τHat : ℕ → Ω → ℤ := fun L ω ↦ paperMLEEstimator (fun (l : Fin L) n ↦ YSeq l n ω)
        HasLaw Y30 (pilotMatrixMeasure 30 30 (stoTransitionIndex 30 τ) (segmentVariance α₁ ch.σsSq
          ch.σwSq) (segmentVariance α₂ ch.σsSq ch.σwSq)) P ∧ Pairwise ((· ⟂ᵢ[P] ·) on fun l ω n ↦
          YSeq l n ω) ∧ (∀ l, HasLaw (fun ω n ↦ YSeq l n ω) (Measure.pi fun n : Fin 30 ↦
          circularComplexGaussian (if (n : ℕ) < stoTransitionIndex 30 τ then segmentVariance α₁
          ch.σsSq ch.σwSq else segmentVariance α₂ ch.σsSq ch.σwSq)) P) ∧ (∀ᵐ ω ∂P,
          ∀ᶠ L : ℕ in atTop, τHat L ω = τ ∧ fullMLEEstimator (fun (l : Fin L) n ↦ YSeq l n ω) =
          τ ∧ stoEstimationError τ (τHat L ω) = 0) ∧ (∀ k : ℤ, Tendsto (fun L : ℕ ↦ (P.real {ω |
          edDecision ch.P0 ch.P1 T (energyStatistic (signalWindow (stoCompensate (stoShiftedStream
            (yStream false ω) τ) (τHat L ω)) k : Fin 50 → ℂ)) ≠ false} + P.real {ω | edDecision
          ch.P0 ch.P1 T (energyStatistic (signalWindow (stoCompensate (stoShiftedStream (yStream
            true ω) τ) (τHat L ω)) k : Fin 50 → ℂ)) ≠ true}) / 2) atTop (𝓝 B))) := by
  intro ch T B
  have hP0 : ch.P0 = 2 := by simp [ch, AmBCChannel.P0_def, directLinkPower_def]; norm_num
  have hP1 : ch.P1 = 5 := by
    simp [ch, AmBCChannel.P1_def, backscatterLinkPower_def, compositeChannel_def]; norm_num
  have hs0 : 0 ≤ ch.σsSq := by norm_num [ch]
  have hw0 : 0 < ch.σwSq := by norm_num [ch]
  have hP_lt : ch.P0 < ch.P1 := by linarith
  have h50 : (50 : ℝ) * ch.P0 < T ∧ T < (50 : ℝ) * ch.P1 ∧ edIdealBER 50 ch.P0 ch.P1
      (edOptimalThreshold 50 ch.P0 ch.P1) ≤ B ∧ B ∈ Ioo 0 (1 / 2) ∧ B ≤ edAverageAdjacentBER 50 10
      ch.P0 ch.P1 T := by
    have hb := sectionIV_benchmark_witness; dsimp only at hb; simp only [show ‖(1 : ℂ)‖ ^ 2 *
      (1 : ℝ) + 1 = ch.P0 by rw [hP0]; norm_num, show ‖(1 : ℂ) + 1 * 1‖ ^ 2 * (1 : ℝ) + 1 = ch.P1
      by rw [hP1]; norm_num] at hb; exact ⟨hb.2.1.1, hb.2.1.2, hb.2.2.2.1, hb.2.2.2.2.1,
      hb.2.2.2.2.2.1⟩
  obtain ⟨hprob, hrow, hindep_pilot, hs30, hw30, hsw30, hsw_data, hwin⟩ := benchmarkMeas_core
  refine ⟨⟨hP0, hP1, hs0, hw0, hP_lt⟩, by norm_num [trueTransitionOfSTO_apply,
    mem_paperCandidateSet_iff], h50, BenchmarkΩ, inferInstance, benchmarkMeas, fun l n ω ↦
    (ω.1 l).1 n, fun l n ω ↦ (ω.1 l).2 n, fun m ω ↦ (ω.2 m).1, fun m ω ↦ (ω.2 m).2, hprob,
    hsw_data, fun k ↦ ⟨hwin k, fun b ↦ ?_⟩, fun τ hτ ↦ ?_⟩
  · have hPpos := ookPower_pos ch.h ch.ζ ch.g hs0 hw0 b
    have hind_y := (hwin k).comp (fun _ p ↦ idealReceivedSample ch.h ch.ζ ch.g b p.1 p.2)
      (fun _ ↦ measurable_idealReceivedSample ch.h ch.ζ ch.g b)
    have hsq_y : ∀ n : Fin 50, HasLaw (fun ω ↦ ‖idealReceivedSample ch.h ch.ζ ch.g b ((ω.2
        (edWindowIndex 50 k n)).1) ((ω.2 (edWindowIndex 50 k n)).2)‖ ^ 2) (expMeasure
        (ch.power b)⁻¹) benchmarkMeas := fun _ ↦ hasLaw_norm_sq_idealReceivedSample ch hs0 hw0 b
      (hsw_data _).1 (hsw_data _).2.1 (hsw_data _).2.2
    exact ⟨hasLaw_energyStatistic_idealReceivedSample (by norm_num) ch hs0 hw0 b (hwin k) (fun _ ↦
        (hsw_data _).1) (fun _ ↦ (hsw_data _).2.1) (fun _ ↦ (hsw_data _).2.2),
      by simpa using integral_energyStatistic_eq (by norm_num) hPpos hind_y hsq_y,
      by simpa using variance_energyStatistic_eq (by norm_num) hPpos hind_y hsq_y⟩
  · intro α₁ α₂ Y30 YSeq τHat
    have ⟨hτ_ne, hbound, hpaper⟩ : τ ≠ 0 ∧ 2 * |τ| < (30 : ℤ) ∧ (2 ≤ |τ| ∨ 0 < τ ∧ 3 ≤ 30) := by
      rcases hτ with rfl | rfl <;> norm_num
    have hind_Y : Pairwise ((· ⟂ᵢ[benchmarkMeas] ·) on fun l ω n ↦ YSeq l n ω) := by
      let g : ((Fin 30 → ℂ) × (Fin 30 → ℂ)) → Fin 30 → ℂ := fun p n ↦ pilotWindowSampleSTO α₁ α₂
        (stoTransitionIndex 30 τ) (fun (_ : Fin 1) ↦ p.1) (fun (_ : Fin 1) ↦ p.2) 0 n
      exact fun _ _ h ↦ (hindep_pilot.comp (fun _ ↦ g) (fun _ ↦ Measurable.of_eval fun _ ↦ by
        simp only [g, pilotWindowSampleSTO_def]; split_ifs <;> fun_prop)).indepFun h
    have hrow_f := fun l ↦ measurePreserving_fst.fun_comp_hasLaw (hrow l)
    have hrow_s := fun l ↦ measurePreserving_snd.fun_comp_hasLaw (hrow l)
    have hlaw_Y : ∀ l, HasLaw (fun ω n ↦ YSeq l n ω) (Measure.pi fun n : Fin 30 ↦
        circularComplexGaussian (if (n : ℕ) < stoTransitionIndex 30 τ then segmentVariance α₁
          ch.σsSq ch.σwSq else segmentVariance α₂ ch.σsSq ch.σwSq)) benchmarkMeas := fun l ↦
      hasLaw_pilotRow_pilotWindowSampleSTO α₁ α₂ (stoTransitionIndex 30 τ) hs0 hw0.le (hrow_f l)
        (hrow_s l) ((indepFun_iff_hasLaw_prodMk_prod (hrow_f l) (hrow_s l)).mpr (hrow l))
    have hint := fun k ↦ ae_eventually_compensated_ambc_ber_eq_edIdealBER (by norm_num) ch hs0 hw0
      hP_lt.ne hτ_ne hbound hpaper YSeq hind_Y hlaw_Y k (fun m ω ↦ (ω.2 m).1) (fun m ω ↦
      (ω.2 m).2) (fun m ↦ (hsw_data m).1) (fun m ↦ (hsw_data m).2.1) (fun m ↦ (hsw_data m).2.2)
      (hwin k)
    refine ⟨hasLaw_pilotMatrixSTO α₁ α₂ (stoTransitionIndex 30 τ) hs0 hw0.le hs30 hw30 hsw30,
      hind_Y, hlaw_Y, (hint 0).1.mono fun _ h ↦ h.mono fun _ ⟨hp, hf, _⟩ ↦ ⟨hp, hf, by
        simp [τHat, hp, stoEstimationError_apply]⟩, fun k ↦ (hint k).2.2.1⟩

end Papers.arxiv_2510_02981
