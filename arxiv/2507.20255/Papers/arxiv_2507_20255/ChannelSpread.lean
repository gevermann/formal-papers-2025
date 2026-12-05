module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendon McBain, Yi Hong, Emanuele Viterbo,
   "Stochastic Channel Models for Satellite Mega-Constellations", arXiv:2507.20255 (v1),
   https://arxiv.org/abs/2507.20255, DOI: https://doi.org/10.1109/TCOMM.2025.3591171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2507_20255.SignalDistributions
public import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Probability.Density

/-! # Global Channel Parameters, Rayleigh Fading, and Starlink Benchmark
Global channel spread parameters (Definition 3, `main.tex:584-602, 647`), repaired path-loss
integral (`Proposition 3`, `main.tex:635-643`) with Discrepancy 2 counterexample, Rayleigh
fading CDF (`Appendix E`, `main.tex:784-825`) with Discrepancy 3 counterexample, Remark 1
position- and central-angle-dependent shadowing reductions, and intended-domain joint
non-vacuity on Starlink parameters (`Table II`) for `arXiv:2507.20255v1` under standard Lean
axioms. -/

public section
namespace Papers.arxiv_2507_20255
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Interval ENNReal Topology

private lemma itel {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma iter {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma measurableSet_visibleCap' (b ϕu σ : ℝ) : MeasurableSet (visibleCap b ϕu σ) := by
  rw [visibleCap_def]
  have hc : Measurable fun p : ℝ × ℝ ↦ centralAngle ϕu p.1 p.2 := by
    simp only [centralAngle_def]; fun_prop
  exact (measurableSet_le measurable_const measurable_fst).inter <|
    (measurableSet_le measurable_fst measurable_const).inter <|
      (measurableSet_le measurable_const measurable_snd).inter <|
        (measurableSet_le measurable_snd measurable_const).inter
          (measurableSet_le hc measurable_const)

private lemma visibleSatMeasure_ae_mem_visibleCap {b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    ∀ᵐ ω ∂(visibleSatMeasure b ϕu σ₁), ω.1 ∈ visibleCap b ϕu σ₁ := by
  have := isProbabilityMeasure_visibleSatMeasure hb hϕu hσ₁ hvis
  have hm : MeasurableSet (Prod.fst ⁻¹' visibleCap b ϕu σ₁ : Set ((ℝ × ℝ) × ℝ)) :=
    measurable_fst (measurableSet_visibleCap' b ϕu σ₁)
  rw [ae_iff, visibleSatMeasure_def, cond_apply hm,
    show (Prod.fst ⁻¹' visibleCap b ϕu σ₁) ∩ {ω | ¬ω.1 ∈ visibleCap b ϕu σ₁} = ∅ from
      eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ ↦ h2 h1, measure_empty, mul_zero]

private lemma ae_visibleGainRV_mem_Icc {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    ∀ᵐ ω ∂(visibleSatMeasure b ϕu σ₁),
      visibleGainRV r R ϕu ω ∈
        Icc (channelGain r R σ₁) (channelGain r R (minCentralAngle b ϕu)) := by
  have h0 : 0 ≤ minCentralAngle b ϕu := minCentralAngle_apply b ϕu ▸ le_max_left _ _
  have hπ : σ₁ ≤ π := hσ₁.2.trans (by linarith [pi_pos])
  filter_upwards [visibleSatMeasure_ae_mem_visibleCap hb hϕu hσ₁ hvis] with ω hω
  have hσ : centralAngle ϕu ω.1.1 ω.1.2 ∈ Icc (minCentralAngle b ϕu) σ₁ :=
    image_centralAngle_visibleCap hb.1.le hb.2 hϕu.1 hϕu.2 hσ₁.2 hvis.le ▸ ⟨ω.1, hω, rfl⟩
  have hanti := (strictAntiOn_channelGain hr hrR h0 hπ).antitoneOn
  rw [visibleGainRV_apply]
  exact ⟨hanti hσ ⟨(minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis).le, le_rfl⟩ hσ.2,
    hanti ⟨le_rfl, (minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis).le⟩ hσ hσ.1⟩

private lemma ae_visibleDelayRV_mem_Icc {r R c b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    ∀ᵐ ω ∂(visibleSatMeasure b ϕu σ₁),
      visibleDelayRV r R c ϕu ω ∈
        Icc (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁) := by
  have h0 : 0 ≤ minCentralAngle b ϕu := minCentralAngle_apply b ϕu ▸ le_max_left _ _
  have hπ : σ₁ ≤ π := hσ₁.2.trans (by linarith [pi_pos])
  filter_upwards [visibleSatMeasure_ae_mem_visibleCap hb hϕu hσ₁ hvis] with ω hω
  have hσ : centralAngle ϕu ω.1.1 ω.1.2 ∈ Icc (minCentralAngle b ϕu) σ₁ :=
    image_centralAngle_visibleCap hb.1.le hb.2 hϕu.1 hϕu.2 hσ₁.2 hvis.le ▸ ⟨ω.1, hω, rfl⟩
  have hmono := (strictMonoOn_propDelay hr hrR hc h0 hπ).monotoneOn
  rw [visibleDelayRV_apply]
  exact ⟨hmono ⟨le_rfl, (minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis).le⟩ hσ hσ.1,
    hmono hσ ⟨(minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis).le, le_rfl⟩ hσ.2⟩

private lemma measurable_visibleGainRV' (r R ϕu : ℝ) : Measurable (visibleGainRV r R ϕu) := by
  simp only [visibleGainRV_def, channelGain_def, centralAngle_def]; fun_prop

private lemma measurable_visibleDelayRV' (r R c ϕu : ℝ) :
    Measurable (visibleDelayRV r R c ϕu) := by
  simp only [visibleDelayRV_def, propDelay_def, centralAngle_def]; fun_prop

private lemma measurable_visibleDopplerRV' (r R v b ϕu : ℝ) :
    Measurable (visibleDopplerRV r R v b ϕu) := by
  simp only [visibleDopplerRV_def, dopplerShift_def, norm_lineOfSight_eq, centralAngle_def,
    directionAngle_def]; fun_prop

private lemma integrable_visibleGainRV {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    Integrable (visibleGainRV r R ϕu) (visibleSatMeasure b ϕu σ₁) := by
  have := isProbabilityMeasure_visibleSatMeasure hb hϕu hσ₁ hvis
  refine Integrable.of_bound (measurable_visibleGainRV' r R ϕu).aestronglyMeasurable
    (channelGain r R (minCentralAngle b ϕu)) ?_
  filter_upwards [ae_visibleGainRV_mem_Icc hr hrR hb hϕu hσ₁ hvis] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos ((channelGain_pos hr hrR σ₁).trans_le hω.1)]; exact hω.2

/-! ### Definition 3 (`main.tex:584-602, 647`): Global channel parameters and spread -/

/-- Constellation availability probability `p_a` is strictly positive for `N ≥ 1` and
nonempty visible cap (`main.tex:351`). -/
theorem availabilityProb_pos {N : ℕ} (hN : 1 ≤ N) {b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    0 < availabilityProb N b ϕu σ₁ := by
  have hp0 := satSuccessProb_pos hb.1 hb.2 hϕu.1 hϕu.2 hσ₁.1 hσ₁.2 hvis
  have hp1 := satSuccessProb_le_one hb.1 hb.2 ϕu σ₁
  rw [availabilityProb_apply, sub_pos]
  exact pow_lt_one₀ (sub_nonneg.mpr hp1) (by linarith) (by omega)

/-- Average channel power gain `ρ² = p_a E[\overline{G}]` is strictly positive (`main.tex:587`). -/
theorem avgChannelGainSq_pos {N : ℕ} (hN : 1 ≤ N) {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) : 0 < avgChannelGainSq N r R b ϕu σ₁ := by
  have := isProbabilityMeasure_visibleSatMeasure hb hϕu hσ₁ hvis
  rw [avgChannelGainSq_apply]
  refine mul_pos (availabilityProb_pos hN hb hϕu hσ₁ hvis) ?_
  calc 0 < channelGain r R σ₁ := channelGain_pos hr hrR σ₁
    _ = ∫ _, channelGain r R σ₁ ∂(visibleSatMeasure b ϕu σ₁) := by simp
    _ ≤ ∫ ω, visibleGainRV r R ϕu ω ∂(visibleSatMeasure b ϕu σ₁) :=
        integral_mono_ae (integrable_const _) (integrable_visibleGainRV hr hrR hb hϕu hσ₁ hvis)
          ((ae_visibleGainRV_mem_Icc hr hrR hb hϕu hσ₁ hvis).mono fun _ h ↦ h.1)

/-- Bounds `p_a G(σ₁) ≤ ρ² ≤ p_a G(σmin)` on the average channel power gain. -/
theorem avgChannelGainSq_bounds {N : ℕ} {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    availabilityProb N b ϕu σ₁ * channelGain r R σ₁ ≤ avgChannelGainSq N r R b ϕu σ₁ ∧
      avgChannelGainSq N r R b ϕu σ₁ ≤
        availabilityProb N b ϕu σ₁ * channelGain r R (minCentralAngle b ϕu) := by
  have := isProbabilityMeasure_visibleSatMeasure hb hϕu hσ₁ hvis
  have hpa : 0 ≤ availabilityProb N b ϕu σ₁ := by
    rw [availabilityProb_apply, sub_nonneg]
    exact pow_le_one₀ (sub_nonneg.mpr (satSuccessProb_le_one hb.1 hb.2 ϕu σ₁))
      (by linarith [satSuccessProb_nonneg b ϕu σ₁])
  have hint := integrable_visibleGainRV hr hrR hb hϕu hσ₁ hvis
  have hae := ae_visibleGainRV_mem_Icc hr hrR hb hϕu hσ₁ hvis
  rw [avgChannelGainSq_apply]
  refine ⟨mul_le_mul_of_nonneg_left ?_ hpa, mul_le_mul_of_nonneg_left ?_ hpa⟩
  · simpa using integral_mono_ae (integrable_const _) hint (hae.mono fun _ h ↦ h.1)
  · simpa using integral_mono_ae hint (integrable_const _) (hae.mono fun _ h ↦ h.2)

/-- Power-weighted mean propagation delay lies in `[T(σmin), T(σ₁)]` (`main.tex:595`). -/
theorem meanDelay_mem_Icc {N : ℕ} (hN : 1 ≤ N) {r R c b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    meanDelay N r R c b ϕu σ₁ ∈
      Icc (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁) := by
  have := isProbabilityMeasure_visibleSatMeasure hb hϕu hσ₁ hvis
  set μ := visibleSatMeasure b ϕu σ₁
  have hpa := availabilityProb_pos hN hb hϕu hσ₁ hvis
  have hGint := integrable_visibleGainRV hr hrR hb hϕu hσ₁ hvis
  have hG_pos : 0 < ∫ ω, visibleGainRV r R ϕu ω ∂μ := by
    have hρ := avgChannelGainSq_pos hN hr hrR hb hϕu hσ₁ hvis
    rw [avgChannelGainSq_apply] at hρ; exact (mul_pos_iff_of_pos_left hpa).mp hρ
  have hTG_int : Integrable (fun ω ↦ visibleDelayRV r R c ϕu ω * visibleGainRV r R ϕu ω) μ := by
    refine Integrable.of_bound
      ((measurable_visibleDelayRV' r R c ϕu).mul (measurable_visibleGainRV' r R ϕu)
        ).aestronglyMeasurable
      (propDelay r R c σ₁ * channelGain r R (minCentralAngle b ϕu)) ?_
    filter_upwards [ae_visibleDelayRV_mem_Icc hr hrR hc hb hϕu hσ₁ hvis,
      ae_visibleGainRV_mem_Icc hr hrR hb hϕu hσ₁ hvis] with ω hT hG
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ((propDelay_pos hr hrR hc _).trans_le hT.1),
      abs_of_pos ((channelGain_pos hr hrR σ₁).trans_le hG.1)]
    exact mul_le_mul hT.2 hG.2 ((channelGain_pos hr hrR σ₁).trans_le hG.1).le
      (propDelay_pos hr hrR hc σ₁).le
  have hcoe : availabilityProb N b ϕu σ₁ / avgChannelGainSq N r R b ϕu σ₁ =
      (∫ ω, visibleGainRV r R ϕu ω ∂μ)⁻¹ := by
    rw [avgChannelGainSq_apply, div_mul_eq_div_div, div_self hpa.ne', one_div]
  rw [meanDelay_apply, hcoe]
  refine ⟨?_, ?_⟩
  · rw [le_inv_mul_iff₀ hG_pos, mul_comm, ← integral_const_mul]
    refine integral_mono_ae (hGint.const_mul _) hTG_int ?_
    filter_upwards [ae_visibleDelayRV_mem_Icc hr hrR hc hb hϕu hσ₁ hvis,
      ae_visibleGainRV_mem_Icc hr hrR hb hϕu hσ₁ hvis] with ω hT hG
    exact mul_le_mul_of_nonneg_right hT.1 ((channelGain_pos hr hrR σ₁).trans_le hG.1).le
  · rw [inv_mul_le_iff₀ hG_pos, mul_comm _ (propDelay r R c σ₁), ← integral_const_mul]
    refine integral_mono_ae hTG_int (hGint.const_mul _) ?_
    filter_upwards [ae_visibleDelayRV_mem_Icc hr hrR hc hb hϕu hσ₁ hvis,
      ae_visibleGainRV_mem_Icc hr hrR hb hϕu hσ₁ hvis] with ω hT hG
    exact mul_le_mul_of_nonneg_right hT.2 ((channelGain_pos hr hrR σ₁).trans_le hG.1).le

/-- RMS delay spread `σ_τ` is always nonnegative (`main.tex:591`). -/
theorem rmsDelaySpread_nonneg (N : ℕ) (r R c b ϕu σ₁ : ℝ) :
    0 ≤ rmsDelaySpread N r R c b ϕu σ₁ := by
  rw [rmsDelaySpread_apply]; positivity

/-- RMS Doppler spread `σ_ν` is always nonnegative (`main.tex:599`). -/
theorem rmsDopplerSpread_nonneg (N : ℕ) (r R v b ϕu σ₁ : ℝ) :
    0 ≤ rmsDopplerSpread N r R v b ϕu σ₁ := by
  rw [rmsDopplerSpread_apply]; positivity

/-- Channel spread factor `2 σ_τ σ_ν` is always nonnegative (`main.tex:647`). -/
theorem channelSpreadFactor_nonneg (N : ℕ) (r R c v b ϕu σ₁ : ℝ) :
    0 ≤ channelSpreadFactor N r R c v b ϕu σ₁ := by
  rw [channelSpreadFactor_apply]
  exact mul_nonneg (mul_nonneg (by norm_num) (rmsDelaySpread_nonneg N r R c b ϕu σ₁))
    (rmsDopplerSpread_nonneg N r R v b ϕu σ₁)

/-- Power-weighted mean Doppler shift vanishes identically (`\overline{ν} = 0`, `main.tex:601`). -/
theorem meanDoppler_eq_zero (N : ℕ) (r R v : ℝ) {b : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (ϕu σ₁ : ℝ) : meanDoppler N r R v b ϕu σ₁ = 0 := by
  rw [meanDoppler_apply]
  have hm : Measurable (fun ω : (ℝ × ℝ) × ℝ ↦
      (visibleDopplerRV r R v b ϕu ω, visibleGainRV r R ϕu ω)) :=
    (measurable_visibleDopplerRV' r R v b ϕu).prodMk (measurable_visibleGainRV' r R ϕu)
  have hm' : Measurable (fun ω : (ℝ × ℝ) × ℝ ↦
      (-visibleDopplerRV r R v b ϕu ω, visibleGainRV r R ϕu ω)) :=
    (measurable_visibleDopplerRV' r R v b ϕu).neg.prodMk (measurable_visibleGainRV' r R ϕu)
  have h1 : ∫ ω, visibleDopplerRV r R v b ϕu ω * visibleGainRV r R ϕu ω
      ∂(visibleSatMeasure b ϕu σ₁) =
      ∫ p : ℝ × ℝ, p.1 * p.2 ∂((visibleSatMeasure b ϕu σ₁).map
        (fun ω ↦ (visibleDopplerRV r R v b ϕu ω, visibleGainRV r R ϕu ω))) :=
    (integral_map hm.aemeasurable (measurable_fst.mul measurable_snd).aestronglyMeasurable).symm
  have h2 : ∫ ω, (-visibleDopplerRV r R v b ϕu ω) * visibleGainRV r R ϕu ω
      ∂(visibleSatMeasure b ϕu σ₁) =
      ∫ p : ℝ × ℝ, p.1 * p.2 ∂((visibleSatMeasure b ϕu σ₁).map
        (fun ω ↦ (-visibleDopplerRV r R v b ϕu ω, visibleGainRV r R ϕu ω))) :=
    (integral_map hm'.aemeasurable (measurable_fst.mul measurable_snd).aestronglyMeasurable).symm
  rw [visibleSatMeasure_map_neg_doppler_gain r R v hb ϕu σ₁, ← h1] at h2
  have hneg : ∫ ω, (-visibleDopplerRV r R v b ϕu ω) * visibleGainRV r R ϕu ω
      ∂(visibleSatMeasure b ϕu σ₁) =
      -(∫ ω, visibleDopplerRV r R v b ϕu ω * visibleGainRV r R ϕu ω
        ∂(visibleSatMeasure b ϕu σ₁)) := by
    simp_rw [neg_mul]; exact integral_neg _
  rw [hneg] at h2
  have hz : ∫ ω, visibleDopplerRV r R v b ϕu ω * visibleGainRV r R ϕu ω
      ∂(visibleSatMeasure b ϕu σ₁) = 0 := by linarith
  rw [hz, mul_zero]

/-- A satellite channel is underspread iff its spread factor `2 σ_τ σ_ν < 1` (`main.tex:647`). -/
def IsUnderspread (N : ℕ) (r R c v b ϕu σ₁ : ℝ) : Prop :=
  channelSpreadFactor N r R c v b ϕu σ₁ < 1

theorem isUnderspread_def :
    IsUnderspread = fun N r R c v b ϕu σ₁ ↦ channelSpreadFactor N r R c v b ϕu σ₁ < 1 := by rfl

@[simp]
theorem isUnderspread_iff (N : ℕ) (r R c v b ϕu σ₁ : ℝ) :
    IsUnderspread N r R c v b ϕu σ₁ ↔ channelSpreadFactor N r R c v b ϕu σ₁ < 1 := by rfl

/-! ### Proposition 3 (`main.tex:635-643`): Repaired path-loss integral & Discrepancy 2 -/

/-- Layer-cake expectation of visible channel gain (`main.tex:642`, repaired with `gmin`
boundary term). -/
theorem expect_visibleGain_eq_gmin_add_integral {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    ∫ ω, visibleGainRV r R ϕu ω ∂(visibleSatMeasure b ϕu σ₁) =
      channelGain r R σ₁ + (1 / satSuccessProb b ϕu σ₁) *
        ∫ g in channelGain r R σ₁..channelGain r R (minCentralAngle b ϕu),
          capProb b ϕu (channelGainInv r R g) := by
  have := isProbabilityMeasure_visibleSatMeasure hb hϕu hσ₁ hvis
  have := isProbabilityMeasure_visibleGainLaw r R hb hϕu hσ₁ hvis
  have hint := integrable_visibleGainRV hr hrR hb hϕu hσ₁ hvis
  have h0 : 0 ≤ minCentralAngle b ϕu := minCentralAngle_apply b ϕu ▸ le_max_left _ _
  have hlt_s : minCentralAngle b ϕu < σ₁ := minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis
  have hπ : σ₁ ≤ π := hσ₁.2.trans (by linarith [pi_pos])
  set gmin := channelGain r R σ₁; set gmax := channelGain r R (minCentralAngle b ϕu)
  have hgmin : 0 < gmin := channelGain_pos hr hrR σ₁
  have hlt : gmin < gmax :=
    strictAntiOn_channelGain hr hrR h0 hπ ⟨le_rfl, hlt_s.le⟩ ⟨hlt_s.le, le_rfl⟩ hlt_s
  have hnn : 0 ≤ᵐ[visibleSatMeasure b ϕu σ₁] visibleGainRV r R ϕu :=
    (ae_visibleGainRV_mem_Icc hr hrR hb hϕu hσ₁ hvis).mono fun _ h ↦ hgmin.le.trans h.1
  have hbdd : visibleGainRV r R ϕu ≤ᵐ[visibleSatMeasure b ϕu σ₁] fun _ ↦ gmax :=
    (ae_visibleGainRV_mem_Icc hr hrR hb hϕu hσ₁ hvis).mono fun _ h ↦ h.2
  rw [hint.integral_eq_integral_Ioc_meas_le hnn hbdd]
  have htail_lt : ∀ g : ℝ, (visibleSatMeasure b ϕu σ₁).real {ω | g < visibleGainRV r R ϕu ω} =
      1 - cdf (visibleGainLaw r R b ϕu σ₁) g := fun g ↦ by
    rw [cdf_eq_real, visibleGainLaw_def,
      map_measureReal_apply (measurable_visibleGainRV' r R ϕu) measurableSet_Iic,
      show {ω | g < visibleGainRV r R ϕu ω} =
        (visibleGainRV r R ϕu ⁻¹' Iic g)ᶜ from by ext ω; simp [not_le],
      probReal_compl_eq_one_sub (measurableSet_Iic.preimage (measurable_visibleGainRV' r R ϕu))]
  have hae : ∀ᵐ g ∂(volume.restrict (Ioc 0 gmax)),
      (visibleSatMeasure b ϕu σ₁).real {ω | g ≤ visibleGainRV r R ϕu ω} =
        1 - cdf (visibleGainLaw r R b ϕu σ₁) g := by
    have h1 := MeasureTheory.meas_le_ae_eq_meas_lt volume (μ := visibleSatMeasure b ϕu σ₁)
      (visibleGainRV r R ϕu)
    filter_upwards [ae_restrict_of_ae h1] with g hg
    rw [Measure.real_def, congrArg ENNReal.toReal hg, ← Measure.real_def, htail_lt g]
  rw [setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hae),
    ← intervalIntegral.integral_of_le (hgmin.le.trans hlt.le)]
  have hcdf_int : ∀ a' b' : ℝ,
      IntegrableOn (fun g ↦ 1 - cdf (visibleGainLaw r R b ϕu σ₁) g) (Icc a' b') := fun a' b' ↦ by
    have : IsFiniteMeasure (volume.restrict (Icc a' b')) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
      (Integrable.of_bound ((monotone_cdf (μ := visibleGainLaw r R b ϕu σ₁)).measurable
        ).aestronglyMeasurable 1 (.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg (μ := visibleGainLaw r R b ϕu σ₁) _)]
        exact cdf_le_one (μ := visibleGainLaw r R b ϕu σ₁) _))
  have hint1 : IntervalIntegrable (fun g ↦ 1 - cdf (visibleGainLaw r R b ϕu σ₁) g) volume
      0 gmin :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hgmin.le).mpr (hcdf_int 0 gmin)
  have hint2 : IntervalIntegrable (fun g ↦ 1 - cdf (visibleGainLaw r R b ϕu σ₁) g) volume
      gmin gmax :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr (hcdf_int gmin gmax)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpart1 : ∫ g in (0 : ℝ)..gmin, (1 - cdf (visibleGainLaw r R b ϕu σ₁) g) = gmin := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hgmin.le fun g hg ↦ by
        rw [cdf_visibleGain_of_lt_min hr hrR hb hϕu hσ₁ hvis hg.2, sub_zero],
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hpart2 : ∫ g in gmin..gmax, (1 - cdf (visibleGainLaw r R b ϕu σ₁) g) =
      (1 / satSuccessProb b ϕu σ₁) *
        ∫ g in gmin..gmax, capProb b ϕu (channelGainInv r R g) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le hlt.le fun g hg ↦ by
      rw [cdf_visibleGain_eq hr hrR hb hϕu hσ₁ hvis ⟨hg.1.le, hg.2.le⟩]; ring
  rw [hpart1, hpart2]

/-- Repaired Proposition 3 (`main.tex:638`): exact average channel power gain integral. -/
theorem avgChannelGainSq_eq_integral_capProb {N : ℕ} {r R b ϕu σ₁ : ℝ} (hr : 0 < r)
    (hrR : r < R) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2))
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    avgChannelGainSq N r R b ϕu σ₁ =
      availabilityProb N b ϕu σ₁ * channelGain r R σ₁ +
        (availabilityProb N b ϕu σ₁ / satSuccessProb b ϕu σ₁) *
          ∫ g in channelGain r R σ₁..channelGain r R (minCentralAngle b ϕu),
            capProb b ϕu (channelGainInv r R g) := by
  rw [avgChannelGainSq_apply, expect_visibleGain_eq_gmin_add_integral hr hrR hb hϕu hσ₁ hvis]
  ring

/-- Repaired Proposition 3 (`main.tex:636`): channel path loss `P_L = -10 \log_{10}(ρ²)`. -/
theorem pathLossDB_eq_integral_capProb {N : ℕ} {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    pathLossDB N r R b ϕu σ₁ = -10 * Real.logb 10 (
      availabilityProb N b ϕu σ₁ * channelGain r R σ₁ +
        (availabilityProb N b ϕu σ₁ / satSuccessProb b ϕu σ₁) *
          ∫ g in channelGain r R σ₁..channelGain r R (minCentralAngle b ϕu),
            capProb b ϕu (channelGainInv r R g)) := by
  rw [pathLossDB_apply, avgChannelGainSq_eq_integral_capProb hr hrR hb hϕu hσ₁ hvis]

/-- Discrepancy 2 counterexample (`main.tex:638`): for every valid mega-constellation, the
printed `avgChannelGainSq` integral missing the `p_a g_min` term is strictly smaller than the
true value. -/
theorem avgChannelGainSq_ne_unedited_paper_formula {N : ℕ} (hN : 1 ≤ N) {r R b ϕu σ₁ : ℝ}
    (hr : 0 < r) (hrR : r < R) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2))
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    avgChannelGainSq N r R b ϕu σ₁ ≠
      (availabilityProb N b ϕu σ₁ / satSuccessProb b ϕu σ₁) *
        ∫ g in channelGain r R σ₁..channelGain r R (minCentralAngle b ϕu),
          capProb b ϕu (channelGainInv r R g) := by
  rw [avgChannelGainSq_eq_integral_capProb hr hrR hb hϕu hσ₁ hvis]
  have hpos := mul_pos (availabilityProb_pos hN hb hϕu hσ₁ hvis) (channelGain_pos hr hrR σ₁)
  linarith

/-! ### Appendix E (`main.tex:784-825`): Rayleigh fading, Discrepancy 3, and Remark 1 -/

/-- If `X ~ Rayleigh(σ = √(1 / 2))` (`σ²_Rayleigh = 1 / 2`), then `Z = X² ~ Exp(1)`
(`main.tex:786`). -/
theorem map_sq_rayleighMeasure_half :
    (ProbabilityTheory.rayleighMeasure √(1 / 2)).map (fun x : ℝ ↦ x ^ 2) = expMeasure 1 := by
  have hσ : (0 : ℝ) < √(1 / 2) := by positivity
  rw [ProbabilityTheory.rayleighMeasure_map_sq hσ, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Law of the Rayleigh-faded visible satellite gain `Y = Z * \overline{G}` where
`Z ~ Exp(1)` and `\overline{G}` are independent (`main.tex:789`). -/
noncomputable def rayleighFadedGainLaw (r R b ϕu σ₁ : ℝ) : Measure ℝ :=
  ((expMeasure 1).prod (visibleGainLaw r R b ϕu σ₁)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)

theorem rayleighFadedGainLaw_def (r R b ϕu σ₁ : ℝ) :
    rayleighFadedGainLaw r R b ϕu σ₁ =
      ((expMeasure 1).prod (visibleGainLaw r R b ϕu σ₁)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  rfl

/-- `rayleighFadedGainLaw` coincides with the pushforward of `X² * visibleGainRV` under
`(ProbabilityTheory.rayleighMeasure √(1 / 2)).prod (visibleSatMeasure b ϕu σ₁)`
(`main.tex:786-789`). -/
theorem rayleighFadedGainLaw_eq_map_rayleighMeasure {r R b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    rayleighFadedGainLaw r R b ϕu σ₁ =
      ((ProbabilityTheory.rayleighMeasure √(1 / 2)).prod (visibleSatMeasure b ϕu σ₁)).map
        (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ p.1 ^ 2 * visibleGainRV r R ϕu p.2) := by
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have := ProbabilityTheory.isProbabilityMeasure_rayleighMeasure
    (by positivity : (0 : ℝ) < √(1 / 2))
  have := isProbabilityMeasure_visibleSatMeasure hb hϕu hσ₁ hvis
  have := isProbabilityMeasure_visibleGainLaw r R hb hϕu hσ₁ hvis
  have hm1 : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  have hm2 : Measurable (visibleGainRV r R ϕu) := measurable_visibleGainRV' r R ϕu
  have hm_prod : Measurable (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ (p.1 ^ 2, visibleGainRV r R ϕu p.2)) :=
    (hm1.comp measurable_fst).prodMk (hm2.comp measurable_snd)
  have hprod : (expMeasure 1).prod (visibleGainLaw r R b ϕu σ₁) =
      ((ProbabilityTheory.rayleighMeasure √(1 / 2)).prod (visibleSatMeasure b ϕu σ₁)).map
        (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ (p.1 ^ 2, visibleGainRV r R ϕu p.2)) := by
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [← map_sq_rayleighMeasure_half, visibleGainLaw_def,
      Measure.map_apply hm_prod (hA.prod hB), Measure.map_apply hm1 hA,
      Measure.map_apply hm2 hB, show (fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦
        (p.1 ^ 2, visibleGainRV r R ϕu p.2)) ⁻¹' (A ×ˢ B) =
        ((fun x : ℝ ↦ x ^ 2) ⁻¹' A) ×ˢ (visibleGainRV r R ϕu ⁻¹' B) from rfl,
      Measure.prod_prod]
  rw [rayleighFadedGainLaw_def, hprod, Measure.map_map (by fun_prop) hm_prod]; rfl

/-- Appendix E eq. (`\label{eq:gen_gain_CDF}`, `main.tex:798`): Rayleigh-faded visible gain
CDF expressed as an exponential expectation over the no-fading gain CDF. -/
theorem cdf_rayleighFadedGainLaw_eq_integral {r R b ϕu σ₁ y : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    cdf (rayleighFadedGainLaw r R b ϕu σ₁) y =
      ∫ z in Ioi (0 : ℝ), Real.exp (-z) * cdf (visibleGainLaw r R b ϕu σ₁) (y / z) := by
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have := isProbabilityMeasure_visibleGainLaw r R hb hϕu hσ₁ hvis
  have hprobF : IsProbabilityMeasure (rayleighFadedGainLaw r R b ϕu σ₁) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      p.1 * p.2).aemeasurable).mpr inferInstance
  set μ := visibleGainLaw r R b ϕu σ₁
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ≤ y} :=
    measurableSet_le (measurable_fst.mul measurable_snd) measurable_const
  have h_ae : ∀ᵐ z ∂(expMeasure 1), μ ((fun g ↦ (z, g)) ⁻¹' {p : ℝ × ℝ | p.1 * p.2 ≤ y}) =
      ENNReal.ofReal (cdf μ (y / z)) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun z hz ↦ by
      rw [show (fun g ↦ (z, g)) ⁻¹' {p : ℝ × ℝ | p.1 * p.2 ≤ y} = Iic (y / z) from
        ext fun g ↦ by simp only [mem_preimage, mem_ofPred_eq, mem_Iic, mul_comm z g,
          le_div_iff₀ hz], ofReal_cdf]
  have hint_c : Integrable (fun z ↦ cdf μ (y / z)) (expMeasure 1) :=
    Integrable.of_bound (((monotone_cdf (μ := μ)).measurable.comp
      (measurable_const.div measurable_id)).aestronglyMeasurable) 1 (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg (μ := μ) _)]; exact cdf_le_one (μ := μ) _)
  rw [cdf_eq_real, rayleighFadedGainLaw_def,
    map_measureReal_apply (by fun_prop) measurableSet_Iic, Measure.real_def,
    show (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iic y = {p : ℝ × ℝ | p.1 * p.2 ≤ y} from rfl,
    Measure.prod_apply hm, lintegral_congr_ae h_ae,
    ← ofReal_integral_eq_lintegral_ofReal hint_c (.of_forall fun _ ↦ cdf_nonneg (μ := μ) _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ cdf_nonneg (μ := μ) _),
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (by norm_num : (0 : ℝ) < 1)]
  simp only [one_mul, smul_eq_mul]

/-- Repaired Appendix E (`main.tex:801`): exact Rayleigh-faded visible gain CDF including
the leading `1 -` contribution from `∫₀^{y/g_max} e^{-z} dz = 1 - e^{-y/g_max}`. -/
theorem cdf_rayleighFadedGainLaw_eq {r R b ϕu σ₁ y : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (hy : 0 ≤ y) :
    cdf (rayleighFadedGainLaw r R b ϕu σ₁) y =
      1 - Real.exp (-y / channelGain r R σ₁) - (1 / satSuccessProb b ϕu σ₁) *
        ∫ z in (y / channelGain r R (minCentralAngle b ϕu))..(y / channelGain r R σ₁),
          Real.exp (-z) * capProb b ϕu (channelGainInv r R (y / z)) := by
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have := isProbabilityMeasure_visibleGainLaw r R hb hϕu hσ₁ hvis
  rw [cdf_rayleighFadedGainLaw_eq_integral hb hϕu hσ₁ hvis]
  set gmin := channelGain r R σ₁; set gmax := channelGain r R (minCentralAngle b ϕu)
  have hgmin : 0 < gmin := channelGain_pos hr hrR σ₁
  have h0 : 0 ≤ minCentralAngle b ϕu := minCentralAngle_apply b ϕu ▸ le_max_left _ _
  have hlt_s : minCentralAngle b ϕu < σ₁ := minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis
  have hπ : σ₁ ≤ π := hσ₁.2.trans (by linarith [pi_pos])
  have hgmax : gmin < gmax :=
    strictAntiOn_channelGain hr hrR h0 hπ ⟨le_rfl, hlt_s.le⟩ ⟨hlt_s.le, le_rfl⟩ hlt_s
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp only [zero_div, neg_zero, exp_zero, sub_self, intervalIntegral.integral_same, mul_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ by
      rw [cdf_visibleGain_of_lt_min hr hrR hb hϕu hσ₁ hvis hgmin, mul_zero]
  · set a := y / gmax; set b' := y / gmin
    have ha : 0 < a := div_pos hy_pos (hgmin.trans hgmax)
    have hab : a < b' := div_lt_div_of_pos_left hy_pos hgmin hgmax
    let F : ℝ → ℝ := fun z ↦ exp (-z) * cdf (visibleGainLaw r R b ϕu σ₁) (y / z)
    have hF_int : IntegrableOn F (Ioi 0) := by
      have hexp : IntegrableOn (fun z : ℝ ↦ exp (-z)) (Ioi 0) := by
        simpa [one_mul, exponentialPDFReal] using
          (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi
            (by norm_num : (0 : ℝ) < 1) (fun _ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
      exact hexp.mono' ((Measurable.mul (by fun_prop)
          ((monotone_cdf (μ := visibleGainLaw r R b ϕu σ₁)).measurable.comp
            (measurable_const.div measurable_id))).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun z _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le
            (cdf_nonneg (μ := visibleGainLaw r R b ϕu σ₁) _))]
          exact mul_le_of_le_one_right (exp_pos _).le
            (cdf_le_one (μ := visibleGainLaw r R b ϕu σ₁) _))
    have h_split1 : Ioi (0 : ℝ) = Ioc 0 b' ∪ Ioi b' := (Ioc_union_Ioi_eq_Ioi (ha.trans hab).le).symm
    have h_part3 : ∫ z in Ioi b', F z = 0 := setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      have hz' : y / z < gmin := (div_lt_iff₀ ((ha.trans hab).trans hz)).mpr
        (by rw [mul_comm, ← div_lt_iff₀ hgmin]; exact hz)
      dsimp [F]; rw [cdf_visibleGain_of_lt_min hr hrR hb hϕu hσ₁ hvis hz', mul_zero]
    rw [h_split1, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hF_int.mono_set Ioc_subset_Ioi_self) (hF_int.mono_set (Ioi_subset_Ioi (ha.trans hab).le)),
      h_part3, add_zero, ← intervalIntegral.integral_of_le (ha.le.trans hab.le),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
          (hF_int.mono_set Ioc_subset_Ioi_self))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
          (hF_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))))]
    have hI1 : ∫ z in (0 : ℝ)..a, F z = 1 - exp (-a) := by
      have hc : ∫ z in (0 : ℝ)..a, F z = ∫ z in (0 : ℝ)..a, exp (-z) :=
        intervalIntegral.integral_congr_Ioo_of_le ha.le fun z hz ↦ by
          have hg : gmax ≤ y / z := (le_div_iff₀ hz.1).mpr
            (by rw [mul_comm, ← le_div_iff₀ (hgmin.trans hgmax)]; exact hz.2.le)
          dsimp [F]; rw [cdf_visibleGain_of_max_le hr hrR hb hϕu hσ₁ hvis hg, mul_one]
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ -exp (-z))
        (fun z _ ↦ (((hasDerivAt_id z).neg).exp.neg).congr_deriv (by simp))
        ((by fun_prop : Continuous fun z : ℝ ↦ exp (-z)).intervalIntegrable 0 a)]
      simp; ring
    have hI2 : ∫ z in a..b', F z = exp (-a) - exp (-b') - (1 / satSuccessProb b ϕu σ₁) *
        ∫ z in a..b', exp (-z) * capProb b ϕu (channelGainInv r R (y / z)) := by
      have hc : ∫ z in a..b', F z = ∫ z in a..b', (exp (-z) - (1 / satSuccessProb b ϕu σ₁) *
          (exp (-z) * capProb b ϕu (channelGainInv r R (y / z)))) :=
        intervalIntegral.integral_congr_Ioo_of_le hab.le fun z hz ↦ by
          have hmem : y / z ∈ Icc gmin gmax :=
            ⟨(le_div_iff₀ (ha.trans hz.1)).mpr (by
                rw [mul_comm, ← le_div_iff₀ hgmin]; exact hz.2.le),
             (div_le_iff₀ (ha.trans hz.1)).mpr (by
               rw [mul_comm, ← div_le_iff₀ (hgmin.trans hgmax)]; exact hz.1.le)⟩
          dsimp [F]; rw [cdf_visibleGain_eq hr hrR hb hϕu hσ₁ hvis hmem]; ring
      have he1 : IntervalIntegrable (fun z : ℝ ↦ exp (-z)) volume a b' :=
        (by fun_prop : Continuous fun z : ℝ ↦ exp (-z)).intervalIntegrable a b'
      have he2 : IntervalIntegrable (fun z ↦ (1 / satSuccessProb b ϕu σ₁) *
          (exp (-z) * capProb b ϕu (channelGainInv r R (y / z)))) volume a b' := by
        refine (he1.sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
          (hF_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))))).congr
          fun z hz ↦ ?_
        rw [uIoc_of_le hab.le] at hz
        have hmem : y / z ∈ Icc gmin gmax :=
          ⟨(le_div_iff₀ (ha.trans hz.1)).mpr (by rw [mul_comm, ← le_div_iff₀ hgmin]; exact hz.2),
           (div_le_iff₀ (ha.trans hz.1)).mpr (by
             rw [mul_comm, ← div_le_iff₀ (hgmin.trans hgmax)]; exact hz.1.le)⟩
        dsimp [F]; rw [cdf_visibleGain_eq hr hrR hb hϕu hσ₁ hvis hmem]; ring
      rw [hc, intervalIntegral.integral_sub he1 he2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ -exp (-z))
          (fun z _ ↦ (((hasDerivAt_id z).neg).exp.neg).congr_deriv (by simp)) he1]
      ring
    rw [hI1, hI2, show -b' = -y / gmin from by dsimp [b']; ring]; ring

/-- Discrepancy 3 counterexample (`main.tex:801`): at `y = 2 * g_max > 0`, the unedited
formula without `1 -` falls strictly below `e^{-2} < 1/2 < 1 - e^{-2} ≤ cdf(y)` for every valid
constellation. -/
theorem cdf_rayleighFadedGainLaw_ne_unedited_paper_formula {r R b ϕu σ₁ : ℝ} (hr : 0 < r)
    (hrR : r < R) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2))
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    let y := 2 * channelGain r R (minCentralAngle b ϕu)
    0 < y ∧ cdf (rayleighFadedGainLaw r R b ϕu σ₁) y ≠
      Real.exp (-y / channelGain r R σ₁) - (1 / satSuccessProb b ϕu σ₁) *
        ∫ z in (y / channelGain r R (minCentralAngle b ϕu))..(y / channelGain r R σ₁),
          Real.exp (-z) * capProb b ϕu (channelGainInv r R (y / z)) := by
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have := isProbabilityMeasure_visibleGainLaw r R hb hϕu hσ₁ hvis
  set gmin := channelGain r R σ₁; set gmax := channelGain r R (minCentralAngle b ϕu)
  have hgmin : 0 < gmin := channelGain_pos hr hrR σ₁
  have h0 : 0 ≤ minCentralAngle b ϕu := minCentralAngle_apply b ϕu ▸ le_max_left _ _
  have hlt_s : minCentralAngle b ϕu < σ₁ := minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis
  have hπ : σ₁ ≤ π := hσ₁.2.trans (by linarith [pi_pos])
  have hgmax : gmin < gmax :=
    strictAntiOn_channelGain hr hrR h0 hπ ⟨le_rfl, hlt_s.le⟩ ⟨hlt_s.le, le_rfl⟩ hlt_s
  have hy_pos : 0 < 2 * gmax := mul_pos two_pos (hgmin.trans hgmax)
  refine ⟨hy_pos, ?_⟩
  let F : ℝ → ℝ := fun z ↦ exp (-z) * cdf (visibleGainLaw r R b ϕu σ₁) (2 * gmax / z)
  have hF_int : IntegrableOn F (Ioi 0) := by
    have hexp : IntegrableOn (fun z : ℝ ↦ exp (-z)) (Ioi 0) := by
      simpa [one_mul, exponentialPDFReal] using
        (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi
          (by norm_num : (0 : ℝ) < 1) (fun _ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
    exact hexp.mono' ((Measurable.mul (by fun_prop)
        ((monotone_cdf (μ := visibleGainLaw r R b ϕu σ₁)).measurable.comp
          (measurable_const.div measurable_id))).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun z _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le
          (cdf_nonneg (μ := visibleGainLaw r R b ϕu σ₁) _))]
        exact mul_le_of_le_one_right (exp_pos _).le
          (cdf_le_one (μ := visibleGainLaw r R b ϕu σ₁) _))
  have hI : ∫ z in (0 : ℝ)..2, exp (-z) = 1 - exp (-2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ -exp (-z))
      (fun z _ ↦ (((hasDerivAt_id z).neg).exp.neg).congr_deriv (by simp))
      ((by fun_prop : Continuous fun z : ℝ ↦ exp (-z)).intervalIntegrable 0 2)]
    simp; ring
  have hmono : ∫ z in Ioc (0 : ℝ) 2, F z ≤ ∫ z in Ioi (0 : ℝ), F z :=
    setIntegral_mono_set hF_int (Eventually.of_forall fun z ↦
      mul_nonneg (exp_pos _).le (cdf_nonneg (μ := visibleGainLaw r R b ϕu σ₁) _))
      (Ioc_subset_Ioi_self.eventuallySubset)
  have hI_eq : ∫ z in Ioc (0 : ℝ) 2, F z = 1 - exp (-2) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    trans ∫ z in (0 : ℝ)..2, exp (-z)
    · exact intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 2) fun z hz ↦ by
        have hle : gmax ≤ 2 * gmax / z := (le_div_iff₀ hz.1).mpr
          (by nlinarith [hz.2, hgmin.trans hgmax])
        dsimp [F]; rw [cdf_visibleGain_of_max_le hr hrR hb hϕu hσ₁ hvis hle, mul_one]
    · exact hI
  have hlow : 1 - exp (-2) ≤ cdf (rayleighFadedGainLaw r R b ϕu σ₁) (2 * gmax) := by
    rw [cdf_rayleighFadedGainLaw_eq_integral hb hϕu hσ₁ hvis]
    exact hI_eq.ge.trans hmono
  have he2 : exp (-2) < 1 / 2 := by
    have h2e : (2 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp2 : (4 : ℝ) < exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ < (exp 1) ^ 2 := by nlinarith
        _ = exp (1 + 1) := by rw [sq, exp_add]
        _ = exp 2 := by norm_num
    rw [exp_neg, inv_lt_comm₀ (exp_pos 2) (by norm_num)]; linarith
  have hc_pos : 0 ≤ (1 / satSuccessProb b ϕu σ₁) * ∫ z in (2 * gmax / gmax)..(2 * gmax / gmin),
      exp (-z) * capProb b ϕu (channelGainInv r R (2 * gmax / z)) := by
    refine mul_nonneg (one_div_nonneg.mpr (satSuccessProb_nonneg b ϕu σ₁)) ?_
    have hle : 2 * gmax / gmax ≤ 2 * gmax / gmin :=
      div_le_div_of_nonneg_left hy_pos.le hgmin hgmax.le
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg (exp_pos _).le (capProb_nonneg _ _ _)
  have hexp_lt : exp (-(2 * gmax) / gmin) < exp (-2) := by
    refine exp_lt_exp.mpr ?_
    rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ hgmin]; linarith
  linarith

/-! ### Remark 1 (`main.tex:813-824`): Position- vs. central-angle-dependent shadowing -/

/-- Shadowed visible gain law obtained by multiplying the geometric gain by a conditionally
distributed fading power `Z ~ κ (θ, ϕ)`. -/
noncomputable def shadowedGainLaw (r R b ϕu σ₁ : ℝ) (κ : Kernel (ℝ × ℝ) ℝ) : Measure ℝ :=
  ((ProbabilityTheory.cond (satellitePosMeasure b) (visibleCap b ϕu σ₁)) ⊗ₘ κ).map
    (fun x : (ℝ × ℝ) × ℝ ↦ x.2 * channelGain r R (centralAngle ϕu x.1.1 x.1.2))

theorem shadowedGainLaw_def (r R b ϕu σ₁ : ℝ) (κ : Kernel (ℝ × ℝ) ℝ) :
    shadowedGainLaw r R b ϕu σ₁ κ =
      ((ProbabilityTheory.cond (satellitePosMeasure b) (visibleCap b ϕu σ₁)) ⊗ₘ κ).map
        (fun x : (ℝ × ℝ) × ℝ ↦ x.2 * channelGain r R (centralAngle ϕu x.1.1 x.1.2)) := by rfl

private lemma cdf_shadowedGainLaw_eq_integral_cond {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (κ : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel κ] (y : ℝ) :
    cdf (shadowedGainLaw r R b ϕu σ₁ κ) y =
      ∫ p : ℝ × ℝ, (κ p).real (Iic (y / channelGain r R (centralAngle ϕu p.1 p.2)))
        ∂(ProbabilityTheory.cond (satellitePosMeasure b) (visibleCap b ϕu σ₁)) := by
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  have hm_sat : satellitePosMeasure b (visibleCap b ϕu σ₁) ≠ 0 := by
    have hp := satSuccessProb_pos hb.1 hb.2 hϕu.1.le hϕu.2 hσ₁.1 hσ₁.2 hvis
    intro h0; simp [satSuccessProb_apply, capProb_apply, Measure.real_def, h0] at hp
  have := cond_isProbabilityMeasure hm_sat
  set μ := ProbabilityTheory.cond (satellitePosMeasure b) (visibleCap b ϕu σ₁)
  let G : ℝ × ℝ → ℝ := fun p ↦ channelGain r R (centralAngle ϕu p.1 p.2)
  have hGm : Measurable G := by
    dsimp [G]; simp only [channelGain_def, centralAngle_def]; fun_prop
  have hm_map : Measurable fun x : (ℝ × ℝ) × ℝ ↦ x.2 * G x.1 :=
    measurable_snd.mul (hGm.comp measurable_fst)
  have : IsProbabilityMeasure (shadowedGainLaw r R b ϕu σ₁ κ) :=
    (Measure.isProbabilityMeasure_map_iff hm_map.aemeasurable).mpr inferInstance
  have hm_ev : MeasurableSet {x : (ℝ × ℝ) × ℝ | x.2 * G x.1 ≤ y} :=
    measurableSet_le hm_map measurable_const
  have hcond_eq : ∀ p : ℝ × ℝ, (κ p) (Prod.mk p ⁻¹' {x : (ℝ × ℝ) × ℝ | x.2 * G x.1 ≤ y}) =
      ENNReal.ofReal ((κ p).real (Iic (y / G p))) := fun p ↦ by
    have hGp : 0 < G p := channelGain_pos hr hrR _
    rw [show Prod.mk p ⁻¹' {x : (ℝ × ℝ) × ℝ | x.2 * G x.1 ≤ y} = Iic (y / G p) from
      ext fun z ↦ by simp only [mem_preimage, mem_ofPred_eq, mem_Iic, le_div_iff₀ hGp],
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h_eq : (fun p ↦ (κ p (Prod.mk p ⁻¹' {x : (ℝ × ℝ) × ℝ | x.2 * G x.1 ≤ y})).toReal) =
      fun p ↦ (κ p).real (Iic (y / G p)) := funext fun p ↦ by
    rw [hcond_eq p, ENNReal.toReal_ofReal measureReal_nonneg]
  have hK_m : Measurable fun p : ℝ × ℝ ↦ (κ p).real (Iic (y / G p)) :=
    h_eq ▸ (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hm_ev).ennreal_toReal
  have hK_int : Integrable (fun p : ℝ × ℝ ↦ (κ p).real (Iic (y / G p))) μ :=
    Integrable.of_bound hK_m.aestronglyMeasurable 1 (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [cdf_eq_real, shadowedGainLaw_def, map_measureReal_apply hm_map measurableSet_Iic,
    Measure.real_def, show (fun x : (ℝ × ℝ) × ℝ ↦ x.2 * G x.1) ⁻¹' Iic y =
      {x : (ℝ × ℝ) × ℝ | x.2 * G x.1 ≤ y} from rfl,
    Measure.compProd_apply hm_ev, lintegral_congr hcond_eq,
    ← ofReal_integral_eq_lintegral_ofReal hK_int (.of_forall fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- Remark 1 (`main.tex:813-824`), general position-dependent shadowing: the faded gain CDF
equals the double integral over `visibleCap` of the conditional fading CDF. -/
theorem cdf_shadowedGainLaw_eq_double_integral {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (κ : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel κ] (y : ℝ) :
    cdf (shadowedGainLaw r R b ϕu σ₁ κ) y =
      (1 / (2 * π * satSuccessProb b ϕu σ₁)) * ∫ p in visibleCap b ϕu σ₁,
        polarAnglePDF b p.2 *
          (κ p).real (Iic (y / channelGain r R (centralAngle ϕu p.1 p.2))) := by
  rw [cdf_shadowedGainLaw_eq_integral_cond hr hrR hb hϕu hσ₁ hvis κ y]
  have := isProbabilityMeasure_azimuthMeasure
  have := isProbabilityMeasure_polarAngleMeasure hb.1 hb.2
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  let G : ℝ × ℝ → ℝ := fun p ↦ channelGain r R (centralAngle ϕu p.1 p.2)
  have hGm : Measurable G := by
    dsimp [G]; simp only [channelGain_def, centralAngle_def]; fun_prop
  have hm_ev : MeasurableSet {x : (ℝ × ℝ) × ℝ | x.2 * G x.1 ≤ y} :=
    measurableSet_le (measurable_snd.mul (hGm.comp measurable_fst)) measurable_const
  have h_eq : (fun p ↦ (κ p (Prod.mk p ⁻¹' {x : (ℝ × ℝ) × ℝ | x.2 * G x.1 ≤ y})).toReal) =
      fun p ↦ (κ p).real (Iic (y / G p)) := funext fun p ↦ by
    have hGp : 0 < G p := channelGain_pos hr hrR _
    rw [show Prod.mk p ⁻¹' {x : (ℝ × ℝ) × ℝ | x.2 * G x.1 ≤ y} = Iic (y / G p) from
      ext fun z ↦ by simp only [mem_preimage, mem_ofPred_eq, mem_Iic, le_div_iff₀ hGp],
      Measure.real_def]
  have hKm : Measurable fun p : ℝ × ℝ ↦ (κ p).real (Iic (y / G p)) :=
    h_eq ▸ (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hm_ev).ennreal_toReal
  have hm_cap : MeasurableSet (visibleCap b ϕu σ₁) := measurableSet_visibleCap' b ϕu σ₁
  let F : ℝ × ℝ → ℝ := (visibleCap b ϕu σ₁).indicator fun p ↦ (κ p).real (Iic (y / G p))
  have hFm : Measurable F := hKm.indicator hm_cap
  have hF_int : Integrable F (satellitePosMeasure b) :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (.of_forall fun p ↦ by
      classical
      dsimp [F]; rw [indicator_apply]; split_ifs
      · rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
      · simp)
  have hinner : ∀ θ : ℝ, ∫ ϕ, F (θ, ϕ) ∂(polarAngleMeasure b) =
      ∫ ϕ, polarAnglePDF b ϕ * F (θ, ϕ) := fun θ ↦ by
    rw [polarAngleMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_polarAnglePDF b).aemeasurable (.of_forall (polarAnglePDF_nonneg hb.2))]
    simp only [smul_eq_mul]
  have hdom : Integrable (fun p : ℝ × ℝ ↦ polarAnglePDF b p.2 * F p) volume := by
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        (Icc (0 : ℝ) (2 * π)).indicator (fun _ ↦ (1 : ℝ)) p.1 * polarAnglePDF b p.2)
        (volume.prod volume) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc).mul_prod (integrable_polarAnglePDF hb.1 hb.2)
    rw [← Measure.volume_eq_prod] at hprod_int
    refine hprod_int.mono' (((measurable_polarAnglePDF b).comp measurable_snd).mul
        hFm).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    classical
    dsimp [F]; rw [indicator_apply]; split_ifs with hp
    · rw [indicator_of_mem (show p.1 ∈ Icc 0 (2 * π) from
          ⟨(mem_visibleCap_iff.mp hp).1, (mem_visibleCap_iff.mp hp).2.1⟩), one_mul,
        abs_mul, abs_of_nonneg (polarAnglePDF_nonneg hb.2 p.2),
        abs_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_right (polarAnglePDF_nonneg hb.2 p.2) measureReal_le_one
    · rw [mul_zero, abs_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (polarAnglePDF_nonneg hb.2 p.2)
  have h_zero_off : ∀ θ ∉ Icc 0 (2 * π), (∫ ϕ, polarAnglePDF b ϕ * F (θ, ϕ)) = 0 := fun θ hθ ↦ by
    have hfn : ∀ ϕ, polarAnglePDF b ϕ * F (θ, ϕ) = 0 := fun ϕ ↦ by
      dsimp [F]; rw [indicator_of_notMem (fun hp ↦ hθ ⟨(mem_visibleCap_iff.mp hp).1,
        (mem_visibleCap_iff.mp hp).2.1⟩), mul_zero]
    simp_rw [hfn]; simp
  have h_prod : ∫ p : ℝ × ℝ, polarAnglePDF b p.2 * F p =
      ∫ θ, ∫ ϕ, polarAnglePDF b ϕ * F (θ, ϕ) := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hdom)]
  have h_fub : ∫ θ, ∫ ϕ, polarAnglePDF b ϕ * F (θ, ϕ) =
      ∫ p in visibleCap b ϕu σ₁, polarAnglePDF b p.2 * (κ p).real (Iic (y / G p)) := by
    rw [← h_prod, ← integral_indicator hm_cap]
    refine congrArg _ (funext fun p ↦ ?_)
    classical
    dsimp [F]; rw [indicator_apply, indicator_apply]; split_ifs <;> simp
  have hF_prod : ∫ p, F p ∂(satellitePosMeasure b) =
      ∫ θ, (∫ ϕ, polarAnglePDF b ϕ * F (θ, ϕ)) ∂azimuthMeasure := by
    rw [satellitePosMeasure_def, integral_prod F (by rwa [← satellitePosMeasure_def])]
    exact integral_congr_ae (Eventually.of_forall hinner)
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def,
    ← capProb_apply, ← satSuccessProb_apply, smul_eq_mul,
    ← integral_indicator hm_cap, show (fun p ↦ (visibleCap b ϕu σ₁).indicator
      (fun p ↦ (κ p).real (Iic (y / G p))) p) = F from rfl, hF_prod,
    azimuthMeasure_def, ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc, sub_zero,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal two_pi_pos.le, smul_eq_mul,
    ← integral_indicator measurableSet_Icc,
    show (Icc (0 : ℝ) (2 * π)).indicator (fun θ ↦ ∫ ϕ, polarAnglePDF b ϕ * F (θ, ϕ)) =
      fun θ ↦ ∫ ϕ, polarAnglePDF b ϕ * F (θ, ϕ) from funext fun θ ↦ by
        rw [indicator_apply]; split_ifs with hθ <;> [rfl; exact (h_zero_off θ hθ).symm],
    h_fub]
  ring

/-- Remark 1 (`main.tex:813-824`), central-angle-dependent shadowing: when the fading
CDF depends only on `σ = centralAngle ϕu θ ϕ`, the expectation reduces to a 1D integral
against `visibleGainPDF` (completely determined by `capProb`). -/
theorem cdf_shadowedGainLaw_of_centralAngle {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (κ : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel κ]
    (K : ℝ → ℝ → ℝ) (hKm : Measurable (fun q : ℝ × ℝ ↦ K q.1 q.2))
    (hK_eq : ∀ p : ℝ × ℝ, ∀ z : ℝ, (κ p).real (Iic z) = K (centralAngle ϕu p.1 p.2) z) (y : ℝ) :
    cdf (shadowedGainLaw r R b ϕu σ₁ κ) y =
      ∫ g, K (channelGainInv r R g) (y / g) * visibleGainPDF r R b ϕu σ₁ g := by
  rw [cdf_shadowedGainLaw_eq_integral_cond hr hrR hb hϕu hσ₁ hvis κ y]
  have := isProbabilityMeasure_directionMarkMeasure
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  have hm_sat : satellitePosMeasure b (visibleCap b ϕu σ₁) ≠ 0 := by
    have hp := satSuccessProb_pos hb.1 hb.2 hϕu.1.le hϕu.2 hσ₁.1 hσ₁.2 hvis
    intro h0; simp [satSuccessProb_apply, capProb_apply, Measure.real_def, h0] at hp
  set μ := ProbabilityTheory.cond (satellitePosMeasure b) (visibleCap b ϕu σ₁)
  have hm_cap : MeasurableSet (visibleCap b ϕu σ₁) := measurableSet_visibleCap' b ϕu σ₁
  have hae_cap : ∀ᵐ p ∂μ, p ∈ visibleCap b ϕu σ₁ := by
    rw [ae_iff, show μ {p | ¬p ∈ visibleCap b ϕu σ₁} = 0 from by
        rw [cond_apply hm_cap, show visibleCap b ϕu σ₁ ∩ {p | ¬p ∈ visibleCap b ϕu σ₁} = ∅ from
          eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ ↦ h2 h1, measure_empty, mul_zero]
      ]
  let G : ℝ × ℝ → ℝ := fun p ↦ channelGain r R (centralAngle ϕu p.1 p.2)
  have hGm : Measurable G := by
    dsimp [G]; simp only [channelGain_def, centralAngle_def]; fun_prop
  let H : ℝ → ℝ := fun g ↦ K (channelGainInv r R g) (y / g)
  have hHm : Measurable H := hKm.comp ((by
    simp only [channelGainInv_def]; fun_prop : Measurable (channelGainInv r R)).prodMk
      (measurable_const.div measurable_id))
  have hae_eq : (fun p : ℝ × ℝ ↦ (κ p).real (Iic (y / G p))) =ᵐ[μ] fun p ↦ H (G p) := by
    filter_upwards [hae_cap] with p hp
    have hσ : centralAngle ϕu p.1 p.2 ∈ Icc 0 π := by
      have hbd := (image_centralAngle_visibleCap hb.1.le hb.2 hϕu.1.le hϕu.2 hσ₁.2 hvis.le
        ▸ ⟨p, hp, rfl⟩ : centralAngle ϕu p.1 p.2 ∈ Icc (minCentralAngle b ϕu) σ₁)
      exact ⟨(minCentralAngle_apply b ϕu ▸ le_max_left _ _).trans hbd.1,
        hbd.2.trans (hσ₁.2.trans (by linarith [pi_pos]))⟩
    dsimp [H, G]; rw [hK_eq, channelGainInv_channelGain hr hrR hσ]
  have hmap : μ.map G = visibleGainLaw r R b ϕu σ₁ := by
    rw [visibleGainLaw_def, visibleSatMeasure_eq_prod hb ϕu σ₁,
      show visibleGainRV r R ϕu = G ∘ Prod.fst from by ext ω; simp [G, visibleGainRV_apply],
      ← Measure.map_map hGm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [integral_congr_ae hae_eq,
    ← integral_map hGm.aemeasurable hHm.aestronglyMeasurable, hmap,
    visibleGainLaw_eq_withDensity hr hrR hb hϕu hσ₁ hvis,
    TauCeti.Probability.integral_withDensity_ofReal
      (integrable_visibleGainPDF hr hrR hb hϕu hσ₁ hvis).aestronglyMeasurable.aemeasurable
      (.of_forall (visibleGainPDF_nonneg hr hrR hb hϕu hσ₁ hvis))]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp [H]; rw [mul_comm]

/-! ### Starlink mega-constellation parameters (`Table II`, `main.tex:185-204, 469`) -/

/-- Earth mean radius in meters (`r = 6371` km). -/
def starlinkEarthRadius : ℝ := 6371000
/-- Starlink orbital shell altitude in meters (`h = 550` km, Table II). -/
def starlinkAltitude : ℝ := 550000
/-- Starlink orbital sphere radius `R = r + h` in meters (`6921` km). -/
def starlinkOrbitRadius : ℝ := starlinkEarthRadius + starlinkAltitude
/-- Starlink orbital speed in meters per second (`v = 7.29` km/s, Table II). -/
def starlinkSpeed : ℝ := 7290
/-- Carrier frequency in Hz (`f_c = 12.7` GHz, Table II). -/
def starlinkCarrierFreq : ℝ := 12700000000
/-- Starlink orbital inclination in radians (`b = 53°`, Table II). -/
noncomputable def starlinkInclination : ℝ := 53 * Real.pi / 180
/-- Total Starlink shell satellites (`N = 3168`, Table II). -/
def starlinkSatCount : ℕ := 3168
/-- Speed of light in meters per second (`c = 299792458` m/s). -/
def speedOfLight : ℝ := 299792458

/-- Joint non-vacuity on both Starlink benchmark regimes (`main.tex:469`):
1. Equatorial user (`ϕu = 90° = π / 2`, `ψmin = 30° = π / 6`);
2. Edge-of-population user (`ϕu = 30° = π / 6`, `ψmin = 10° = π / 18`).
Every standing hypothesis (`1 ≤ N`, `0 < r < R`, `0 < c`, `0 < v`, `b ∈ (0, π / 2]`,
`ϕu ∈ (0, π / 2]`, `σ₁ ∈ (0, π / 2)`, `polarInclination b - ϕu < σ₁`, `0 < p_sat`, `0 < p_a`,
`0 < ρ²`, and `meanDoppler = 0`) holds simultaneously. -/
theorem starlink_joint_nonvacuity :
    (∀ ϕu ψmin : ℝ, (ϕu = Real.pi / 2 ∧ ψmin = Real.pi / 6) ∨
        (ϕu = Real.pi / 6 ∧ ψmin = Real.pi / 18) →
      let r := starlinkEarthRadius; let R := starlinkOrbitRadius; let c := speedOfLight
      let v := starlinkSpeed; let b := starlinkInclination; let N := starlinkSatCount
      let σ₁ := maxCentralAngle r R ψmin
      1 ≤ N ∧ 0 < r ∧ r < R ∧ 0 < c ∧ 0 < v ∧ b ∈ Ioc 0 (Real.pi / 2) ∧
        ϕu ∈ Ioc 0 (Real.pi / 2) ∧ σ₁ ∈ Ioo 0 (Real.pi / 2) ∧
        polarInclination b - ϕu < σ₁ ∧ 0 < satSuccessProb b ϕu σ₁ ∧
        0 < availabilityProb N b ϕu σ₁ ∧ 0 < avgChannelGainSq N r R b ϕu σ₁ ∧
        meanDoppler N r R v b ϕu σ₁ = 0) := by
  intro ϕu ψmin hcase r R c v b N σ₁
  have hN : 1 ≤ N := by dsimp [N, starlinkSatCount]; norm_num
  have hr : 0 < r := by dsimp [r, starlinkEarthRadius]; norm_num
  have hrR : r < R := by
    dsimp [r, R, starlinkEarthRadius, starlinkOrbitRadius, starlinkAltitude]; norm_num
  have hc : 0 < c := by dsimp [c, speedOfLight]; norm_num
  have hv : 0 < v := by dsimp [v, starlinkSpeed]; norm_num
  have hb : b ∈ Ioc 0 (π / 2) := ⟨by dsimp [b, starlinkInclination]; positivity,
    by dsimp [b, starlinkInclination]; linarith [pi_pos]⟩
  have h_core : ∀ hϕu : ϕu ∈ Ioc 0 (π / 2), ∀ hσ₁_oo : σ₁ ∈ Ioo 0 (π / 2),
      polarInclination b - ϕu < σ₁ →
      1 ≤ N ∧ 0 < r ∧ r < R ∧ 0 < c ∧ 0 < v ∧ b ∈ Ioc 0 (π / 2) ∧
        ϕu ∈ Ioc 0 (π / 2) ∧ σ₁ ∈ Ioo 0 (π / 2) ∧
        polarInclination b - ϕu < σ₁ ∧ 0 < satSuccessProb b ϕu σ₁ ∧
        0 < availabilityProb N b ϕu σ₁ ∧ 0 < avgChannelGainSq N r R b ϕu σ₁ ∧
        meanDoppler N r R v b ϕu σ₁ = 0 := fun hϕu hσ₁_oo hvis ↦ by
    have hσ₁ : σ₁ ∈ Ioc 0 (π / 2) := ⟨hσ₁_oo.1, hσ₁_oo.2.le⟩
    exact ⟨hN, hr, hrR, hc, hv, hb, hϕu, hσ₁_oo, hvis,
      satSuccessProb_pos hb.1 hb.2 hϕu.1.le hϕu.2 hσ₁.1 hσ₁.2 hvis,
      availabilityProb_pos hN hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis,
      avgChannelGainSq_pos hN hr hrR hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis,
      meanDoppler_eq_zero N r R v hb ϕu σ₁⟩
  have hR_val : R = 6921000 := by
    dsimp [R, starlinkOrbitRadius, starlinkEarthRadius, starlinkAltitude]; norm_num
  have hr_val : r = 6371000 := by dsimp [r, starlinkEarthRadius]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hϕu : π / 2 ∈ Ioc 0 (π / 2) := ⟨by positivity, le_rfl⟩
    have hψ : π / 6 ∈ Icc 0 (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
    have hσ_lt := maxCentralAngle_lt_pi_div_two hr hrR hψ
    have hd_gt : R - r < elevationDistance r R (π / 6) := by
      have hsq : (65 / 100 : ℝ) < √((R / r) ^ 2 - cos (π / 6) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num), Real.cos_pi_div_six, hr_val, hR_val]
        norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [elevationDistance_apply, Real.sin_pi_div_six]
      rw [hr_val, hR_val] at hsq ⊢; nlinarith
    have hσ_pos : 0 < σ₁ := by
      dsimp [σ₁]; rw [maxCentralAngle_apply, Real.arccos_pos]
      have hden : 0 < 2 * r * R := by positivity
      rw [div_lt_one hden]
      nlinarith [sq_lt_sq' (by linarith [hrR]) hd_gt]
    have hvis : polarInclination b - π / 2 < σ₁ := by
      rw [polarInclination_apply]; dsimp [b, starlinkInclination]; linarith [pi_pos, hσ_pos]
    exact h_core hϕu ⟨hσ_pos, hσ_lt⟩ hvis
  · have hϕu : π / 6 ∈ Ioc 0 (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
    have hψ : π / 18 ∈ Icc 0 (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
    have hσ_lt := maxCentralAngle_lt_pi_div_two hr hrR hψ
    have hpi_bd : π < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hrad_gt : (2700 / 6371 : ℝ) < √((R / r) ^ 2 - cos (π / 18) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num), hr_val, hR_val]
      have hcos_sq : cos (π / 18) ^ 2 ≤ 1 := by
        nlinarith [cos_le_one (π / 18), neg_one_le_cos (π / 18)]
      linarith [show (2700 / 6371 : ℝ) ^ 2 < (6921 / 6371 : ℝ) ^ 2 - 1 by norm_num]
    have hsin_le : sin (π / 18) ≤ 175 / 1000 := by
      have h1 := Real.sin_le (by positivity : 0 ≤ π / 18)
      linarith
    have hd_gt : (1585075 : ℝ) < elevationDistance r R (π / 18) := by
      rw [elevationDistance_apply]
      rw [hr_val] at hrad_gt ⊢; nlinarith
    have hσ_arg_lt : (r ^ 2 + R ^ 2 - elevationDistance r R (π / 18) ^ 2) / (2 * r * R) <
        975 / 1000 := by
      have hd_pos := elevationDistance_pos hr hrR hψ
      have hd_sq : (1585075 : ℝ) ^ 2 < elevationDistance r R (π / 18) ^ 2 := by nlinarith
      rw [hr_val, hR_val] at hd_sq ⊢; linarith
    have hcos_gt : (975 / 1000 : ℝ) < cos (7 * π / 180) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := 7 * π / 180)
      have hx_le : 7 * π / 180 ≤ 1225 / 10000 := by linarith
      have hx_sq : (7 * π / 180) ^ 2 ≤ (1225 / 10000 : ℝ) ^ 2 := by nlinarith [pi_pos]
      linarith
    have hcos_eq :
        cos σ₁ = (r ^ 2 + R ^ 2 - elevationDistance r R (π / 18) ^ 2) / (2 * r * R) := by
      have hd := elevationDistance_eq_sqrt_cos_maxCentralAngle hr hrR hψ
      change elevationDistance r R (π / 18) = √(r ^ 2 + R ^ 2 - 2 * r * R * cos σ₁) at hd
      have hrad : 0 ≤ r ^ 2 + R ^ 2 - 2 * r * R * cos σ₁ := by
        nlinarith [cos_le_one σ₁, sq_nonneg (R - r), mul_pos hr (hr.trans hrR)]
      have hsq : elevationDistance r R (π / 18) ^ 2 = r ^ 2 + R ^ 2 - 2 * r * R * cos σ₁ := by
        rw [hd, Real.sq_sqrt hrad]
      have hden : 2 * r * R ≠ 0 := by positivity
      field_simp; linarith
    have h0_lt_7 : 0 < 7 * π / 180 := by positivity
    have h7_le_π : 7 * π / 180 ≤ π := by linarith [pi_pos]
    have hσ_mem : σ₁ ∈ Icc 0 π := by
      dsimp [σ₁]; rw [maxCentralAngle_apply]; exact ⟨arccos_nonneg _, arccos_le_pi _⟩
    have hvis_lt : 7 * π / 180 < σ₁ :=
      (strictAntiOn_cos.lt_iff_gt hσ_mem ⟨h0_lt_7.le, h7_le_π⟩).mp
        (by rw [hcos_eq]; exact hσ_arg_lt.trans hcos_gt)
    have hvis : polarInclination b - π / 6 < σ₁ := by
      rw [show polarInclination b - π / 6 = 7 * π / 180 by
        rw [polarInclination_apply]; dsimp [b, starlinkInclination]; ring]
      exact hvis_lt
    exact h_core hϕu ⟨h0_lt_7.trans hvis_lt, hσ_lt⟩ hvis

end Papers.arxiv_2507_20255
