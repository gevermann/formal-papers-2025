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

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2507_20255.ChannelModel
public import Papers.arxiv_2507_20255.ChannelJointDensity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Density
import TauCeti.Probability.Density

/-!
# WSSUS Scattering Function, Moment Bridges, and Rayleigh Scattering Invariance

This module defines the delay-Doppler scattering function `scatteringFunction`, formalizes
the correlation-WSSUS theorem (`Theorem 6`, `\label{thm:scat_func}`, Appendix D) together with
its Schwartz and LTV time-domain waveform correlation corollaries, proves the scattering-
function moment identities for `avgChannelGainSq`, `meanDelay`, `rmsDelaySpread`,
`meanDoppler`, and `rmsDopplerSpread`, and proves Rayleigh-faded scattering invariance
(Appendix E Part 2) of `arXiv:2507.20255v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2507.20255».scatteringFunction`: WSSUS scattering function `\mathsf{C}(τ, ν)`.
* `Papers.«arxiv-2507.20255».IsCorrelationWSSUS`, `isCorrelationWSSUS_satelliteChannel`,
  `IsCorrelationWSSUS.schwartz`, `IsCorrelationWSSUS.ltvWaveformCorr`: correlation-WSSUS
  characterization (`\label{thm:scat_func}`).
* `Papers.«arxiv-2507.20255».normalizedScatteringMeasure`,
  `isProbabilityMeasure_normalizedScatteringMeasure`,
  `integral_scatteringFunction_eq_avgChannelGainSq`, `integral_scatteringFunction_delay_mean`,
  `integral_scatteringFunction_delay_var`, `integral_scatteringFunction_doppler_mean`,
  `integral_scatteringFunction_doppler_var`: normalized scattering probability measure and
  moment bridges.
* `Papers.«arxiv-2507.20255».rayleighChannelMeasure`, `rayleighSpreadingFunctional`,
  `rayleigh_isCorrelationWSSUS`: Appendix E Rayleigh-faded scattering invariance.

## Source correspondence

* `main.tex` (`arXiv:2507.20255v1`):
  - `\label{thm:scat_func}` and Appendix D: lines 515–520, 761–782.
  - Normalized scattering-function moments: lines 584–602, 633.
  - Rayleigh-faded scattering invariance (Appendix E Part 2): lines 805–811.
-/

public section

namespace Papers.arxiv_2507_20255

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ComplexConjugate ENNReal SchwartzMap Topology

/-! ### Shared helpers -/

private lemma itel_sc {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma iter_sc {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma measurePreserving_swap_volume :
    MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

private lemma measurableSet_visibleCap_sc (b ϕu σ : ℝ) : MeasurableSet (visibleCap b ϕu σ) := by
  rw [visibleCap_def]
  have hc : Measurable fun p : ℝ × ℝ ↦ centralAngle ϕu p.1 p.2 := by
    simp only [centralAngle_def]; fun_prop
  exact (measurableSet_le measurable_const measurable_fst).inter <|
    (measurableSet_le measurable_fst measurable_const).inter <|
      (measurableSet_le measurable_const measurable_snd).inter <|
        (measurableSet_le measurable_snd measurable_const).inter
          (measurableSet_le hc measurable_const)

private lemma measurable_visibleGainRV_sc (r R ϕu : ℝ) :
    Measurable (visibleGainRV r R ϕu) := by
  simp only [visibleGainRV_def, channelGain_def, centralAngle_def]; fun_prop

private lemma measurable_visibleDelayRV_sc (r R c ϕu : ℝ) :
    Measurable (visibleDelayRV r R c ϕu) := by
  simp only [visibleDelayRV_def, propDelay_def, centralAngle_def]; fun_prop

private lemma measurable_visibleDopplerRV_sc (r R v b ϕu : ℝ) :
    Measurable (visibleDopplerRV r R v b ϕu) := by
  simp only [visibleDopplerRV_def, dopplerShift_def, norm_lineOfSight_eq, centralAngle_def,
    directionAngle_def]; fun_prop

private lemma availabilityProb_pos_sc {N : ℕ} (hN : 1 ≤ N) {b ϕu σ₁ : ℝ}
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) : 0 < availabilityProb N b ϕu σ₁ := by
  have hp0 := satSuccessProb_pos hb.1 hb.2 hϕu.1 hϕu.2 hσ₁.1 hσ₁.2 hvis
  have hp1 := satSuccessProb_le_one hb.1 hb.2 ϕu σ₁
  rw [availabilityProb_apply, sub_pos]
  exact pow_lt_one₀ (sub_nonneg.mpr hp1) (by linarith) (by omega)

private lemma availabilityProb_nonneg_sc (N : ℕ) {b : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (ϕu σ₁ : ℝ) : 0 ≤ availabilityProb N b ϕu σ₁ := by
  rw [availabilityProb_apply, sub_nonneg]
  exact pow_le_one₀ (sub_nonneg.mpr (satSuccessProb_le_one hb.1 hb.2 ϕu σ₁))
    (by linarith [satSuccessProb_nonneg b ϕu σ₁])

private lemma norm_satelliteVelocity_sc {v : ℝ} (hv : 0 ≤ v) (θ ϕ β : ℝ) :
    ‖satelliteVelocity v θ ϕ β‖ = v := by
  have hsq : ‖satelliteVelocity v θ ϕ β‖ ^ 2 = v ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp only [satelliteVelocity_eq_coords, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf; simp only [Real.cos_sq']; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hv]

private lemma abs_dopplerShift_le_sc {r R v : ℝ} (hr : 0 < r) (hrR : r < R) (hv : 0 ≤ v)
    (b ϕu a θ ϕ : ℝ) : |dopplerShift r R v b ϕu a θ ϕ| ≤ v := by
  rw [← dopplerShift_eq_inner_satelliteVelocity_unitLineOfSight hr hrR v b ϕu a θ ϕ]
  have hd_pos : 0 < ‖lineOfSight r R ϕu θ ϕ‖ := norm_lineOfSight_pos hr hrR ϕu θ ϕ
  have hunit : ‖‖lineOfSight r R ϕu θ ϕ‖⁻¹ • lineOfSight r R ϕu θ ϕ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
  calc |inner ℝ (satelliteVelocity v θ ϕ (directionAngle b a ϕ))
        (‖lineOfSight r R ϕu θ ϕ‖⁻¹ • lineOfSight r R ϕu θ ϕ)|
      ≤ ‖satelliteVelocity v θ ϕ (directionAngle b a ϕ)‖ *
          ‖‖lineOfSight r R ϕu θ ϕ‖⁻¹ • lineOfSight r R ϕu θ ϕ‖ := abs_real_inner_le_norm _ _
    _ = v := by rw [norm_satelliteVelocity_sc hv, hunit, mul_one]

private lemma visibleSatMeasure_eq_half_add_sc {b : ℝ} (hb : b ∈ Ioc 0 (π / 2)) (ϕu σ₁ : ℝ) :
    visibleSatMeasure b ϕu σ₁ =
      (1 / 2 : ℝ≥0∞) • visibleDopplerCondMeasure b ϕu σ₁ 1 +
        (1 / 2 : ℝ≥0∞) • visibleDopplerCondMeasure b ϕu σ₁ (-1) := by
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  have := isProbabilityMeasure_directionMarkMeasure
  have hd : directionMarkMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) := by
    ext s hs; classical
    have hu := uniformOn_disjoint_union (u := s) (finite_singleton 1) (finite_singleton (-1))
      (disjoint_singleton.mpr (by norm_num))
    rw [← show ({1, -1} : Set ℝ) = {1} ∪ {-1} from rfl, ← directionMarkMeasure_def,
      directionMarkMeasure_singleton_one, directionMarkMeasure_singleton_neg_one,
      uniformOn_singleton, uniformOn_singleton] at hu
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, indicator_apply,
      Pi.one_apply, mul_ite, mul_one, mul_zero, ← hu]
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (-1 : ℝ) ∈ s <;> simp [h1, h2]
  rw [visibleSatMeasure_eq_prod hb ϕu σ₁, hd, Measure.prod_add, Measure.prod_smul_right,
    Measure.prod_smul_right, visibleDopplerCondMeasure_eq_map_prod hb ϕu σ₁ (Or.inl rfl),
    visibleDopplerCondMeasure_eq_map_prod hb ϕu σ₁ (Or.inr rfl)]

/-! ### Scattering function and `Theorem 6` (`\label{thm:scat_func}`) -/

/-- Delay-Doppler scattering function
`\mathsf{C}(\tau, \nu) = (p_{\rm a} / (2 c^2 \tau^2)) \cdot`
`[f_{\overline{V},\overline{T}|A}(\nu,\tau|+1) + f_{\overline{V},\overline{T}|A}(\nu,\tau|-1)]`
(`Theorem 6`, `main.tex:518`). -/
noncomputable def scatteringFunction (N : ℕ) (r R c v b ϕu σ₁ τ ν : ℝ) : ℝ :=
  (availabilityProb N b ϕu σ₁ / (2 * c ^ 2 * τ ^ 2)) *
    (jointDelayDopplerCondPDF r R c v b ϕu σ₁ 1 ν τ +
      jointDelayDopplerCondPDF r R c v b ϕu σ₁ (-1) ν τ)

theorem scatteringFunction_def :
    scatteringFunction = fun N r R c v b ϕu σ₁ τ ν ↦
      (availabilityProb N b ϕu σ₁ / (2 * c ^ 2 * τ ^ 2)) *
        (jointDelayDopplerCondPDF r R c v b ϕu σ₁ 1 ν τ +
          jointDelayDopplerCondPDF r R c v b ϕu σ₁ (-1) ν τ) := by rfl

@[simp]
theorem scatteringFunction_apply (N : ℕ) (r R c v b ϕu σ₁ τ ν : ℝ) :
    scatteringFunction N r R c v b ϕu σ₁ τ ν =
      (availabilityProb N b ϕu σ₁ / (2 * c ^ 2 * τ ^ 2)) *
        (jointDelayDopplerCondPDF r R c v b ϕu σ₁ 1 ν τ +
          jointDelayDopplerCondPDF r R c v b ϕu σ₁ (-1) ν τ) := by rfl

theorem scatteringFunction_nonneg {N : ℕ} (r R c v : ℝ) {b ϕu σ₁ : ℝ}
    (hb : b ∈ Ioc 0 (π / 2)) (τ ν : ℝ) :
    0 ≤ scatteringFunction N r R c v b ϕu σ₁ τ ν := by
  have hpa : 0 ≤ availabilityProb N b ϕu σ₁ := by
    rw [availabilityProb_apply, sub_nonneg]
    exact pow_le_one₀ (sub_nonneg.mpr (satSuccessProb_le_one hb.1 hb.2 ϕu σ₁))
      (by linarith [satSuccessProb_nonneg b ϕu σ₁])
  rw [scatteringFunction_apply]
  exact mul_nonneg (div_nonneg hpa (by positivity))
    (add_nonneg (jointDelayDopplerCondPDF_nonneg _ _ _ _ _ _ _ _ _ _)
      (jointDelayDopplerCondPDF_nonneg _ _ _ _ _ _ _ _ _ _))

/-- Correlation-WSSUS characterization (`\label{thm:scat_func}`, `main.tex:515-520, 763-769`):
for any 2D Schwartz test functions `φ, ψ ∈ 𝓢(ℝ × ℝ, ℂ)`,
`\mathbb{E}[\mathsf{S}(\varphi) \overline{\mathsf{S}(\psi)}]` equals
`\iint \mathsf{C}(\tau, \nu) \varphi(\tau, \nu) \overline{\psi(\tau, \nu)} d\tau d\nu`. -/
def IsCorrelationWSSUS {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → 𝓢(ℝ × ℝ, ℂ) → ℂ) (C : ℝ × ℝ → ℝ) : Prop :=
  ∀ φ ψ : 𝓢(ℝ × ℝ, ℂ),
    Integrable (fun ω ↦ S ω φ * starRingEnd ℂ (S ω ψ)) μ ∧
      Integrable (fun p : ℝ × ℝ ↦ (C p : ℂ) * (φ p * starRingEnd ℂ (ψ p))) volume ∧
      ∫ ω, S ω φ * starRingEnd ℂ (S ω ψ) ∂μ =
        ∫ p : ℝ × ℝ, (C p : ℂ) * (φ p * starRingEnd ℂ (ψ p)) ∂volume

theorem isCorrelationWSSUS_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → 𝓢(ℝ × ℝ, ℂ) → ℂ) (C : ℝ × ℝ → ℝ) :
    IsCorrelationWSSUS μ S C =
      (∀ φ ψ : 𝓢(ℝ × ℝ, ℂ),
        Integrable (fun ω ↦ S ω φ * starRingEnd ℂ (S ω ψ)) μ ∧
          Integrable (fun p : ℝ × ℝ ↦ (C p : ℂ) * (φ p * starRingEnd ℂ (ψ p))) volume ∧
          ∫ ω, S ω φ * starRingEnd ℂ (S ω ψ) ∂μ =
            ∫ p : ℝ × ℝ, (C p : ℂ) * (φ p * starRingEnd ℂ (ψ p)) ∂volume) := by rfl

theorem isCorrelationWSSUS_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → 𝓢(ℝ × ℝ, ℂ) → ℂ) (C : ℝ × ℝ → ℝ) :
    IsCorrelationWSSUS μ S C ↔
      ∀ φ ψ : 𝓢(ℝ × ℝ, ℂ),
        Integrable (fun ω ↦ S ω φ * starRingEnd ℂ (S ω ψ)) μ ∧
          Integrable (fun p : ℝ × ℝ ↦ (C p : ℂ) * (φ p * starRingEnd ℂ (ψ p))) volume ∧
          ∫ ω, S ω φ * starRingEnd ℂ (S ω ψ) ∂μ =
            ∫ p : ℝ × ℝ, (C p : ℂ) * (φ p * starRingEnd ℂ (ψ p)) ∂volume := by rfl

/-- Schwartz test-function bilinear correlation identity implied by `IsCorrelationWSSUS`,
together with quadratic nonnegativity `0 ≤ ∫ p, C p * ‖φ p‖ ^ 2`. -/
theorem IsCorrelationWSSUS.schwartz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Ω → 𝓢(ℝ × ℝ, ℂ) → ℂ} {C : ℝ × ℝ → ℝ}
    (h : IsCorrelationWSSUS μ S C) (φ ψ : 𝓢(ℝ × ℝ, ℂ)) :
    (∫ ω, S ω φ * starRingEnd ℂ (S ω ψ) ∂μ =
        ∫ p : ℝ × ℝ, (C p : ℂ) * (φ p * starRingEnd ℂ (ψ p)) ∂volume) ∧
      0 ≤ ∫ p : ℝ × ℝ, C p * ‖φ p‖ ^ 2 ∂volume := by
  refine ⟨(h φ ψ).2.2, ?_⟩
  have hdiag := (h φ φ).2.2
  have h_re_lhs : (∫ ω, S ω φ * starRingEnd ℂ (S ω φ) ∂μ).re =
      ∫ ω, ‖S ω φ‖ ^ 2 ∂μ := by
    have hmul : ∀ ω, S ω φ * starRingEnd ℂ (S ω φ) = ((‖S ω φ‖ ^ 2 : ℝ) : ℂ) := fun ω ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hmul, integral_complex_ofReal, Complex.ofReal_re]
  have h_re_rhs : (∫ p : ℝ × ℝ, (C p : ℂ) * (φ p * starRingEnd ℂ (φ p)) ∂volume).re =
      ∫ p : ℝ × ℝ, C p * ‖φ p‖ ^ 2 ∂volume := by
    have hmul : ∀ p : ℝ × ℝ,
        (C p : ℂ) * (φ p * starRingEnd ℂ (φ p)) = ((C p * ‖φ p‖ ^ 2 : ℝ) : ℂ) := fun p ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    simp_rw [hmul, integral_complex_ofReal, Complex.ofReal_re]
  rw [← h_re_rhs, ← hdiag, h_re_lhs]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private noncomputable def ddSupportBox (r R c v b ϕu σ₁ : ℝ) : Set (ℝ × ℝ) :=
  Icc (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁) ×ˢ Icc (-v) v

private lemma visibleCap_delay_doppler_mem {r R c v b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (hv : 0 ≤ v) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2))
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁)
    {ω : (ℝ × ℝ) × ℝ} (hω : ω.1 ∈ visibleCap b ϕu σ₁) :
    (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω) ∈
      ddSupportBox r R c v b ϕu σ₁ := by
  have h0 : 0 ≤ minCentralAngle b ϕu := minCentralAngle_apply b ϕu ▸ le_max_left _ _
  have hlt_s : minCentralAngle b ϕu < σ₁ := minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis
  have hπ : σ₁ ≤ π := hσ₁.2.trans (by linarith [pi_pos])
  have hσ : centralAngle ϕu ω.1.1 ω.1.2 ∈ Icc (minCentralAngle b ϕu) σ₁ :=
    image_centralAngle_visibleCap hb.1.le hb.2 hϕu.1 hϕu.2 hσ₁.2 hvis.le ▸ ⟨ω.1, hω, rfl⟩
  have hmono := (strictMonoOn_propDelay hr hrR hc h0 hπ).monotoneOn
  rw [ddSupportBox, mem_prod]
  dsimp only
  rw [visibleDelayRV_apply, visibleDopplerRV_apply]
  refine ⟨⟨hmono ⟨le_rfl, hlt_s.le⟩ hσ hσ.1, hmono hσ ⟨hlt_s.le, le_rfl⟩ hσ.2⟩,
    abs_le.mp (abs_dopplerShift_le_sc hr hrR hv b ϕu ω.2 ω.1.1 ω.1.2)⟩

private lemma visibleGain_eq_inv_c_sq_delay_sq {r R c : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (ϕu : ℝ) (ω : (ℝ × ℝ) × ℝ) :
    visibleGainRV r R ϕu ω = (c ^ 2 * visibleDelayRV r R c ϕu ω ^ 2)⁻¹ := by
  rw [visibleGainRV_apply, visibleDelayRV_apply, channelGain_apply, propDelay_apply, mul_pow,
    Real.sq_sqrt (lineOfSight_radicand_pos hr hrR _).le]
  have hcne : c ≠ 0 := hc.ne'
  congr 1; field_simp

private lemma integrable_scatteringFunction_mul (N : ℕ) {r R c v b ϕu σ₁ : ℝ}
    (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × ℝ → E} (hHm : AEStronglyMeasurable H volume)
    (hH_bd : ∃ M : ℝ, ∀ p ∈ ddSupportBox r R c v b ϕu σ₁, ‖H p‖ ≤ M) :
    Integrable (fun p : ℝ × ℝ ↦ scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 • H p) volume := by
  have := isProbabilityMeasure_visibleDopplerCondMeasure hb ⟨hϕu.1.le, hϕu.2⟩
    ⟨hσ₁.1, hσ₁.2.le⟩ hvis (Or.inl rfl)
  have := isProbabilityMeasure_visibleDopplerCondMeasure hb ⟨hϕu.1.le, hϕu.2⟩
    ⟨hσ₁.1, hσ₁.2.le⟩ hvis (Or.inr rfl)
  have := hasPDF_visibleDelayDopplerCond hr hrR hc hv hb hϕu hσ₁ hvis (Or.inl rfl)
  have := hasPDF_visibleDelayDopplerCond hr hrR hc hv hb hϕu hσ₁ hvis (Or.inr rfl)
  obtain ⟨M, hM⟩ := hH_bd
  let X₁ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun ω ↦
    (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω)
  have hpdf1_int : Integrable (fun q : ℝ × ℝ ↦ jointDelayDopplerCondPDF r R c v b ϕu σ₁ 1 q.1 q.2)
      volume := by
    have h1 : Integrable (fun q : ℝ × ℝ ↦
        (pdf X₁ (visibleDopplerCondMeasure b ϕu σ₁ 1) volume q).toReal • (1 : ℝ)) volume :=
      (MeasureTheory.pdf.integrable_pdf_smul_iff (X := X₁) (μ := volume)
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) volume)).mpr
        (integrable_const _)
    simpa [jointDelayDopplerCondPDF_apply, X₁] using h1
  have hpdf2_int : Integrable (fun q : ℝ × ℝ ↦
      jointDelayDopplerCondPDF r R c v b ϕu σ₁ (-1) q.1 q.2) volume := by
    have h2 : Integrable (fun q : ℝ × ℝ ↦
        (pdf X₁ (visibleDopplerCondMeasure b ϕu σ₁ (-1)) volume q).toReal • (1 : ℝ)) volume :=
      (MeasureTheory.pdf.integrable_pdf_smul_iff (X := X₁) (μ := volume)
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) volume)).mpr
        (integrable_const _)
    simpa [jointDelayDopplerCondPDF_apply, X₁] using h2
  have hsum_swap : Integrable (fun p : ℝ × ℝ ↦
      jointDelayDopplerCondPDF r R c v b ϕu σ₁ 1 p.2 p.1 +
        jointDelayDopplerCondPDF r R c v b ϕu σ₁ (-1) p.2 p.1) volume := by
    have hswap : Integrable (fun p : ℝ × ℝ ↦
        jointDelayDopplerCondPDF r R c v b ϕu σ₁ 1 p.2 p.1 +
          jointDelayDopplerCondPDF r R c v b ϕu σ₁ (-1) p.2 p.1) volume :=
      (measurePreserving_swap_volume.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr (hpdf1_int.add hpdf2_int)
    exact hswap
  let Cbd : ℝ := max M 0 *
    (availabilityProb N b ϕu σ₁ / (2 * c ^ 2 * propDelay r R c (minCentralAngle b ϕu) ^ 2))
  have hm_scat : Measurable (fun p : ℝ × ℝ ↦ scatteringFunction N r R c v b ϕu σ₁ p.1 p.2) := by
    simp only [scatteringFunction_def, jointDelayDopplerCondPDF_def]
    have hm1 : Measurable (pdf X₁ (visibleDopplerCondMeasure b ϕu σ₁ 1) volume) :=
      measurable_pdf _ _ _
    have hm2 : Measurable (pdf X₁ (visibleDopplerCondMeasure b ϕu σ₁ (-1)) volume) :=
      measurable_pdf _ _ _
    exact (measurable_const.div (measurable_const.mul (measurable_fst.pow_const 2))).mul
      (((hm1.comp measurable_swap).ennreal_toReal).add
        ((hm2.comp measurable_swap).ennreal_toReal))
  refine (hsum_swap.const_mul Cbd).mono' (hm_scat.aestronglyMeasurable.smul hHm) ?_
  filter_upwards [measurePreserving_swap_volume.quasiMeasurePreserving.ae
      (jointDelayDopplerCondPDF_ae_zero_of_notMem hr hrR hc hv hb hϕu hσ₁ hvis (Or.inl rfl)),
    measurePreserving_swap_volume.quasiMeasurePreserving.ae
      (jointDelayDopplerCondPDF_ae_zero_of_notMem hr hrR hc hv hb hϕu hσ₁ hvis (Or.inr rfl))]
    with p hp1 hp2
  by_cases hp : p ∈ ddSupportBox r R c v b ϕu σ₁
  · have hτ0 : 0 < propDelay r R c (minCentralAngle b ϕu) := propDelay_pos hr hrR hc _
    have hτ_le : propDelay r R c (minCentralAngle b ϕu) ≤ p.1 := hp.1.1
    have hden_le : availabilityProb N b ϕu σ₁ / (2 * c ^ 2 * p.1 ^ 2) ≤
        availabilityProb N b ϕu σ₁ / (2 * c ^ 2 * propDelay r R c (minCentralAngle b ϕu) ^ 2) := by
      have hpa : 0 ≤ availabilityProb N b ϕu σ₁ := availabilityProb_nonneg_sc N hb ϕu σ₁
      exact div_le_div_of_nonneg_left hpa (by positivity)
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hτ_le) (by positivity))
    have hscat_nn := scatteringFunction_nonneg (N := N) (ϕu := ϕu) (σ₁ := σ₁) r R c v hb p.1 p.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscat_nn]
    have h_normH : ‖H p‖ ≤ max M 0 := (hM p hp).trans (le_max_left _ _)
    calc scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 * ‖H p‖
        ≤ scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 * max M 0 :=
            mul_le_mul_of_nonneg_left h_normH hscat_nn
      _ ≤ ((availabilityProb N b ϕu σ₁ / (2 * c ^ 2 * propDelay r R c (minCentralAngle b ϕu) ^ 2)) *
            (jointDelayDopplerCondPDF r R c v b ϕu σ₁ 1 p.2 p.1 +
              jointDelayDopplerCondPDF r R c v b ϕu σ₁ (-1) p.2 p.1)) * max M 0 := by
            refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
            rw [scatteringFunction_apply]
            exact mul_le_mul_of_nonneg_right hden_le
              (add_nonneg (jointDelayDopplerCondPDF_nonneg _ _ _ _ _ _ _ _ _ _)
                (jointDelayDopplerCondPDF_nonneg _ _ _ _ _ _ _ _ _ _))
      _ = Cbd * (jointDelayDopplerCondPDF r R c v b ϕu σ₁ 1 p.2 p.1 +
            jointDelayDopplerCondPDF r R c v b ϕu σ₁ (-1) p.2 p.1) := by dsimp [Cbd]; ring
  · have hp_swap : Prod.swap p ∉
        Icc (-v) v ×ˢ Icc (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁) := by
      intro hs; exact hp ⟨hs.2, hs.1⟩
    simp only [Prod.fst_swap, Prod.snd_swap] at hp1 hp2
    rw [scatteringFunction_apply, hp1 hp_swap, hp2 hp_swap, add_zero, mul_zero, zero_smul,
      norm_zero, mul_zero]

private lemma integral_chosenSatellite_eq_scatteringFunction (N : ℕ)
    {r R c v b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ × ℝ → E} (hHm : Measurable H)
    (hH_bd : ∃ M : ℝ, ∀ p ∈ ddSupportBox r R c v b ϕu σ₁, ‖H p‖ ≤ M) :
    ∫ p : ℝ × ℝ, scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 • H p ∂volume =
      availabilityProb N b ϕu σ₁ •
        ∫ ω, visibleGainRV r R ϕu ω •
          H (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω)
          ∂(visibleSatMeasure b ϕu σ₁) := by
  have := isProbabilityMeasure_visibleSatMeasure hb ⟨hϕu.1.le, hϕu.2⟩ ⟨hσ₁.1, hσ₁.2.le⟩ hvis
  obtain ⟨M, hM⟩ := hH_bd
  let X₁ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun ω ↦
    (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω)
  let Bswap : Set (ℝ × ℝ) :=
    Icc (-v) v ×ˢ Icc (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁)
  let K : ℝ × ℝ → E := Bswap.indicator fun q ↦ (c ^ 2 * q.2 ^ 2)⁻¹ • H (q.2, q.1)
  have hKm : Measurable K := (measurable_const.mul (measurable_snd.pow_const 2)).inv.smul
    (hHm.comp (measurable_snd.prodMk measurable_fst)) |>.indicator (measurableSet_Icc.prod
      measurableSet_Icc)
  have hK_bd : ∀ q, ‖K q‖ ≤
      (c ^ 2 * propDelay r R c (minCentralAngle b ϕu) ^ 2)⁻¹ * max M 0 := fun q ↦ by
    dsimp [K]; rw [indicator_apply]; split_ifs with hq
    · have hτ0 : 0 < propDelay r R c (minCentralAngle b ϕu) := propDelay_pos hr hrR hc _
      have hτ : (c ^ 2 * q.2 ^ 2)⁻¹ ≤ (c ^ 2 * propDelay r R c (minCentralAngle b ϕu) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hq.2.1])
          hq.2.1) (by positivity))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul hτ ((hM (q.2, q.1) ⟨hq.2, hq.1⟩).trans (le_max_left _ _))
        (norm_nonneg _) (by positivity)
    · rw [norm_zero]; exact mul_nonneg (by positivity) (le_max_right _ _)
  have h_cond_eq : ∀ {a : ℝ} (ha : a = 1 ∨ a = -1),
      ∫ ω, visibleGainRV r R ϕu ω •
          H (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω)
          ∂(visibleDopplerCondMeasure b ϕu σ₁ a) =
        ∫ p : ℝ × ℝ, ((c ^ 2 * p.1 ^ 2)⁻¹ *
          jointDelayDopplerCondPDF r R c v b ϕu σ₁ a p.2 p.1) • H p ∂volume := fun {a} ha ↦ by
    have := isProbabilityMeasure_visibleDopplerCondMeasure hb ⟨hϕu.1.le, hϕu.2⟩
      ⟨hσ₁.1, hσ₁.2.le⟩ hvis ha
    have := hasPDF_visibleDelayDopplerCond hr hrR hc hv hb hϕu hσ₁ hvis ha
    have hsat_cap : ∀ᵐ ω ∂(visibleDopplerCondMeasure b ϕu σ₁ a), ω.1 ∈ visibleCap b ϕu σ₁ := by
      have h1 : ∀ᵐ ω ∂(visibleSatMeasure b ϕu σ₁), ω.1 ∈ visibleCap b ϕu σ₁ := by
        rw [ae_iff, visibleSatMeasure_def, ProbabilityTheory.cond_apply
          (measurable_fst (measurableSet_visibleCap_sc b ϕu σ₁)),
          show (Prod.fst ⁻¹' visibleCap b ϕu σ₁) ∩ {ω | ¬ω.1 ∈ visibleCap b ϕu σ₁} = ∅ from
            eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ ↦ h2 h1, measure_empty, mul_zero]
      rw [ae_iff, visibleDopplerCondMeasure_def, ProbabilityTheory.cond_apply
        (measurableSet_eq_fun (by simp only [visibleMarkRV_def]; fun_prop) measurable_const),
        measure_mono_null inter_subset_right (ae_iff.mp h1), mul_zero]
    have hae_K : (fun ω ↦ visibleGainRV r R ϕu ω •
        H (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω)) =ᵐ[
          visibleDopplerCondMeasure b ϕu σ₁ a] fun ω ↦ K (X₁ ω) := by
      filter_upwards [hsat_cap] with ω hω
      have hmem := visibleCap_delay_doppler_mem hr hrR hc hv.le hb ⟨hϕu.1.le, hϕu.2⟩
        ⟨hσ₁.1, hσ₁.2.le⟩ hvis hω
      dsimp [K, X₁]
      rw [indicator_of_mem (show X₁ ω ∈ Bswap from ⟨hmem.2, hmem.1⟩),
        visibleGain_eq_inv_c_sq_delay_sq hr hrR hc ϕu ω]
    rw [integral_congr_ae hae_K, ← MeasureTheory.pdf.integral_pdf_smul (X := X₁)
      (μ := volume) hKm.aestronglyMeasurable,
      ← measurePreserving_swap_volume.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (fun q : ℝ × ℝ ↦
          (pdf X₁ (visibleDopplerCondMeasure b ϕu σ₁ a) volume q).toReal • K q)]
    refine integral_congr_ae ?_
    filter_upwards [measurePreserving_swap_volume.quasiMeasurePreserving.ae
      (jointDelayDopplerCondPDF_ae_zero_of_notMem hr hrR hc hv hb hϕu hσ₁ hvis ha)] with p hp
    dsimp only [MeasurableEquiv.prodComm, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      Prod.swap] at hp ⊢
    simp only [K, indicator_apply]
    by_cases hps : (p.2, p.1) ∈ Bswap
    · rw [itel_sc hps, jointDelayDopplerCondPDF_apply, smul_smul, mul_comm, Prod.mk.eta]
    · rw [iter_sc hps, smul_zero, hp hps, mul_zero, zero_smul]
  have h1 := h_cond_eq (Or.inl rfl)
  have h2 := h_cond_eq (Or.inr rfl)
  have hint_pos : ∀ (a : ℝ) (ha : a = 1 ∨ a = -1),
      Integrable (fun ω ↦ visibleGainRV r R ϕu ω •
          H (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω))
        (visibleDopplerCondMeasure b ϕu σ₁ a) := fun a ha ↦ by
    have := isProbabilityMeasure_visibleDopplerCondMeasure hb ⟨hϕu.1.le, hϕu.2⟩
      ⟨hσ₁.1, hσ₁.2.le⟩ hvis ha
    have hsat_cap : ∀ᵐ ω ∂(visibleDopplerCondMeasure b ϕu σ₁ a), ω.1 ∈ visibleCap b ϕu σ₁ := by
      have h1' : ∀ᵐ ω ∂(visibleSatMeasure b ϕu σ₁), ω.1 ∈ visibleCap b ϕu σ₁ := by
        rw [ae_iff, visibleSatMeasure_def, ProbabilityTheory.cond_apply
          (measurable_fst (measurableSet_visibleCap_sc b ϕu σ₁)),
          show (Prod.fst ⁻¹' visibleCap b ϕu σ₁) ∩ {ω | ¬ω.1 ∈ visibleCap b ϕu σ₁} = ∅ from
            eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ ↦ h2 h1, measure_empty, mul_zero]
      rw [ae_iff, visibleDopplerCondMeasure_def, ProbabilityTheory.cond_apply
        (measurableSet_eq_fun (by simp only [visibleMarkRV_def]; fun_prop) measurable_const),
        measure_mono_null inter_subset_right (ae_iff.mp h1'), mul_zero]
    refine Integrable.of_bound
      ((measurable_visibleGainRV_sc r R ϕu).aestronglyMeasurable.smul
        (hHm.comp ((measurable_visibleDelayRV_sc r R c ϕu).prodMk
          (measurable_visibleDopplerRV_sc r R v b ϕu))).aestronglyMeasurable)
      (channelGain r R (minCentralAngle b ϕu) * max M 0) ?_
    filter_upwards [hsat_cap] with ω hω
    have hmem := visibleCap_delay_doppler_mem hr hrR hc hv.le hb ⟨hϕu.1.le, hϕu.2⟩
      ⟨hσ₁.1, hσ₁.2.le⟩ hvis hω
    have hg_le : visibleGainRV r R ϕu ω ≤ channelGain r R (minCentralAngle b ϕu) := by
      have h0 : 0 ≤ minCentralAngle b ϕu := minCentralAngle_apply b ϕu ▸ le_max_left _ _
      have hπ : σ₁ ≤ π := hσ₁.2.le.trans (by linarith [pi_pos])
      have hσ : centralAngle ϕu ω.1.1 ω.1.2 ∈ Icc (minCentralAngle b ϕu) σ₁ :=
        image_centralAngle_visibleCap hb.1.le hb.2 hϕu.1.le hϕu.2 hσ₁.2.le hvis.le ▸ ⟨ω.1, hω, rfl⟩
      rw [visibleGainRV_apply]
      exact (strictAntiOn_channelGain hr hrR h0 hπ).antitoneOn ⟨le_rfl, (minCentralAngle_apply
        b ϕu ▸ max_lt hσ₁.1 hvis).le⟩ hσ hσ.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by rw [visibleGainRV_apply]; exact
      (channelGain_pos hr hrR _).le)]
    exact mul_le_mul hg_le ((hM _ hmem).trans (le_max_left _ _)) (norm_nonneg _)
      (channelGain_pos hr hrR _).le
  have hint_sat :
      ∫ ω, visibleGainRV r R ϕu ω •
          H (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω)
          ∂(visibleSatMeasure b ϕu σ₁) =
        (1 / 2 : ℝ) • (∫ ω, visibleGainRV r R ϕu ω •
            H (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω)
            ∂(visibleDopplerCondMeasure b ϕu σ₁ 1)) +
          (1 / 2 : ℝ) • (∫ ω, visibleGainRV r R ϕu ω •
            H (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω)
            ∂(visibleDopplerCondMeasure b ϕu σ₁ (-1))) := by
    rw [visibleSatMeasure_eq_half_add_sc hb ϕu σ₁,
      integral_add_measure ((hint_pos 1 (Or.inl rfl)).smul_measure (by simp))
        ((hint_pos (-1) (Or.inr rfl)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [hint_sat, h1, h2]
  have hint_p : ∀ {a : ℝ} (ha : a = 1 ∨ a = -1),
      Integrable (fun p : ℝ × ℝ ↦ ((c ^ 2 * p.1 ^ 2)⁻¹ *
        jointDelayDopplerCondPDF r R c v b ϕu σ₁ a p.2 p.1) • H p) volume := fun {a} ha ↦ by
    have := isProbabilityMeasure_visibleDopplerCondMeasure hb ⟨hϕu.1.le, hϕu.2⟩
      ⟨hσ₁.1, hσ₁.2.le⟩ hvis ha
    have := hasPDF_visibleDelayDopplerCond hr hrR hc hv hb hϕu hσ₁ hvis ha
    have hm_X : Measurable X₁ :=
      (measurable_visibleDopplerRV_sc r R v b ϕu).prodMk (measurable_visibleDelayRV_sc r R c ϕu)
    have hK_int : Integrable (fun q ↦
        (pdf X₁ (visibleDopplerCondMeasure b ϕu σ₁ a) volume q).toReal • K q) volume :=
      (MeasureTheory.pdf.integrable_pdf_smul_iff (X := X₁) (μ := volume)
        hKm.aestronglyMeasurable).mpr (Integrable.of_bound (hKm.comp hm_X).aestronglyMeasurable
          ((c ^ 2 * propDelay r R c (minCentralAngle b ϕu) ^ 2)⁻¹ * max M 0)
          (Eventually.of_forall fun ω ↦ hK_bd (X₁ ω)))
    have hcomp : Integrable (fun p : ℝ × ℝ ↦
        (pdf X₁ (visibleDopplerCondMeasure b ϕu σ₁ a) volume (p.2, p.1)).toReal • K (p.2, p.1))
        volume :=
      (measurePreserving_swap_volume.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr hK_int
    refine hcomp.congr ?_
    filter_upwards [measurePreserving_swap_volume.quasiMeasurePreserving.ae
      (jointDelayDopplerCondPDF_ae_zero_of_notMem hr hrR hc hv hb hϕu hσ₁ hvis ha)] with p hp
    dsimp only [Prod.swap] at hp ⊢
    simp only [K, indicator_apply]
    by_cases hps : (p.2, p.1) ∈ Bswap
    · rw [itel_sc hps, jointDelayDopplerCondPDF_apply, smul_smul, mul_comm, Prod.mk.eta]
    · rw [iter_sc hps, smul_zero, hp hps, mul_zero, zero_smul]
  have hp1 : Integrable (fun p : ℝ × ℝ ↦ (availabilityProb N b ϕu σ₁ / 2) •
      (((c ^ 2 * p.1 ^ 2)⁻¹ * jointDelayDopplerCondPDF r R c v b ϕu σ₁ 1 p.2 p.1) • H p))
      volume := MeasureTheory.Integrable.smul _ (hint_p (Or.inl rfl))
  have hp2 : Integrable (fun p : ℝ × ℝ ↦ (availabilityProb N b ϕu σ₁ / 2) •
      (((c ^ 2 * p.1 ^ 2)⁻¹ * jointDelayDopplerCondPDF r R c v b ϕu σ₁ (-1) p.2 p.1) • H p))
      volume := MeasureTheory.Integrable.smul _ (hint_p (Or.inr rfl))
  rw [smul_add, smul_smul, smul_smul, mul_one_div, ← integral_smul, ← integral_smul,
    ← integral_add hp1 hp2]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp only [smul_smul, ← add_smul, scatteringFunction_apply]
  congr 1; ring

private lemma integral_channelModel_eq_scatteringFunction {N : ℕ} (hN : 1 ≤ N)
    {r R c v b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ × ℝ → E} (hHm : Measurable H)
    (hH_bd : ∃ M : ℝ, ∀ p ∈ ddSupportBox r R c v b ϕu σ₁, ‖H p‖ ≤ M) :
    ∫ s, (hasVisibleSatEvent N b ϕu σ₁).indicator (fun s ↦
        visibleGainRV r R ϕu (chosenSatellite b ϕu σ₁ s) •
          H (visibleDelayRV r R c ϕu (chosenSatellite b ϕu σ₁ s),
             visibleDopplerRV r R v b ϕu (chosenSatellite b ϕu σ₁ s))) s
        ∂(channelModelMeasure N b) =
      ∫ p : ℝ × ℝ, scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 • H p ∂volume := by
  have := isProbabilityMeasure_nbppMeasure N hb.1 hb.2
  have := isProbabilityMeasure_ccuPermMeasure N
  have := isProbabilityMeasure_channelModelMeasure N hb.1 hb.2
  have hm_ev : MeasurableSet (hasVisibleSatEvent N b ϕu σ₁) :=
    measurableSet_hasVisibleSatEvent N b ϕu σ₁
  have hm_ch : Measurable (chosenSatellite b ϕu σ₁ (N := N)) :=
    measurable_chosenSatellite b ϕu σ₁ N
  have hm_F : Measurable (fun ω : (ℝ × ℝ) × ℝ ↦ visibleGainRV r R ϕu ω •
      H (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω)) :=
    (measurable_visibleGainRV_sc r R ϕu).smul
      (hHm.comp ((measurable_visibleDelayRV_sc r R c ϕu).prodMk
        (measurable_visibleDopplerRV_sc r R v b ϕu)))
  rw [integral_indicator hm_ev]
  have hcond_eq :
      ∫ s in hasVisibleSatEvent N b ϕu σ₁,
          visibleGainRV r R ϕu (chosenSatellite b ϕu σ₁ s) •
            H (visibleDelayRV r R c ϕu (chosenSatellite b ϕu σ₁ s),
               visibleDopplerRV r R v b ϕu (chosenSatellite b ϕu σ₁ s))
          ∂(channelModelMeasure N b) =
        availabilityProb N b ϕu σ₁ •
          ∫ s, visibleGainRV r R ϕu (chosenSatellite b ϕu σ₁ s) •
              H (visibleDelayRV r R c ϕu (chosenSatellite b ϕu σ₁ s),
                 visibleDopplerRV r R v b ϕu (chosenSatellite b ϕu σ₁ s))
            ∂(ProbabilityTheory.cond (channelModelMeasure N b) (hasVisibleSatEvent N b ϕu σ₁)) := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def,
      channelModelMeasure_real_hasVisibleSatEvent N hb.1 hb.2 ϕu σ₁, smul_smul,
      mul_inv_cancel₀ (availabilityProb_pos_sc hN hb ⟨hϕu.1.le, hϕu.2⟩ ⟨hσ₁.1, hσ₁.2.le⟩
        hvis).ne', one_smul]
  rw [hcond_eq, ← integral_map hm_ch.aemeasurable hm_F.aestronglyMeasurable,
    map_cond_channelModelMeasure_chosenSatellite hN hb ⟨hϕu.1.le, hϕu.2⟩ ⟨hσ₁.1, hσ₁.2.le⟩ hvis,
    ← integral_chosenSatellite_eq_scatteringFunction N hr hrR hc hv hb hϕu hσ₁ hvis hHm hH_bd]

private lemma integrable_channelModel_chosen_mul {N : ℕ} {r R c v b ϕu σ₁ : ℝ}
    (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ × ℝ → E} (hHm : Measurable H)
    (hH_bd : ∃ M : ℝ, ∀ p ∈ ddSupportBox r R c v b ϕu σ₁, ‖H p‖ ≤ M) :
    Integrable (fun s ↦ (hasVisibleSatEvent N b ϕu σ₁).indicator (fun s ↦
        visibleGainRV r R ϕu (chosenSatellite b ϕu σ₁ s) •
          H (visibleDelayRV r R c ϕu (chosenSatellite b ϕu σ₁ s),
             visibleDopplerRV r R v b ϕu (chosenSatellite b ϕu σ₁ s))) s)
      (channelModelMeasure N b) := by
  have := isProbabilityMeasure_channelModelMeasure N hb.1 hb.2
  have hm_ev : MeasurableSet (hasVisibleSatEvent N b ϕu σ₁) :=
    measurableSet_hasVisibleSatEvent N b ϕu σ₁
  have hm_ch : Measurable (chosenSatellite b ϕu σ₁ (N := N)) :=
    measurable_chosenSatellite b ϕu σ₁ N
  have hm_F : Measurable (fun ω : (ℝ × ℝ) × ℝ ↦ visibleGainRV r R ϕu ω •
      H (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω)) :=
    (measurable_visibleGainRV_sc r R ϕu).smul
      (hHm.comp ((measurable_visibleDelayRV_sc r R c ϕu).prodMk
        (measurable_visibleDopplerRV_sc r R v b ϕu)))
  obtain ⟨M, hM⟩ := hH_bd
  refine Integrable.of_bound ((hm_F.comp hm_ch).indicator hm_ev).aestronglyMeasurable
    (channelGain r R (minCentralAngle b ϕu) * max M 0) (Eventually.of_forall fun s ↦ ?_)
  classical
  rw [indicator_apply]; split_ifs with hs
  · have hmem := visibleCap_delay_doppler_mem hr hrR hc hv.le hb ⟨hϕu.1.le, hϕu.2⟩
      ⟨hσ₁.1, hσ₁.2.le⟩ hvis (chosenSatellite_mem_visibleCap hs)
    have h0 : 0 ≤ minCentralAngle b ϕu := minCentralAngle_apply b ϕu ▸ le_max_left _ _
    have hπ : σ₁ ≤ π := hσ₁.2.le.trans (by linarith [pi_pos])
    have hσ : centralAngle ϕu (chosenSatellite b ϕu σ₁ s).1.1 (chosenSatellite b ϕu σ₁ s).1.2 ∈
        Icc (minCentralAngle b ϕu) σ₁ :=
      image_centralAngle_visibleCap hb.1.le hb.2 hϕu.1.le hϕu.2 hσ₁.2.le hvis.le ▸
        ⟨(chosenSatellite b ϕu σ₁ s).1, chosenSatellite_mem_visibleCap hs, rfl⟩
    have hg_le : visibleGainRV r R ϕu (chosenSatellite b ϕu σ₁ s) ≤
        channelGain r R (minCentralAngle b ϕu) := by
      rw [visibleGainRV_apply]
      exact (strictAntiOn_channelGain hr hrR h0 hπ).antitoneOn
        ⟨le_rfl, (minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis).le⟩ hσ hσ.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by rw [visibleGainRV_apply]; exact
      (channelGain_pos hr hrR _).le)]
    exact mul_le_mul hg_le ((hM _ hmem).trans (le_max_left _ _)) (norm_nonneg _)
      (channelGain_pos hr hrR _).le
  · rw [norm_zero]
    exact mul_nonneg (channelGain_pos hr hrR _).le (le_max_right _ _)

private lemma exp_neg_two_pi_I_mul_conj (ν : ℝ) :
    Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ)) *
      starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ))) = 1 := by
  have heq : (-2 * Real.pi * Complex.I * (ν : ℂ)) = ((-2 * Real.pi * ν : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, heq, Complex.norm_exp_ofReal_mul_I, one_pow,
    Complex.ofReal_one]

/-- **Theorem 6 (`\label{thm:scat_func}`, `main.tex:515-520`, Appendix D)**:
the mega-constellation LTV satellite channel is correlation-WSSUS with scattering function
`scatteringFunction N r R c v b ϕu σ₁`. -/
theorem isCorrelationWSSUS_satelliteChannel {N : ℕ} (hN : 1 ≤ N) {r R c v b ϕu σ₁ : ℝ}
    (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    IsCorrelationWSSUS (channelModelMeasure N b)
      (spreadingFunctional r R c v N b ϕu σ₁)
      (fun p ↦ scatteringFunction N r R c v b ϕu σ₁ p.1 p.2) := by
  intro φ ψ
  let H : ℝ × ℝ → ℂ := fun p ↦ φ p * starRingEnd ℂ (ψ p)
  have hHm : Measurable H :=
    φ.continuous.measurable.mul (continuous_star.comp ψ.continuous).measurable
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := φ.decay 0 0
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := ψ.decay 0 0
  have hH_bd : ∃ M : ℝ, ∀ p ∈ ddSupportBox r R c v b ϕu σ₁, ‖H p‖ ≤ M :=
    ⟨C₁ * C₂, fun p _ ↦ by
      have h1 : ‖φ p‖ ≤ C₁ := by simpa [norm_iteratedFDeriv_zero] using hC₁ p
      have h2 : ‖ψ p‖ ≤ C₂ := by simpa [norm_iteratedFDeriv_zero] using hC₂ p
      dsimp [H]; rw [norm_mul, starRingEnd_apply, norm_star]
      exact mul_le_mul h1 h2 (norm_nonneg _) hC₁_pos.le⟩
  have h_id : (fun s ↦ spreadingFunctional r R c v N b ϕu σ₁ s φ *
        starRingEnd ℂ (spreadingFunctional r R c v N b ϕu σ₁ s ψ)) =
      (hasVisibleSatEvent N b ϕu σ₁).indicator fun s ↦
        visibleGainRV r R ϕu (chosenSatellite b ϕu σ₁ s) •
          H (visibleDelayRV r R c ϕu (chosenSatellite b ϕu σ₁ s),
             visibleDopplerRV r R v b ϕu (chosenSatellite b ϕu σ₁ s)) := by
    ext s
    classical
    rw [spreadingFunctional_def, spreadingFunctional_def, indicator_apply, indicator_apply,
      indicator_apply]
    split_ifs with hs
    · set ω := chosenSatellite b ϕu σ₁ s
      have hg_nn : 0 ≤ visibleGainRV r R ϕu ω := by
        rw [visibleGainRV_apply]; exact (channelGain_pos hr hrR _).le
      simp only [map_mul, Complex.conj_ofReal, Complex.real_smul]
      rw [show (√(visibleGainRV r R ϕu ω) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (visibleDopplerRV r R v b ϕu ω : ℂ)) *
            φ (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω) *
            ((√(visibleGainRV r R ϕu ω) : ℂ) *
              starRingEnd ℂ
                (Complex.exp (-2 * Real.pi * Complex.I * (visibleDopplerRV r R v b ϕu ω : ℂ))) *
              starRingEnd ℂ (ψ (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω))) =
          ((√(visibleGainRV r R ϕu ω) * √(visibleGainRV r R ϕu ω) : ℝ) : ℂ) *
            (Complex.exp (-2 * Real.pi * Complex.I * (visibleDopplerRV r R v b ϕu ω : ℂ)) *
              starRingEnd ℂ
                (Complex.exp (-2 * Real.pi * Complex.I * (visibleDopplerRV r R v b ϕu ω : ℂ)))) *
            H (visibleDelayRV r R c ϕu ω, visibleDopplerRV r R v b ϕu ω) by
          dsimp [H]; push_cast; ring,
        Real.mul_self_sqrt hg_nn, exp_neg_two_pi_I_mul_conj, mul_one]
    · simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h_id]
    exact integrable_channelModel_chosen_mul hr hrR hc hv hb hϕu hσ₁ hvis hHm hH_bd
  · exact (integrable_scatteringFunction_mul N hr hrR hc hv hb hϕu hσ₁ hvis
      hHm.aestronglyMeasurable hH_bd).congr (Eventually.of_forall fun p ↦ by
        simp [Complex.real_smul, H, mul_assoc])
  · rw [h_id, integral_channelModel_eq_scatteringFunction hN hr hrR hc hv hb hϕu hσ₁ hvis
      hHm hH_bd]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp [Complex.real_smul, H, mul_assoc]

/-- **LTV waveform correlation (`Theorem 6`, `Definition 2`, `main.tex:480-485, 515-520`)**:
applying `IsCorrelationWSSUS` via a smooth compactly supported Schwartz cutoff on the
delay-Doppler box yields the second-order time-domain cross-correlation of `ltvChannelOp` for
Schwartz input waveforms `x, y : 𝓢(ℝ, ℂ)`. -/
theorem IsCorrelationWSSUS.ltvWaveformCorr {N : ℕ} {r R c v b ϕu σ₁ : ℝ}
    (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁)
    (hW : IsCorrelationWSSUS (channelModelMeasure N b)
      (spreadingFunctional r R c v N b ϕu σ₁)
      (fun p ↦ scatteringFunction N r R c v b ϕu σ₁ p.1 p.2))
    (x y : 𝓢(ℝ, ℂ)) (t₁ t₂ : ℝ) :
    ∫ s, ltvChannelOp r R c v N b ϕu σ₁ s x t₁ *
        starRingEnd ℂ (ltvChannelOp r R c v N b ϕu σ₁ s y t₂) ∂(channelModelMeasure N b) =
      ∫ p : ℝ × ℝ, (scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * ((t₁ - t₂ : ℝ) : ℂ) * (p.2 : ℂ)) *
          x (t₁ - p.1) * starRingEnd ℂ (y (t₂ - p.1))) ∂volume := by
  let R₀ : ℝ := max (propDelay r R c σ₁) v + 1
  have hR₀ : 0 < R₀ := by positivity
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨R₀, R₀ + 1, hR₀, by linarith⟩
  have hχ_one : ∀ p ∈ ddSupportBox r R c v b ϕu σ₁, χ p = 1 := fun p hp ↦ by
    refine χ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    have hτ_pos : 0 < p.1 := (propDelay_pos hr hrR hc (minCentralAngle b ϕu)).trans_le hp.1.1
    rw [Real.norm_eq_abs, abs_of_pos hτ_pos, Real.norm_eq_abs]
    exact ⟨hp.1.2.trans (by dsimp [χ, R₀]; linarith [le_max_left (propDelay r R c σ₁) v]),
      (abs_le.mpr hp.2).trans (by dsimp [χ, R₀]; linarith [le_max_right (propDelay r R c σ₁) v])⟩
  let mkKern : 𝓢(ℝ, ℂ) → ℝ → ℝ × ℝ → ℂ := fun z t p ↦
    (χ p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * (t : ℂ)) * z (t - p.1)
  have h_supp : ∀ z t, HasCompactSupport (mkKern z t) := fun z t ↦ by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) χ.rOut)
      fun p hp ↦ ?_
    by_contra hn
    have h0 : χ p = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right]; exact le_of_not_ge (mt mem_closedBall_zero_iff.mpr hn))
    exact hp (by simp [mkKern, h0])
  have h_smooth : ∀ z : 𝓢(ℝ, ℂ), ∀ t : ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mkKern z t) := fun z t ↦ by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ (χ p : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp χ.contDiff
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * (t : ℂ))) :=
      Complex.contDiff_exp.comp
        (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul contDiff_const))
    have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ z (t - p.1)) :=
      z.smooth'.comp (contDiff_const.sub contDiff_fst)
    exact (h1.mul h2).mul h3
  let φ₁ : 𝓢(ℝ × ℝ, ℂ) := (h_supp x t₁).toSchwartzMap (h_smooth x t₁)
  let φ₂ : 𝓢(ℝ × ℝ, ℂ) := (h_supp y t₂).toSchwartzMap (h_smooth y t₂)
  have h_ltv1 : ∀ s, ltvChannelOp r R c v N b ϕu σ₁ s x t₁ =
      spreadingFunctional r R c v N b ϕu σ₁ s φ₁ := fun s ↦
    ltvChannelOp_eq_of_mem fun τ ν hs hτ hν ↦ by
      have hmem := visibleCap_delay_doppler_mem hr hrR hc hv.le hb ⟨hϕu.1.le, hϕu.2⟩
        ⟨hσ₁.1, hσ₁.2.le⟩ hvis (chosenSatellite_mem_visibleCap hs)
      rw [← hτ, ← hν] at hmem
      simp [φ₁, mkKern, hχ_one (τ, ν) hmem]
  have h_ltv2 : ∀ s, ltvChannelOp r R c v N b ϕu σ₁ s y t₂ =
      spreadingFunctional r R c v N b ϕu σ₁ s φ₂ := fun s ↦
    ltvChannelOp_eq_of_mem fun τ ν hs hτ hν ↦ by
      have hmem := visibleCap_delay_doppler_mem hr hrR hc hv.le hb ⟨hϕu.1.le, hϕu.2⟩
        ⟨hσ₁.1, hσ₁.2.le⟩ hvis (chosenSatellite_mem_visibleCap hs)
      rw [← hτ, ← hν] at hmem
      simp [φ₂, mkKern, hχ_one (τ, ν) hmem]
  simp_rw [h_ltv1, h_ltv2, (hW φ₁ φ₂).2.2]
  refine integral_congr_ae ?_
  filter_upwards [measurePreserving_swap_volume.quasiMeasurePreserving.ae
      (jointDelayDopplerCondPDF_ae_zero_of_notMem hr hrR hc hv hb hϕu hσ₁ hvis (Or.inl rfl)),
    measurePreserving_swap_volume.quasiMeasurePreserving.ae
      (jointDelayDopplerCondPDF_ae_zero_of_notMem hr hrR hc hv hb hϕu hσ₁ hvis (Or.inr rfl))]
    with p hp1 hp2
  by_cases hp : p ∈ ddSupportBox r R c v b ϕu σ₁
  · have hc1 : χ p = 1 := hχ_one p hp
    have hexp_conj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * (t₂ : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I * (p.2 : ℂ) * (t₂ : ℂ)) := by
      have harg : 2 * Real.pi * Complex.I * (p.2 : ℂ) * (t₂ : ℂ) =
          ((2 * Real.pi * p.2 * t₂ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; push_cast; ring
    have hφ1 : φ₁ p = mkKern x t₁ p := rfl
    have hφ2 : φ₂ p = mkKern y t₂ p := rfl
    rw [hφ1, hφ2]
    simp only [mkKern, hc1, Complex.ofReal_one, one_mul, map_mul, hexp_conj]
    rw [show (Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) * (t₁ : ℂ)) * x (t₁ - p.1)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (p.2 : ℂ) * (t₂ : ℂ)) *
            starRingEnd ℂ (y (t₂ - p.1))) =
        (Complex.exp (2 * Real.pi * Complex.I * ((t₁ - t₂ : ℝ) : ℂ) * (p.2 : ℂ)) *
          x (t₁ - p.1) * starRingEnd ℂ (y (t₂ - p.1))) by
      rw [show 2 * Real.pi * Complex.I * ((t₁ - t₂ : ℝ) : ℂ) * (p.2 : ℂ) =
          (2 * Real.pi * Complex.I * (p.2 : ℂ) * (t₁ : ℂ)) +
          (-2 * Real.pi * Complex.I * (p.2 : ℂ) * (t₂ : ℂ)) by push_cast; ring, Complex.exp_add]
      ring]
  · have hp_swap : Prod.swap p ∉
        Icc (-v) v ×ˢ Icc (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁) :=
      fun hs ↦ hp ⟨hs.2, hs.1⟩
    simp only [Prod.fst_swap, Prod.snd_swap] at hp1 hp2
    simp [scatteringFunction_apply, hp1 hp_swap, hp2 hp_swap]

/-! ### Scattering-function moment identities (`main.tex:584-602, 633`) -/

/-- Total integral of the scattering function equals average channel power gain
`ρ² = p_a E[\overline{G}]` (`main.tex:587, 633`). -/
theorem integral_scatteringFunction_eq_avgChannelGainSq {N : ℕ}
    {r R c v b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    ∫ p : ℝ × ℝ, scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 ∂volume =
      avgChannelGainSq N r R b ϕu σ₁ := by
  have h := integral_chosenSatellite_eq_scatteringFunction N hr hrR hc hv hb hϕu hσ₁ hvis
    (H := fun _ : ℝ × ℝ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ _ ↦ by norm_num⟩
  simpa [avgChannelGainSq_apply] using h

/-- Normalized scattering probability measure on `ℝ × ℝ` with density `C(τ, ν) / ρ²`
(`main.tex:633`). -/
noncomputable def normalizedScatteringMeasure (N : ℕ) (r R c v b ϕu σ₁ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p : ℝ × ℝ ↦
    ENNReal.ofReal (scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 / avgChannelGainSq N r R b ϕu σ₁)

theorem normalizedScatteringMeasure_def (N : ℕ) (r R c v b ϕu σ₁ : ℝ) :
    normalizedScatteringMeasure N r R c v b ϕu σ₁ =
      volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal
          (scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 / avgChannelGainSq N r R b ϕu σ₁) := by
  rfl

/-- For `N ≥ 1` and a nonempty visible cap, the normalized scattering function `C(τ, ν) / ρ²`
defines a probability measure (`main.tex:633`). -/
theorem isProbabilityMeasure_normalizedScatteringMeasure {N : ℕ} (hN : 1 ≤ N)
    {r R c v b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    IsProbabilityMeasure (normalizedScatteringMeasure N r R c v b ϕu σ₁) := by
  have := isProbabilityMeasure_visibleSatMeasure hb ⟨hϕu.1.le, hϕu.2⟩ ⟨hσ₁.1, hσ₁.2.le⟩ hvis
  have hint : Integrable (fun p : ℝ × ℝ ↦ scatteringFunction N r R c v b ϕu σ₁ p.1 p.2) volume := by
    simpa only [smul_eq_mul, mul_one] using
      integrable_scatteringFunction_mul N hr hrR hc hv hb hϕu hσ₁ hvis
        (H := fun _ : ℝ × ℝ ↦ (1 : ℝ)) aestronglyMeasurable_const ⟨1, fun _ _ ↦ by norm_num⟩
  have hint_div : Integrable (fun p : ℝ × ℝ ↦
      scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 / avgChannelGainSq N r R b ϕu σ₁) volume :=
    hint.div_const _
  have hρ_pos : 0 < avgChannelGainSq N r R b ϕu σ₁ := by
    have hpa := availabilityProb_pos_sc hN hb ⟨hϕu.1.le, hϕu.2⟩ ⟨hσ₁.1, hσ₁.2.le⟩ hvis
    have hsat_cap : ∀ᵐ ω ∂(visibleSatMeasure b ϕu σ₁), ω.1 ∈ visibleCap b ϕu σ₁ := by
      rw [ae_iff, visibleSatMeasure_def, ProbabilityTheory.cond_apply
        (measurable_fst (measurableSet_visibleCap_sc b ϕu σ₁)),
        show (Prod.fst ⁻¹' visibleCap b ϕu σ₁) ∩ {ω | ¬ω.1 ∈ visibleCap b ϕu σ₁} = ∅ from
          eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ ↦ h2 h1, measure_empty, mul_zero]
    have hg_int : Integrable (visibleGainRV r R ϕu) (visibleSatMeasure b ϕu σ₁) := by
      refine Integrable.of_bound (measurable_visibleGainRV_sc r R ϕu).aestronglyMeasurable
        (channelGain r R (minCentralAngle b ϕu)) ?_
      filter_upwards [hsat_cap] with ω hω
      have h0 : 0 ≤ minCentralAngle b ϕu := minCentralAngle_apply b ϕu ▸ le_max_left _ _
      have hπ : σ₁ ≤ π := hσ₁.2.le.trans (by linarith [pi_pos])
      have hσ : centralAngle ϕu ω.1.1 ω.1.2 ∈ Icc (minCentralAngle b ϕu) σ₁ :=
        image_centralAngle_visibleCap hb.1.le hb.2 hϕu.1.le hϕu.2 hσ₁.2.le hvis.le ▸ ⟨ω.1, hω, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by rw [visibleGainRV_apply]; exact
        (channelGain_pos hr hrR _).le), visibleGainRV_apply]
      exact (strictAntiOn_channelGain hr hrR h0 hπ).antitoneOn
        ⟨le_rfl, (minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis).le⟩ hσ hσ.1
    have h_low : channelGain r R σ₁ ≤
        ∫ ω, visibleGainRV r R ϕu ω ∂(visibleSatMeasure b ϕu σ₁) := by
      calc channelGain r R σ₁
          = ∫ _, channelGain r R σ₁ ∂(visibleSatMeasure b ϕu σ₁) := by simp
        _ ≤ ∫ ω, visibleGainRV r R ϕu ω ∂(visibleSatMeasure b ϕu σ₁) := by
            refine integral_mono_ae (integrable_const _) hg_int ?_
            filter_upwards [hsat_cap] with ω hω
            have h0 : 0 ≤ minCentralAngle b ϕu := minCentralAngle_apply b ϕu ▸ le_max_left _ _
            have hπ : σ₁ ≤ π := hσ₁.2.le.trans (by linarith [pi_pos])
            have hσ : centralAngle ϕu ω.1.1 ω.1.2 ∈ Icc (minCentralAngle b ϕu) σ₁ :=
              image_centralAngle_visibleCap hb.1.le hb.2 hϕu.1.le hϕu.2 hσ₁.2.le hvis.le ▸
                ⟨ω.1, hω, rfl⟩
            rw [visibleGainRV_apply]
            exact (strictAntiOn_channelGain hr hrR h0 hπ).antitoneOn
              hσ ⟨(minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis).le, le_rfl⟩ hσ.2
    rw [avgChannelGainSq_apply]
    exact mul_pos hpa ((channelGain_pos hr hrR σ₁).trans_le h_low)
  have hnn : ∀ p : ℝ × ℝ,
      0 ≤ scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 / avgChannelGainSq N r R b ϕu σ₁ :=
    fun p ↦ div_nonneg (scatteringFunction_nonneg r R c v hb p.1 p.2) hρ_pos.le
  refine ⟨?_⟩
  rw [normalizedScatteringMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint_div (.of_forall hnn),
    integral_div, integral_scatteringFunction_eq_avgChannelGainSq hr hrR hc hv hb hϕu hσ₁ hvis,
    div_self hρ_pos.ne', ENNReal.ofReal_one]

/-- First delay moment of the normalized scattering function `C(τ, ν) / ρ²` equals `meanDelay`
(`main.tex:595, 633`). -/
theorem integral_scatteringFunction_delay_mean {N : ℕ}
    {r R c v b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    ∫ p : ℝ × ℝ, p.1 *
        (scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 / avgChannelGainSq N r R b ϕu σ₁) ∂volume =
      meanDelay N r R c b ϕu σ₁ := by
  have h := integral_chosenSatellite_eq_scatteringFunction N hr hrR hc hv hb hϕu hσ₁ hvis
    (H := fun p : ℝ × ℝ ↦ p.1) measurable_fst
    ⟨propDelay r R c σ₁, fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_pos ((propDelay_pos hr hrR hc _).trans_le hp.1.1)]
      exact hp.1.2⟩
  simp_rw [smul_eq_mul] at h
  have h1 : (∫ p : ℝ × ℝ, p.1 * (scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 /
      avgChannelGainSq N r R b ϕu σ₁) ∂volume) =
      (avgChannelGainSq N r R b ϕu σ₁)⁻¹ *
        ∫ p : ℝ × ℝ, scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 * p.1 ∂volume := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  rw [h1, h, meanDelay_apply]
  simp_rw [mul_comm (visibleGainRV r R ϕu _) (visibleDelayRV r R c ϕu _)]
  ring

/-- Second central delay moment of the normalized scattering function equals `rmsDelaySpread²`
(`main.tex:591, 633`). -/
theorem integral_scatteringFunction_delay_var {N : ℕ}
    {r R c v b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    ∫ p : ℝ × ℝ, (p.1 - meanDelay N r R c b ϕu σ₁) ^ 2 *
        (scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 / avgChannelGainSq N r R b ϕu σ₁) ∂volume =
      rmsDelaySpread N r R c b ϕu σ₁ ^ 2 := by
  let τbar := meanDelay N r R c b ϕu σ₁
  let M : ℝ := (propDelay r R c σ₁ + |τbar|) ^ 2
  have h := integral_chosenSatellite_eq_scatteringFunction N hr hrR hc hv hb hϕu hσ₁ hvis
    (H := fun p : ℝ × ℝ ↦ (p.1 - τbar) ^ 2) ((measurable_fst.sub measurable_const).pow_const 2)
    ⟨M, fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hτ_pos := (propDelay_pos hr hrR hc _).trans_le hp.1.1
      have habs : |p.1 - τbar| ≤ propDelay r R c σ₁ + |τbar| :=
        (abs_sub _ _).trans (by rw [abs_of_pos hτ_pos]; linarith [hp.1.2])
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2⟩
  simp_rw [smul_eq_mul] at h
  have h1 : (∫ p : ℝ × ℝ, (p.1 - τbar) ^ 2 *
      (scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 / avgChannelGainSq N r R b ϕu σ₁) ∂volume) =
      (avgChannelGainSq N r R b ϕu σ₁)⁻¹ *
        ∫ p : ℝ × ℝ, scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 * (p.1 - τbar) ^ 2 ∂volume := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  have hρ_nn : 0 ≤ avgChannelGainSq N r R b ϕu σ₁ := by
    rw [← integral_scatteringFunction_eq_avgChannelGainSq hr hrR hc hv hb hϕu hσ₁ hvis]
    exact integral_nonneg fun p ↦ scatteringFunction_nonneg r R c v hb p.1 p.2
  have hpa_nn : 0 ≤ availabilityProb N b ϕu σ₁ := availabilityProb_nonneg_sc N hb ϕu σ₁
  have hE_nn : 0 ≤ ∫ ω, (visibleDelayRV r R c ϕu ω - τbar) ^ 2 * visibleGainRV r R ϕu ω
      ∂(visibleSatMeasure b ϕu σ₁) :=
    integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _)
      (by rw [visibleGainRV_apply]; exact (channelGain_pos hr hrR _).le)
  rw [h1, h, rmsDelaySpread_apply, mul_pow, inv_pow,
    Real.sq_sqrt hρ_nn, Real.sq_sqrt (mul_nonneg hpa_nn hE_nn)]
  simp_rw [mul_comm (visibleGainRV r R ϕu _) ((visibleDelayRV r R c ϕu _ - τbar) ^ 2)]

/-- First Doppler moment of the normalized scattering function equals `meanDoppler`
(`main.tex:601, 633`). -/
theorem integral_scatteringFunction_doppler_mean {N : ℕ}
    {r R c v b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    ∫ p : ℝ × ℝ, p.2 *
        (scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 / avgChannelGainSq N r R b ϕu σ₁) ∂volume =
      meanDoppler N r R v b ϕu σ₁ := by
  have h := integral_chosenSatellite_eq_scatteringFunction N hr hrR hc hv hb hϕu hσ₁ hvis
    (H := fun p : ℝ × ℝ ↦ p.2) measurable_snd
    ⟨v, fun p hp ↦ by rw [Real.norm_eq_abs]; exact abs_le.mpr hp.2⟩
  simp_rw [smul_eq_mul] at h
  have h1 : (∫ p : ℝ × ℝ, p.2 * (scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 /
      avgChannelGainSq N r R b ϕu σ₁) ∂volume) =
      (avgChannelGainSq N r R b ϕu σ₁)⁻¹ *
        ∫ p : ℝ × ℝ, scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 * p.2 ∂volume := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  rw [h1, h, meanDoppler_apply]
  simp_rw [mul_comm (visibleGainRV r R ϕu _) (visibleDopplerRV r R v b ϕu _)]
  ring

/-- Second Doppler moment of the normalized scattering function equals `rmsDopplerSpread²`
(`main.tex:599, 633`). -/
theorem integral_scatteringFunction_doppler_var {N : ℕ}
    {r R c v b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    ∫ p : ℝ × ℝ, p.2 ^ 2 *
        (scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 / avgChannelGainSq N r R b ϕu σ₁) ∂volume =
      rmsDopplerSpread N r R v b ϕu σ₁ ^ 2 := by
  have h := integral_chosenSatellite_eq_scatteringFunction N hr hrR hc hv hb hϕu hσ₁ hvis
    (H := fun p : ℝ × ℝ ↦ p.2 ^ 2)
    ((measurable_snd : Measurable fun p : ℝ × ℝ ↦ p.2).pow_const 2)
    ⟨v ^ 2, fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hp.2) 2⟩
  simp_rw [smul_eq_mul] at h
  have h1 : (∫ p : ℝ × ℝ, p.2 ^ 2 * (scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 /
      avgChannelGainSq N r R b ϕu σ₁) ∂volume) =
      (avgChannelGainSq N r R b ϕu σ₁)⁻¹ *
        ∫ p : ℝ × ℝ, scatteringFunction N r R c v b ϕu σ₁ p.1 p.2 * p.2 ^ 2 ∂volume := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  have hρ_nn : 0 ≤ avgChannelGainSq N r R b ϕu σ₁ := by
    rw [← integral_scatteringFunction_eq_avgChannelGainSq hr hrR hc hv hb hϕu hσ₁ hvis]
    exact integral_nonneg fun p ↦ scatteringFunction_nonneg r R c v hb p.1 p.2
  have hpa_nn : 0 ≤ availabilityProb N b ϕu σ₁ := availabilityProb_nonneg_sc N hb ϕu σ₁
  have hE_nn : 0 ≤ ∫ ω, visibleDopplerRV r R v b ϕu ω ^ 2 * visibleGainRV r R ϕu ω
      ∂(visibleSatMeasure b ϕu σ₁) :=
    integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _)
      (by rw [visibleGainRV_apply]; exact (channelGain_pos hr hrR _).le)
  rw [h1, h, rmsDopplerSpread_apply, mul_pow, inv_pow,
    Real.sq_sqrt hρ_nn, Real.sq_sqrt (mul_nonneg hpa_nn hE_nn)]
  simp_rw [mul_comm (visibleGainRV r R ϕu _) (visibleDopplerRV r R v b ϕu _ ^ 2)]

/-! ### Appendix E Part 2 (`main.tex:805-811`): Rayleigh-faded scattering invariance -/

/-- Joint product probability measure
`(ProbabilityTheory.rayleighMeasure √(1 / 2)).prod (channelModelMeasure N b)` for the
Rayleigh-faded mega-constellation channel (`main.tex:786-811`). -/
noncomputable def rayleighChannelMeasure (N : ℕ) (b : ℝ) :
    Measure (ℝ × ((Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N))) :=
  (ProbabilityTheory.rayleighMeasure √(1 / 2)).prod (channelModelMeasure N b)

theorem rayleighChannelMeasure_def (N : ℕ) (b : ℝ) :
    rayleighChannelMeasure N b =
      (ProbabilityTheory.rayleighMeasure √(1 / 2)).prod (channelModelMeasure N b) := by rfl

/-- Rayleigh-faded spreading functional `X · \mathsf{S}(φ)` (`main.tex:789, 806`). -/
noncomputable def rayleighSpreadingFunctional (r R c v : ℝ) (N : ℕ) (b ϕu σ₁ : ℝ)
    (p : ℝ × ((Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N))) (φ : 𝓢(ℝ × ℝ, ℂ)) : ℂ :=
  (p.1 : ℂ) * spreadingFunctional r R c v N b ϕu σ₁ p.2 φ

theorem rayleighSpreadingFunctional_def (r R c v : ℝ) (N : ℕ) (b ϕu σ₁ : ℝ)
    (p : ℝ × ((Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N))) (φ : 𝓢(ℝ × ℝ, ℂ)) :
    rayleighSpreadingFunctional r R c v N b ϕu σ₁ p φ =
      (p.1 : ℂ) * spreadingFunctional r R c v N b ϕu σ₁ p.2 φ := by rfl

/-- **Appendix E Part 2 (`main.tex:805-811`)**: multiplying the LTV channel by an independent
`Rayleigh(σ = √(1 / 2))` (`σ² = 1 / 2`) amplitude leaves the channel correlation-WSSUS with the
identical scattering function `scatteringFunction N r R c v b ϕu σ₁`. -/
theorem rayleigh_isCorrelationWSSUS {N : ℕ} (hN : 1 ≤ N) {r R c v b ϕu σ₁ : ℝ}
    (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hv : 0 < v)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    IsCorrelationWSSUS (rayleighChannelMeasure N b)
      (rayleighSpreadingFunctional r R c v N b ϕu σ₁)
      (fun p ↦ scatteringFunction N r R c v b ϕu σ₁ p.1 p.2) := by
  have hσ : (0 : ℝ) < √(1 / 2) := by positivity
  have := isProbabilityMeasure_nbppMeasure N hb.1 hb.2
  have := isProbabilityMeasure_ccuPermMeasure N
  have := isProbabilityMeasure_channelModelMeasure N hb.1 hb.2
  have := ProbabilityTheory.isProbabilityMeasure_rayleighMeasure hσ
  have hW := isCorrelationWSSUS_satelliteChannel hN hr hrR hc hv hb hϕu hσ₁ hvis
  have hR_int : Integrable (fun x : ℝ ↦ x ^ 2) (ProbabilityTheory.rayleighMeasure √(1 / 2)) :=
    ProbabilityTheory.integrable_pow_rayleighMeasure √(1 / 2) 2
  have hR_eq : ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.rayleighMeasure √(1 / 2)) = 1 := by
    rw [ProbabilityTheory.integral_sq_rayleighMeasure hσ, Real.sq_sqrt (by norm_num)]
    norm_num
  have hR_intC : Integrable (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ))
      (ProbabilityTheory.rayleighMeasure √(1 / 2)) :=
    Complex.ofRealCLM.integrable_comp hR_int
  intro φ ψ
  obtain ⟨hS_int, hC_int, hS_eq⟩ := hW φ ψ
  have hprod_eq : (fun p : ℝ × ((Fin N → (ℝ × ℝ) × ℝ) × Equiv.Perm (Fin N)) ↦
        rayleighSpreadingFunctional r R c v N b ϕu σ₁ p φ *
          starRingEnd ℂ (rayleighSpreadingFunctional r R c v N b ϕu σ₁ p ψ)) =
      fun p ↦ ((p.1 ^ 2 : ℝ) : ℂ) *
        (spreadingFunctional r R c v N b ϕu σ₁ p.2 φ *
          starRingEnd ℂ (spreadingFunctional r R c v N b ϕu σ₁ p.2 ψ)) := by
    ext ⟨x, s⟩
    simp only [rayleighSpreadingFunctional_def, map_mul, Complex.conj_ofReal]
    push_cast; ring
  refine ⟨?_, hC_int, ?_⟩
  · rw [rayleighChannelMeasure_def, hprod_eq]
    exact hR_intC.mul_prod hS_int
  · rw [rayleighChannelMeasure_def, hprod_eq,
      integral_prod_mul (L := ℂ) (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ))
        (fun s ↦ spreadingFunctional r R c v N b ϕu σ₁ s φ *
          starRingEnd ℂ (spreadingFunctional r R c v N b ϕu σ₁ s ψ)),
      integral_complex_ofReal, hR_eq, Complex.ofReal_one, one_mul, hS_eq]

end Papers.arxiv_2507_20255
