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

public import Mathlib.Probability.Density
public import Papers.arxiv_2507_20255.CapProbability
public import Papers.arxiv_2507_20255.ConstellationGeometry
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.Density

/-! # Visible-Satellite Signal Distributions, Densities, and Joint Delay-Doppler CDF
Conditional visible-satellite laws, gain/delay CDFs (`\label{thm:cdfs}`), unconditional PDFs and
pointwise derivatives (`\label{thm:pdfs}`), Doppler CDFs (`\label{thm:Doppler_CDF}`, Appendix C),
ascending/descending symmetries, and joint delay-Doppler CDFs (`\label{thm:DD_CDF}`) for
`arXiv:2507.20255v1` under standard Lean axioms (`main.tex` lines 366–473, 720–725). -/

public section
namespace Papers.arxiv_2507_20255
open MeasureTheory ProbabilityTheory Real Set
open scoped Interval ENNReal Topology

/-! ### Shared measurability and conditioning helpers -/
private lemma itel {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma iter {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private lemma measurable_ca (ϕu : ℝ) : Measurable fun p : ℝ × ℝ ↦ centralAngle ϕu p.1 p.2 := by
  simp only [centralAngle_def]; fun_prop
private lemma measurableSet_visibleCap (b ϕu σ : ℝ) : MeasurableSet (visibleCap b ϕu σ) := by
  rw [visibleCap_def]; exact (measurableSet_le measurable_const measurable_fst).inter <|
    (measurableSet_le measurable_fst measurable_const).inter <| (measurableSet_le
    measurable_const measurable_snd).inter <| (measurableSet_le measurable_snd
    measurable_const).inter (measurableSet_le (measurable_ca ϕu) measurable_const)
private lemma measurable_visibleGainRV (r R ϕu : ℝ) : Measurable (visibleGainRV r R ϕu) := by
  simp only [visibleGainRV_def, channelGain_def, centralAngle_def]; fun_prop
private lemma measurable_visibleDelayRV (r R c ϕu : ℝ) :
    Measurable (visibleDelayRV r R c ϕu) := by
  simp only [visibleDelayRV_def, propDelay_def, centralAngle_def]; fun_prop
private lemma measurable_dopplerShift_uncurry (r R v b ϕu : ℝ) :
    Measurable fun ω : (ℝ × ℝ) × ℝ ↦ dopplerShift r R v b ϕu ω.2 ω.1.1 ω.1.2 := by
  simp only [dopplerShift_apply, norm_lineOfSight_eq, centralAngle_def, directionAngle_def]
  fun_prop
private lemma measurable_visibleDopplerRV (r R v b ϕu : ℝ) :
    Measurable (visibleDopplerRV r R v b ϕu) :=
  visibleDopplerRV_def r R v b ϕu ▸ measurable_dopplerShift_uncurry r R v b ϕu
private lemma measurable_dopplerShift (r R v b ϕu a : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ dopplerShift r R v b ϕu a p.1 p.2 :=
  (measurable_dopplerShift_uncurry r R v b ϕu).comp (measurable_id.prodMk measurable_const)
private lemma ae_polarAngleMeasure_mem_Ioo {b : ℝ} :
    ∀ᵐ ϕ ∂(polarAngleMeasure b), ϕ ∈ Ioo (polarInclination b) (π - polarInclination b) := by
  rw [ae_iff, show {a : ℝ | a ∉ Ioo (polarInclination b) (π - polarInclination b)} =
      (Ioo (polarInclination b) (π - polarInclination b))ᶜ from rfl, polarAngleMeasure_def,
    withDensity_apply _ measurableSet_Ioo.compl,
    lintegral_eq_zero_iff (measurable_polarAnglePDF b).ennreal_ofReal]
  filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with ϕ hϕ
  rw [polarAnglePDF_apply, iter hϕ, ENNReal.ofReal_zero]; rfl
private lemma satPos_visibleCap_ne_zero {b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    satellitePosMeasure b (visibleCap b ϕu σ₁) ≠ 0 := fun h0 ↦ by
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  have h := satSuccessProb_pos hb.1 hb.2 hϕu.1 hϕu.2 hσ₁.1 hσ₁.2 hvis
  simp [satSuccessProb_apply, capProb_apply, Measure.real_def, h0] at h
private lemma cond_directionMarkMeasure_singleton {a : ℝ} (ha : a = 1 ∨ a = -1) :
    ProbabilityTheory.cond directionMarkMeasure {a} = Measure.dirac a := by
  have := isProbabilityMeasure_directionMarkMeasure
  have ha0 : directionMarkMeasure {a} ≠ 0 := by rcases ha with rfl | rfl <;>
    simp [directionMarkMeasure_singleton_one, directionMarkMeasure_singleton_neg_one]
  ext s hs; rw [cond_apply (measurableSet_singleton a), Measure.dirac_apply' _ hs]
  by_cases has : a ∈ s
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr has), indicator_of_mem has, Pi.one_apply]
    exact ENNReal.inv_mul_cancel ha0 (measure_ne_top _ _)
  · simp [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr has), has]
private lemma directionMarkMeasure_eq_half_dirac : directionMarkMeasure =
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
private lemma isProbabilityMeasure_map_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr ‹_›

/-! ### Conditional visible-satellite probability measures -/
/-- `visibleSatMeasure b ϕu σ₁` is a probability measure on `((ℝ × ℝ) × ℝ)` when visible. -/
theorem isProbabilityMeasure_visibleSatMeasure {b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    IsProbabilityMeasure (visibleSatMeasure b ϕu σ₁) := by
  have := isProbabilityMeasure_directionMarkMeasure
  have := isProbabilityMeasure_markedSatelliteMeasure hb.1 hb.2
  rw [visibleSatMeasure_def]; refine cond_isProbabilityMeasure ?_
  rw [markedSatelliteMeasure_def, ← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  exact satPos_visibleCap_ne_zero hb hϕu hσ₁ hvis
/-- Given visibility, `(Θ, Φ)` and direction mark `A` remain independent (`main.tex:368-370`). -/
theorem visibleSatMeasure_eq_prod {b : ℝ} (hb : b ∈ Ioc 0 (π / 2)) (ϕu σ₁ : ℝ) :
    visibleSatMeasure b ϕu σ₁ = (ProbabilityTheory.cond (satellitePosMeasure b)
      (visibleCap b ϕu σ₁)).prod directionMarkMeasure := by
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  have := isProbabilityMeasure_directionMarkMeasure
  rw [visibleSatMeasure_def, markedSatelliteMeasure_def]
  exact (Measure.prod_eq fun A B _ _ ↦ by
    rw [cond_apply (measurable_fst (measurableSet_visibleCap b ϕu σ₁)),
      cond_apply (measurableSet_visibleCap b ϕu σ₁), ← prod_univ, prod_inter_prod, univ_inter,
      Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_assoc]).symm
/-- Conditioning `visibleSatMeasure` on `A = a` separates as a product with `Measure.dirac a`. -/
theorem visibleDopplerCondMeasure_eq_map_prod {b : ℝ} (hb : b ∈ Ioc 0 (π / 2)) (ϕu σ₁ : ℝ)
    {a : ℝ} (ha : a = 1 ∨ a = -1) : visibleDopplerCondMeasure b ϕu σ₁ a =
      (ProbabilityTheory.cond (satellitePosMeasure b) (visibleCap b ϕu σ₁)).prod
        (Measure.dirac a) := by
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  have := isProbabilityMeasure_directionMarkMeasure
  rw [visibleDopplerCondMeasure_def, visibleSatMeasure_eq_prod hb ϕu σ₁,
    show {ω : (ℝ × ℝ) × ℝ | visibleMarkRV ω = a} = Prod.snd ⁻¹' {a} from
      (Set.ext fun ω ↦ by simp [visibleMarkRV_apply])]
  by_cases h0 : satellitePosMeasure b (visibleCap b ϕu σ₁) = 0
  · simp [cond_eq_zero_of_meas_eq_zero h0]
  · have := cond_isProbabilityMeasure h0; rw [← cond_directionMarkMeasure_singleton ha]
    exact (Measure.prod_eq fun A B _ _ ↦ by
      rw [cond_apply (measurable_snd (measurableSet_singleton a)),
        cond_apply (measurableSet_singleton a), ← univ_prod, prod_inter_prod, univ_inter,
        Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, mul_left_comm]).symm
/-- `visibleGainLaw r R b ϕu σ₁` is a probability measure. -/
theorem isProbabilityMeasure_visibleGainLaw (r R : ℝ) {b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    IsProbabilityMeasure (visibleGainLaw r R b ϕu σ₁) :=
  have := isProbabilityMeasure_visibleSatMeasure hb hϕu hσ₁ hvis
  visibleGainLaw_def r R b ϕu σ₁ ▸ isProbabilityMeasure_map_of (measurable_visibleGainRV r R ϕu)
/-- `visibleDelayLaw r R c b ϕu σ₁` is a probability measure. -/
theorem isProbabilityMeasure_visibleDelayLaw (r R c : ℝ) {b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    IsProbabilityMeasure (visibleDelayLaw r R c b ϕu σ₁) :=
  have := isProbabilityMeasure_visibleSatMeasure hb hϕu hσ₁ hvis
  visibleDelayLaw_def r R c b ϕu σ₁ ▸
    isProbabilityMeasure_map_of (measurable_visibleDelayRV r R c ϕu)
/-- `visibleDopplerLaw r R v b ϕu σ₁` is a probability measure. -/
theorem isProbabilityMeasure_visibleDopplerLaw (r R v : ℝ) {b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    IsProbabilityMeasure (visibleDopplerLaw r R v b ϕu σ₁) :=
  have := isProbabilityMeasure_visibleSatMeasure hb hϕu hσ₁ hvis
  visibleDopplerLaw_def r R v b ϕu σ₁ ▸
    isProbabilityMeasure_map_of (measurable_visibleDopplerRV r R v b ϕu)
/-- `visibleDopplerCondMeasure b ϕu σ₁ a` is a probability measure for `a ∈ {1, -1}`. -/
theorem isProbabilityMeasure_visibleDopplerCondMeasure {b ϕu σ₁ a : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁)
    (ha : a = 1 ∨ a = -1) : IsProbabilityMeasure (visibleDopplerCondMeasure b ϕu σ₁ a) :=
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  have := cond_isProbabilityMeasure (satPos_visibleCap_ne_zero hb hϕu hσ₁ hvis)
  visibleDopplerCondMeasure_eq_map_prod hb ϕu σ₁ ha ▸ inferInstance
/-- `visibleDopplerCondLaw r R v b ϕu σ₁ a` is a probability measure for `a ∈ {1, -1}`. -/
theorem isProbabilityMeasure_visibleDopplerCondLaw (r R v : ℝ) {b ϕu σ₁ a : ℝ}
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (ha : a = 1 ∨ a = -1) :
    IsProbabilityMeasure (visibleDopplerCondLaw r R v b ϕu σ₁ a) :=
  have := isProbabilityMeasure_visibleDopplerCondMeasure hb hϕu hσ₁ hvis ha
  visibleDopplerCondLaw_def r R v b ϕu σ₁ a ▸
    isProbabilityMeasure_map_of (measurable_visibleDopplerRV r R v b ϕu)
/-- `visibleDelayDopplerCondLaw r R c v b ϕu σ₁ a` is a probability measure for `a ∈ {1, -1}`. -/
theorem isProbabilityMeasure_visibleDelayDopplerCondLaw (r R c v : ℝ) {b ϕu σ₁ a : ℝ}
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (ha : a = 1 ∨ a = -1) :
    IsProbabilityMeasure (visibleDelayDopplerCondLaw r R c v b ϕu σ₁ a) :=
  have := isProbabilityMeasure_visibleDopplerCondMeasure hb hϕu hσ₁ hvis ha
  visibleDelayDopplerCondLaw_def r R c v b ϕu σ₁ a ▸ isProbabilityMeasure_map_of
    ((measurable_visibleDopplerRV r R v b ϕu).prodMk (measurable_visibleDelayRV r R c ϕu))

/-! ### Theorem 3 (`\label{thm:cdfs}`): CDFs of visible gain and propagation delay -/
private lemma cond_satPos_real_eq {b : ℝ} (hb : b ∈ Ioc 0 (π / 2)) (ϕu σ₁ : ℝ)
    (S : Set (ℝ × ℝ)) : (ProbabilityTheory.cond (satellitePosMeasure b)
      (visibleCap b ϕu σ₁)).real S =
      (satellitePosMeasure b).real (visibleCap b ϕu σ₁ ∩ S) / satSuccessProb b ϕu σ₁ := by
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  rw [Measure.real_def, cond_apply (measurableSet_visibleCap b ϕu σ₁), ENNReal.toReal_mul,
    ENNReal.toReal_inv, satSuccessProb_apply, capProb_apply, Measure.real_def, Measure.real_def,
    div_eq_inv_mul]
private lemma cap_angle_bounds {b ϕu σ₁ : ℝ} (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    0 ≤ minCentralAngle b ϕu ∧ minCentralAngle b ϕu < σ₁ ∧ σ₁ ≤ π :=
  ⟨minCentralAngle_apply b ϕu ▸ le_max_left _ _, minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis,
    hσ₁.2.trans (by linarith [pi_pos])⟩
private lemma centralAngle_mem_visible {b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁)
    {p : ℝ × ℝ} (hp : p ∈ visibleCap b ϕu σ₁) :
    centralAngle ϕu p.1 p.2 ∈ Icc (minCentralAngle b ϕu) σ₁ :=
  image_centralAngle_visibleCap hb.1.le hb.2 hϕu.1 hϕu.2 hσ₁.2 hvis.le ▸ ⟨p, hp, rfl⟩
private lemma visibleCap_mono {b ϕu σ σ₁ : ℝ} (hle : σ ≤ σ₁) :
    visibleCap b ϕu σ ⊆ visibleCap b ϕu σ₁ := fun _ hp ↦ by
  simp only [mem_visibleCap_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.trans hle⟩
private lemma satAngleLaw_real_Iic {f : ℝ → ℝ} (hf : Measurable f) {b : ℝ}
    (hb : b ∈ Ioc 0 (π / 2)) (ϕu σ₁ y : ℝ) :
    ((visibleSatMeasure b ϕu σ₁).map fun ω ↦ f (centralAngle ϕu ω.1.1 ω.1.2)).real (Iic y) =
      (satellitePosMeasure b).real (visibleCap b ϕu σ₁ ∩
        {p | f (centralAngle ϕu p.1 p.2) ≤ y}) / satSuccessProb b ϕu σ₁ := by
  have := isProbabilityMeasure_directionMarkMeasure
  have hm : Measurable fun p : ℝ × ℝ ↦ f (centralAngle ϕu p.1 p.2) := hf.comp (measurable_ca ϕu)
  rw [show (fun ω : (ℝ × ℝ) × ℝ ↦ f (centralAngle ϕu ω.1.1 ω.1.2)) =
      (fun p : ℝ × ℝ ↦ f (centralAngle ϕu p.1 p.2)) ∘ Prod.fst from rfl,
    ← Measure.map_map hm measurable_fst, visibleSatMeasure_eq_prod hb, Measure.map_fst_prod,
    measure_univ, one_smul, map_measureReal_apply hm measurableSet_Iic,
    cond_satPos_real_eq hb]; rfl
private lemma gainLaw_real_Iic {r R b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2)) (g : ℝ) :
    (visibleGainLaw r R b ϕu σ₁).real (Iic g) = (satellitePosMeasure b).real (visibleCap b ϕu σ₁ ∩
      {p | channelGain r R (centralAngle ϕu p.1 p.2) ≤ g}) / satSuccessProb b ϕu σ₁ :=
  visibleGainLaw_def r R b ϕu σ₁ ▸ visibleGainRV_def r R ϕu ▸ satAngleLaw_real_Iic
    (by simp only [channelGain_def]; fun_prop) hb ϕu σ₁ g
private lemma delayLaw_real_Iic {r R c b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2)) (τ : ℝ) :
    (visibleDelayLaw r R c b ϕu σ₁).real (Iic τ) = (satellitePosMeasure b).real
      (visibleCap b ϕu σ₁ ∩ {p | propDelay r R c (centralAngle ϕu p.1 p.2) ≤ τ}) /
        satSuccessProb b ϕu σ₁ :=
  visibleDelayLaw_def r R c b ϕu σ₁ ▸ visibleDelayRV_def r R c ϕu ▸ satAngleLaw_real_Iic
    (by simp only [propDelay_def]; fun_prop) hb ϕu σ₁ τ
private lemma channelGainInv_mem_Icc {r R b ϕu σ₁ g : ℝ} (hr : 0 < r) (hrR : r < R)
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁)
    (hg : g ∈ Icc (channelGain r R σ₁) (channelGain r R (minCentralAngle b ϕu))) :
    channelGainInv r R g ∈ Icc (minCentralAngle b ϕu) σ₁ ∧
      channelGain r R (channelGainInv r R g) = g := by
  obtain ⟨h0, hlt, hπ⟩ := cap_angle_bounds hσ₁ hvis
  obtain ⟨σ', hσ', e⟩ := (bijOn_channelGain hr hrR h0 hlt.le hπ).surjOn hg
  have hinv := e ▸ channelGainInv_channelGain hr hrR ⟨h0.trans hσ'.1, hσ'.2.trans hπ⟩
  exact ⟨hinv ▸ hσ', hinv ▸ e⟩
private lemma propDelayInv_mem_Icc {r R c b ϕu σ₁ τ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁)
    (hτ : τ ∈ Icc (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁)) :
    propDelayInv r R c τ ∈ Icc (minCentralAngle b ϕu) σ₁ ∧
      propDelay r R c (propDelayInv r R c τ) = τ := by
  obtain ⟨h0, hlt, hπ⟩ := cap_angle_bounds hσ₁ hvis
  obtain ⟨σ', hσ', e⟩ := (bijOn_propDelay hr hrR hc h0 hlt.le hπ).surjOn hτ
  have hinv := e ▸ propDelayInv_propDelay hr hrR hc ⟨h0.trans hσ'.1, hσ'.2.trans hπ⟩
  exact ⟨hinv ▸ hσ', hinv ▸ e⟩
private lemma visibleCap_inter_propDelay_le {r R c b ϕu σ₁ τ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2))
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁)
    (hτ : τ ∈ Icc (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁)) :
    visibleCap b ϕu σ₁ ∩ {p : ℝ × ℝ | propDelay r R c (centralAngle ϕu p.1 p.2) ≤ τ} =
      visibleCap b ϕu (propDelayInv r R c τ) := by
  obtain ⟨h0, _, hπ⟩ := cap_angle_bounds hσ₁ hvis
  obtain ⟨hσ, hτ_eq⟩ := propDelayInv_mem_Icc hr hrR hc hσ₁ hvis hτ
  have hmono := strictMonoOn_propDelay hr hrR hc h0 hπ
  ext p; simp only [mem_inter_iff, mem_ofPred_eq, mem_visibleCap_iff]
  refine ⟨fun ⟨hp, hle⟩ ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, (hmono.le_iff_le
    (centralAngle_mem_visible hb hϕu hσ₁ hvis (mem_visibleCap_iff.mpr hp)) hσ).mp
    (hτ_eq.symm ▸ hle)⟩, fun hp ↦ ⟨⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.trans hσ.2⟩,
    hτ_eq ▸ (hmono.le_iff_le (centralAngle_mem_visible hb hϕu hσ₁ hvis
      (visibleCap_mono hσ.2 (mem_visibleCap_iff.mpr hp))) hσ).mpr hp.2.2.2.2⟩⟩
private lemma visibleCap_inter_ge_real {b ϕu σ σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2)) (hle : σ ≤ σ₁) :
    (satellitePosMeasure b).real (visibleCap b ϕu σ₁ ∩ {p | σ ≤ centralAngle ϕu p.1 p.2}) =
      satSuccessProb b ϕu σ₁ - capProb b ϕu σ := by
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  have hm : (visibleCap b ϕu σ₁ ∩ {p | σ ≤ centralAngle ϕu p.1 p.2} : Set (ℝ × ℝ)) =ᵐ[
      satellitePosMeasure b] visibleCap b ϕu σ₁ \ visibleCap b ϕu σ :=
    ae_eq_set.mpr ⟨measure_mono_null (fun p ⟨⟨_, hge⟩, hn⟩ ↦ by
      simp only [mem_sdiff, not_and, not_not] at hn
      exact le_antisymm (mem_visibleCap_iff.mp (hn ‹_›)).2.2.2.2 hge)
      (satellitePosMeasure_centralAngle_eq_zero hb.1 hb.2 ϕu σ), by
      rw [sdiff_eq_empty.mpr (show visibleCap b ϕu σ₁ \ visibleCap b ϕu σ ⊆
        visibleCap b ϕu σ₁ ∩ {p | σ ≤ centralAngle ϕu p.1 p.2} from fun p ⟨hp, hn⟩ ↦ ⟨hp,
          le_of_not_gt fun hlt ↦ hn <| mem_visibleCap_iff.mpr (by
            have h := mem_visibleCap_iff.mp hp; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hlt.le⟩)⟩),
        measure_empty]⟩
  rw [measureReal_congr hm, measureReal_sdiff (visibleCap_mono hle)
      (measurableSet_visibleCap b ϕu σ) (measure_ne_top _ _),
    ← capProb_apply, ← capProb_apply, ← satSuccessProb_apply]
/-- Theorem 3 (`\label{thm:cdfs}`, `main.tex:375`): visible gain CDF on `[G(σ₁), G(σmin)]`. -/
theorem cdf_visibleGain_eq {r R b ϕu σ₁ g : ℝ} (hr : 0 < r) (hrR : r < R) (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁)
    (hg : g ∈ Icc (channelGain r R σ₁) (channelGain r R (minCentralAngle b ϕu))) :
    cdf (visibleGainLaw r R b ϕu σ₁) g =
      1 - capProb b ϕu (channelGainInv r R g) / satSuccessProb b ϕu σ₁ := by
  have := isProbabilityMeasure_visibleGainLaw r R hb hϕu hσ₁ hvis
  obtain ⟨h0, _, hπ⟩ := cap_angle_bounds hσ₁ hvis
  obtain ⟨hσ, hg_eq⟩ := channelGainInv_mem_Icc hr hrR hσ₁ hvis hg; set σ := channelGainInv r R g
  have hS : visibleCap b ϕu σ₁ ∩ {p | channelGain r R (centralAngle ϕu p.1 p.2) ≤ g} =
      visibleCap b ϕu σ₁ ∩ {p | σ ≤ centralAngle ϕu p.1 p.2} :=
    ext fun _ ↦ and_congr_right fun hp ↦ hg_eq ▸ (strictAntiOn_channelGain hr hrR h0 hπ).le_iff_ge
      (centralAngle_mem_visible hb hϕu hσ₁ hvis hp) hσ
  rw [cdf_eq_real, gainLaw_real_Iic hb, hS, visibleCap_inter_ge_real hb hσ.2, sub_div,
    div_self (satSuccessProb_pos hb.1 hb.2 hϕu.1 hϕu.2 hσ₁.1 hσ₁.2 hvis).ne']
/-- Visible gain CDF vanishes strictly below the minimum visible gain `G(σ₁)`. -/
theorem cdf_visibleGain_of_lt_min {r R b ϕu σ₁ g : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (hg : g < channelGain r R σ₁) :
    cdf (visibleGainLaw r R b ϕu σ₁) g = 0 := by
  have := isProbabilityMeasure_visibleGainLaw r R hb hϕu hσ₁ hvis
  obtain ⟨h0, hlt, hπ⟩ := cap_angle_bounds hσ₁ hvis
  have he : visibleCap b ϕu σ₁ ∩ {p | channelGain r R (centralAngle ϕu p.1 p.2) ≤ g} = ∅ :=
    eq_empty_of_forall_notMem fun p ⟨hp, (hle : channelGain r R _ ≤ g)⟩ ↦ by
      have hc := centralAngle_mem_visible hb hϕu hσ₁ hvis hp
      linarith [(strictAntiOn_channelGain hr hrR h0 hπ).antitoneOn hc ⟨hlt.le, le_rfl⟩ hc.2]
  rw [cdf_eq_real, gainLaw_real_Iic hb, he, measureReal_empty, zero_div]
/-- Visible gain CDF equals `1` at and above the maximum visible gain `G(σmin)`. -/
theorem cdf_visibleGain_of_max_le {r R b ϕu σ₁ g : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (hg : channelGain r R (minCentralAngle b ϕu) ≤ g) :
    cdf (visibleGainLaw r R b ϕu σ₁) g = 1 := by
  have := isProbabilityMeasure_visibleGainLaw r R hb hϕu hσ₁ hvis
  obtain ⟨h0, hlt, hπ⟩ := cap_angle_bounds hσ₁ hvis
  rw [cdf_eq_real, gainLaw_real_Iic hb, inter_eq_left.mpr fun p hp ↦ by
    have hc := centralAngle_mem_visible hb hϕu hσ₁ hvis hp
    exact ((strictAntiOn_channelGain hr hrR h0 hπ).antitoneOn ⟨le_rfl, hlt.le⟩ hc hc.1).trans hg,
    ← capProb_apply, ← satSuccessProb_apply,
    div_self (satSuccessProb_pos hb.1 hb.2 hϕu.1 hϕu.2 hσ₁.1 hσ₁.2 hvis).ne']
/-- Theorem 3 (`\label{thm:cdfs}`, `main.tex:379`): visible delay CDF on `[T(σmin), T(σ₁)]`. -/
theorem cdf_visibleDelay_eq {r R c b ϕu σ₁ τ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁)
    (hτ : τ ∈ Icc (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁)) :
    cdf (visibleDelayLaw r R c b ϕu σ₁) τ =
      capProb b ϕu (propDelayInv r R c τ) / satSuccessProb b ϕu σ₁ := by
  have := isProbabilityMeasure_visibleDelayLaw r R c hb hϕu hσ₁ hvis
  rw [cdf_eq_real, delayLaw_real_Iic hb,
    visibleCap_inter_propDelay_le hr hrR hc hb hϕu hσ₁ hvis hτ, capProb_apply]
/-- Visible delay CDF vanishes at and below the minimum visible delay `T(σmin)`. -/
theorem cdf_visibleDelay_of_le_min {r R c b ϕu σ₁ τ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (hτ : τ ≤ propDelay r R c (minCentralAngle b ϕu)) :
    cdf (visibleDelayLaw r R c b ϕu σ₁) τ = 0 := by
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  have := isProbabilityMeasure_visibleDelayLaw r R c hb hϕu hσ₁ hvis
  obtain ⟨h0, hlt, hπ⟩ := cap_angle_bounds hσ₁ hvis
  have hnull : satellitePosMeasure b (visibleCap b ϕu σ₁ ∩
      {p | propDelay r R c (centralAngle ϕu p.1 p.2) ≤ τ}) = 0 := measure_mono_null
    (fun p ⟨hp, h⟩ ↦ by
      have hcm := centralAngle_mem_visible hb hϕu hσ₁ hvis hp
      have hmo := strictMonoOn_propDelay hr hrR hc h0 hπ
      exact hmo.injOn hcm ⟨le_rfl, hlt.le⟩
        (le_antisymm (h.trans hτ) (hmo.monotoneOn ⟨le_rfl, hlt.le⟩ hcm hcm.1)))
    (satellitePosMeasure_centralAngle_eq_zero hb.1 hb.2 ϕu _)
  rw [cdf_eq_real, delayLaw_real_Iic hb, Measure.real_def, hnull, ENNReal.toReal_zero, zero_div]
/-- Visible delay CDF equals `1` at and above the maximum visible delay `T(σ₁)`. -/
theorem cdf_visibleDelay_of_max_le {r R c b ϕu σ₁ τ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (hτ : propDelay r R c σ₁ ≤ τ) :
    cdf (visibleDelayLaw r R c b ϕu σ₁) τ = 1 := by
  have := isProbabilityMeasure_visibleDelayLaw r R c hb hϕu hσ₁ hvis
  obtain ⟨h0, hlt, hπ⟩ := cap_angle_bounds hσ₁ hvis
  rw [cdf_eq_real, delayLaw_real_Iic hb, inter_eq_left.mpr fun p hp ↦ by
    have hcm := centralAngle_mem_visible hb hϕu hσ₁ hvis hp
    exact ((strictMonoOn_propDelay hr hrR hc h0 hπ).monotoneOn hcm ⟨hlt.le, le_rfl⟩
      hcm.2).trans hτ, ← capProb_apply, ← satSuccessProb_apply,
    div_self (satSuccessProb_pos hb.1 hb.2 hϕu.1 hϕu.2 hσ₁.1 hσ₁.2 hvis).ne']


/-! ### Theorem 4 (`\label{thm:pdfs}`): Unconditional densities and pointwise derivatives -/
private lemma capProbCosDeriv_nonpos {b ϕu σ : ℝ} (hb₁ : b ≤ π / 2)
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ : 0 ≤ σ) : capProbCosDeriv b ϕu σ ≤ 0 := by
  rw [capProbCosDeriv_apply]; refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  rw [intervalIntegral.integral_of_le (abs_le.mpr ⟨by linarith [hϕu.1], by linarith⟩)]
  refine setIntegral_nonpos measurableSet_Ioc fun ϕ _ ↦ ?_
  by_cases hϕ : ϕ ∈ Ioo 0 π
  · have := sin_pos_of_pos_of_lt_pi hϕu.1 (by linarith [hϕu.2, pi_pos])
    have := sin_pos_of_pos_of_lt_pi hϕ.1 hϕ.2; rw [capArcLengthCosDeriv_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (polarAnglePDF_nonneg hb₁ ϕ)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sqrt_nonneg _))
  · rw [polarAnglePDF_apply, iter fun hm ↦ by
      rw [polarInclination_apply] at hm; exact hϕ ⟨by linarith [hm.1], by linarith [hm.2]⟩,
      zero_mul]
private lemma gainSub_deriv {r R x : ℝ} (hr : 0 < r) (hrR : r < R) (hx : 0 < x) :
    HasDerivAt (fun y ↦ (y * (r ^ 2 + R ^ 2) - 1) / (2 * y * r * R))
      (1 / (2 * x ^ 2 * r * R)) x := by
  have := hr.ne'; have := (hr.trans hrR).ne'; have hxne := hx.ne'
  have heq : (fun y : ℝ ↦ (y * (r ^ 2 + R ^ 2) - 1) / (2 * y * r * R)) =ᶠ[𝓝 x]
      fun y ↦ (r ^ 2 + R ^ 2) / (2 * r * R) - (2 * r * R)⁻¹ * y⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y); have := hy.ne'; field_simp
  exact (((hasDerivAt_inv hxne).const_mul (2 * r * R)⁻¹).const_sub _).congr_of_eventuallyEq
    heq |>.congr_deriv (by field_simp)
private lemma gainSub_channelGain {r R σ : ℝ} (hr : 0 < r) (hrR : r < R) :
    (channelGain r R σ * (r ^ 2 + R ^ 2) - 1) / (2 * channelGain r R σ * r * R) = cos σ := by
  rw [channelGain_apply]; set d := r ^ 2 + R ^ 2 - 2 * r * R * cos σ with hd
  have : d ≠ 0 := (lineOfSight_radicand_pos hr hrR σ).ne'
  have := hr.ne'; have := (hr.trans hrR).ne'; field_simp; rw [hd]; ring
private lemma delaySub_deriv (r R c x : ℝ) : HasDerivAt
    (fun y ↦ (r ^ 2 + R ^ 2 - c ^ 2 * y ^ 2) / (2 * r * R)) (-(c ^ 2 * x / (r * R))) x :=
  ((((hasDerivAt_pow 2 x).const_mul (c ^ 2)).const_sub (r ^ 2 + R ^ 2)).div_const
    (2 * r * R)).congr_deriv (by norm_num; ring)
private lemma delaySub_propDelay {r R c : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (σ : ℝ) :
    (r ^ 2 + R ^ 2 - c ^ 2 * propDelay r R c σ ^ 2) / (2 * r * R) = cos σ := by
  rw [propDelay_apply, mul_pow, sq_sqrt (lineOfSight_radicand_pos hr hrR σ).le]
  have := hc.ne'; have := hr.ne'; have := (hr.trans hrR).ne'; field_simp; ring
private lemma intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Ioo a b, f x = g x) :
    IntervalIntegrable g volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hf).congr_fun h measurableSet_Ioo)
private def HasDensityPkg {α : Type*} [MeasurableSpace α] (ν : Measure α) (X : α → ℝ)
    (μ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, cdf μ x = ∫ t in Iic x, f t) ∧ μ = volume.withDensity
    (fun x ↦ ENNReal.ofReal (f x)) ∧ HasPDF X ν volume ∧
    pdf X ν volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x)
private lemma density_package_of_Ioo {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {μ : Measure ℝ} {X : α → ℝ} (hX : Measurable X) (hμ : μ = ν.map X) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hnn : ∀ x, 0 ≤ f x) (hout : ∀ x ∉ Ioo a b, f x = 0)
    (hlo : ∀ x ≤ a, cdf μ x = 0) (hhi : ∀ x, b ≤ x → cdf μ x = 1)
    (hmid : ∀ x ∈ Ioc a b, IntervalIntegrable f volume a x ∧ ∫ t in a..x, f t = cdf μ x) :
    HasDensityPkg ν X μ f := by
  have hint : Integrable f := (show (Ioo a b).indicator f = f from funext fun x ↦ by
    rw [indicator_apply]; split_ifs with h; exacts [rfl, (hout x h).symm]) ▸
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hmid b ⟨hab, le_rfl⟩).1).integrable_indicator measurableSet_Ioo
  have hcdf : ∀ x, cdf μ x = ∫ t in Iic x, f t := fun x ↦ by
    rcases le_or_gt x a with hle | hgt
    · rw [hlo x hle, setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ≤ x) ↦
        hout t fun hm ↦ not_le.mpr hm.1 (ht.trans hle)]
    · have hs : ∫ t in Iic x, f t = ∫ t in a..min x b, f t := by
        rw [intervalIntegral.integral_of_le (le_min hgt.le hab.le), ← integral_indicator
          measurableSet_Iic, ← integral_indicator measurableSet_Ioc]; congr 1; funext t
        simp only [indicator_apply, mem_Iic, mem_Ioc, le_min_iff]; split_ifs with h1 h2 h2
        exacts [rfl, hout t fun h ↦ h2 ⟨h.1, h1, h.2.le⟩, absurd h2.2.1 h1, rfl]
      rcases le_or_gt x b with h2 | h2
      · rw [hs, min_eq_left h2, (hmid x ⟨hgt, h2⟩).2]
      · rw [hs, min_eq_right h2.le, (hmid b ⟨hab, le_rfl⟩).2, hhi b le_rfl, hhi x h2.le]
  have htot : ∫ t, f t = 1 := by
    rw [← hhi b le_rfl, hcdf b, ← integral_indicator measurableSet_Iic,
      (show (Iic b).indicator f = f from funext fun x ↦ by
        rw [indicator_apply]; split_ifs with h; exacts [rfl, (hout x fun m ↦ h m.2.le).symm])]
  let ρ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have : IsProbabilityMeasure ρ := ⟨by rw [withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn), htot,
    ENNReal.ofReal_one]⟩
  have hlaw : μ = ρ := Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ by
    rw [cdf_eq_real, show cdf ρ x = ρ.real (Iic x) from cdf_eq_real ρ x,
      TauCeti.Probability.measureReal_withDensity_ofReal (.of_forall hnn) measurableSet_Iic
        hint.aemeasurable.restrict, ← cdf_eq_real, hcdf x])
  have hpd := hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  exact ⟨hint, hcdf, hlaw, TauCeti.Probability.hasPDF_of_hasLaw_withDensity hpd
    ⟨hX.aemeasurable, hμ.symm.trans hlaw⟩, TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hpd
    ⟨hX.aemeasurable, hμ.symm.trans hlaw⟩⟩
private lemma hasDerivAt_capProb_comp {b ϕu x₀ σ α β φ' : ℝ} {μ : Measure ℝ} {φ : ℝ → ℝ}
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ : σ ∈ Ioo 0 (π / 2))
    (hc1 : |ϕu - σ| ≠ polarInclination b) (hc2 : ϕu + σ ≠ polarInclination b)
    (hc3 : ϕu + σ ≠ π - polarInclination b) (hφ : HasDerivAt φ φ' x₀) (hφ_cos : φ x₀ = cos σ)
    (hF : cdf μ =ᶠ[𝓝 x₀] fun y ↦ α + β * capProb b ϕu (arccos (φ y))) :
    HasDerivAt (cdf μ) (β * capProbCosDeriv b ϕu σ * φ') x₀ := by
  have hcap := hasDerivAt_capProb_cos hb hϕu hσ hc1 hc2 hc3; rw [← hφ_cos] at hcap
  exact (((((hcap.comp x₀ hφ).const_mul β).const_add α).congr_of_eventuallyEq hF).congr_deriv
    (by ring))
/-- The visible gain PDF `visibleGainPDF r R b ϕu σ₁` is everywhere nonnegative. -/
theorem visibleGainPDF_nonneg {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (g : ℝ) : 0 ≤ visibleGainPDF r R b ϕu σ₁ g := by
  rw [visibleGainPDF_apply]; split_ifs with hg
  · have := (channelGain_pos hr hrR σ₁).trans hg.1; have := hr.trans hrR
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity))
      (div_nonpos_of_nonpos_of_nonneg (capProbCosDeriv_nonpos hb.2 hϕu
        (channelGainInv_apply r R g ▸ arccos_nonneg _))
        (satSuccessProb_pos hb.1 hb.2 hϕu.1.le hϕu.2 hσ₁.1 hσ₁.2 hvis).le)
  · exact le_rfl
/-- The visible delay PDF `visibleDelayPDF r R c b ϕu σ₁` is everywhere nonnegative. -/
theorem visibleDelayPDF_nonneg {r R c b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (τ : ℝ) : 0 ≤ visibleDelayPDF r R c b ϕu σ₁ τ := by
  rw [visibleDelayPDF_apply]; split_ifs with hτ
  · have := (propDelay_pos hr hrR hc (minCentralAngle b ϕu)).trans hτ.1; have := hr.trans hrR
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity))
      (div_nonpos_of_nonpos_of_nonneg (capProbCosDeriv_nonpos hb.2 hϕu
        (propDelayInv_apply r R c τ ▸ arccos_nonneg _))
        (satSuccessProb_pos hb.1 hb.2 hϕu.1.le hϕu.2 hσ₁.1 hσ₁.2 hvis).le)
  · exact le_rfl
private lemma visibleGain_density_pack {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) : HasDensityPkg (visibleSatMeasure b ϕu σ₁)
      (visibleGainRV r R ϕu) (visibleGainLaw r R b ϕu σ₁) (visibleGainPDF r R b ϕu σ₁) := by
  have := isProbabilityMeasure_visibleGainLaw r R hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis
  obtain ⟨h0, hlt_s, hπ⟩ := cap_angle_bounds hσ₁ hvis
  have hlt := strictAntiOn_channelGain hr hrR h0 hπ ⟨le_rfl, hlt_s.le⟩ ⟨hlt_s.le, le_rfl⟩ hlt_s
  refine density_package_of_Ioo (measurable_visibleGainRV r R ϕu) (visibleGainLaw_def r R b ϕu σ₁)
    hlt (visibleGainPDF_nonneg hr hrR hb hϕu hσ₁ hvis) (fun g hg ↦ by rw [visibleGainPDF_apply,
      iter hg]) (fun g hg ↦ ?_) (fun g hg ↦ cdf_visibleGain_of_max_le hr hrR hb ⟨hϕu.1.le, hϕu.2⟩
      hσ₁ hvis hg) fun g hg ↦ ?_
  · rcases lt_or_eq_of_le hg with h | rfl
    · exact cdf_visibleGain_of_lt_min hr hrR hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis h
    · rw [cdf_visibleGain_eq hr hrR hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis ⟨le_rfl, hlt.le⟩,
        channelGainInv_channelGain hr hrR ⟨hσ₁.1.le, hπ⟩, ← satSuccessProb_apply,
        div_self (satSuccessProb_pos hb.1 hb.2 hϕu.1.le hϕu.2 hσ₁.1 hσ₁.2 hvis).ne', sub_self]
  · set g₀ := channelGain r R σ₁; have := hr.trans hrR
    obtain ⟨hσ, hg_eq⟩ := channelGainInv_mem_Icc hr hrR hσ₁ hvis ⟨hg.1.le, hg.2⟩
    let φ : ℝ → ℝ := fun x ↦ (x * (r ^ 2 + R ^ 2) - 1) / (2 * x * r * R)
    let φ' : ℝ → ℝ := fun x ↦ 1 / (2 * x ^ 2 * r * R)
    have hcont : ContinuousOn φ (uIcc g₀ g) := uIcc_of_le hg.1.le ▸ ContinuousOn.div
      (by fun_prop) (by fun_prop) fun x hx ↦ by
        have := (channelGain_pos hr hrR σ₁).trans_le hx.1; positivity
    have hd : ∀ x ∈ Ioo (min g₀ g) (max g₀ g), HasDerivAt φ (φ' x) x := fun x hx ↦
      gainSub_deriv hr hrR ((channelGain_pos hr hrR σ₁).trans ((min_eq_left hg.1.le ▸ hx).1))
    have hnn : ∀ x ∈ Ioo (min g₀ g) (max g₀ g), 0 ≤ φ' x := fun _ _ ↦ by positivity
    have hcap := capProb_sub_eq_integral_capProbCosDeriv hb hϕu (h0.trans hσ.1) hσ.2 hσ₁.2
    have hφ₁ : φ g = cos (channelGainInv r R g) := by
      conv_lhs => rw [← hg_eq]; exact gainSub_channelGain hr hrR
    have hIoo : ∀ x ∈ Ioo g₀ g, ((fun u ↦ -capProbCosDeriv b ϕu (arccos u) /
        satSuccessProb b ϕu σ₁) ∘ φ) x * φ' x = visibleGainPDF r R b ϕu σ₁ x := fun x hx ↦ by
      rw [visibleGainPDF_apply, itel ⟨hx.1, hx.2.trans_le hg.2⟩, channelGainInv_apply]
      dsimp [φ, φ', Function.comp_apply]; ring
    refine ⟨intervalIntegrable_congr_Ioo hg.1.le
      ((intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hcont hd hnn).mpr (by
        rw [show φ g₀ = cos σ₁ from gainSub_channelGain hr hrR, hφ₁,
          intervalIntegrable_iff_integrableOn_Icc_of_le
            (cos_le_cos_of_nonneg_of_le_pi (h0.trans hσ.1) hπ hσ.2)]
        exact hcap.1.neg.div_const _)) hIoo, ?_⟩
    rw [← intervalIntegral.integral_congr_Ioo_of_le hg.1.le hIoo,
      intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hcont hd hnn,
      show φ g₀ = cos σ₁ from gainSub_channelGain hr hrR, hφ₁, intervalIntegral.integral_div,
      ← hcap.2, ← satSuccessProb_apply, sub_div,
      div_self (satSuccessProb_pos hb.1 hb.2 hϕu.1.le hϕu.2 hσ₁.1 hσ₁.2 hvis).ne',
      cdf_visibleGain_eq hr hrR hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis ⟨hg.1.le, hg.2⟩]
/-- `visibleGainPDF r R b ϕu σ₁` is Lebesgue integrable on `ℝ`. -/
theorem integrable_visibleGainPDF {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) : Integrable (visibleGainPDF r R b ϕu σ₁) :=
  (visibleGain_density_pack hr hrR hb hϕu hσ₁ hvis).1
/-- Unconditional CDF-integral identity for visible satellite gain (`main.tex:408`). -/
theorem cdf_visibleGain_eq_integral_visibleGainPDF {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (g : ℝ) :
    cdf (visibleGainLaw r R b ϕu σ₁) g = ∫ x in Iic g, visibleGainPDF r R b ϕu σ₁ x :=
  (visibleGain_density_pack hr hrR hb hϕu hσ₁ hvis).2.1 g
/-- Exact density characterization of `visibleGainLaw` via `withDensity`. -/
theorem visibleGainLaw_eq_withDensity {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) : visibleGainLaw r R b ϕu σ₁ =
      volume.withDensity (fun g ↦ ENNReal.ofReal (visibleGainPDF r R b ϕu σ₁ g)) :=
  (visibleGain_density_pack hr hrR hb hϕu hσ₁ hvis).2.2.1
/-- The visible gain random variable has a Lebesgue PDF under `visibleSatMeasure`. -/
theorem hasPDF_visibleGainRV {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    HasPDF (visibleGainRV r R ϕu) (visibleSatMeasure b ϕu σ₁) volume :=
  (visibleGain_density_pack hr hrR hb hϕu hσ₁ hvis).2.2.2.1
/-- `pdf (visibleGainRV r R ϕu)` agrees a.e. with `ENNReal.ofReal ∘ visibleGainPDF`. -/
theorem pdf_visibleGainRV_ae_eq {r R b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    pdf (visibleGainRV r R ϕu) (visibleSatMeasure b ϕu σ₁) volume =ᵐ[volume]
      fun g ↦ ENNReal.ofReal (visibleGainPDF r R b ϕu σ₁ g) :=
  (visibleGain_density_pack hr hrR hb hϕu hσ₁ hvis).2.2.2.2
private lemma visibleDelay_density_pack {r R c b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2))
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    HasDensityPkg (visibleSatMeasure b ϕu σ₁) (visibleDelayRV r R c ϕu)
      (visibleDelayLaw r R c b ϕu σ₁) (visibleDelayPDF r R c b ϕu σ₁) := by
  have := isProbabilityMeasure_visibleDelayLaw r R c hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis
  obtain ⟨h0, hlt_s, hπ⟩ := cap_angle_bounds hσ₁ hvis
  have hlt := strictMonoOn_propDelay hr hrR hc h0 hπ ⟨le_rfl, hlt_s.le⟩ ⟨hlt_s.le, le_rfl⟩ hlt_s
  refine density_package_of_Ioo (measurable_visibleDelayRV r R c ϕu)
    (visibleDelayLaw_def r R c b ϕu σ₁) hlt (visibleDelayPDF_nonneg hr hrR hc hb hϕu hσ₁ hvis)
    (fun τ hτ ↦ by rw [visibleDelayPDF_apply, iter hτ])
    (fun τ hτ ↦ cdf_visibleDelay_of_le_min hr hrR hc hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis hτ)
    (fun τ hτ ↦ cdf_visibleDelay_of_max_le hr hrR hc hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis hτ)
    fun τ hτ ↦ ?_
  set τ₀ := propDelay r R c (minCentralAngle b ϕu); have := hr.trans hrR
  obtain ⟨hσ, hτ_eq⟩ := propDelayInv_mem_Icc hr hrR hc hσ₁ hvis ⟨hτ.1.le, hτ.2⟩
  let ψ : ℝ → ℝ := fun x ↦ (r ^ 2 + R ^ 2 - c ^ 2 * x ^ 2) / (2 * r * R)
  let ψ' : ℝ → ℝ := fun x ↦ -(c ^ 2 * x / (r * R))
  have hcont : ContinuousOn ψ (uIcc τ₀ τ) := by dsimp [ψ]; fun_prop
  have hnp : ∀ x ∈ Ioo (min τ₀ τ) (max τ₀ τ), ψ' x ≤ 0 := fun x hx ↦ by
    have := (propDelay_pos hr hrR hc (minCentralAngle b ϕu)).trans ((min_eq_left hτ.1.le ▸ hx).1)
    dsimp [ψ']; exact neg_nonpos.mpr (by positivity)
  have hcap := capProb_sub_eq_integral_capProbCosDeriv hb hϕu h0 hσ.1 (hσ.2.trans hσ₁.2)
  have hψ₁ : ψ τ = cos (propDelayInv r R c τ) := by
    conv_lhs => rw [← hτ_eq]; exact delaySub_propDelay hr hrR hc _
  have hIoo : ∀ x ∈ Ioo τ₀ τ, ((fun u ↦ capProbCosDeriv b ϕu (arccos u) /
      satSuccessProb b ϕu σ₁) ∘ ψ) x * ψ' x = visibleDelayPDF r R c b ϕu σ₁ x := fun x hx ↦ by
    rw [visibleDelayPDF_apply, itel ⟨hx.1, hx.2.trans_le hτ.2⟩, propDelayInv_apply]
    dsimp [ψ, ψ', Function.comp_apply]; ring
  refine ⟨intervalIntegrable_congr_Ioo hτ.1.le
    ((intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos hcont
      (fun x _ ↦ delaySub_deriv r R c x) hnp).mpr (by
      rw [show ψ τ₀ = cos (minCentralAngle b ϕu) from delaySub_propDelay hr hrR hc _, hψ₁]
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le
        (cos_le_cos_of_nonneg_of_le_pi h0 (hσ.2.trans hπ) hσ.1)).mpr (hcap.1.div_const _)).symm))
    hIoo, ?_⟩
  rw [← intervalIntegral.integral_congr_Ioo_of_le hτ.1.le hIoo,
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos hcont
      (fun x _ ↦ delaySub_deriv r R c x) hnp,
    show ψ τ₀ = cos (minCentralAngle b ϕu) from delaySub_propDelay hr hrR hc _, hψ₁,
    intervalIntegral.integral_symm, intervalIntegral.integral_div, ← neg_div,
    ← intervalIntegral.integral_neg, ← hcap.2,
    capProb_of_le_minCentralAngle hb.1 hb.2 hϕu.1.le hϕu.2 le_rfl, sub_zero,
    cdf_visibleDelay_eq hr hrR hc hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis ⟨hτ.1.le, hτ.2⟩]
/-- `visibleDelayPDF r R c b ϕu σ₁` is Lebesgue integrable on `ℝ`. -/
theorem integrable_visibleDelayPDF {r R c b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) : Integrable (visibleDelayPDF r R c b ϕu σ₁) :=
  (visibleDelay_density_pack hr hrR hc hb hϕu hσ₁ hvis).1
/-- Unconditional CDF-integral identity for visible propagation delay (`main.tex:412`). -/
theorem cdf_visibleDelay_eq_integral_visibleDelayPDF {r R c b ϕu σ₁ : ℝ} (hr : 0 < r)
    (hrR : r < R) (hc : 0 < c) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2))
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) (τ : ℝ) :
    cdf (visibleDelayLaw r R c b ϕu σ₁) τ = ∫ x in Iic τ, visibleDelayPDF r R c b ϕu σ₁ x :=
  (visibleDelay_density_pack hr hrR hc hb hϕu hσ₁ hvis).2.1 τ
/-- Exact density characterization of `visibleDelayLaw` via `withDensity`. -/
theorem visibleDelayLaw_eq_withDensity {r R c b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2))
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) :
    visibleDelayLaw r R c b ϕu σ₁ =
      volume.withDensity (fun τ ↦ ENNReal.ofReal (visibleDelayPDF r R c b ϕu σ₁ τ)) :=
  (visibleDelay_density_pack hr hrR hc hb hϕu hσ₁ hvis).2.2.1
/-- The visible delay random variable has a Lebesgue PDF under `visibleSatMeasure`. -/
theorem hasPDF_visibleDelayRV {r R c b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    HasPDF (visibleDelayRV r R c ϕu) (visibleSatMeasure b ϕu σ₁) volume :=
  (visibleDelay_density_pack hr hrR hc hb hϕu hσ₁ hvis).2.2.2.1
/-- `pdf (visibleDelayRV r R c ϕu)` agrees a.e. with `ENNReal.ofReal ∘ visibleDelayPDF`. -/
theorem pdf_visibleDelayRV_ae_eq {r R c b ϕu σ₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) :
    pdf (visibleDelayRV r R c ϕu) (visibleSatMeasure b ϕu σ₁) volume =ᵐ[volume]
      fun τ ↦ ENNReal.ofReal (visibleDelayPDF r R c b ϕu σ₁ τ) :=
  (visibleDelay_density_pack hr hrR hc hb hϕu hσ₁ hvis).2.2.2.2
/-- Pointwise chain-rule derivative of the visible gain CDF at non-caustic points. -/
theorem hasDerivAt_cdf_visibleGain {r R b ϕu σ₁ g : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁)
    (hg : g ∈ Ioo (channelGain r R σ₁) (channelGain r R (minCentralAngle b ϕu)))
    (hc1 : |ϕu - channelGainInv r R g| ≠ polarInclination b)
    (hc2 : ϕu + channelGainInv r R g ≠ polarInclination b)
    (hc3 : ϕu + channelGainInv r R g ≠ π - polarInclination b) :
    HasDerivAt (cdf (visibleGainLaw r R b ϕu σ₁)) (visibleGainPDF r R b ϕu σ₁ g) g := by
  obtain ⟨h0, hlt, hπ⟩ := cap_angle_bounds hσ₁ hvis
  obtain ⟨hσ, hg_eq⟩ := channelGainInv_mem_Icc hr hrR hσ₁ hvis ⟨hg.1.le, hg.2.le⟩
  set σ := channelGainInv r R g; have hanti := strictAntiOn_channelGain hr hrR h0 hπ
  refine (hasDerivAt_capProb_comp (α := 1) (β := -(satSuccessProb b ϕu σ₁)⁻¹) hb hϕu
    ⟨h0.trans_lt ((hanti.lt_iff_gt hσ ⟨le_rfl, hlt.le⟩).mp (hg_eq ▸ hg.2)),
      ((hanti.lt_iff_gt ⟨hlt.le, le_rfl⟩ hσ).mp (hg_eq ▸ hg.1)).trans_le hσ₁.2⟩
    hc1 hc2 hc3 (gainSub_deriv hr hrR ((channelGain_pos hr hrR σ₁).trans hg.1))
    (by conv_lhs => rw [← hg_eq]; exact gainSub_channelGain hr hrR) (by
      filter_upwards [Ioo_mem_nhds hg.1 hg.2] with y hy
      rw [cdf_visibleGain_eq hr hrR hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis ⟨hy.1.le, hy.2.le⟩,
        channelGainInv_apply]; ring)).congr_deriv (by rw [visibleGainPDF_apply, itel hg]; ring)
/-- Pointwise chain-rule derivative of the visible delay CDF at non-caustic points. -/
theorem hasDerivAt_cdf_visibleDelay {r R c b ϕu σ₁ τ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2))
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁)
    (hτ : τ ∈ Ioo (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁))
    (hc1 : |ϕu - propDelayInv r R c τ| ≠ polarInclination b)
    (hc2 : ϕu + propDelayInv r R c τ ≠ polarInclination b)
    (hc3 : ϕu + propDelayInv r R c τ ≠ π - polarInclination b) :
    HasDerivAt (cdf (visibleDelayLaw r R c b ϕu σ₁)) (visibleDelayPDF r R c b ϕu σ₁ τ) τ := by
  obtain ⟨h0, hlt, hπ⟩ := cap_angle_bounds hσ₁ hvis
  obtain ⟨hσ, hτ_eq⟩ := propDelayInv_mem_Icc hr hrR hc hσ₁ hvis ⟨hτ.1.le, hτ.2.le⟩
  set σ := propDelayInv r R c τ; have hmono := strictMonoOn_propDelay hr hrR hc h0 hπ
  refine (hasDerivAt_capProb_comp (α := 0) (β := (satSuccessProb b ϕu σ₁)⁻¹) hb hϕu
    ⟨h0.trans_lt ((hmono.lt_iff_lt ⟨le_rfl, hlt.le⟩ hσ).mp (hτ_eq ▸ hτ.1)),
      ((hmono.lt_iff_lt hσ ⟨hlt.le, le_rfl⟩).mp (hτ_eq ▸ hτ.2)).trans_le hσ₁.2⟩
    hc1 hc2 hc3 (delaySub_deriv r R c τ)
    (by conv_lhs => rw [← hτ_eq]; exact delaySub_propDelay hr hrR hc _) (by
      filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with y hy
      rw [cdf_visibleDelay_eq hr hrR hc hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis ⟨hy.1.le, hy.2.le⟩,
        propDelayInv_apply]; ring)).congr_deriv (by rw [visibleDelayPDF_apply, itel hτ]; ring)

/-! ### Theorem 5 (`\label{thm:Doppler_CDF}`), Appendix C, and symmetries -/
private lemma satellitePosMeasure_real_visibleCap_inter_doppler {r R v b ϕu σ a ν : ℝ}
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ : σ ∈ Icc 0 (π / 2)) :
    (satellitePosMeasure b).real (visibleCap b ϕu σ ∩ {p : ℝ × ℝ |
        dopplerShift r R v b ϕu a p.1 p.2 ≤ ν}) = (1 / (2 * π)) * ∫ ϕ in (0 : ℝ)..π,
      ∫ θ in (π / 2 - capArcLength ϕu σ ϕ / 2)..(π / 2 + capArcLength ϕu σ ϕ / 2),
        polarAnglePDF b ϕ * ({p : ℝ × ℝ | dopplerShift r R v b ϕu a p.1 p.2 ≤ ν}.indicator 1
          (θ, ϕ)) := by
  have := isProbabilityMeasure_azimuthMeasure
  have := isProbabilityMeasure_polarAngleMeasure hb.1 hb.2
  set D : Set (ℝ × ℝ) := {p | dopplerShift r R v b ϕu a p.1 p.2 ≤ ν}
  have hDm : MeasurableSet D :=
    measurableSet_le (measurable_dopplerShift r R v b ϕu a) measurable_const
  have hLm : Measurable (capArcLength ϕu σ) := capArcLength_def ▸ Measurable.ite
    measurableSet_Icc measurable_const (Measurable.ite measurableSet_Ioo
      (by simp only [capArcLengthInner_def]; fun_prop) measurable_const)
  let F : ℝ × ℝ → ℝ := {p : ℝ × ℝ | π / 2 - capArcLength ϕu σ p.2 / 2 < p.1 ∧
    p.1 < π / 2 + capArcLength ϕu σ p.2 / 2 ∧ p ∈ D}.indicator 1
  have hFm : Measurable F := measurable_one.indicator <| (measurableSet_lt (measurable_const.sub
    ((hLm.comp measurable_snd).div_const 2)) measurable_fst).inter ((measurableSet_lt
      measurable_fst (measurable_const.add ((hLm.comp measurable_snd).div_const 2))).inter hDm)
  let μθ : Measure ℝ := volume.restrict (Icc (-(π / 2)) (3 * π / 2))
  have hμθ : IsFiniteMeasure μθ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  let I : ℝ → ℝ := fun ϕ ↦ ∫ θ, F (θ, ϕ) ∂μθ
  have hIm : Measurable I := hFm.stronglyMeasurable.integral_prod_left'.measurable
  have hI_eq : ∀ ϕ ∈ Ioo 0 π, I ϕ = ∫ θ in (π / 2 - capArcLength ϕu σ ϕ / 2)..
      (π / 2 + capArcLength ϕu σ ϕ / 2), D.indicator 1 (θ, ϕ) := fun ϕ hϕ ↦ by
    have hL : 0 ≤ capArcLength ϕu σ ϕ ∧ capArcLength ϕu σ ϕ ≤ 2 * π := by
      rw [capArcLength_eq_capArcLengthInner hϕu hσ hϕ, capArcLengthInner_apply]
      set X := (sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - cos σ * (sin ϕu)⁻¹)
      exact ⟨by linarith [neg_pi_div_two_le_arcsin X], by linarith [arcsin_le_pi_div_two X]⟩
    rw [show I ϕ = ∫ θ in Icc (-(π / 2)) (3 * π / 2), F (θ, ϕ) from rfl,
      show (fun θ ↦ F (θ, ϕ)) = (Ioo (π / 2 - capArcLength ϕu σ ϕ / 2)
        (π / 2 + capArcLength ϕu σ ϕ / 2)).indicator (fun θ ↦ D.indicator 1 (θ, ϕ)) from by
        ext θ; simp only [F, indicator_apply, mem_ofPred_eq, mem_Ioo, Pi.one_apply]
        split_ifs <;> first | rfl | exact False.elim (by tauto),
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (show Ioo _ _ ⊆ Icc _ _ from
        fun _ hθ ↦ ⟨by linarith [hθ.1, hL.2], by linarith [hθ.2, hL.2]⟩),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [hL.1])]
  have hcongr : ∀ᵐ ϕ ∂(polarAngleMeasure b), azimuthMeasure ((fun θ ↦ (θ, ϕ)) ⁻¹'
      (visibleCap b ϕu σ ∩ D)) = ENNReal.ofReal ((2 * π)⁻¹ * I ϕ) :=
    ae_polarAngleMeasure_mem_Ioo.mono fun ϕ hϕ ↦ by
      rw [polarInclination_apply] at hϕ
      have h0pi : ϕ ∈ Ioo 0 π := ⟨by linarith [hϕ.1, hb.2], by linarith [hϕ.2, hb.2]⟩
      set Sθ : Set ℝ := {θ | centralAngle ϕu θ ϕ ≤ σ} ∩ ((fun θ ↦ (θ, ϕ)) ⁻¹' D)
      have hpre : (fun θ ↦ (θ, ϕ)) ⁻¹' (visibleCap b ϕu σ ∩ D) = Icc 0 (2 * π) ∩ Sθ := by
        ext θ; simp only [Sθ, mem_preimage, mem_inter_iff, mem_visibleCap_iff, mem_Icc,
          mem_ofPred_eq, polarInclination_apply]
        exact ⟨fun ⟨h, hD⟩ ↦ ⟨⟨h.1, h.2.1⟩, h.2.2.2.2, hD⟩,
          fun ⟨h1, h2, hD⟩ ↦ ⟨⟨h1.1, h1.2, hϕ.1.le, hϕ.2.le, h2⟩, hD⟩⟩
      have hmS : MeasurableSet Sθ := (measurableSet_le ((measurable_ca ϕu).comp
        measurable_prodMk_right) measurable_const).inter (hDm.preimage measurable_prodMk_right)
      have hslice : volume.real (Icc 0 (2 * π) ∩ Sθ) = I ϕ := by classical
        rw [← mul_one (volume.real _), ← smul_eq_mul, ← setIntegral_const,
          ← setIntegral_indicator hmS, hI_eq ϕ h0pi, ← integral_Icc_indicator_centralAngle_le
            hϕu hσ h0pi (fun θ ↦ by simp only [indicator_apply, D, mem_ofPred_eq, Pi.one_apply,
              dopplerShift_add_two_pi])]
        refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
        simp only [Sθ, indicator_apply, mem_inter_iff, mem_preimage, mem_ofPred_eq, Pi.one_apply]
        split_ifs <;> first | rfl | exact False.elim (by tauto)
      rw [hpre, azimuthMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc, ← inter_assoc,
        inter_self, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by
          rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)),
        ← ENNReal.ofReal_inv_of_pos two_pi_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr two_pi_pos.le), ← Measure.real_def, hslice]
  let g : ℝ → ℝ := fun ϕ ↦ polarAnglePDF b ϕ * ((2 * π)⁻¹ * I ϕ)
  have hnn : ∀ ϕ, 0 ≤ g ϕ := fun ϕ ↦ mul_nonneg (polarAnglePDF_nonneg hb.2 ϕ) (mul_nonneg
    (by positivity) (integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have hint : Integrable g := (integrable_polarAnglePDF hb.1 hb.2).mono_nonneg
    ((measurable_polarAnglePDF b).mul (hIm.const_mul _)).aestronglyMeasurable (.of_forall hnn)
    (.of_forall fun ϕ ↦ by
      have hm : I ϕ ≤ 2 * π := (integral_mono_of_nonneg (.of_forall fun _ ↦ indicator_nonneg
        (fun _ _ ↦ zero_le_one) _) (integrable_const (1 : ℝ)) (.of_forall fun _ ↦
          show F _ ≤ 1 from by dsimp [F]; rw [indicator_apply]; split_ifs <;> norm_num)).trans_eq
        (by rw [integral_const, smul_eq_mul, mul_one, Measure.real_def,
          Measure.restrict_apply_univ, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [pi_pos])]; ring)
      exact mul_le_of_le_one_right (polarAnglePDF_nonneg hb.2 ϕ)
        ((inv_mul_le_iff₀ two_pi_pos).mpr (by linarith)))
  have hind : (Ioo 0 π).indicator g = g := funext fun ϕ ↦ by
    rw [indicator_apply]; split_ifs with hϕ; · rfl
    rw [show g ϕ = polarAnglePDF b ϕ * ((2 * π)⁻¹ * I ϕ) from rfl, polarAnglePDF_apply,
      iter fun hm ↦ hϕ (by rw [polarInclination_apply] at hm; exact ⟨by linarith [hm.1, hb.2],
        by linarith [hm.2, hb.2]⟩), zero_mul]
  rw [Measure.real_def, satellitePosMeasure_def, Measure.prod_apply_symm
      ((measurableSet_visibleCap b ϕu σ).inter hDm), lintegral_congr_ae hcongr,
    polarAngleMeasure_def, lintegral_withDensity_eq_lintegral_mul _
      (measurable_polarAnglePDF b).ennreal_ofReal ((hIm.const_mul _).ennreal_ofReal), Pi.mul_def,
    show (fun ϕ ↦ ENNReal.ofReal (polarAnglePDF b ϕ) * ENNReal.ofReal ((2 * π)⁻¹ * I ϕ)) =
      fun ϕ ↦ ENNReal.ofReal (g ϕ) from funext fun ϕ ↦
        (ENNReal.ofReal_mul (polarAnglePDF_nonneg hb.2 ϕ)).symm,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn), ENNReal.toReal_ofReal
      (integral_nonneg hnn), ← hind, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le pi_pos.le fun ϕ hϕ ↦ ?_
  dsimp [g]; simp_rw [hI_eq ϕ hϕ, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ by ring
private lemma map_visibleDopplerCondMeasure {α : Type*} [MeasurableSpace α] {b : ℝ}
    (hb : b ∈ Ioc 0 (π / 2)) (ϕu σ₁ : ℝ) {a : ℝ} (ha : a = 1 ∨ a = -1) {F : ℝ × ℝ → α}
    (hF : Measurable F) {G : (ℝ × ℝ) × ℝ → α} (hG : Measurable G)
    (hEq : ∀ p : ℝ × ℝ, G (p, a) = F p) : (visibleDopplerCondMeasure b ϕu σ₁ a).map G =
      (ProbabilityTheory.cond (satellitePosMeasure b) (visibleCap b ϕu σ₁)).map F := by
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  rw [visibleDopplerCondMeasure_eq_map_prod hb ϕu σ₁ ha]; ext s hs
  rw [Measure.map_apply hG hs, Measure.map_apply hF hs, Measure.prod_apply_symm (hG hs),
    lintegral_dirac' _ (measurable_measure_prodMk_right (hG hs))]
  congr 1; ext p; simp only [mem_preimage, hEq]
private lemma visibleDelayDopplerCondLaw_eq_map (r R c v : ℝ) {b : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (ϕu σ₁ : ℝ) {a : ℝ} (ha : a = 1 ∨ a = -1) : visibleDelayDopplerCondLaw r R c v b ϕu σ₁ a =
      (ProbabilityTheory.cond (satellitePosMeasure b) (visibleCap b ϕu σ₁)).map (fun p : ℝ × ℝ ↦
        (dopplerShift r R v b ϕu a p.1 p.2, propDelay r R c (centralAngle ϕu p.1 p.2))) :=
  visibleDelayDopplerCondLaw_def r R c v b ϕu σ₁ a ▸ map_visibleDopplerCondMeasure hb ϕu σ₁ ha
    ((measurable_dopplerShift r R v b ϕu a).prodMk
      (by simp only [propDelay_def, centralAngle_def]; fun_prop))
    ((measurable_visibleDopplerRV r R v b ϕu).prodMk (measurable_visibleDelayRV r R c ϕu))
    (fun p ↦ by simp [visibleDopplerRV_apply, visibleDelayRV_apply])
/-- Theorem 5 (`\label{thm:Doppler_CDF}`, `main.tex:423`): conditional Doppler CDF given `a`. -/
theorem cdf_visibleDopplerCondLaw_eq (r R v : ℝ) {b ϕu σ₁ a : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (ha : a = 1 ∨ a = -1) (ν : ℝ) :
    cdf (visibleDopplerCondLaw r R v b ϕu σ₁ a) ν =
      (1 / (2 * π * satSuccessProb b ϕu σ₁)) * ∫ ϕ in (0 : ℝ)..π,
        ∫ θ in (π / 2 - capArcLength ϕu σ₁ ϕ / 2)..(π / 2 + capArcLength ϕu σ₁ ϕ / 2),
          polarAnglePDF b ϕ *
            ({p : ℝ × ℝ | dopplerShift r R v b ϕu a p.1 p.2 ≤ ν}.indicator 1 (θ, ϕ)) := by
  have := isProbabilityMeasure_visibleDopplerCondLaw r R v hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis ha
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  have := cond_isProbabilityMeasure (satPos_visibleCap_ne_zero hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis)
  have hm := measurable_dopplerShift r R v b ϕu a
  rw [cdf_eq_real, visibleDopplerCondLaw_def, map_visibleDopplerCondMeasure
      (F := fun p ↦ dopplerShift r R v b ϕu a p.1 p.2) hb ϕu σ₁ ha hm
      (measurable_visibleDopplerRV r R v b ϕu) (fun p ↦ visibleDopplerRV_apply r R v b ϕu (p, a)),
    map_measureReal_apply hm measurableSet_Iic, cond_satPos_real_eq hb,
    show (fun p : ℝ × ℝ ↦ dopplerShift r R v b ϕu a p.1 p.2) ⁻¹' Iic ν =
      {p | dopplerShift r R v b ϕu a p.1 p.2 ≤ ν} from rfl,
    satellitePosMeasure_real_visibleCap_inter_doppler hb hϕu ⟨hσ₁.1.le, hσ₁.2⟩]; ring
/-- Theorem 5 (`\label{thm:Doppler_CDF}`, `main.tex:423`) with `capArcLengthInner`. -/
theorem cdf_visibleDopplerCondLaw_eq_capArcLengthInner (r R v : ℝ) {b ϕu σ₁ a : ℝ}
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (ha : a = 1 ∨ a = -1) (ν : ℝ) :
    cdf (visibleDopplerCondLaw r R v b ϕu σ₁ a) ν =
      (1 / (2 * π * satSuccessProb b ϕu σ₁)) * ∫ ϕ in (0 : ℝ)..π,
        ∫ θ in (π / 2 - capArcLengthInner ϕu σ₁ ϕ / 2)..
            (π / 2 + capArcLengthInner ϕu σ₁ ϕ / 2),
          polarAnglePDF b ϕ *
            ({p : ℝ × ℝ | dopplerShift r R v b ϕu a p.1 p.2 ≤ ν}.indicator 1 (θ, ϕ)) := by
  rw [cdf_visibleDopplerCondLaw_eq r R v hb hϕu hσ₁ hvis ha ν]
  congr 1; refine intervalIntegral.integral_congr_Ioo_of_le pi_pos.le fun ϕ hϕ ↦ ?_
  rw [capArcLength_eq_capArcLengthInner hϕu ⟨hσ₁.1.le, hσ₁.2⟩ hϕ]
private lemma visibleSatMeasure_real_eq_half_add {b : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (ϕu σ₁ : ℝ) (E : Set ((ℝ × ℝ) × ℝ)) : (visibleSatMeasure b ϕu σ₁).real E =
      (1 / 2 : ℝ) * (visibleDopplerCondMeasure b ϕu σ₁ 1).real E +
        (1 / 2 : ℝ) * (visibleDopplerCondMeasure b ϕu σ₁ (-1)).real E := by
  have heq : visibleSatMeasure b ϕu σ₁ = (1 / 2 : ℝ≥0∞) • visibleDopplerCondMeasure b ϕu σ₁ 1 +
      (1 / 2 : ℝ≥0∞) • visibleDopplerCondMeasure b ϕu σ₁ (-1) := by
    rw [visibleSatMeasure_eq_prod hb ϕu σ₁, directionMarkMeasure_eq_half_dirac, Measure.prod_add,
      Measure.prod_smul_right, Measure.prod_smul_right,
      visibleDopplerCondMeasure_eq_map_prod hb ϕu σ₁ (Or.inl rfl),
      visibleDopplerCondMeasure_eq_map_prod hb ϕu σ₁ (Or.inr rfl)]
  rw [Measure.real_def, heq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (visibleDopplerCondMeasure_def b ϕu σ₁ 1 ▸
      measure_ne_top _ _)) (ENNReal.mul_ne_top (by simp)
        (visibleDopplerCondMeasure_def b ϕu σ₁ (-1) ▸ measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, Measure.real_def, Measure.real_def]
/-- Theorem 5 (`main.tex:426`): unconditioned visible Doppler CDF equals the symmetric average. -/
theorem cdf_visibleDopplerLaw_eq_half_add (r R v : ℝ) {b ϕu σ₁ : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioc 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (ν : ℝ) :
    cdf (visibleDopplerLaw r R v b ϕu σ₁) ν =
      (1 / 2) * cdf (visibleDopplerCondLaw r R v b ϕu σ₁ 1) ν +
        (1 / 2) * cdf (visibleDopplerCondLaw r R v b ϕu σ₁ (-1)) ν := by
  have := isProbabilityMeasure_visibleDopplerLaw r R v hb hϕu hσ₁ hvis
  have := isProbabilityMeasure_visibleDopplerCondLaw r R v hb hϕu hσ₁ hvis (Or.inl rfl)
  have := isProbabilityMeasure_visibleDopplerCondLaw r R v hb hϕu hσ₁ hvis (Or.inr rfl)
  have hm := measurable_visibleDopplerRV r R v b ϕu
  rw [cdf_eq_real, cdf_eq_real, cdf_eq_real, visibleDopplerLaw_def, visibleDopplerCondLaw_def,
    visibleDopplerCondLaw_def, map_measureReal_apply hm measurableSet_Iic,
    map_measureReal_apply hm measurableSet_Iic, map_measureReal_apply hm measurableSet_Iic,
    visibleSatMeasure_real_eq_half_add hb ϕu σ₁ _]
private noncomputable def azimuthFlip (θ : ℝ) : ℝ := if θ ≤ π then π - θ else 3 * π - θ
private lemma centralAngle_azimuthFlip (ϕu θ ϕ : ℝ) :
    centralAngle ϕu (azimuthFlip θ) ϕ = centralAngle ϕu θ ϕ := by
  dsimp [azimuthFlip]; split_ifs
  · exact centralAngle_pi_sub ϕu θ ϕ
  · rw [show 3 * π - θ = (π - θ) + 2 * π by ring, centralAngle_add_two_pi, centralAngle_pi_sub]
private lemma dopplerShift_neg_azimuthFlip (r R v b ϕu a θ ϕ : ℝ) :
    dopplerShift r R v b ϕu (-a) (azimuthFlip θ) ϕ = -dopplerShift r R v b ϕu a θ ϕ := by
  dsimp [azimuthFlip]; split_ifs
  · exact dopplerShift_neg_pi_sub r R v b ϕu a θ ϕ
  · rw [show 3 * π - θ = (π - θ) + 2 * π by ring, dopplerShift_add_two_pi,
      dopplerShift_neg_pi_sub]
private lemma measurePreserving_azimuthFlip_azimuthMeasure :
    MeasurePreserving azimuthFlip azimuthMeasure azimuthMeasure := by
  have hm : Measurable azimuthFlip := Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)
  have hpart : ∀ {A : Set ℝ} {g : ℝ → ℝ}, MeasurableSet A → MeasurePreserving g volume volume →
      g ⁻¹' A = A → (∀ x ∈ A, azimuthFlip x = g x) →
      (volume.restrict A).map azimuthFlip = volume.restrict A := fun hA hmp hgA hfg ↦ by
    rw [Measure.map_congr (ae_restrict_of_forall_mem hA hfg)]; ext s hs
    rw [Measure.map_apply hmp.measurable hs, Measure.restrict_apply (hmp.measurable hs),
      Measure.restrict_apply hs]; conv_lhs => rw [← hgA, ← preimage_inter]
    exact hmp.measure_preimage (hs.inter hA).nullMeasurableSet
  have hcc : (Icc 0 (2 * π) : Set ℝ) =ᵐ[volume] Ioo 0 π ∪ Ioo π (2 * π) :=
    Ioo_ae_eq_Icc.symm.trans <| ae_eq_set.mpr ⟨measure_mono_null (fun x ⟨h1, h2⟩ ↦ by
      simp only [mem_union, mem_Ioo, not_or, not_and, mem_singleton_iff] at h2 ⊢
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      exacts [h2.1 h1.1 h, h2.2 h h1.2]) Real.volume_singleton, by
      rw [sdiff_eq_empty.mpr (show (Ioo 0 π ∪ Ioo π (2 * π) : Set ℝ) ⊆ Ioo 0 (2 * π) from
        union_subset (fun _ h ↦ ⟨h.1, by linarith [h.2, pi_pos]⟩)
          (fun _ h ↦ ⟨by linarith [h.1, pi_pos], h.2⟩)), measure_empty]⟩
  have hpre : ∀ c d : ℝ, ((fun x : ℝ ↦ c + x) ∘ Neg.neg) ⁻¹' Ioo d (c - d) = Ioo d (c - d) :=
    fun c d ↦ ext fun x ↦ by simp only [preimage_comp, mem_preimage, mem_Ioo]; constructor <;>
      exact fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩
  refine ⟨hm, ?_⟩
  rw [azimuthMeasure_def, ProbabilityTheory.cond, Measure.map_smul _ hm.aemeasurable,
    Measure.restrict_congr_set hcc, Measure.restrict_union
      (disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]) measurableSet_Ioo,
    Measure.map_add _ _ hm, hpart measurableSet_Ioo ((measurePreserving_add_left volume π).comp
      (Measure.measurePreserving_neg volume)) (by simpa using hpre π 0) (fun _ hx ↦ itel hx.2.le),
    hpart measurableSet_Ioo ((measurePreserving_add_left volume (3 * π)).comp
      (Measure.measurePreserving_neg volume)) (by
      simpa [show 3 * π - π = 2 * π by ring] using hpre (3 * π) π) (fun _ hx ↦ iter hx.1.not_ge)]
private lemma measurePreserving_cond_satPos_flip {b : ℝ} (hb : b ∈ Ioc 0 (π / 2)) (ϕu σ₁ : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (azimuthFlip p.1, p.2))
      (ProbabilityTheory.cond (satellitePosMeasure b) (visibleCap b ϕu σ₁))
      (ProbabilityTheory.cond (satellitePosMeasure b) (visibleCap b ϕu σ₁)) := by
  have := isProbabilityMeasure_azimuthMeasure
  have := isProbabilityMeasure_polarAngleMeasure hb.1 hb.2
  let S : ℝ × ℝ → ℝ × ℝ := fun p ↦ (azimuthFlip p.1, p.2)
  have hS : MeasurePreserving S (satellitePosMeasure b) (satellitePosMeasure b) :=
    satellitePosMeasure_def b ▸ measurePreserving_azimuthFlip_azimuthMeasure.prod (.id _)
  have hnull : satellitePosMeasure b ((Icc 0 (2 * π) ×ˢ univ : Set (ℝ × ℝ))ᶜ) = 0 := by
    rw [show (Icc 0 (2 * π) ×ˢ (univ : Set ℝ))ᶜ = (Icc 0 (2 * π))ᶜ ×ˢ univ by ext p; simp,
      satellitePosMeasure_def, Measure.prod_prod, azimuthMeasure_def,
      ProbabilityTheory.cond_apply measurableSet_Icc, inter_compl_self, measure_empty, mul_zero,
      zero_mul]
  have hpre : (S ⁻¹' visibleCap b ϕu σ₁ : Set (ℝ × ℝ)) =ᵐ[satellitePosMeasure b]
      visibleCap b ϕu σ₁ := ae_eq_set.mpr ⟨measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ by
      simp only [mem_preimage, mem_visibleCap_iff, S, centralAngle_azimuthFlip] at hp1
      simp only [mem_compl_iff, mem_prod, mem_Icc, mem_univ, and_true]
      exact fun hIcc ↦ hp2 (mem_visibleCap_iff.mpr ⟨hIcc.1, hIcc.2, hp1.2.2.1, hp1.2.2.2.1,
        hp1.2.2.2.2⟩)) hnull, by
    rw [sdiff_eq_empty.mpr (show visibleCap b ϕu σ₁ ⊆ S ⁻¹' visibleCap b ϕu σ₁ from fun p hp ↦ by
      simp only [mem_preimage, mem_visibleCap_iff, S, centralAngle_azimuthFlip] at hp ⊢
      refine ⟨?_, ?_, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩ <;>
        (dsimp [azimuthFlip]; split_ifs <;> linarith [hp.1, hp.2.1])), measure_empty]⟩
  refine ⟨hS.measurable, ?_⟩; ext E hE
  rw [Measure.map_apply hS.measurable hE,
    ProbabilityTheory.cond_apply (measurableSet_visibleCap b ϕu σ₁),
    ProbabilityTheory.cond_apply (measurableSet_visibleCap b ϕu σ₁)]
  have h_ae : (visibleCap b ϕu σ₁ ∩ S ⁻¹' E : Set (ℝ × ℝ)) =ᵐ[satellitePosMeasure b]
      S ⁻¹' (visibleCap b ϕu σ₁ ∩ E) := by
    filter_upwards [hpre] with p hp
    change (p ∈ visibleCap b ϕu σ₁ ∧ p ∈ S ⁻¹' E) ↔
      (p ∈ S ⁻¹' visibleCap b ϕu σ₁ ∧ p ∈ S ⁻¹' E)
    exact and_congr_left' (by simp [hp])
  congr 1; rw [measure_congr h_ae,
    hS.measure_preimage ((measurableSet_visibleCap b ϕu σ₁).inter hE).nullMeasurableSet]
private lemma measurePreserving_visibleSatMeasure_flip {b : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (ϕu σ₁ : ℝ) : MeasurePreserving (fun ω : (ℝ × ℝ) × ℝ ↦ ((azimuthFlip ω.1.1, ω.1.2), -ω.2))
      (visibleSatMeasure b ϕu σ₁) (visibleSatMeasure b ϕu σ₁) := by
  have := isProbabilityMeasure_directionMarkMeasure
  have hd : directionMarkMeasure.map Neg.neg = directionMarkMeasure := by
    rw [directionMarkMeasure_eq_half_dirac, Measure.map_add _ _ measurable_neg,
      Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_dirac' measurable_neg 1,
      Measure.map_dirac' measurable_neg (-1), neg_neg, add_comm]
  exact visibleSatMeasure_eq_prod hb ϕu σ₁ ▸
    (measurePreserving_cond_satPos_flip hb ϕu σ₁).prod ⟨measurable_neg, hd⟩
/-- Ascending/descending symmetry (`main.tex:469`): negating `a` flips Doppler and keeps delay. -/
theorem visibleDelayDopplerCondLaw_neg_eq_map (r R c v : ℝ) {b : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (ϕu σ₁ : ℝ) {a : ℝ} (ha : a = 1 ∨ a = -1) :
    visibleDelayDopplerCondLaw r R c v b ϕu σ₁ (-a) =
      (visibleDelayDopplerCondLaw r R c v b ϕu σ₁ a).map (fun p : ℝ × ℝ ↦ (-p.1, p.2)) := by
  have ha' : -a = 1 ∨ -a = -1 := by rcases ha with rfl | rfl <;> simp
  have hm : ∀ a', Measurable fun p : ℝ × ℝ ↦
      (dopplerShift r R v b ϕu a' p.1 p.2, propDelay r R c (centralAngle ϕu p.1 p.2)) :=
    fun a' ↦ (measurable_dopplerShift r R v b ϕu a').prodMk
      (by simp only [propDelay_def, centralAngle_def]; fun_prop)
  have hf := measurePreserving_cond_satPos_flip hb ϕu σ₁
  rw [visibleDelayDopplerCondLaw_eq_map r R c v hb ϕu σ₁ ha',
    visibleDelayDopplerCondLaw_eq_map r R c v hb ϕu σ₁ ha, Measure.map_map (by fun_prop) (hm a)]
  conv_lhs => rw [← hf.map_eq, Measure.map_map (hm (-a)) hf.measurable]
  congr 1; funext p
  simp only [Function.comp_apply, dopplerShift_neg_azimuthFlip, centralAngle_azimuthFlip]
/-- Exact symmetry around `0` of the unconditioned visible Doppler law (`main.tex:469`). -/
theorem visibleDopplerLaw_map_neg (r R v : ℝ) {b : ℝ} (hb : b ∈ Ioc 0 (π / 2)) (ϕu σ₁ : ℝ) :
    (visibleDopplerLaw r R v b ϕu σ₁).map Neg.neg = visibleDopplerLaw r R v b ϕu σ₁ := by
  have hS := measurePreserving_visibleSatMeasure_flip hb ϕu σ₁
  rw [visibleDopplerLaw_def,
    Measure.map_map measurable_neg (measurable_visibleDopplerRV r R v b ϕu)]
  conv_rhs =>
    rw [← hS.map_eq, Measure.map_map (measurable_visibleDopplerRV r R v b ϕu) hS.measurable]
  congr 1; funext ω
  simp only [Function.comp_apply, visibleDopplerRV_apply, dopplerShift_neg_azimuthFlip]
/-- Joint `(visibleDopplerRV, visibleGainRV)` symmetry under Doppler negation (`main.tex:469`). -/
theorem visibleSatMeasure_map_neg_doppler_gain (r R v : ℝ) {b : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (ϕu σ₁ : ℝ) : (visibleSatMeasure b ϕu σ₁).map
        (fun ω ↦ (-visibleDopplerRV r R v b ϕu ω, visibleGainRV r R ϕu ω)) =
      (visibleSatMeasure b ϕu σ₁).map
        (fun ω ↦ (visibleDopplerRV r R v b ϕu ω, visibleGainRV r R ϕu ω)) := by
  have hS := measurePreserving_visibleSatMeasure_flip hb ϕu σ₁
  conv_rhs => rw [← hS.map_eq, Measure.map_map
    ((measurable_visibleDopplerRV r R v b ϕu).prodMk (measurable_visibleGainRV r R ϕu))
    hS.measurable]
  congr 1; funext ω; simp only [Function.comp_apply, visibleDopplerRV_apply, visibleGainRV_apply,
    dopplerShift_neg_azimuthFlip, centralAngle_azimuthFlip]

/-! ### Corollary 1 (`\label{thm:DD_CDF}`): Joint delay-Doppler CDF -/
/-- Conditional joint CDF `F_{\overline{V},\overline{T}|A}(ν, τ | a)` given `A = a`. -/
noncomputable def jointDelayDopplerCondCDF (r R c v b ϕu σ₁ a ν τ : ℝ) : ℝ :=
  (visibleDelayDopplerCondLaw r R c v b ϕu σ₁ a).real (Iic ν ×ˢ Iic τ)
theorem jointDelayDopplerCondCDF_def : jointDelayDopplerCondCDF = fun r R c v b ϕu σ₁ a ν τ ↦
    (visibleDelayDopplerCondLaw r R c v b ϕu σ₁ a).real (Iic ν ×ˢ Iic τ) := by rfl
@[simp] theorem jointDelayDopplerCondCDF_apply (r R c v b ϕu σ₁ a ν τ : ℝ) :
    jointDelayDopplerCondCDF r R c v b ϕu σ₁ a ν τ =
      (visibleDelayDopplerCondLaw r R c v b ϕu σ₁ a).real (Iic ν ×ˢ Iic τ) := by rfl
/-- Unconditioned joint CDF `F_{\overline{V},\overline{T}}(ν, τ)` of delay and Doppler. -/
noncomputable def jointDelayDopplerCDF (r R c v b ϕu σ₁ ν τ : ℝ) : ℝ :=
  ((visibleSatMeasure b ϕu σ₁).map
    (fun ω ↦ (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω))).real (Iic ν ×ˢ Iic τ)
theorem jointDelayDopplerCDF_def : jointDelayDopplerCDF = fun r R c v b ϕu σ₁ ν τ ↦
    ((visibleSatMeasure b ϕu σ₁).map (fun ω ↦
      (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω))).real (Iic ν ×ˢ Iic τ) := by rfl
@[simp] theorem jointDelayDopplerCDF_apply (r R c v b ϕu σ₁ ν τ : ℝ) :
    jointDelayDopplerCDF r R c v b ϕu σ₁ ν τ = ((visibleSatMeasure b ϕu σ₁).map (fun ω ↦
      (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω))).real (Iic ν ×ˢ Iic τ) := by rfl
/-- Corollary 1 (`\label{thm:DD_CDF}`, `main.tex:442`): conditional joint delay-Doppler CDF. -/
theorem jointDelayDopplerCondCDF_eq {r R c v b ϕu σ₁ a τ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2))
    (hσ₁ : σ₁ ∈ Ioc 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁)
    (hτ : τ ∈ Icc (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁))
    (ha : a = 1 ∨ a = -1) (ν : ℝ) :
    jointDelayDopplerCondCDF r R c v b ϕu σ₁ a ν τ =
      (1 / (2 * π * satSuccessProb b ϕu σ₁)) * ∫ ϕ in (0 : ℝ)..π,
        ∫ θ in (π / 2 - capArcLength ϕu (propDelayInv r R c τ) ϕ / 2)..
            (π / 2 + capArcLength ϕu (propDelayInv r R c τ) ϕ / 2),
          polarAnglePDF b ϕ *
            ({p : ℝ × ℝ | dopplerShift r R v b ϕu a p.1 p.2 ≤ ν}.indicator 1 (θ, ϕ)) := by
  have h0 : 0 ≤ minCentralAngle b ϕu := minCentralAngle_apply b ϕu ▸ le_max_left _ _
  obtain ⟨hσ_mem, _⟩ := propDelayInv_mem_Icc hr hrR hc hσ₁ hvis hτ
  have hm : Measurable fun p : ℝ × ℝ ↦
      (dopplerShift r R v b ϕu a p.1 p.2, propDelay r R c (centralAngle ϕu p.1 p.2)) :=
    (measurable_dopplerShift r R v b ϕu a).prodMk
      (by simp only [propDelay_def, centralAngle_def]; fun_prop)
  have hpre : visibleCap b ϕu σ₁ ∩ ((fun p : ℝ × ℝ ↦ (dopplerShift r R v b ϕu a p.1 p.2,
      propDelay r R c (centralAngle ϕu p.1 p.2))) ⁻¹' (Iic ν ×ˢ Iic τ)) =
      visibleCap b ϕu (propDelayInv r R c τ) ∩
        {p : ℝ × ℝ | dopplerShift r R v b ϕu a p.1 p.2 ≤ ν} := by
    rw [show (fun p : ℝ × ℝ ↦ (dopplerShift r R v b ϕu a p.1 p.2,
        propDelay r R c (centralAngle ϕu p.1 p.2))) ⁻¹' (Iic ν ×ˢ Iic τ) =
        {p : ℝ × ℝ | dopplerShift r R v b ϕu a p.1 p.2 ≤ ν} ∩
        {p : ℝ × ℝ | propDelay r R c (centralAngle ϕu p.1 p.2) ≤ τ} from rfl,
      inter_left_comm, visibleCap_inter_propDelay_le hr hrR hc hb ⟨hϕu.1.le, hϕu.2⟩ hσ₁ hvis hτ,
      inter_comm]
  rw [jointDelayDopplerCondCDF_apply, visibleDelayDopplerCondLaw_eq_map r R c v hb ϕu σ₁ ha,
    map_measureReal_apply hm (measurableSet_Iic.prod measurableSet_Iic), cond_satPos_real_eq hb,
    hpre, satellitePosMeasure_real_visibleCap_inter_doppler hb hϕu
      ⟨h0.trans hσ_mem.1, hσ_mem.2.trans hσ₁.2⟩]; ring
/-- Corollary 1 (`main.tex:444`): unconditioned joint delay-Doppler CDF. -/
theorem jointDelayDopplerCDF_eq_half_add (r R c v : ℝ) {b : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (ϕu σ₁ ν τ : ℝ) : jointDelayDopplerCDF r R c v b ϕu σ₁ ν τ =
      (1 / 2) * jointDelayDopplerCondCDF r R c v b ϕu σ₁ 1 ν τ +
        (1 / 2) * jointDelayDopplerCondCDF r R c v b ϕu σ₁ (-1) ν τ := by
  have hm : Measurable fun ω : (ℝ × ℝ) × ℝ ↦
      (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω) :=
    (measurable_visibleDopplerRV r R v b ϕu).prodMk (measurable_visibleDelayRV r R c ϕu)
  rw [jointDelayDopplerCDF_apply, jointDelayDopplerCondCDF_apply, jointDelayDopplerCondCDF_apply,
    visibleDelayDopplerCondLaw_def, visibleDelayDopplerCondLaw_def,
    map_measureReal_apply hm (measurableSet_Iic.prod measurableSet_Iic),
    map_measureReal_apply hm (measurableSet_Iic.prod measurableSet_Iic),
    map_measureReal_apply hm (measurableSet_Iic.prod measurableSet_Iic),
    visibleSatMeasure_real_eq_half_add hb ϕu σ₁ _]

end Papers.arxiv_2507_20255
