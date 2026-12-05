module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mary Chriselda Antony Oliver, Emmanuel
   Hartman, Tom Needham, "Conic Formulations of Transport Metrics for Unbalanced Measure
   Networks and Hypernetworks", arXiv:2508.10888 (v2), https://arxiv.org/abs/2508.10888. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_10888/README.md.
-/

public import Papers.arxiv_2508_10888.Defs
public import PaperLib.MeasureTheory.OptimalTransport.ConicTransport.SemiCouplingGluing

import Papers.arxiv_2508_10888.PolishWeak
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Conic Co-Optimal Transport Metric for Measure Hypernetworks

Formalizes Sections 5.1–5.2 of
`CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`) on arbitrary Polish
measure hypernetworks under standard Lean axioms:
- Remark: `cotDist_toHypernetwork_le_gwDist`.
- Weak semicontinuity (`upperSemicontinuousOn_prodHellingerPairing_ccot`,
  `lowerSemicontinuousOn_ccotLoss`) and Lemma 8 (`\label{lem:CCOT_realized}`,
  `exists_optimal_ccotLoss` on compact nonempty spaces).
- Theorem 2: pseudometric axioms (`ccotDist_comm`, `ccotDist_self`,
  `ccotDist_triangle`), vanishing (`ccotDist_eq_zero_iff_projectiveWeaklyIsomorphic`,
  `ccotDist_eq_zero_iff_weaklyIsomorphic_of_{mass_eq,isProbability}`), and `ccotMetricSpaceQuot`.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

universe u u' v v' w w'

/-! ### 0. Shared Real-Mass Helpers -/

private lemma prod_real_univ {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure ν] :
    (μ.prod ν).real univ = μ.real univ * ν.real univ := by
  rw [Measure.real, Measure.real, Measure.real, ← univ_prod_univ, Measure.prod_prod,
    ENNReal.toReal_mul]

private lemma isFiniteMeasure_smul_of_ne_top {Z : Type*} [MeasurableSpace Z] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (μ : Measure Z) [IsFiniteMeasure μ] : IsFiniteMeasure (c • μ) :=
  ⟨by simp [ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ univ)]⟩

private def mkOfRealSmulFM {Z : Type*} [MeasurableSpace Z] (r : ℝ) (μ : Measure Z)
    [IsFiniteMeasure μ] : FiniteMeasure Z :=
  ⟨ENNReal.ofReal r • μ, isFiniteMeasure_smul_of_ne_top ENNReal.ofReal_ne_top μ⟩

private lemma isProbabilityMeasure_inv_real_smul {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsFiniteMeasure μ] (hpos : 0 < μ.real univ) :
    IsProbabilityMeasure (ENNReal.ofReal (μ.real univ)⁻¹ • μ) := ⟨by
  rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top μ univ),
    ← ENNReal.ofReal_mul (inv_pos.2 hpos).le, ← Measure.real_def, inv_mul_cancel₀ hpos.ne',
    ENNReal.ofReal_one]⟩

private lemma ccotKernel_nonneg {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}} (p) :
    0 ≤ ccotDistortionKernel δ Ω HX HY p := ccotDistortionKernel_apply .. ▸ hΩ.nonneg _

private lemma ccotKernel_abs_le_one {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}} (p) :
    |ccotDistortionKernel δ Ω HX HY p| ≤ 1 :=
  (abs_of_nonneg (ccotKernel_nonneg hΩ p)).trans_le (ccotDistortionKernel_apply .. ▸ hΩ.le_one _)

private lemma prodHellingerPairing_ccot_le_const_one (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}}
    (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)) (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier'))
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure γ₀'] [IsFiniteMeasure γ₁'] :
    prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' ≤
      prodHellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ γ₀' γ₁' :=
  prodHellingerPairing_mono (M := 1) (Ψ := fun _ ↦ (1 : ℝ))
    (measurable_ccotDistortionKernel δ HX HY hΩ) measurable_const (ccotKernel_abs_le_one hΩ)
    (fun _ ↦ by norm_num) (fun p ↦ by rw [ccotDistortionKernel_apply]; exact hΩ.le_one _)
    γ₀ γ₁ γ₀' γ₁'

private lemma exists_ccotLoss_lt (δ : ℝ) (Ω : ℝ → ℝ) (HX : MeasureHypernetwork.{u, u'})
    (HY : MeasureHypernetwork.{v, v'}) [Nonempty HX.Carrier] [Nonempty HY.Carrier]
    [Nonempty HX.Carrier'] [Nonempty HY.Carrier'] {c : ℝ} (hc : ccotDist δ Ω HX HY ^ 2 < c) :
    ∃ (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)) (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')),
      IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ ∧ IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ' ∧
      ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' < c := by
  obtain ⟨γ₀₀, γ₁₀, hγ₀⟩ := exists_isHeteroSemiCoupling HX.μ HY.μ
  obtain ⟨γ₀'₀, γ₁'₀, hγ'₀⟩ := exists_isHeteroSemiCoupling HX.μ' HY.μ'
  rw [ccotDist_sq_eq_sInf] at hc
  obtain ⟨_, ⟨γ₀, γ₁, γ₀', γ₁', hγ, hγ', rfl⟩, hlt⟩ :=
    (exists_lt_of_csInf_lt · hc) ⟨_, γ₀₀, γ₁₀, γ₀'₀, γ₁'₀, hγ₀, hγ'₀, rfl⟩
  exact ⟨γ₀, γ₁, γ₀', γ₁', hγ, hγ', hlt⟩

/-! ### 1. Networks as Hypernetworks and `COT_p ≤ GW_p` -/

/-- Viewing probability measure networks `NX` and `NY` as measure hypernetworks via diagonal
embedding yields `cotDist p NX.toHypernetwork NY.toHypernetwork ≤ gwDist p NX NY`. -/
theorem cotDist_toHypernetwork_le_gwDist (p : ℝ≥0∞)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    (hX : NX.IsProbability) (hY : NY.IsProbability) :
    cotDist p NX.toHypernetwork NY.toHypernetwork ≤ gwDist p NX NY := by
  have _ := hX.isProbabilityMeasure; have _ := hY.isProbabilityMeasure
  obtain ⟨MX, hMX⟩ := NX.bdd_ω; obtain ⟨MY, hMY⟩ := NY.bdd_ω
  have h1 : Measurable fun q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) ↦
      NX.ω (q.1.1, q.2.1) := NX.measurable_ω.comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) ↦
      NY.ω (q.1.2, q.2.2) := NY.measurable_ω.comp
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hmem : MemLp (fun q ↦ NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) p
      ((NX.μ.prod NY.μ).prod (NX.μ.prod NY.μ)) :=
    MemLp.of_bound (h1.sub h2).aestronglyMeasurable (max MX 0 + max MY 0)
      (Eventually.of_forall fun q ↦ by
        have h0 := NX.nonneg_ω (q.1.1, q.2.1); have h3 := NY.nonneg_ω (q.1.2, q.2.2)
        rw [Real.norm_eq_abs]; refine abs_le.2 ⟨?_, ?_⟩
        · linarith [hMY (q.1.2, q.2.2), le_max_right MX 0, le_max_left MY 0]
        · linarith [hMX (q.1.1, q.2.1), le_max_left MX 0, le_max_right MY 0])
  have hlt : TauCeti.gromovWassersteinEDist p NX.μ NX.ω NY.μ NY.ω < ⊤ :=
    (TauCeti.gromovWassersteinEDist_le (TauCeti.isCoupling_prod NX.μ NY.μ) p NX.ω NY.ω).trans_lt
      (by
        rw [TauCeti.gromovWassersteinDistortion_def, eLpNorm_congr_eNorm_ae
          (h1.edist h2).aestronglyMeasurable (h1.sub h2).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])]
        exact hmem.eLpNorm_lt_top)
  rw [cotDist_def, gwDist_def]
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hlt.ne ?_) (by positivity)
  rw [TauCeti.gromovWassersteinEDist_def]; refine le_iInf₂ fun π hπ ↦ ?_
  rw [TauCeti.gromovWassersteinDistortion_def]
  exact iInf_le_of_le π (iInf_le_of_le hπ (iInf_le_of_le π (iInf_le _ hπ)))

/-! ### 2. Weak Lower Semicontinuity and Minimizer Attainment for `CCOT_δ` -/

private lemma hellingerPairing_indicator_le_sqrt {Z : Type*} [MeasurableSpace Z]
    {S : Set Z} (hS : MeasurableSet S) (α β : Measure Z) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    hellingerPairing (S.indicator fun _ ↦ (1 : ℝ)) α β ≤ Real.sqrt (α.real S * β.real univ) := by
  have hwd : α.restrict S = (α + β).withDensity (S.indicator (α.rnDeriv (α + β))) := by
    ext s hs; rw [Measure.restrict_apply hs]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq α (α + β)
      (Measure.le_add_right le_rfl).absolutelyContinuous]
    rw [withDensity_apply _ (hs.inter hS), withDensity_apply _ hs,
      ← lintegral_indicator (hs.inter hS), ← lintegral_indicator hs]
    exact lintegral_congr_ae (Eventually.of_forall fun z ↦ by
      by_cases hzs : z ∈ s <;> by_cases hzS : z ∈ S <;> simp [hzs, hzS])
  have heq : hellingerPairing (S.indicator fun _ ↦ (1 : ℝ)) α β =
      hellingerPairing (fun _ ↦ (1 : ℝ)) (α.restrict S) β := by
    rw [hellingerPairing_def, hellingerPairing_eq_of_ac (γ := α + β) measurable_const
      (fun _ ↦ zero_le_one) (Measure.restrict_le_self.trans
        (Measure.le_add_right le_rfl)).absolutelyContinuous
      (Measure.le_add_left le_rfl).absolutelyContinuous]
    refine integral_congr_ae ?_; filter_upwards [hwd ▸ Measure.rnDeriv_withDensity (α + β)
      ((Measure.measurable_rnDeriv α (α + β)).indicator hS)] with z hz
    rw [hz]; by_cases hzS : z ∈ S <;> simp [hzS]
  exact heq ▸ (hellingerPairing_const_one_le_sqrt (α.restrict S) β).trans_eq
    (by rw [Measure.real, Measure.restrict_apply .univ, univ_inter, ← Measure.real])

private lemma abs_hellingerPairing_sub_le_of_indicator {Z : Type*} [MeasurableSpace Z]
    {Φ Ψ : Z → ℝ} (hΦm : Measurable Φ) (hΨm : Measurable Ψ) (hΦb : ∀ z, |Φ z| ≤ 1)
    (hΨb : ∀ z, |Ψ z| ≤ 1) {A B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hagree : ∀ z, z ∉ A → z ∉ B → Φ z = Ψ z) (μ ν : Measure Z)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    |hellingerPairing Φ μ ν - hellingerPairing Ψ μ ν| ≤
      2 * (Real.sqrt (μ.real A * ν.real univ) + Real.sqrt (μ.real univ * ν.real B)) := by
  set σ := μ + ν
  have hInd := fun {S : Set Z} (hS : MeasurableSet S) ↦ integrable_hellinger_integrand
    (Φ := S.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hS) (M := 1)
    (fun z ↦ by by_cases hz : z ∈ S <;> simp [hz]) μ ν σ
  have hsub : hellingerPairing Φ μ ν - hellingerPairing Ψ μ ν =
      ∫ z, (Φ z - Ψ z) * Real.sqrt (μ.rnDeriv σ z).toReal *
        Real.sqrt (ν.rnDeriv σ z).toReal ∂σ := by
    rw [hellingerPairing_def, hellingerPairing_def,
      ← integral_sub (integrable_hellinger_integrand hΦm hΦb μ ν σ)
        (integrable_hellinger_integrand hΨm hΨb μ ν σ)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  calc |hellingerPairing Φ μ ν - hellingerPairing Ψ μ ν|
      ≤ ∫ z, |(Φ z - Ψ z) * Real.sqrt (μ.rnDeriv σ z).toReal *
          Real.sqrt (ν.rnDeriv σ z).toReal| ∂σ := hsub ▸ abs_integral_le_integral_abs
    _ ≤ ∫ z, 2 * (A.indicator (fun _ ↦ (1 : ℝ)) z * Real.sqrt (μ.rnDeriv σ z).toReal *
            Real.sqrt (ν.rnDeriv σ z).toReal + B.indicator (fun _ ↦ (1 : ℝ)) z *
            Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal) ∂σ :=
        integral_mono (((integrable_hellinger_integrand hΦm hΦb μ ν σ).sub
          (integrable_hellinger_integrand hΨm hΨb μ ν σ)).abs.congr (Eventually.of_forall fun _ ↦
            congrArg abs (by simp only [Pi.sub_apply]; ring)))
          (((hInd hA).add (hInd hB)).const_mul 2) fun z ↦ by
        set w := Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal
        have hw : 0 ≤ w := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hd : |Φ z - Ψ z| ≤ 2 := (abs_sub _ _).trans (by linarith [hΦb z, hΨb z])
        rw [mul_assoc, abs_mul, abs_of_nonneg hw, mul_assoc (A.indicator _ z),
          mul_assoc (B.indicator _ z)]
        by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B
        · rw [indicator_of_mem hzA, indicator_of_mem hzB]; nlinarith
        · rw [indicator_of_mem hzA, indicator_of_notMem hzB]; nlinarith
        · rw [indicator_of_notMem hzA, indicator_of_mem hzB]; nlinarith
        · rw [indicator_of_notMem hzA, indicator_of_notMem hzB, hagree z hzA hzB]; norm_num
    _ = 2 * (hellingerPairing (A.indicator fun _ ↦ (1 : ℝ)) μ ν +
          hellingerPairing (B.indicator fun _ ↦ (1 : ℝ)) ν μ) := by
        rw [integral_const_mul, integral_add (hInd hA) (hInd hB), ← hellingerPairing_def,
          ← hellingerPairing_def, hellingerPairing_comm (B.indicator _) μ ν]
    _ ≤ 2 * (Real.sqrt (μ.real A * ν.real univ) + Real.sqrt (μ.real univ * ν.real B)) := by
        have h2 := hellingerPairing_indicator_le_sqrt hB ν μ; rw [mul_comm (ν.real B)] at h2
        linarith [hellingerPairing_indicator_le_sqrt hA μ ν]

private lemma dist_le_of_mem_Icc {a b C : ℝ} (ha0 : 0 ≤ a) (haC : a ≤ C)
    (hb0 : 0 ≤ b) (hbC : b ≤ C) : dist a b ≤ C := by
  rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith

private lemma exists_boundedContinuous_omega_near_hyper (H : MeasureHypernetwork.{u, u'})
    {η : ℝ} (hη : 0 < η) :
    ∃ (F : Set (H.Carrier × H.Carrier')) (ωc : (H.Carrier × H.Carrier') →ᵇ ℝ),
      IsClosed F ∧ (H.μ.prod H.μ') Fᶜ < ENNReal.ofReal η ∧ ∀ p ∈ F, ωc p = H.ω p := by
  let _ : MetricSpace H.Carrier := TopologicalSpace.metrizableSpaceMetric H.Carrier
  let _ : MetricSpace H.Carrier' := TopologicalSpace.metrizableSpaceMetric H.Carrier'
  obtain ⟨M, hM⟩ := H.bdd_ω
  have _ := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure (H.μ.prod H.μ')
  obtain ⟨F, -, hFc, hFm, hFcont⟩ := H.measurable_ω.exists_isClosed_measure_sdiff_lt_continuousOn
    MeasurableSet.univ (measure_ne_top (H.μ.prod H.μ') univ) (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨ωc, -, hωc⟩ :=
    BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding
      (BoundedContinuousFunction.mkOfBound
        ⟨F.domRestrict H.ω, continuousOn_iff_continuous_domRestrict.1 hFcont⟩ (max M 0)
        fun x y ↦ dist_le_of_mem_Icc (H.nonneg_ω x.1) ((hM x.1).trans (le_max_left M 0))
          (H.nonneg_ω y.1) ((hM y.1).trans (le_max_left M 0)))
      (fun p ↦ ⟨H.nonneg_ω p.1, (hM p.1).trans (le_max_left M 0)⟩)
      (le_max_right M 0) hFc.isClosedEmbedding_subtypeVal
  exact ⟨F, ωc, hFc, by rwa [show Fᶜ = univ \ F by ext; simp], fun p hp ↦ congr_fun hωc ⟨p, hp⟩⟩

private lemma exists_boundedContinuous_ccotWeight_near (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩc : ContinuousOn Ω (Ici 0)) (HX : MeasureHypernetwork.{u, u'})
    (HY : MeasureHypernetwork.{v, v'}) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φc : ((HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier')) →ᵇ ℝ,
      (∀ p, 0 ≤ Φc p) ∧
      ∀ (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier))
        (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')),
        IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ → IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ' →
        |prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' -
          prodHellingerPairing Φc γ₀ γ₁ γ₀' γ₁'| < ε := by
  have hΦm := measurable_ccotDistortionKernel δ HX HY hΩ
  have hΩcont : Continuous Ω :=
    (funext fun z ↦ (le_total z 0).elim
      (fun hz ↦ by rw [max_eq_right hz, hΩ.zero_eq z hz, hΩ.apply_zero])
      (fun hz ↦ by rw [max_eq_left hz]) : Ω = fun z ↦ Ω (max z 0)) ▸
      hΩc.comp_continuous (continuous_id.max continuous_const) fun z ↦ le_max_right z 0
  set C : ℝ := Real.sqrt (HY.μ.real univ * HY.μ'.real univ) +
    Real.sqrt (HX.μ.real univ * HX.μ'.real univ)
  set η : ℝ := (ε / (2 * (C + 1))) ^ 2
  obtain ⟨FX, ωXc, hFXc, hFXm, hωXc⟩ := exists_boundedContinuous_omega_near_hyper HX
    (by positivity : 0 < η)
  obtain ⟨FY, ωYc, hFYc, hFYm, hωYc⟩ := exists_boundedContinuous_omega_near_hyper HY
    (by positivity : 0 < η)
  let gX := Prod.map (Prod.fst : HX.Carrier × HY.Carrier → _)
    (Prod.fst : HX.Carrier' × HY.Carrier' → _)
  let gY := Prod.map (Prod.snd : HX.Carrier × HY.Carrier → _)
    (Prod.snd : HX.Carrier' × HY.Carrier' → _)
  let Φc : ((HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier')) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun p ↦ Ω (|ωXc (gX p) - ωYc (gY p)| / (2 * δ)), hΩcont.comp
        ((continuous_abs.comp ((ωXc.continuous.comp (continuous_fst.prodMap continuous_fst)).sub
          (ωYc.continuous.comp (continuous_snd.prodMap continuous_snd)))).div_const _)⟩
      1 fun _ _ ↦ dist_le_of_mem_Icc (hΩ.nonneg _) (hΩ.le_one _) (hΩ.nonneg _) (hΩ.le_one _)
  refine ⟨Φc, fun _ ↦ hΩ.nonneg _, fun γ₀ γ₁ γ₀' γ₁' hγ hγ' ↦ ?_⟩
  have _ := hγ.isFiniteMeasure_fst; have _ := hγ.isFiniteMeasure_snd
  have _ := hγ'.isFiniteMeasure_fst; have _ := hγ'.isFiniteMeasure_snd
  rw [prodHellingerPairing_eq_hellingerPairing_prod hΦm (ccotKernel_nonneg hΩ),
    prodHellingerPairing_eq_hellingerPairing_prod Φc.continuous.measurable (fun _ ↦ hΩ.nonneg _)]
  have hle := abs_hellingerPairing_sub_le_of_indicator hΦm Φc.continuous.measurable
    (ccotKernel_abs_le_one hΩ)
    (fun _ ↦ (abs_of_nonneg (hΩ.nonneg _)).trans_le (hΩ.le_one _))
    (hFXc.isOpen_compl.measurableSet.preimage (continuous_fst.prodMap continuous_fst).measurable)
    (hFYc.isOpen_compl.measurableSet.preimage (continuous_snd.prodMap continuous_snd).measurable)
    (fun p hpX hpY ↦ by
      rw [ccotDistortionKernel_apply, show Φc p = Ω _ from rfl,
        hωXc _ (notMem_compl_iff.1 hpX), hωYc _ (notMem_compl_iff.1 hpY)]; rfl)
    (γ₀.prod γ₀') (γ₁.prod γ₁')
  have hmX : (γ₀.prod γ₀').real (gX ⁻¹' FXᶜ) = (HX.μ.prod HX.μ').real FXᶜ := by
    rw [Measure.real, ← Measure.map_apply (continuous_fst.prodMap continuous_fst).measurable
      hFXc.isOpen_compl.measurableSet, ← Measure.map_prod_map γ₀ γ₀' measurable_fst measurable_fst,
      hγ.fst_eq, hγ'.fst_eq, ← Measure.real]
  have hmY : (γ₁.prod γ₁').real (gY ⁻¹' FYᶜ) = (HY.μ.prod HY.μ').real FYᶜ := by
    rw [Measure.real, ← Measure.map_apply (continuous_snd.prodMap continuous_snd).measurable
      hFYc.isOpen_compl.measurableSet, ← Measure.map_prod_map γ₁ γ₁' measurable_snd measurable_snd,
      hγ.snd_eq, hγ'.snd_eq, ← Measure.real]
  rw [hmX, hmY, prod_real_univ, prod_real_univ, hγ.real_univ_left, hγ'.real_univ_left,
    hγ.real_univ_right, hγ'.real_univ_right] at hle
  have hsX : Real.sqrt ((HX.μ.prod HX.μ').real FXᶜ) ≤ ε / (2 * (C + 1)) :=
    (Real.sqrt_le_sqrt (ENNReal.toReal_lt_of_lt_ofReal hFXm).le).trans_eq
      (Real.sqrt_sq (by positivity))
  have hsY : Real.sqrt ((HY.μ.prod HY.μ').real FYᶜ) ≤ ε / (2 * (C + 1)) :=
    (Real.sqrt_le_sqrt (ENNReal.toReal_lt_of_lt_ofReal hFYm).le).trans_eq
      (Real.sqrt_sq (by positivity))
  have h1' := mul_le_mul_of_nonneg_right hsX (Real.sqrt_nonneg (HY.μ.real univ * HY.μ'.real univ))
  have h2' := mul_le_mul_of_nonneg_left hsY (Real.sqrt_nonneg (HX.μ.real univ * HX.μ'.real univ))
  rw [← Real.sqrt_mul measureReal_nonneg] at h1'; rw [← Real.sqrt_mul (by positivity)] at h2'
  have hlt : 2 * (C * (ε / (2 * (C + 1)))) < ε := by
    rw [show 2 * (C * (ε / (2 * (C + 1)))) = ε * (C / (C + 1)) by field_simp]
    exact mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).2 (lt_add_one C))
  exact hle.trans_lt (lt_of_le_of_lt (by dsimp only [C]; linarith) hlt)

/-- Weak upper semicontinuity of `prodHellingerPairing (ccotDistortionKernel δ Ω HX HY)` on the
product set of heterogeneous semi-couplings for arbitrary Polish measure hypernetworks `HX` and
`HY`. -/
theorem upperSemicontinuousOn_prodHellingerPairing_ccot (δ : ℝ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) (hΩ_cont : ContinuousOn Ω (Ici 0))
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'}) :
    UpperSemicontinuousOn
      (fun q : (FiniteMeasure (HX.Carrier × HY.Carrier) ×
          FiniteMeasure (HX.Carrier × HY.Carrier)) ×
        (FiniteMeasure (HX.Carrier' × HY.Carrier') ×
          FiniteMeasure (HX.Carrier' × HY.Carrier')) ↦
        prodHellingerPairing (ccotDistortionKernel δ Ω HX HY)
          (q.1.1 : Measure _) (q.1.2 : Measure _) (q.2.1 : Measure _) (q.2.2 : Measure _))
      {q | IsHeteroSemiCoupling (q.1.1 : Measure _) (q.1.2 : Measure _) HX.μ HY.μ ∧
        IsHeteroSemiCoupling (q.2.1 : Measure _) (q.2.2 : Measure _) HX.μ' HY.μ'} := by
  intro q hq c hlt; dsimp only at hlt
  set ε : ℝ := (c - prodHellingerPairing (ccotDistortionKernel δ Ω HX HY)
    (q.1.1 : Measure _) (q.1.2 : Measure _) (q.2.1 : Measure _) (q.2.2 : Measure _)) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith [hlt]
  obtain ⟨Φc, hΦcnn, hnear⟩ := exists_boundedContinuous_ccotWeight_near δ hΩ hΩ_cont HX HY hε
  have hq1 := (abs_lt.1 (hnear _ _ _ _ hq.1 hq.2)).1
  have hU := (upperSemicontinuous_iff_isOpen_preimage.1
    (upperSemicontinuous_prodHellingerPairing_polish Φc hΦcnn)) (c - ε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hU.mem_nhds (by
    change prodHellingerPairing Φc _ _ _ _ < c - ε; dsimp only [ε] at hq1 ⊢; linarith)] with
    q' hq'U hq'S
  have hq'2 := (abs_lt.1 (hnear _ _ _ _ hq'S.1 hq'S.2)).2
  change prodHellingerPairing Φc _ _ _ _ < c - ε at hq'U; linarith

/-- Weak lower semicontinuity of `ccotLoss δ Ω HX HY` on the product set of heterogeneous
semi-couplings for arbitrary Polish measure hypernetworks `HX` and `HY`. -/
theorem lowerSemicontinuousOn_ccotLoss (δ : ℝ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) (hΩ_cont : ContinuousOn Ω (Ici 0))
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'}) :
    LowerSemicontinuousOn
      (fun q : (FiniteMeasure (HX.Carrier × HY.Carrier) ×
          FiniteMeasure (HX.Carrier × HY.Carrier)) ×
        (FiniteMeasure (HX.Carrier' × HY.Carrier') ×
          FiniteMeasure (HX.Carrier' × HY.Carrier')) ↦
        ccotLoss δ Ω HX HY (q.1.1 : Measure _) (q.1.2 : Measure _)
          (q.2.1 : Measure _) (q.2.2 : Measure _))
      {q | IsHeteroSemiCoupling (q.1.1 : Measure _) (q.1.2 : Measure _) HX.μ HY.μ ∧
        IsHeteroSemiCoupling (q.2.1 : Measure _) (q.2.2 : Measure _) HX.μ' HY.μ'} := by
  intro q hq c hlt; dsimp only at hlt
  rcases eq_or_ne δ 0 with rfl | hδ
  · rw [ccotLoss_eq_prodHellingerPairing 0 hΩ hq.1 hq.2] at hlt
    rw [eventually_nhdsWithin_iff]; refine Eventually.of_forall fun q' hq' ↦ ?_
    dsimp only; rw [ccotLoss_eq_prodHellingerPairing 0 hΩ hq'.1 hq'.2]; simpa using hlt
  · have h8 : 0 < 8 * δ ^ 2 := by positivity
    set M : ℝ := HX.μ.real univ * HX.μ'.real univ + HY.μ.real univ * HY.μ'.real univ
    rw [ccotLoss_eq_prodHellingerPairing δ hΩ hq.1 hq.2] at hlt
    set c' : ℝ := (4 * δ ^ 2 * M - c) / (8 * δ ^ 2)
    have hlt' : prodHellingerPairing (ccotDistortionKernel δ Ω HX HY)
        (q.1.1 : Measure _) (q.1.2 : Measure _) (q.2.1 : Measure _) (q.2.2 : Measure _) < c' := by
      rw [lt_div_iff₀ h8]; dsimp only [M]; linarith only [hlt]
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_nhdsWithin_iff.1
      (upperSemicontinuousOn_prodHellingerPairing_ccot δ hΩ hΩ_cont HX HY q hq c' hlt')] with
      q' hq' hq'S
    have hlt_q' := hq' hq'S; rw [lt_div_iff₀ h8] at hlt_q'
    change c < ccotLoss δ Ω HX HY _ _ _ _; rw [ccotLoss_eq_prodHellingerPairing δ hΩ hq'S.1 hq'S.2]
    dsimp only [M] at hlt_q'; linarith

/-- **Lemma 8**: Attainment of the infimum defining
`ccotDist δ Ω HX HY` by optimal heterogeneous semi-couplings `(γ₀, γ₁)` and `(γ₀', γ₁')` for
compact nonempty measure hypernetworks when `Ω` is a cone kernel continuous on `[0, ∞)`. -/
theorem exists_optimal_ccotLoss (δ : ℝ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) (hΩ_cont : ContinuousOn Ω (Ici 0))
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
    [CompactSpace HX.Carrier] [CompactSpace HY.Carrier]
    [CompactSpace HX.Carrier'] [CompactSpace HY.Carrier']
    [Nonempty HX.Carrier] [Nonempty HY.Carrier]
    [Nonempty HX.Carrier'] [Nonempty HY.Carrier'] :
    ∃ (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)) (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')),
      IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ ∧ IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ' ∧
      ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' = ccotDist δ Ω HX HY ^ 2 ∧
      Real.sqrt (ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁') = ccotDist δ Ω HX HY := by
  let _ := TopologicalSpace.metrizableSpaceMetric HX.Carrier
  let _ := TopologicalSpace.metrizableSpaceMetric HY.Carrier
  let _ := TopologicalSpace.metrizableSpaceMetric HX.Carrier'
  let _ := TopologicalSpace.metrizableSpaceMetric HY.Carrier'
  let F := FiniteMeasure (HX.Carrier × HY.Carrier); let F' :=
    FiniteMeasure (HX.Carrier' × HY.Carrier')
  let S₁ : Set (F × F) := {p | IsHeteroSemiCoupling (p.1 : Measure _) (p.2 : Measure _) HX.μ HY.μ}
  let S₂ : Set (F' × F') :=
    {p | IsHeteroSemiCoupling (p.1 : Measure _) (p.2 : Measure _) HX.μ' HY.μ'}
  obtain ⟨γ₀₀, γ₀₁, hγ₀⟩ := exists_isHeteroSemiCoupling HX.μ HY.μ
  obtain ⟨γ₀₀', γ₀₁', hγ₀'⟩ := exists_isHeteroSemiCoupling HX.μ' HY.μ'
  have _ := hγ₀.isFiniteMeasure_fst; have _ := hγ₀.isFiniteMeasure_snd
  have _ := hγ₀'.isFiniteMeasure_fst; have _ := hγ₀'.isFiniteMeasure_snd
  obtain ⟨q, hq, hmin⟩ := (lowerSemicontinuousOn_ccotLoss δ hΩ hΩ_cont HX HY).exists_isMinOn
    (⟨((⟨γ₀₀, inferInstance⟩, ⟨γ₀₁, inferInstance⟩),
      (⟨γ₀₀', inferInstance⟩, ⟨γ₀₁', inferInstance⟩)), ⟨hγ₀, hγ₀'⟩⟩ : (S₁ ×ˢ S₂).Nonempty)
    ((isCompact_isHeteroSemiCoupling ⟨HX.μ, inferInstance⟩ ⟨HY.μ, inferInstance⟩).prod
      (isCompact_isHeteroSemiCoupling ⟨HX.μ', inferInstance⟩ ⟨HY.μ', inferInstance⟩))
  have hloss_eq : ccotLoss δ Ω HX HY (q.1.1 : Measure _) (q.1.2 : Measure _)
      (q.2.1 : Measure _) (q.2.2 : Measure _) = ccotDist δ Ω HX HY ^ 2 :=
    le_antisymm (le_ccotDist_sq_of_forall δ Ω HX HY fun σ₀ σ₁ σ₀' σ₁' hσ hσ' ↦ by
      have _ := hσ.isFiniteMeasure_fst; have _ := hσ.isFiniteMeasure_snd
      have _ := hσ'.isFiniteMeasure_fst; have _ := hσ'.isFiniteMeasure_snd
      exact hmin (show ((⟨σ₀, inferInstance⟩, ⟨σ₁, inferInstance⟩),
        (⟨σ₀', inferInstance⟩, ⟨σ₁', inferInstance⟩)) ∈ S₁ ×ˢ S₂ from ⟨hσ, hσ'⟩))
      (ccotDist_sq_le_ccotLoss δ Ω hq.1 hq.2)
  exact ⟨q.1.1, q.1.2, q.2.1, q.2.2, hq.1, hq.2, hloss_eq,
    by rw [hloss_eq, Real.sqrt_sq (ccotDist_nonneg δ Ω HX HY)]⟩

/-! ### 3. Pseudometric Properties and Projective Weak-Isomorphism Characterization -/

/-- Projective weak isomorphism between measure hypernetworks: either both product masses vanish
or `(HX.scaleMeasures c c⁻¹)` is weakly isomorphic to `HY` for some positive `c : ℝ≥0`. -/
def MeasureHypernetwork.ProjectiveWeaklyIsomorphic
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'}) : Prop :=
  (HX.μ.real univ * HX.μ'.real univ = 0 ∧ HY.μ.real univ * HY.μ'.real univ = 0) ∨
    ∃ c : ℝ≥0, 0 < c ∧ (HX.scaleMeasures c c⁻¹).WeaklyIsomorphic HY

/-- Definitional unfolding of `MeasureHypernetwork.ProjectiveWeaklyIsomorphic`. -/
theorem MeasureHypernetwork.projectiveWeaklyIsomorphic_def
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'}) :
    HX.ProjectiveWeaklyIsomorphic HY ↔
      (HX.μ.real univ * HX.μ'.real univ = 0 ∧ HY.μ.real univ * HY.μ'.real univ = 0) ∨
        ∃ c : ℝ≥0, 0 < c ∧ (HX.scaleMeasures c c⁻¹).WeaklyIsomorphic HY := by rfl

private lemma ccotLoss_swap (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
    {γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)} {γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) (hγ' : IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ') :
    ccotLoss δ Ω HY HX (γ₁.map Prod.swap) (γ₀.map Prod.swap)
        (γ₁'.map Prod.swap) (γ₀'.map Prod.swap) = ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' := by
  have _ := hγ.isFiniteMeasure_fst; have _ := hγ.isFiniteMeasure_snd
  have _ := hγ'.isFiniteMeasure_fst; have _ := hγ'.isFiniteMeasure_snd
  let e1 : (HX.Carrier × HY.Carrier) ≃ᵐ (HY.Carrier × HX.Carrier) := MeasurableEquiv.prodComm
  let e1' : (HX.Carrier' × HY.Carrier') ≃ᵐ (HY.Carrier' × HX.Carrier') := MeasurableEquiv.prodComm
  have ha1 : γ₁.map Prod.swap + γ₀.map Prod.swap = (γ₀ + γ₁).map e1 := by
    change γ₁.map e1 + γ₀.map e1 = _; rw [← Measure.map_add _ _ e1.measurable, add_comm]
  have ha2 : γ₁'.map Prod.swap + γ₀'.map Prod.swap = (γ₀' + γ₁').map e1' := by
    change γ₁'.map e1' + γ₀'.map e1' = _; rw [← Measure.map_add _ _ e1'.measurable, add_comm]
  have hmp : ((γ₀ + γ₁).map e1).prod ((γ₀' + γ₁').map e1') =
      ((γ₀ + γ₁).prod (γ₀' + γ₁')).map (e1.prodCongr e1') :=
    (Measure.map_prod_map _ _ e1.measurable e1'.measurable).trans (Measure.map_congr .rfl)
  rw [ccotLoss_eq_prodHellingerPairing δ hΩ hγ.swap hγ'.swap,
    ccotLoss_eq_prodHellingerPairing δ hΩ hγ hγ']
  have hpair : prodHellingerPairing (ccotDistortionKernel δ Ω HY HX)
      (γ₁.map Prod.swap) (γ₀.map Prod.swap) (γ₁'.map Prod.swap) (γ₀'.map Prod.swap) =
      prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' := by
    simp only [prodHellingerPairing_def, ha1, ha2, hmp,
      (e1.prodCongr e1').measurableEmbedding.integral_map]
    refine integral_congr_ae ?_
    filter_upwards
      [Measure.quasiMeasurePreserving_fst.ae (e1.measurableEmbedding.rnDeriv_map γ₀ (γ₀ + γ₁)),
      Measure.quasiMeasurePreserving_fst.ae (e1.measurableEmbedding.rnDeriv_map γ₁ (γ₀ + γ₁)),
      Measure.quasiMeasurePreserving_snd.ae (e1'.measurableEmbedding.rnDeriv_map γ₀' (γ₀' + γ₁')),
      Measure.quasiMeasurePreserving_snd.ae (e1'.measurableEmbedding.rnDeriv_map γ₁' (γ₀' + γ₁'))]
      with ⟨p₁, p₂⟩ h0 h1 h0' h1'
    have hker : ccotDistortionKernel δ Ω HY HX ((e1.prodCongr e1') (p₁, p₂)) =
        ccotDistortionKernel δ Ω HX HY (p₁, p₂) := by
      simp only [ccotDistortionKernel_apply]; rw [abs_sub_comm]; rfl
    change ccotDistortionKernel δ Ω HY HX ((e1.prodCongr e1') (p₁, p₂)) *
        (Real.sqrt ((γ₁.map e1).rnDeriv ((γ₀ + γ₁).map e1) (e1 p₁)).toReal *
          Real.sqrt ((γ₁'.map e1').rnDeriv ((γ₀' + γ₁').map e1') (e1' p₂)).toReal) *
        (Real.sqrt ((γ₀.map e1).rnDeriv ((γ₀ + γ₁).map e1) (e1 p₁)).toReal *
          Real.sqrt ((γ₀'.map e1').rnDeriv ((γ₀' + γ₁').map e1') (e1' p₂)).toReal) = _
    rw [hker, h0, h1, h0', h1']; ring
  rw [hpair]; ring

private lemma ccotDist_le_swap (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (A : MeasureHypernetwork.{u, u'}) (B : MeasureHypernetwork.{v, v'}) :
    ccotDist δ Ω A B ≤ ccotDist δ Ω B A := by
  by_cases hne : (∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ B.μ A.μ) ∧
      (∃ γ₀' γ₁', IsHeteroSemiCoupling γ₀' γ₁' B.μ' A.μ')
  · rw [← Real.sqrt_sq (ccotDist_nonneg δ Ω A B), ← Real.sqrt_sq (ccotDist_nonneg δ Ω B A)]
    refine Real.sqrt_le_sqrt
      (le_ccotDist_sq_of_forall_of_nonempty δ Ω B A hne fun γ₀ γ₁ γ₀' γ₁' hγ hγ' ↦ ?_)
    rw [← ccotLoss_swap δ hΩ B A hγ hγ']; exact ccotDist_sq_le_ccotLoss δ Ω hγ.swap hγ'.swap
  · have hne' : ¬ ((∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ A.μ B.μ) ∧
        (∃ γ₀' γ₁', IsHeteroSemiCoupling γ₀' γ₁' A.μ' B.μ')) :=
      fun ⟨⟨γ₀, γ₁, hγ⟩, ⟨γ₀', γ₁', hγ'⟩⟩ ↦
        hne ⟨⟨γ₁.map Prod.swap, γ₀.map Prod.swap, hγ.swap⟩,
             ⟨γ₁'.map Prod.swap, γ₀'.map Prod.swap, hγ'.swap⟩⟩
    rw [ccotDist_eq_of_not_exists δ Ω A B hne', ccotDist_eq_of_not_exists δ Ω B A hne, add_comm]

/-- Symmetry of `ccotDist`. -/
theorem ccotDist_comm (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'}) :
    ccotDist δ Ω HX HY = ccotDist δ Ω HY HX :=
  le_antisymm (ccotDist_le_swap δ hΩ HX HY) (ccotDist_le_swap δ hΩ HY HX)

/-- Diagonal vanishing `ccotDist δ Ω HX HX = 0` for `0 < δ`. -/
theorem ccotDist_self {δ : ℝ} (_ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (HX : MeasureHypernetwork.{u, u'}) : ccotDist δ Ω HX HX = 0 := by
  let γ := HX.μ.map fun x ↦ (x, x); let γ' := HX.μ'.map fun x' ↦ (x', x')
  have hd : Measurable fun x : HX.Carrier ↦ (x, x) := measurable_id.prodMk measurable_id
  have hd' : Measurable fun x' : HX.Carrier' ↦ (x', x') := measurable_id.prodMk measurable_id
  have hγ : IsHeteroSemiCoupling γ γ HX.μ HX.μ :=
    ⟨(Measure.map_map measurable_fst hd).trans Measure.map_id,
     (Measure.map_map measurable_snd hd).trans Measure.map_id⟩
  have hγ' : IsHeteroSemiCoupling γ' γ' HX.μ' HX.μ' :=
    ⟨(Measure.map_map measurable_fst hd').trans Measure.map_id,
     (Measure.map_map measurable_snd hd').trans Measure.map_id⟩
  have hloss0 : ccotLoss δ Ω HX HX γ γ γ' γ' = 0 := by
    rw [← ccotLossWith_eq_ccotLoss δ hΩ HX HX .rfl .rfl .rfl .rfl, ccotLossWith_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((ae_map_iff hd.aemeasurable
        (measurableSet_eq_fun measurable_fst measurable_snd)).2 (Eventually.of_forall fun _ ↦ rfl)),
      Measure.quasiMeasurePreserving_snd.ae ((ae_map_iff hd'.aemeasurable
        (measurableSet_eq_fun measurable_fst measurable_snd)).2 (Eventually.of_forall fun _ ↦ rfl))]
      with q hq hq'
    rw [ccotConePointX_apply, ccotConePointY_apply, hq, hq', genConeDist_self hΩ]; norm_num
  exact le_antisymm ((ccotDist_le_sqrt_ccotLoss δ Ω hγ hγ').trans (by rw [hloss0, Real.sqrt_zero]))
    (ccotDist_nonneg δ Ω HX HX)

private lemma l2_triangle_sq {α : Type*} [MeasurableSpace α] (τ : Measure α)
    (f g h : α → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) (hh0 : ∀ t, 0 ≤ h t)
    (hle : ∀ t, h t ≤ f t + g t) (hmf : Measurable f) (hmg : Measurable g)
    (hf2 : Integrable (fun t ↦ f t ^ 2) τ) (hg2 : Integrable (fun t ↦ g t ^ 2) τ)
    (hh2 : Integrable (fun t ↦ h t ^ 2) τ) :
    ∫ t, h t ^ 2 ∂τ ≤ (Real.sqrt (∫ t, f t ^ 2 ∂τ) + Real.sqrt (∫ t, g t ^ 2 ∂τ)) ^ 2 := by
  have hf_lp : MemLp f (ENNReal.ofReal 2) τ := by
    simpa [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hmf.aestronglyMeasurable).2 hf2
  have hg_lp : MemLp g (ENNReal.ofReal 2) τ := by
    simpa [ENNReal.ofReal_ofNat] using (memLp_two_iff_integrable_sq hmg.aestronglyMeasurable).2 hg2
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hf0) (Eventually.of_forall hg0) hf_lp hg_lp
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hfg : Integrable (fun t ↦ f t * g t) τ :=
    ((hf2.add hg2).div_const 2).mono' (hmf.mul hmg).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 t) (hg0 t))]
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f t - g t)])
  have h1 : ∫ t, h t ^ 2 ∂τ ≤ ∫ t, (f t + g t) ^ 2 ∂τ := integral_mono hh2
    (((hf2.add (hfg.const_mul 2)).add hg2).congr (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.add_apply]; ring)) fun t ↦ by nlinarith [hle t, hh0 t]
  have hexp : ∫ t, (f t + g t) ^ 2 ∂τ =
      (∫ t, f t ^ 2 ∂τ) + 2 * (∫ t, f t * g t ∂τ) + ∫ t, g t ^ 2 ∂τ := by
    simp_rw [show ∀ t, (f t + g t) ^ 2 = (f t ^ 2 + 2 * (f t * g t)) + g t ^ 2 from fun _ ↦ by ring]
    rw [integral_add (hf2.fun_add (hfg.const_mul 2)) hg2, integral_add hf2 (hfg.const_mul 2),
      integral_const_mul]
  have hsq1 := Real.sq_sqrt (integral_nonneg (μ := τ) fun t ↦ sq_nonneg (f t))
  have hsq2 := Real.sq_sqrt (integral_nonneg (μ := τ) fun t ↦ sq_nonneg (g t))
  nlinarith [add_sq (Real.sqrt (∫ t, f t ^ 2 ∂τ)) (Real.sqrt (∫ t, g t ^ 2 ∂τ))]

private lemma integral_coneQuad_sq_eq {α : Type*} [MeasurableSpace α] (τ : Measure α)
    {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) (a b z : α → ℝ)
    (ha0 : ∀ t, 0 ≤ a t) (hb0 : ∀ t, 0 ≤ b t) (ha : Integrable a τ) (hb : Integrable b τ)
    (hma : Measurable a) (hmb : Measurable b) (hmz : Measurable z) :
    Integrable (fun t ↦
        Real.sqrt (a t + b t - 2 * Real.sqrt (a t) * Real.sqrt (b t) * Ω (z t)) ^ 2) τ ∧
      ∫ t, Real.sqrt (a t + b t - 2 * Real.sqrt (a t) * Real.sqrt (b t) * Ω (z t)) ^ 2 ∂τ =
        (∫ t, a t ∂τ) + (∫ t, b t ∂τ) -
          2 * ∫ t, Ω (z t) * (Real.sqrt (a t) * Real.sqrt (b t)) ∂τ := by
  have hcr : Integrable (fun t ↦ Ω (z t) * (Real.sqrt (a t) * Real.sqrt (b t))) τ :=
    ((ha.add hb).div_const 2).mono'
      ((hΩ.measurable.comp hmz).mul (hma.sqrt.mul hmb.sqrt)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΩ.nonneg _),
          abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        have h1 := mul_le_mul_of_nonneg_right (hΩ.le_one (z t))
          (mul_nonneg (Real.sqrt_nonneg (a t)) (Real.sqrt_nonneg (b t)))
        have hsqa := Real.sq_sqrt (ha0 t); have hsqb := Real.sq_sqrt (hb0 t)
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (Real.sqrt (a t) - Real.sqrt (b t))])
  have hsub : ∀ t, Real.sqrt (a t + b t - 2 * Real.sqrt (a t) * Real.sqrt (b t) * Ω (z t)) ^ 2 =
      (a t + b t) - 2 * (Ω (z t) * (Real.sqrt (a t) * Real.sqrt (b t))) := fun t ↦ by
    have h := hΩ.coneQuad_nonneg (Real.sqrt_nonneg (a t)) (Real.sqrt_nonneg (b t)) (z t)
    rw [Real.sq_sqrt (ha0 t), Real.sq_sqrt (hb0 t)] at h; rw [Real.sq_sqrt h]; ring
  refine ⟨((ha.add hb).sub (hcr.const_mul 2)).congr (Eventually.of_forall fun t ↦ (hsub t).symm),
    ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hsub), integral_sub (ha.fun_add hb) (hcr.const_mul 2),
    integral_add ha hb, integral_const_mul]

private lemma sqrt_sum_add_sq_le {σ₁₂ σ₂₃ i₁₂ i₂₃ : ℝ} (hσ₁₂ : 0 ≤ σ₁₂) (hσ₂₃ : 0 ≤ σ₂₃)
    (hi₁ : 0 ≤ i₁₂) (hi₂ : 0 ≤ i₂₃) :
    Real.sqrt (σ₁₂ + σ₂₃ + (Real.sqrt i₁₂ + Real.sqrt i₂₃) ^ 2) ≤
      Real.sqrt (σ₁₂ + i₁₂) + Real.sqrt (σ₂₃ + i₂₃) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hcs : Real.sqrt i₁₂ * Real.sqrt i₂₃ ≤ Real.sqrt (σ₁₂ + i₁₂) * Real.sqrt (σ₂₃ + i₂₃) := by
    rw [← Real.sqrt_mul hi₁, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt
      (by nlinarith [mul_nonneg hσ₁₂ hσ₂₃, mul_nonneg hσ₁₂ hi₂, mul_nonneg hi₁ hσ₂₃])
  rw [add_sq (Real.sqrt i₁₂), add_sq (Real.sqrt (σ₁₂ + i₁₂)), Real.sq_sqrt hi₁, Real.sq_sqrt hi₂,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; linarith

private lemma genConeDist_mkPoint_eq_two_delta {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ}
    (hΩk : IsConeKernel Ω) (u v x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    genConeDist δ Ω (.mkPoint u (Real.sqrt x)) (.mkPoint v (Real.sqrt y)) =
      2 * δ * Real.sqrt (x + y - 2 * Real.sqrt x * Real.sqrt y * Ω (|u - v| / (2 * δ))) := by
  have hq := hΩk.coneQuad_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y) (|u - v| / (2 * δ))
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at hq
  rw [← Real.sqrt_sq (genConeDist_nonneg hδ.le _ _),
    ← Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _)),
    genConeDist_mkPoint_sq hΩk δ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt hx, Real.sq_sqrt hy, mul_pow, Real.sq_sqrt hq, Real.dist_eq,
    show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring]

private lemma ccotDist_glued_le {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsMetricConeKernel δ Ω)
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
    (HZ : MeasureHypernetwork.{w, w'})
    [Nonempty HX.Carrier] [Nonempty HZ.Carrier] [Nonempty HX.Carrier'] [Nonempty HZ.Carrier']
    {γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)} {γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')}
    {σ₀ σ₁ : Measure (HY.Carrier × HZ.Carrier)} {σ₀' σ₁' : Measure (HY.Carrier' × HZ.Carrier')}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) (hγ' : IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ')
    (hσ : IsHeteroSemiCoupling σ₀ σ₁ HY.μ HZ.μ) (hσ' : IsHeteroSemiCoupling σ₀' σ₁' HY.μ' HZ.μ') :
    ccotDist δ Ω HX HZ ≤ Real.sqrt (ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁') +
      Real.sqrt (ccotLoss δ Ω HY HZ σ₀ σ₁ σ₀' σ₁') := by
  have hδ := hΩ.delta_pos; have hΩk := hΩ.isConeKernel
  inhabit HX.Carrier; inhabit HZ.Carrier; inhabit HX.Carrier'; inhabit HZ.Carrier'
  have _ := hγ.isFiniteMeasure_fst; have _ := hγ.isFiniteMeasure_snd
  have _ := hσ.isFiniteMeasure_fst; have _ := hσ.isFiniteMeasure_snd
  have _ := hγ'.isFiniteMeasure_fst; have _ := hγ'.isFiniteMeasure_snd
  have _ := hσ'.isFiniteMeasure_fst; have _ := hσ'.isFiniteMeasure_snd
  obtain ⟨τ, _, hτ₁₂, hτ₂₃⟩ := exists_semiCoupling_glue hγ hσ
  obtain ⟨τ', _, hτ'₁₂, hτ'₂₃⟩ := exists_semiCoupling_glue hγ' hσ'
  have _ := isFiniteMeasure_gluedSemiCouplingLeft γ₀ γ₁ hτ₁₂ (default : HZ.Carrier)
  have _ := isFiniteMeasure_gluedSemiCouplingRight σ₀ σ₁ hτ₂₃ (default : HX.Carrier)
  have _ := isFiniteMeasure_gluedSemiCouplingLeft γ₀' γ₁' hτ'₁₂ (default : HZ.Carrier')
  have _ := isFiniteMeasure_gluedSemiCouplingRight σ₀' σ₁' hτ'₂₃ (default : HX.Carrier')
  have hη := isHeteroSemiCoupling_glued hγ hσ hτ₁₂ hτ₂₃ (default : HX.Carrier)
    (default : HZ.Carrier)
  have hη' :=
    isHeteroSemiCoupling_glued hγ' hσ' hτ'₁₂ hτ'₂₃ (default : HX.Carrier') (default : HZ.Carrier')
  let T := HX.Carrier × HY.Carrier × HZ.Carrier; let T' := HX.Carrier' × HY.Carrier' × HZ.Carrier'
  let a : T → ℝ := fun t ↦ (gluedDensityLeft γ₀ γ₁ (t.1, t.2.1)).toReal
  let c : T → ℝ := fun t ↦ (gluedDensityRight σ₀ σ₁ t.2).toReal
  let a' : T' → ℝ := fun s ↦ (gluedDensityLeft γ₀' γ₁' (s.1, s.2.1)).toReal
  let c' : T' → ℝ := fun s ↦ (gluedDensityRight σ₀' σ₁' s.2).toReal
  set S₁ := (γ₀.restrict {z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}ᶜ).real univ
  set S₁' := (γ₀'.restrict {z | 0 < γ₁'.rnDeriv (γ₀' + γ₁') z}ᶜ).real univ
  set T₃ := (σ₁.restrict {z | 0 < σ₀.rnDeriv (σ₁ + σ₀) z}ᶜ).real univ
  set T₃' := (σ₁'.restrict {z | 0 < σ₀'.rnDeriv (σ₁' + σ₀') z}ᶜ).real univ
  set A₁ := ∫ t, a t ∂τ; set A₁' := ∫ s, a' s ∂τ'
  set C₃ := ∫ t, c t ∂τ; set C₃' := ∫ s, c' s ∂τ'
  have hπ₁₂ : Measurable (fun t : T ↦ (t.1, t.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hπ'₁₂ : Measurable (fun s : T' ↦ (s.1, s.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hma : Measurable a := ((measurable_gluedDensityLeft γ₀ γ₁).comp hπ₁₂).ennreal_toReal
  have hmc : Measurable c :=
    ((measurable_gluedDensityRight σ₀ σ₁).comp measurable_snd).ennreal_toReal
  have hma' : Measurable a' := ((measurable_gluedDensityLeft γ₀' γ₁').comp hπ'₁₂).ennreal_toReal
  have hmc' : Measurable c' :=
    ((measurable_gluedDensityRight σ₀' σ₁').comp measurable_snd).ennreal_toReal
  have hγ₁_m : γ₁.real univ = τ.real univ := by
    rw [← hτ₁₂, Measure.real, Measure.map_apply hπ₁₂ .univ, preimage_univ]; rfl
  have hσ₀_m : σ₀.real univ = τ.real univ := by
    simp [Measure.real, ← hτ₂₃, Measure.map_apply measurable_snd .univ]
  have hγ₁'_m : γ₁'.real univ = τ'.real univ := by
    rw [← hτ'₁₂, Measure.real, Measure.map_apply hπ'₁₂ .univ, preimage_univ]; rfl
  have hσ₀'_m : σ₀'.real univ = τ'.real univ := by
    simp [Measure.real, ← hτ'₂₃, Measure.map_apply measurable_snd .univ]
  let z₁₂ : T × T' → ℝ := fun p ↦ |HX.ω (p.1.1, p.2.1) - HY.ω (p.1.2.1, p.2.2.1)| / (2 * δ)
  let z₂₃ : T × T' → ℝ := fun p ↦ |HY.ω (p.1.2.1, p.2.2.1) - HZ.ω (p.1.2.2, p.2.2.2)| / (2 * δ)
  let z₁₃ : T × T' → ℝ := fun p ↦ |HX.ω (p.1.1, p.2.1) - HZ.ω (p.1.2.2, p.2.2.2)| / (2 * δ)
  have hωX_m : Measurable fun p : T × T' ↦ HX.ω (p.1.1, p.2.1) := HX.measurable_ω.comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hωY_m : Measurable fun p : T × T' ↦ HY.ω (p.1.2.1, p.2.2.1) := HY.measurable_ω.comp
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hωZ_m : Measurable fun p : T × T' ↦ HZ.ω (p.1.2.2, p.2.2.2) := HZ.measurable_ω.comp
    ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hmz₁₂ := (continuous_abs.measurable.comp (hωX_m.sub hωY_m)).div_const (2 * δ)
  have hmz₂₃ := (continuous_abs.measurable.comp (hωY_m.sub hωZ_m)).div_const (2 * δ)
  have hmz₁₃ := (continuous_abs.measurable.comp (hωX_m.sub hωZ_m)).div_const (2 * δ)
  let aa' : T × T' → ℝ := fun p ↦ a p.1 * a' p.2; let cc' : T × T' → ℝ := fun p ↦ c p.1 * c' p.2
  let d₁₂ : T × T' → ℝ := fun p ↦
    Real.sqrt (aa' p + 1 - 2 * Real.sqrt (aa' p) * Real.sqrt 1 * Ω (z₁₂ p))
  let d₂₃ : T × T' → ℝ := fun p ↦
    Real.sqrt (1 + cc' p - 2 * Real.sqrt 1 * Real.sqrt (cc' p) * Ω (z₂₃ p))
  let d₁₃ : T × T' → ℝ := fun p ↦
    Real.sqrt (aa' p + cc' p - 2 * Real.sqrt (aa' p) * Real.sqrt (cc' p) * Ω (z₁₃ p))
  have hma_p : Measurable aa' := (hma.comp measurable_fst).mul (hma'.comp measurable_snd)
  have hmc_p : Measurable cc' := (hmc.comp measurable_fst).mul (hmc'.comp measurable_snd)
  have hint_aa' : Integrable aa' (τ.prod τ') :=
    (integrable_toReal_gluedDensityLeft γ₀ γ₁ hτ₁₂).mul_prod
      (integrable_toReal_gluedDensityLeft γ₀' γ₁' hτ'₁₂)
  have hint_cc' : Integrable cc' (τ.prod τ') :=
    (integrable_toReal_gluedDensityRight σ₀ σ₁ hτ₂₃).mul_prod
      (integrable_toReal_gluedDensityRight σ₀' σ₁' hτ'₂₃)
  have haa0 : ∀ p, 0 ≤ aa' p := fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hcc0 : ∀ p, 0 ≤ cc' p := fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  obtain ⟨hd₁₂_sq, hI12'⟩ := integral_coneQuad_sq_eq (τ.prod τ') hΩk aa' (fun _ ↦ 1) z₁₂
    haa0 (fun _ ↦ zero_le_one) hint_aa' (integrable_const 1) hma_p measurable_const hmz₁₂
  obtain ⟨hd₂₃_sq, hI23'⟩ := integral_coneQuad_sq_eq (τ.prod τ') hΩk (fun _ ↦ 1) cc' z₂₃
    (fun _ ↦ zero_le_one) hcc0 (integrable_const 1) hint_cc' measurable_const hmc_p hmz₂₃
  obtain ⟨hd₁₃_sq, hI13'⟩ := integral_coneQuad_sq_eq (τ.prod τ') hΩk aa' cc' z₁₃
    haa0 hcc0 hint_aa' hint_cc' hma_p hmc_p hmz₁₃
  have hmink := l2_triangle_sq (τ.prod τ') d₁₂ d₂₃ d₁₃ (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) (fun p ↦ by
      have htri := hΩ.triangle (.mkPoint (HX.ω (p.1.1, p.2.1)) (Real.sqrt (aa' p)))
        (.mkPoint (HY.ω (p.1.2.1, p.2.2.1)) (Real.sqrt 1))
        (.mkPoint (HZ.ω (p.1.2.2, p.2.2.2)) (Real.sqrt (cc' p)))
      rw [genConeDist_mkPoint_eq_two_delta hδ hΩk _ _ _ _ (haa0 p) (hcc0 p),
        genConeDist_mkPoint_eq_two_delta hδ hΩk _ _ _ _ (haa0 p) zero_le_one,
        genConeDist_mkPoint_eq_two_delta hδ hΩk _ _ _ _ zero_le_one (hcc0 p), ← mul_add] at htri
      exact le_of_mul_le_mul_left htri (by positivity))
    (((hma_p.add measurable_const).sub (((measurable_const.mul hma_p.sqrt).mul measurable_const).mul
      (hΩk.measurable.comp hmz₁₂))).sqrt)
    (((measurable_const.add hmc_p).sub (((measurable_const.mul measurable_const).mul hmc_p.sqrt).mul
      (hΩk.measurable.comp hmz₂₃))).sqrt) hd₁₂_sq hd₂₃_sq hd₁₃_sq
  have hint_prod_aa' : ∫ p, aa' p ∂(τ.prod τ') = A₁ * A₁' := by
    simpa [aa', A₁, A₁'] using integral_prod_mul (μ := τ) (ν := τ') a a'
  have hint_prod_cc' : ∫ p, cc' p ∂(τ.prod τ') = C₃ * C₃' := by
    simpa [cc', C₃, C₃'] using integral_prod_mul (μ := τ) (ν := τ') c c'
  have hint_prod_one : ∫ _ : T × T', (1 : ℝ) ∂(τ.prod τ') = τ.real univ * τ'.real univ := by
    rw [integral_const, smul_eq_mul, mul_one, prod_real_univ]
  have hpair₁₂ := prodHellingerPairing_eq_integral_gluedDensityLeft
    (measurable_ccotDistortionKernel δ HX HY hΩk) (ccotKernel_nonneg hΩk) γ₀ γ₁ γ₀' γ₁' hτ₁₂ hτ'₁₂
  have hpair₂₃ := prodHellingerPairing_eq_integral_gluedDensityRight
    (measurable_ccotDistortionKernel δ HY HZ hΩk) (ccotKernel_nonneg hΩk) σ₀ σ₁ σ₀' σ₁' hτ₂₃ hτ'₂₃
  have hpush₁₃ := le_prodHellingerPairing_gluedSemiCoupling
    (measurable_ccotDistortionKernel δ HX HZ hΩk) (ccotKernel_nonneg hΩk) (M := 1)
    (ccotKernel_abs_le_one hΩk) γ₀ γ₁ σ₀ σ₁ hτ₁₂ hτ₂₃ γ₀' γ₁' σ₀' σ₁' hτ'₁₂ hτ'₂₃
    (default : HX.Carrier) (default : HZ.Carrier) (default : HX.Carrier') (default : HZ.Carrier')
  have hI12 : ∫ p, d₁₂ p ^ 2 ∂(τ.prod τ') = A₁ * A₁' + τ.real univ * τ'.real univ -
      2 * prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' := by
    rw [hI12', hint_prod_aa', hint_prod_one, hpair₁₂]; congr 2
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); dsimp only [z₁₂, aa', a, a']
    rw [ccotDistortionKernel_apply, Real.sqrt_one, mul_one, Real.sqrt_mul ENNReal.toReal_nonneg]
  have hI23 : ∫ p, d₂₃ p ^ 2 ∂(τ.prod τ') = τ.real univ * τ'.real univ + C₃ * C₃' -
      2 * prodHellingerPairing (ccotDistortionKernel δ Ω HY HZ) σ₀ σ₁ σ₀' σ₁' := by
    rw [hI23', hint_prod_cc', hint_prod_one, hpair₂₃]; congr 2
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); dsimp only [z₂₃, cc', c, c']
    rw [ccotDistortionKernel_apply, Real.sqrt_one, one_mul, Real.sqrt_mul ENNReal.toReal_nonneg]
  have hI13 : ∫ p, d₁₃ p ^ 2 ∂(τ.prod τ') = A₁ * A₁' + C₃ * C₃' -
      2 * ∫ p, Ω (z₁₃ p) * (Real.sqrt (aa' p) * Real.sqrt (cc' p)) ∂(τ.prod τ') := by
    rw [hI13', hint_prod_aa', hint_prod_cc']
  set σ₁₂ := S₁ * S₁' + S₁ * A₁' + A₁ * S₁'; set σ₂₃ := T₃ * T₃' + T₃ * C₃' + C₃ * T₃'
  have hσ₁₂ : 0 ≤ σ₁₂ := by
    have : 0 ≤ A₁ := integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
    have : 0 ≤ A₁' := integral_nonneg fun _ ↦ ENNReal.toReal_nonneg; positivity
  have hσ₂₃ : 0 ≤ σ₂₃ := by
    have : 0 ≤ C₃ := integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
    have : 0 ≤ C₃' := integral_nonneg fun _ ↦ ENNReal.toReal_nonneg; positivity
  have hγ₀_m := real_univ_eq_restrict_compl_add_integral_gluedDensityLeft γ₀ γ₁ hτ₁₂
  have hσ₁_m := real_univ_eq_restrict_compl_add_integral_gluedDensityRight σ₀ σ₁ hτ₂₃
  have hγ₀'_m := real_univ_eq_restrict_compl_add_integral_gluedDensityLeft γ₀' γ₁' hτ'₁₂
  have hσ₁'_m := real_univ_eq_restrict_compl_add_integral_gluedDensityRight σ₀' σ₁' hτ'₂₃
  have hf₁ : ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' =
      4 * δ ^ 2 * (σ₁₂ + ∫ p, d₁₂ p ^ 2 ∂(τ.prod τ')) := by
    rw [ccotLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩk,
      hγ₀_m, hγ₀'_m, hγ₁_m, hγ₁'_m, hI12]; dsimp only [σ₁₂, S₁, S₁', A₁, A₁', a, a']; ring
  have hf₂ : ccotLoss δ Ω HY HZ σ₀ σ₁ σ₀' σ₁' =
      4 * δ ^ 2 * (σ₂₃ + ∫ p, d₂₃ p ^ 2 ∂(τ.prod τ')) := by
    rw [ccotLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩk,
      hσ₀_m, hσ₀'_m, hσ₁_m, hσ₁'_m, hI23]; dsimp only [σ₂₃, T₃, T₃', C₃, C₃', c, c']; ring
  have hf₃ : ccotLoss δ Ω HX HZ
        (gluedSemiCouplingLeft γ₀ γ₁ τ (default : HZ.Carrier))
        (gluedSemiCouplingRight σ₀ σ₁ τ (default : HX.Carrier))
        (gluedSemiCouplingLeft γ₀' γ₁' τ' (default : HZ.Carrier'))
        (gluedSemiCouplingRight σ₀' σ₁' τ' (default : HX.Carrier')) ≤
      4 * δ ^ 2 * (σ₁₂ + σ₂₃ + ∫ p, d₁₃ p ^ 2 ∂(τ.prod τ')) := by
    rw [ccotLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩk,
      real_univ_gluedSemiCouplingLeft γ₀ γ₁ hτ₁₂ (default : HZ.Carrier),
      real_univ_gluedSemiCouplingLeft γ₀' γ₁' hτ'₁₂ (default : HZ.Carrier'),
      real_univ_gluedSemiCouplingRight σ₀ σ₁ hτ₂₃ (default : HX.Carrier),
      real_univ_gluedSemiCouplingRight σ₀' σ₁' hτ'₂₃ (default : HX.Carrier'),
      hγ₀_m, hγ₀'_m, hσ₁_m, hσ₁'_m, hI13,
      show 4 * δ ^ 2 * (σ₁₂ + σ₂₃ + (A₁ * A₁' + C₃ * C₃' - 2 * ∫ p, Ω (z₁₃ p) *
        (Real.sqrt (aa' p) * Real.sqrt (cc' p)) ∂(τ.prod τ'))) =
        4 * δ ^ 2 * ((S₁ + A₁) * (S₁' + A₁') + (T₃ + C₃) * (T₃' + C₃')) -
        8 * δ ^ 2 * ∫ p, Ω (z₁₃ p) * (Real.sqrt (aa' p) * Real.sqrt (cc' p)) ∂(τ.prod τ') by
          dsimp only [σ₁₂, σ₂₃]; ring]
    have hpush₁₃' : ∫ p : T × T',
          Ω (z₁₃ p) * (Real.sqrt (aa' p) * Real.sqrt (cc' p)) ∂(τ.prod τ') ≤
        prodHellingerPairing (ccotDistortionKernel δ Ω HX HZ)
          (gluedSemiCouplingLeft γ₀ γ₁ τ (default : HZ.Carrier))
          (gluedSemiCouplingRight σ₀ σ₁ τ (default : HX.Carrier))
          (gluedSemiCouplingLeft γ₀' γ₁' τ' (default : HZ.Carrier'))
          (gluedSemiCouplingRight σ₀' σ₁' τ' (default : HX.Carrier')) := by
      simpa only [z₁₃, aa', cc', a, a', c, c', ccotDistortionKernel_apply] using hpush₁₃
    linarith [mul_le_mul_of_nonneg_left hpush₁₃' (by positivity : 0 ≤ 8 * δ ^ 2)]
  have h2δ : (0 : ℝ) ≤ 2 * δ := by positivity
  refine (ccotDist_le_sqrt_ccotLoss δ Ω hη hη').trans ((Real.sqrt_le_sqrt hf₃).trans ?_)
  calc Real.sqrt (4 * δ ^ 2 * (σ₁₂ + σ₂₃ + ∫ p, d₁₃ p ^ 2 ∂(τ.prod τ')))
      = 2 * δ * Real.sqrt (σ₁₂ + σ₂₃ + ∫ p, d₁₃ p ^ 2 ∂(τ.prod τ')) := by
        rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq h2δ]
    _ ≤ 2 * δ * Real.sqrt (σ₁₂ + σ₂₃ + (Real.sqrt (∫ p, d₁₂ p ^ 2 ∂(τ.prod τ')) +
          Real.sqrt (∫ p, d₂₃ p ^ 2 ∂(τ.prod τ'))) ^ 2) := by gcongr
    _ ≤ 2 * δ * (Real.sqrt (σ₁₂ + ∫ p, d₁₂ p ^ 2 ∂(τ.prod τ')) +
          Real.sqrt (σ₂₃ + ∫ p, d₂₃ p ^ 2 ∂(τ.prod τ'))) := mul_le_mul_of_nonneg_left
        (sqrt_sum_add_sq_le hσ₁₂ hσ₂₃ (integral_nonneg fun _ ↦ sq_nonneg _)
          (integral_nonneg fun _ ↦ sq_nonneg _)) h2δ
    _ = Real.sqrt (ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁') +
          Real.sqrt (ccotLoss δ Ω HY HZ σ₀ σ₁ σ₀' σ₁') := by
        rw [hf₁, hf₂, show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq h2δ, mul_add]

private lemma nonempty_of_measure_ne_zero {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (hμ : μ ≠ 0) : Nonempty Z := by
  by_contra hZ; have : IsEmpty Z := not_nonempty_iff.mp hZ; exact hμ (Subsingleton.elim μ 0)

private lemma real_univ_pos_of_ne_zero {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) : 0 < μ.real univ :=
  ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.1 hμ) (measure_ne_top _ _)

private lemma sqrt_mass_prod_diff_le_ccotDist (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'}) :
    2 * |δ| * |Real.sqrt (HX.μ.real univ * HX.μ'.real univ) -
        Real.sqrt (HY.μ.real univ * HY.μ'.real univ)| ≤ ccotDist δ Ω HX HY := by
  set a : ℝ := HX.μ.real univ * HX.μ'.real univ; set b : ℝ := HY.μ.real univ * HY.μ'.real univ
  have ha : 0 ≤ a := mul_nonneg measureReal_nonneg measureReal_nonneg
  have hb : 0 ≤ b := mul_nonneg measureReal_nonneg measureReal_nonneg
  have hsq_le : (2 * |δ| * |Real.sqrt a - Real.sqrt b|) ^ 2 ≤ ccotDist δ Ω HX HY ^ 2 := by
    by_cases hne : (∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) ∧
        (∃ γ₀' γ₁', IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ')
    · refine le_ccotDist_sq_of_forall_of_nonempty δ Ω HX HY hne fun γ₀ γ₁ γ₀' γ₁' hγ hγ' ↦ ?_
      have _ := hγ.isFiniteMeasure_fst; have _ := hγ.isFiniteMeasure_snd
      have _ := hγ'.isFiniteMeasure_fst; have _ := hγ'.isFiniteMeasure_snd
      have hH_le : prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' ≤
          Real.sqrt a * Real.sqrt b := by
        have h1 : prodHellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ γ₀' γ₁' ≤ Real.sqrt (a * b) := by
          rw [prodHellingerPairing_eq_hellingerPairing_prod measurable_const (fun _ ↦ zero_le_one)]
          refine (hellingerPairing_const_one_le_sqrt (γ₀.prod γ₀') (γ₁.prod γ₁')).trans_eq ?_
          rw [prod_real_univ, prod_real_univ, hγ.real_univ_left, hγ'.real_univ_left,
            hγ.real_univ_right, hγ'.real_univ_right]
        exact (prodHellingerPairing_ccot_le_const_one δ hΩ γ₀ γ₁ γ₀' γ₁').trans
          (h1.trans_eq (Real.sqrt_mul ha b))
      rw [ccotLoss_eq_prodHellingerPairing δ hΩ hγ hγ']
      have h4 : (2 * |δ| * |Real.sqrt a - Real.sqrt b|) ^ 2 =
          4 * δ ^ 2 * (a + b - 2 * (Real.sqrt a * Real.sqrt b)) := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs, sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
      rw [h4]; dsimp only [a, b] at hH_le ⊢; nlinarith [sq_nonneg δ]
    · rw [ccotDist_eq_of_not_exists δ Ω HX HY hne,
        show HX.μ.real univ * HX.μ'.real univ + HY.μ.real univ * HY.μ'.real univ = a + b from rfl,
        mul_pow (2 * |δ|) |Real.sqrt a - Real.sqrt b|, mul_pow (2 * |δ|) (Real.sqrt (a + b)),
        Real.sq_sqrt (add_nonneg ha hb)]
      have hab : |Real.sqrt a - Real.sqrt b| ^ 2 ≤ a + b := by
        rw [sq_abs]
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
          mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
      gcongr
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |δ| * |Real.sqrt a - Real.sqrt b|),
    ← Real.sqrt_sq (ccotDist_nonneg δ Ω HX HY)]
  exact Real.sqrt_le_sqrt hsq_le

/-- Triangle inequality for `ccotDist` whenever `IsMetricConeKernel δ Ω` holds on arbitrary Polish
measure hypernetworks. -/
theorem ccotDist_triangle {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsMetricConeKernel δ Ω)
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
    (HZ : MeasureHypernetwork.{w, w'}) :
    ccotDist δ Ω HX HZ ≤ ccotDist δ Ω HX HY + ccotDist δ Ω HY HZ := by
  have hCone := hΩ.isConeKernel
  by_cases hX : HX.μ = 0 ∨ HX.μ' = 0
  · rw [ccotDist_eq_of_prod_zero_left δ hCone hX, ccotDist_eq_of_prod_zero_left δ hCone hX]
    have hlb := sqrt_mass_prod_diff_le_ccotDist δ hCone HY HZ
    have hle := (abs_sub_comm (Real.sqrt (HY.μ.real univ * HY.μ'.real univ))
      (Real.sqrt (HZ.μ.real univ * HZ.μ'.real univ))).trans_ge (le_abs_self _)
    nlinarith [abs_nonneg δ]
  by_cases hZ : HZ.μ = 0 ∨ HZ.μ' = 0
  · rw [ccotDist_eq_of_prod_zero_right δ hCone hZ, ccotDist_eq_of_prod_zero_right δ hCone hZ]
    have hlb := sqrt_mass_prod_diff_le_ccotDist δ hCone HX HY
    have hle := le_abs_self (Real.sqrt (HX.μ.real univ * HX.μ'.real univ) -
      Real.sqrt (HY.μ.real univ * HY.μ'.real univ))
    nlinarith [abs_nonneg δ]
  push Not at hX hZ
  have := nonempty_of_measure_ne_zero hX.1; have := nonempty_of_measure_ne_zero hX.2
  have := nonempty_of_measure_ne_zero hZ.1; have := nonempty_of_measure_ne_zero hZ.2
  by_cases hY : HY.μ = 0 ∨ HY.μ' = 0
  · rw [ccotDist_eq_of_prod_zero_right δ hCone hY, ccotDist_eq_of_prod_zero_left δ hCone hY]
    obtain ⟨γ₀, γ₁, hγ⟩ := exists_isHeteroSemiCoupling HX.μ HZ.μ
    obtain ⟨γ₀', γ₁', hγ'⟩ := exists_isHeteroSemiCoupling HX.μ' HZ.μ'
    set mX : ℝ := HX.μ.real univ * HX.μ'.real univ; set mZ : ℝ := HZ.μ.real univ * HZ.μ'.real univ
    have hmX : 0 ≤ mX := mul_nonneg measureReal_nonneg measureReal_nonneg
    have hmZ : 0 ≤ mZ := mul_nonneg measureReal_nonneg measureReal_nonneg
    have hle_loss : ccotDist δ Ω HX HZ ^ 2 ≤ 4 * δ ^ 2 * (mX + mZ) := by
      refine (ccotDist_sq_le_ccotLoss δ Ω hγ hγ').trans ?_
      rw [ccotLoss_eq_prodHellingerPairing δ hCone hγ hγ']
      have hPnn := prodHellingerPairing_nonneg (ccotKernel_nonneg (δ := δ) hCone) γ₀ γ₁ γ₀' γ₁'
      dsimp only [mX, mZ]; nlinarith [sq_nonneg δ]
    have hsum_sq : 4 * δ ^ 2 * (mX + mZ) ≤
        (2 * |δ| * Real.sqrt mX + 2 * |δ| * Real.sqrt mZ) ^ 2 := by
      rw [← mul_add, mul_pow, show (2 * |δ|) ^ 2 = 4 * δ ^ 2 by nlinarith [sq_abs δ]]
      nlinarith [sq_nonneg δ, Real.sq_sqrt hmX, Real.sq_sqrt hmZ,
        mul_nonneg (Real.sqrt_nonneg mX) (Real.sqrt_nonneg mZ)]
    rw [← Real.sqrt_sq (ccotDist_nonneg δ Ω HX HZ),
      ← Real.sqrt_sq (by positivity : 0 ≤ 2 * |δ| * Real.sqrt mX + 2 * |δ| * Real.sqrt mZ)]
    exact Real.sqrt_le_sqrt (hle_loss.trans hsum_sq)
  push Not at hY
  have := nonempty_of_measure_ne_zero hY.1; have := nonempty_of_measure_ne_zero hY.2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨γ₀, γ₁, γ₀', γ₁', hγ, hγ', hr₁⟩ := exists_ccotLoss_lt δ Ω HX HY
    (sq_lt_sq' (by linarith [ccotDist_nonneg δ Ω HX HY]) (lt_add_of_pos_right _ (half_pos hε)))
  obtain ⟨σ₀, σ₁, σ₀', σ₁', hσ, hσ', hr₂⟩ := exists_ccotLoss_lt δ Ω HY HZ
    (sq_lt_sq' (by linarith [ccotDist_nonneg δ Ω HY HZ]) (lt_add_of_pos_right _ (half_pos hε)))
  have hsr₁ := (Real.sqrt_lt_sqrt (ccotLoss_nonneg _ _ _ _ _ _ _ _) hr₁).trans_eq
    (Real.sqrt_sq (by linarith [ccotDist_nonneg δ Ω HX HY]))
  have hsr₂ := (Real.sqrt_lt_sqrt (ccotLoss_nonneg _ _ _ _ _ _ _ _) hr₂).trans_eq
    (Real.sqrt_sq (by linarith [ccotDist_nonneg δ Ω HY HZ]))
  exact (ccotDist_glued_le hΩ HX HY HZ hγ hγ' hσ hσ').trans (by linarith)

private lemma ccotDist_eq_zero_of_projectiveWeaklyIsomorphic {δ : ℝ} (_ : 0 < δ)
    {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) {HX : MeasureHypernetwork.{u, u'}}
    {HY : MeasureHypernetwork.{v, v'}} (h : HX.ProjectiveWeaklyIsomorphic HY) :
    ccotDist δ Ω HX HY = 0 := by
  rcases h with ⟨hX0, hY0⟩ | ⟨c, hcpos, hiso⟩
  · have hX_or : HX.μ = 0 ∨ HX.μ' = 0 := (mul_eq_zero.1 hX0).imp
      (fun h ↦ Measure.measure_univ_eq_zero.1 (((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right
        (measure_ne_top HX.μ univ)))
      (fun h ↦ Measure.measure_univ_eq_zero.1 (((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right
        (measure_ne_top HX.μ' univ)))
    rw [ccotDist_eq_of_prod_zero_left δ hΩ hX_or, hY0, Real.sqrt_zero, mul_zero]
  · obtain ⟨π_, π'_, hπ_, hπ'_, hae_⟩ :=
      (MeasureHypernetwork.weaklyIsomorphic_iff_exists_couplings).1 hiso
    let π : Measure (HX.Carrier × HY.Carrier) := π_
    let π' : Measure (HX.Carrier' × HY.Carrier') := π'_
    have hπ : TauCeti.IsCoupling π ((c : ℝ≥0∞) • HX.μ) HY.μ := hπ_
    have hπ' : TauCeti.IsCoupling π' (((c⁻¹ : ℝ≥0) : ℝ≥0∞) • HX.μ') HY.μ' := hπ'_
    have hae : (fun q ↦ HX.ω (q.1.1, q.2.1)) =ᵐ[π.prod π'] fun q ↦ HY.ω (q.1.2, q.2.2) := hae_
    have _ : IsFiniteMeasure π := ⟨hπ.measure_univ_right ▸ measure_lt_top HY.μ univ⟩
    have _ : IsFiniteMeasure π' := ⟨hπ'.measure_univ_right ▸ measure_lt_top HY.μ' univ⟩
    have hcn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hcpos.ne'
    let γ₀ : Measure (HX.Carrier × HY.Carrier) := (c⁻¹ : ℝ≥0∞) • π
    let γ₀' : Measure (HX.Carrier' × HY.Carrier') := (c : ℝ≥0∞) • π'
    have hγ : IsHeteroSemiCoupling γ₀ π HX.μ HY.μ := ⟨by
      change ((c⁻¹ : ℝ≥0∞) • π).map Prod.fst = HX.μ
      rw [Measure.map_smul _ measurable_fst.aemeasurable]; change (c⁻¹ : ℝ≥0∞) • π.fst = HX.μ
      rw [hπ.fst_eq, smul_smul, ENNReal.inv_mul_cancel hcn ENNReal.coe_ne_top, one_smul], hπ.snd_eq⟩
    have hγ' : IsHeteroSemiCoupling γ₀' π' HX.μ' HY.μ' := ⟨by
      change ((c : ℝ≥0∞) • π').map Prod.fst = HX.μ'
      rw [Measure.map_smul _ measurable_fst.aemeasurable]; change (c : ℝ≥0∞) • π'.fst = HX.μ'
      rw [hπ'.fst_eq, smul_smul, ENNReal.coe_inv hcpos.ne',
        ENNReal.mul_inv_cancel hcn ENNReal.coe_ne_top, one_smul], hπ'.snd_eq⟩
    have _ := hγ.isFiniteMeasure_fst; have _ := hγ'.isFiniteMeasure_fst
    have hloss0 : ccotLoss δ Ω HX HY γ₀ π γ₀' π' = 0 := by
      have hwd : γ₀ = π.withDensity (fun _ ↦ (c⁻¹ : ℝ≥0∞)) := by ext s _; simp [γ₀]
      have hwd' : γ₀' = π'.withDensity (fun _ ↦ (c : ℝ≥0∞)) := by ext s _; simp [γ₀']
      rw [← ccotLossWith_eq_ccotLoss δ hΩ HX HY (γ₀ := γ₀) (γ₁ := π) (γ₀' := γ₀') (γ₁' := π')
        Measure.smul_absolutelyContinuous .rfl Measure.smul_absolutelyContinuous .rfl,
        ccotLossWith_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (hwd ▸ Measure.rnDeriv_withDensity π measurable_const),
        Measure.quasiMeasurePreserving_snd.ae
          (hwd' ▸ Measure.rnDeriv_withDensity π' measurable_const),
        Measure.quasiMeasurePreserving_fst.ae (Measure.rnDeriv_self π),
        Measure.quasiMeasurePreserving_snd.ae (Measure.rnDeriv_self π'), hae]
        with q h0 h0' h1 h1' hω
      have hc0 : (γ₀.rnDeriv π q.1).toReal * (γ₀'.rnDeriv π' q.2).toReal = 1 := by
        rw [h0, h0', ENNReal.toReal_inv, ENNReal.coe_toReal,
          inv_mul_cancel₀ (NNReal.coe_pos.2 hcpos).ne']
      have hc1 : (π.rnDeriv π q.1).toReal * (π'.rnDeriv π' q.2).toReal = 1 := by
        rw [h1, h1', ENNReal.toReal_one, one_mul]
      rw [ccotConePointX_apply, ccotConePointY_apply, hc0, hc1, Real.sqrt_one,
        show HY.ω (q.1.2, q.2.2) = HX.ω (q.1.1, q.2.1) from hω.symm, genConeDist_self hΩ]; norm_num
    exact le_antisymm ((ccotDist_le_sqrt_ccotLoss δ Ω hγ hγ').trans (by
      rw [hloss0, Real.sqrt_zero])) (ccotDist_nonneg δ Ω HX HY)

private lemma projectiveWeaklyIsomorphic_of_ccotLoss_eq_zero {δ : ℝ} (_ : 0 < δ)
    {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) {HX : MeasureHypernetwork.{u, u'}}
    {HY : MeasureHypernetwork.{v, v'}}
    {γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)} {γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) (hγ' : IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ')
    (hzero : ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' = 0) : HX.ProjectiveWeaklyIsomorphic HY := by
  have _ := hγ.isFiniteMeasure_fst; have _ := hγ.isFiniteMeasure_snd
  have _ := hγ'.isFiniteMeasure_fst; have _ := hγ'.isFiniteMeasure_snd
  have hpair_eq : prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' =
      (HX.μ.real univ * HX.μ'.real univ + HY.μ.real univ * HY.μ'.real univ) / 2 := by
    rw [ccotLoss_eq_prodHellingerPairing δ hΩ hγ hγ'] at hzero
    have hsub := (mul_eq_zero.1 (show (4 * δ ^ 2) * ((HX.μ.real univ * HX.μ'.real univ +
      HY.μ.real univ * HY.μ'.real univ) -
      2 * prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁') = 0 by
      linarith)).resolve_left (by positivity)
    linarith
  have hprod_le : prodHellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ γ₀' γ₁' ≤
      Real.sqrt ((HX.μ.real univ * HX.μ'.real univ) * (HY.μ.real univ * HY.μ'.real univ)) := by
    rw [prodHellingerPairing_eq_hellingerPairing_prod measurable_const (fun _ ↦ zero_le_one)]
    refine (hellingerPairing_const_one_le_sqrt (γ₀.prod γ₀') (γ₁.prod γ₁')).trans_eq ?_
    rw [prod_real_univ, prod_real_univ, hγ.real_univ_left, hγ'.real_univ_left, hγ.real_univ_right,
      hγ'.real_univ_right]
  have hpair_le := prodHellingerPairing_ccot_le_const_one δ hΩ γ₀ γ₁ γ₀' γ₁'
  have hmass_eq : HX.μ.real univ * HX.μ'.real univ = HY.μ.real univ * HY.μ'.real univ := by
    have ha0 : 0 ≤ HX.μ.real univ * HX.μ'.real univ := by positivity
    have hb0 : 0 ≤ HY.μ.real univ * HY.μ'.real univ := by positivity
    have hamgm : (HX.μ.real univ * HX.μ'.real univ + HY.μ.real univ * HY.μ'.real univ) / 2 ≤
        Real.sqrt (HX.μ.real univ * HX.μ'.real univ) *
          Real.sqrt (HY.μ.real univ * HY.μ'.real univ) := by rw [← Real.sqrt_mul ha0]; linarith
    have hrt := sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by
      nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0] :
      (Real.sqrt (HX.μ.real univ * HX.μ'.real univ) -
        Real.sqrt (HY.μ.real univ * HY.μ'.real univ)) ^ 2 ≤ 0) (sq_nonneg _)))
    have hsq := congrArg (· ^ 2) hrt; rwa [Real.sq_sqrt ha0, Real.sq_sqrt hb0] at hsq
  rcases eq_or_lt_of_le (mul_nonneg measureReal_nonneg measureReal_nonneg :
      0 ≤ HX.μ.real univ * HX.μ'.real univ) with hX0 | hXpos
  · exact Or.inl ⟨hX0.symm, (hmass_eq ▸ hX0).symm⟩
  · have hμXpos := pos_of_mul_pos_left hXpos measureReal_nonneg
    have hμX'pos := pos_of_mul_pos_right hXpos measureReal_nonneg
    have hμYpos := pos_of_mul_pos_left (hmass_eq ▸ hXpos) measureReal_nonneg
    have hμY'pos := pos_of_mul_pos_right (hmass_eq ▸ hXpos) measureReal_nonneg
    have hcs_eq : hellingerPairing (fun _ ↦ (1 : ℝ)) (γ₀.prod γ₀') (γ₁.prod γ₁') =
        Real.sqrt ((γ₀.prod γ₀').real univ * (γ₁.prod γ₁').real univ) := by
      refine le_antisymm (hellingerPairing_const_one_le_sqrt _ _) ?_
      rw [← prodHellingerPairing_eq_hellingerPairing_prod measurable_const (fun _ ↦ zero_le_one),
        prod_real_univ, prod_real_univ, hγ.real_univ_left, hγ'.real_univ_left, hγ.real_univ_right,
        hγ'.real_univ_right, ← hmass_eq, Real.sqrt_mul_self (by positivity)]
      linarith [hpair_eq, hpair_le]
    have hcol := (hellingerPairing_const_one_eq_sqrt_iff (γ₀.prod γ₀') (γ₁.prod γ₁')).1 hcs_eq
    have hmass_enn : HX.μ univ * HX.μ' univ = HY.μ univ * HY.μ' univ := by
      rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top HX.μ _)
          (measure_ne_top HX.μ' _)),
        ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top HY.μ _)
          (measure_ne_top HY.μ' _)), ENNReal.toReal_mul, ENNReal.toReal_mul]
      exact congrArg ENNReal.ofReal hmass_eq
    have hcol_univ : (γ₀.prod γ₀') univ = (γ₁.prod γ₁') univ := by
      rw [← univ_prod_univ, Measure.prod_prod, Measure.prod_prod, hγ.measure_univ_left,
        hγ'.measure_univ_left, hγ.measure_univ_right, hγ'.measure_univ_right, hmass_enn]
    have hX_ne : HX.μ univ ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hμXpos
    have hX'_ne : HX.μ' univ ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hμX'pos
    have hY_ne : HY.μ univ ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hμYpos
    have hY'_ne : HY.μ' univ ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hμY'pos
    have hprod_eq : γ₀.prod γ₀' = γ₁.prod γ₁' := by
      have hne0 : (γ₁.prod γ₁') univ ≠ 0 := by
        rw [← hcol_univ, ← univ_prod_univ, Measure.prod_prod, hγ.measure_univ_left,
          hγ'.measure_univ_left]; exact mul_ne_zero hX_ne hX'_ne
      have hsm := congrArg (((γ₁.prod γ₁') univ)⁻¹ • ·) hcol
      rwa [smul_smul, ENNReal.inv_mul_cancel hne0 (measure_ne_top _ _), one_smul, hcol_univ,
        smul_smul, ENNReal.inv_mul_cancel hne0 (measure_ne_top _ _), one_smul] at hsm
    let c : ℝ≥0 := ⟨HY.μ.real univ / HX.μ.real univ, div_nonneg hμYpos.le hμXpos.le⟩
    have hcpos : 0 < c := NNReal.coe_pos.1 (div_pos hμYpos hμXpos)
    have hc_enn : (c : ℝ≥0∞) = HY.μ univ * (HX.μ univ)⁻¹ := by
      rw [← ENNReal.ofReal_coe_nnreal]; change ENNReal.ofReal (HY.μ.real univ / HX.μ.real univ) = _
      rw [div_eq_mul_inv, ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_inv_of_pos hμXpos,
        Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top HY.μ _),
        ENNReal.ofReal_toReal (measure_ne_top HX.μ _)]
    have hγ₀_eq : (c : ℝ≥0∞) • γ₀ = γ₁ := by
      ext s _
      have h_app := congrArg (fun m : Measure _ ↦ m (s ×ˢ univ) * (HY.μ' univ)⁻¹) hprod_eq
      rw [Measure.prod_prod, Measure.prod_prod, hγ'.measure_univ_left, hγ'.measure_univ_right,
        mul_assoc (γ₁ s), ENNReal.mul_inv_cancel hY'_ne (measure_ne_top HY.μ' _), mul_one] at h_app
      have hratio : HY.μ univ * (HX.μ univ)⁻¹ = HX.μ' univ * (HY.μ' univ)⁻¹ := by
        calc HY.μ univ * (HX.μ univ)⁻¹
            = (HY.μ univ * HY.μ' univ) * ((HX.μ univ)⁻¹ * (HY.μ' univ)⁻¹) := by
              rw [show (HY.μ univ * HY.μ' univ) * ((HX.μ univ)⁻¹ * (HY.μ' univ)⁻¹) =
                (HY.μ univ * (HX.μ univ)⁻¹) * (HY.μ' univ * (HY.μ' univ)⁻¹) by ring,
                ENNReal.mul_inv_cancel hY'_ne (measure_ne_top HY.μ' _), mul_one]
          _ = (HX.μ univ * (HX.μ univ)⁻¹) * (HX.μ' univ * (HY.μ' univ)⁻¹) := by
              rw [← hmass_enn]; ring
          _ = HX.μ' univ * (HY.μ' univ)⁻¹ := by
              rw [ENNReal.mul_inv_cancel hX_ne (measure_ne_top HX.μ _), one_mul]
      rw [smul_apply, smul_eq_mul, hc_enn, hratio, ← h_app]; ring
    have hγ₀'_eq : (c⁻¹ : ℝ≥0∞) • γ₀' = γ₁' := by
      ext t _
      have h_app := congrArg (fun m : Measure _ ↦ (HY.μ univ)⁻¹ * m (univ ×ˢ t)) hprod_eq
      rw [Measure.prod_prod, Measure.prod_prod, hγ.measure_univ_left, hγ.measure_univ_right,
        ← mul_assoc (HY.μ univ)⁻¹, ← mul_assoc (HY.μ univ)⁻¹,
        ENNReal.inv_mul_cancel hY_ne (measure_ne_top HY.μ _), one_mul] at h_app
      have hcinv_enn : ((c : ℝ≥0∞))⁻¹ = HX.μ univ * (HY.μ univ)⁻¹ := by
        rw [hc_enn, ENNReal.mul_inv (Or.inl hY_ne) (Or.inr (ENNReal.inv_ne_zero.2
          (measure_ne_top HX.μ _))), inv_inv, mul_comm]
      rw [smul_apply, smul_eq_mul, hcinv_enn, ← h_app]; ring
    refine Or.inr ⟨c, hcpos, (MeasureHypernetwork.weaklyIsomorphic_iff_exists_couplings).2
      ⟨γ₁, γ₁', ⟨?_, hγ.snd_eq⟩, ⟨?_, hγ'.snd_eq⟩, ?_⟩⟩
    · change γ₁.map Prod.fst = (c : ℝ≥0∞) • HX.μ
      rw [← hγ₀_eq, Measure.map_smul _ measurable_fst.aemeasurable, hγ.fst_eq]
    · change γ₁'.map Prod.fst = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) • HX.μ'
      rw [← hγ₀'_eq, Measure.map_smul _ measurable_fst.aemeasurable, hγ'.fst_eq,
        ENNReal.coe_inv hcpos.ne']
    · have hint_one : Integrable (fun _ : (HX.Carrier × HY.Carrier) ×
          (HX.Carrier' × HY.Carrier') ↦ (1 : ℝ)) (γ₁.prod γ₁') := integrable_const 1
      have hint_Φ : Integrable (ccotDistortionKernel δ Ω HX HY) (γ₁.prod γ₁') :=
        hint_one.mono' (measurable_ccotDistortionKernel δ HX HY hΩ).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le (ccotKernel_abs_le_one hΩ p))
      have h_one : ∫ q, (1 - ccotDistortionKernel δ Ω HX HY q) ∂(γ₁.prod γ₁') = 0 := by
        rw [integral_sub hint_one hint_Φ, integral_const, smul_eq_mul, mul_one, prod_real_univ,
          hγ.real_univ_right, hγ'.real_univ_right]
        have hpair2 : prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' =
            ∫ q, ccotDistortionKernel δ Ω HX HY q ∂(γ₁.prod γ₁') := by
          rw [prodHellingerPairing_eq_hellingerPairing_prod
              (measurable_ccotDistortionKernel δ HX HY hΩ) (ccotKernel_nonneg hΩ),
            hellingerPairing_eq_of_ac (measurable_ccotDistortionKernel δ HX HY hΩ)
              (ccotKernel_nonneg hΩ) (hprod_eq ▸ .rfl) .rfl]
          refine integral_congr_ae ?_
          filter_upwards [Measure.rnDeriv_self (γ₁.prod γ₁')] with q hq1
          have hq0 : (γ₀.prod γ₀').rnDeriv (γ₁.prod γ₁') q = 1 := hprod_eq ▸ hq1
          rw [hq0, hq1, ENNReal.toReal_one, Real.sqrt_one, mul_one, mul_one]
        linarith [hpair_eq, hmass_eq]
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun p ↦
        sub_nonneg.2 (by rw [ccotDistortionKernel_apply]; exact hΩ.le_one _))
        (hint_one.sub hint_Φ)).1 h_one] with q hq
      have hq1 : Ω (|HX.ω (q.1.1, q.2.1) - HY.ω (q.1.2, q.2.2)| / (2 * δ)) = 1 := by
        change (1 : ℝ) - ccotDistortionKernel δ Ω HX HY (q.1, q.2) = 0 at hq
        rw [ccotDistortionKernel_apply] at hq; linarith
      have hle0 : |HX.ω (q.1.1, q.2.1) - HY.ω (q.1.2, q.2.2)| ≤ 0 := by
        by_contra! hpos; exact (div_pos hpos (by positivity)).not_ge (hΩ.eq_one_iff.1 hq1)
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hle0 (abs_nonneg _)))

private lemma hellingerPairing_smul {Z : Type*} [MeasurableSpace Z]
    {Φ : Z → ℝ} (hΦm : Measurable Φ) (hΦnn : ∀ z, 0 ≤ Φ z)
    {a b : ℝ≥0∞} (hatop : a ≠ ⊤) (hbtop : b ≠ ⊤)
    (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerPairing Φ (a • μ) (b • ν) =
      Real.sqrt (a.toReal * b.toReal) * hellingerPairing Φ μ ν := by
  have := isFiniteMeasure_smul_of_ne_top hatop μ; have := isFiniteMeasure_smul_of_ne_top hbtop ν
  rw [hellingerPairing_eq_of_ac hΦm hΦnn
      (Measure.smul_absolutelyContinuous.trans (Measure.le_add_right le_rfl).absolutelyContinuous)
      (Measure.smul_absolutelyContinuous.trans (Measure.le_add_left le_rfl).absolutelyContinuous),
    hellingerPairing_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top μ (μ + ν) hatop,
    Measure.rnDeriv_smul_left_of_ne_top ν (μ + ν) hbtop] with z ha hb
  rw [ha, hb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg,
    Real.sqrt_mul ENNReal.toReal_nonneg]; ring

private lemma ccotLoss_smul_eq {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}}
    {γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)} {γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure γ₀'] [IsFiniteMeasure γ₁']
    {a b a' b' c : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (ha' : a' ≠ ⊤) (hb' : b' ≠ ⊤)
    (haa' : a * a' = c) (hbb' : b * b' = c) :
    ccotLoss δ Ω HX HY (a • γ₀) (b • γ₁) (a' • γ₀') (b' • γ₁') =
      c.toReal * ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' := by
  have := isFiniteMeasure_smul_of_ne_top ha γ₀; have := isFiniteMeasure_smul_of_ne_top hb γ₁
  have := isFiniteMeasure_smul_of_ne_top ha' γ₀'; have := isFiniteMeasure_smul_of_ne_top hb' γ₁'
  have hc : c ≠ ⊤ := haa' ▸ ENNReal.mul_ne_top ha ha'
  have haa'_r : a.toReal * a'.toReal = c.toReal := by rw [← ENNReal.toReal_mul, haa']
  have hbb'_r : b.toReal * b'.toReal = c.toReal := by rw [← ENNReal.toReal_mul, hbb']
  have hΦm := measurable_ccotDistortionKernel δ HX HY hΩ
  rw [ccotLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ HX HY,
    ccotLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ HX HY,
    prodHellingerPairing_eq_hellingerPairing_prod hΦm (ccotKernel_nonneg hΩ),
    prodHellingerPairing_eq_hellingerPairing_prod hΦm (ccotKernel_nonneg hΩ),
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, haa',
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, hbb',
    hellingerPairing_smul hΦm (ccotKernel_nonneg hΩ) hc hc,
    Real.sqrt_mul_self ENNReal.toReal_nonneg]
  simp only [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  linear_combination 4 * δ ^ 2 * ((γ₀ univ).toReal * (γ₀' univ).toReal) * haa'_r +
    4 * δ ^ 2 * ((γ₁ univ).toReal * (γ₁' univ).toReal) * hbb'_r

private lemma isHeteroSemiCoupling_smul_pair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {γ₀ γ₁ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ μ ν) (a b : ℝ≥0∞) :
    IsHeteroSemiCoupling (a • γ₀) (b • γ₁) (a • μ) (b • ν) :=
  ⟨by rw [Measure.map_smul _ measurable_fst.aemeasurable, hγ.fst_eq],
   by rw [Measure.map_smul _ measurable_snd.aemeasurable, hγ.snd_eq]⟩

private lemma hellingerPairing_const_one_le_one_of_prob {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {γ₀ γ₁ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hγ : IsHeteroSemiCoupling γ₀ γ₁ μ ν) :
    hellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ ≤ 1 := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  have h1 := hellingerPairing_const_one_le_sqrt γ₀ γ₁
  rw [hγ.real_univ_left, hγ.real_univ_right, Measure.real_def, Measure.real_def,
    measure_univ, measure_univ] at h1; simpa using h1

private lemma exists_zero_ccotLoss_of_ccotDist_eq_zero {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) (hΩ_cont : ContinuousOn Ω (Ici 0))
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
    (hX : HX.μ ≠ 0) (hX' : HX.μ' ≠ 0) (hY : HY.μ ≠ 0) (hY' : HY.μ' ≠ 0)
    (h0 : ccotDist δ Ω HX HY = 0) :
    ∃ (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)) (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')),
      IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ ∧ IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ' ∧
      ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' = 0 := by
  have := nonempty_of_measure_ne_zero hX; have := nonempty_of_measure_ne_zero hX'
  have := nonempty_of_measure_ne_zero hY; have := nonempty_of_measure_ne_zero hY'
  set mX := HX.μ.real univ; set mX' := HX.μ'.real univ
  set mY := HY.μ.real univ; set mY' := HY.μ'.real univ
  have hmX : 0 < mX := real_univ_pos_of_ne_zero hX
  have hmX' : 0 < mX' := real_univ_pos_of_ne_zero hX'
  have hmY : 0 < mY := real_univ_pos_of_ne_zero hY
  have hmY' : 0 < mY' := real_univ_pos_of_ne_zero hY'
  set M := mX * mX'; have hM : 0 < M := mul_pos hmX hmX'
  have hmass : mY * mY' = M := by
    have hlb := sqrt_mass_prod_diff_le_ccotDist δ hΩ HX HY; rw [h0] at hlb
    have h2δ : 0 < 2 * |δ| := by positivity
    have hrt : Real.sqrt M = Real.sqrt (mY * mY') := sub_eq_zero.1 (abs_eq_zero.1
      (le_antisymm (by dsimp only [M, mX, mX', mY, mY'] at hlb ⊢; nlinarith) (abs_nonneg _)))
    have hsq := congrArg (· ^ 2) hrt
    rw [Real.sq_sqrt hM.le, Real.sq_sqrt (mul_pos hmY hmY').le] at hsq; exact hsq.symm
  choose γ₀ γ₁ γ₀' γ₁' hγ hγ' hloss_lt using fun n : ℕ ↦ exists_ccotLoss_lt δ Ω HX HY
    (by rw [h0, zero_pow two_ne_zero]; positivity : ccotDist δ Ω HX HY ^ 2 < 1 / ((n : ℝ) + 1))
  set cX := ENNReal.ofReal mX⁻¹; set cY := ENNReal.ofReal mY⁻¹
  set cX' := ENNReal.ofReal mX'⁻¹; set cY' := ENNReal.ofReal mY'⁻¹
  have := isProbabilityMeasure_inv_real_smul HX.μ hmX
  have := isProbabilityMeasure_inv_real_smul HY.μ hmY
  have := isProbabilityMeasure_inv_real_smul HX.μ' hmX'
  have := isProbabilityMeasure_inv_real_smul HY.μ' hmY'
  let η₀ : ℕ → FiniteMeasure (HX.Carrier × HY.Carrier) := fun n ↦
    let _ := (hγ n).isFiniteMeasure_fst; mkOfRealSmulFM mX⁻¹ (γ₀ n)
  let η₁ : ℕ → FiniteMeasure (HX.Carrier × HY.Carrier) := fun n ↦
    let _ := (hγ n).isFiniteMeasure_snd; mkOfRealSmulFM mY⁻¹ (γ₁ n)
  let η₀' : ℕ → FiniteMeasure (HX.Carrier' × HY.Carrier') := fun n ↦
    let _ := (hγ' n).isFiniteMeasure_fst; mkOfRealSmulFM mX'⁻¹ (γ₀' n)
  let η₁' : ℕ → FiniteMeasure (HX.Carrier' × HY.Carrier') := fun n ↦
    let _ := (hγ' n).isFiniteMeasure_snd; mkOfRealSmulFM mY'⁻¹ (γ₁' n)
  have hη_semi : ∀ n, IsHeteroSemiCoupling (η₀ n : Measure _) (η₁ n : Measure _)
      (cX • HX.μ) (cY • HY.μ) := fun n ↦ isHeteroSemiCoupling_smul_pair (hγ n) cX cY
  have hη'_semi : ∀ n, IsHeteroSemiCoupling (η₀' n : Measure _) (η₁' n : Measure _)
      (cX' • HX.μ') (cY' • HY.μ') := fun n ↦ isHeteroSemiCoupling_smul_pair (hγ' n) cX' cY'
  let Hn : ℕ → ℝ := fun n ↦ hellingerPairing (fun _ ↦ 1) (η₀ n).toMeasure (η₁ n).toMeasure
  let Hn' : ℕ → ℝ := fun n ↦ hellingerPairing (fun _ ↦ 1) (η₀' n).toMeasure (η₁' n).toMeasure
  have hH_le1 : ∀ n, Hn n ≤ 1 := fun n ↦ hellingerPairing_const_one_le_one_of_prob (hη_semi n)
  have hH'_le1 : ∀ n, Hn' n ≤ 1 := fun n ↦ hellingerPairing_const_one_le_one_of_prob (hη'_semi n)
  have hprod_ge : ∀ n : ℕ, 1 - 1 / (8 * δ ^ 2 * M * ((n : ℝ) + 1)) ≤ Hn n * Hn' n := fun n ↦ by
    have := (hγ n).isFiniteMeasure_fst; have := (hγ n).isFiniteMeasure_snd
    have := (hγ' n).isFiniteMeasure_fst; have := (hγ' n).isFiniteMeasure_snd
    have hsm : Hn n = Real.sqrt (mX⁻¹ * mY⁻¹) * hellingerPairing (fun _ ↦ 1) (γ₀ n) (γ₁ n) := by
      change hellingerPairing (fun _ ↦ 1) (cX • γ₀ n) (cY • γ₁ n) = _
      rw [hellingerPairing_smul measurable_const (fun _ ↦ zero_le_one) ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (inv_pos.2 hmX).le,
        ENNReal.toReal_ofReal (inv_pos.2 hmY).le]
    have hsm' : Hn' n =
        Real.sqrt (mX'⁻¹ * mY'⁻¹) * hellingerPairing (fun _ ↦ 1) (γ₀' n) (γ₁' n) := by
      change hellingerPairing (fun _ ↦ 1) (cX' • γ₀' n) (cY' • γ₁' n) = _
      rw [hellingerPairing_smul measurable_const (fun _ ↦ zero_le_one) ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (inv_pos.2 hmX').le,
        ENNReal.toReal_ofReal (inv_pos.2 hmY').le]
    have hsqrt_M : Real.sqrt (mX⁻¹ * mY⁻¹) * Real.sqrt (mX'⁻¹ * mY'⁻¹) = M⁻¹ := by
      rw [← Real.sqrt_mul (by positivity), show mX⁻¹ * mY⁻¹ * (mX'⁻¹ * mY'⁻¹) =
        (mX * mX')⁻¹ * (mY * mY')⁻¹ by rw [mul_inv, mul_inv]; ring,
        hmass, Real.sqrt_mul_self (inv_pos.2 hM).le]
    have hmono := prodHellingerPairing_ccot_le_const_one δ hΩ (γ₀ n) (γ₁ n) (γ₀' n) (γ₁' n)
    rw [prodHellingerPairing_const_one] at hmono
    have hP_le : prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) (γ₀ n) (γ₁ n) (γ₀' n)
        (γ₁' n) ≤ M * (Hn n * Hn' n) := by
      have hM_eq : M * (Hn n * Hn' n) = hellingerPairing (fun _ ↦ 1) (γ₀ n) (γ₁ n) *
          hellingerPairing (fun _ ↦ 1) (γ₀' n) (γ₁' n) := by
        rw [hsm, hsm']; linear_combination (hellingerPairing (fun _ ↦ 1) (γ₀ n) (γ₁ n) *
          hellingerPairing (fun _ ↦ 1) (γ₀' n) (γ₁' n)) * (M * hsqrt_M + mul_inv_cancel₀ hM.ne')
      exact hM_eq ▸ hmono
    have hL := hloss_lt n; rw [ccotLoss_eq_prodHellingerPairing δ hΩ (hγ n) (hγ' n)] at hL
    have hEq : 4 * δ ^ 2 * (mX * mX' + mY * mY') = 8 * δ ^ 2 * M := by rw [hmass]; ring
    have hdiff_le : 8 * δ ^ 2 * M * (1 - Hn n * Hn' n) ≤ 1 / ((n : ℝ) + 1) := by
      dsimp only [mX, mX', mY, mY'] at hEq hP_le ⊢; nlinarith [sq_nonneg δ]
    have hmul := mul_le_mul_of_nonneg_right hdiff_le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    have : 1 - Hn n * Hn' n ≤ 1 / (8 * δ ^ 2 * M * ((n : ℝ) + 1)) :=
      (le_div_iff₀ (by positivity)).2 (by linarith)
    linarith
  have htend_lb : Tendsto (fun n : ℕ ↦ 1 - 1 / (8 * δ ^ 2 * M * ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have h0' : Tendsto (fun n : ℕ ↦ (8 * δ ^ 2 * M * ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (by positivity)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa only [one_div, sub_zero] using tendsto_const_nhds.sub h0'
  have hH_tend : Tendsto Hn atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le htend_lb
    tendsto_const_nhds (fun n ↦ (hprod_ge n).trans (mul_le_of_le_one_right
      (hellingerPairing_nonneg (fun _ ↦ zero_le_one) _ _) (hH'_le1 n))) hH_le1
  have hH'_tend : Tendsto Hn' atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le htend_lb
    tendsto_const_nhds (fun n ↦ (hprod_ge n).trans (mul_le_of_le_one_left
      (hellingerPairing_nonneg (fun _ ↦ zero_le_one) _ _) (hH_le1 n))) hH'_le1
  obtain ⟨p₀, φ, hp₀_semi, hφ_mono, hφ_tend⟩ :=
    exists_subseq_tendsto_semiCoupling_of_hellinger_tendsto_one η₀ η₁ hη_semi hH_tend
  obtain ⟨p₀', ψ, hp₀'_semi, hψ_mono, hψ_tend⟩ :=
    exists_subseq_tendsto_semiCoupling_of_hellinger_tendsto_one (η₀' ∘ φ) (η₁' ∘ φ)
      (fun k ↦ hη'_semi (φ k)) (hH'_tend.comp hφ_mono.tendsto_atTop)
  let χ : ℕ → ℕ := φ ∘ ψ; have hχ_mono : StrictMono χ := hφ_mono.comp hψ_mono
  have hχ_tend : Tendsto (fun k ↦ ((η₀ (χ k), η₁ (χ k)), (η₀' (χ k), η₁' (χ k))))
      atTop (𝓝 (p₀, p₀')) := (hφ_tend.comp hψ_mono.tendsto_atTop).prodMk_nhds hψ_tend
  let HXn : MeasureHypernetwork.{u, u'} :=
    { HX with μ := cX • HX.μ, finiteMeasure := inferInstance,
              μ' := cX' • HX.μ', finiteMeasure' := inferInstance }
  let HYn : MeasureHypernetwork.{v, v'} :=
    { HY with μ := cY • HY.μ, finiteMeasure := inferInstance,
              μ' := cY' • HY.μ', finiteMeasure' := inferInstance }
  have hccot_eq : ∀ (a b : Measure (HX.Carrier × HY.Carrier))
      (a' b' : Measure (HX.Carrier' × HY.Carrier'))
      [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure a'] [IsFiniteMeasure b'],
      ccotLoss δ Ω HXn HYn a b a' b' = ccotLoss δ Ω HX HY a b a' b' := fun _ _ _ _ _ _ _ _ ↦ by
    rw [ccotLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ HXn HYn,
      ccotLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ HX HY,
      ccotDistortionKernel_def, ccotDistortionKernel_def]
  have hcXX' : cX * cX' = ENNReal.ofReal M⁻¹ := by
    rw [← ENNReal.ofReal_mul (inv_pos.2 hmX).le, ← mul_inv]
  have hcYY' : cY * cY' = ENNReal.ofReal M⁻¹ := by
    rw [← ENNReal.ofReal_mul (inv_pos.2 hmY).le, ← mul_inv, hmass]
  set L0 := ccotLoss δ Ω HXn HYn (p₀.1 : Measure _) (p₀.2 : Measure _)
    (p₀'.1 : Measure _) (p₀'.2 : Measure _)
  have hloss_p0_zero : L0 = 0 := by
    refine le_antisymm ?_ (ccotLoss_nonneg _ _ _ _ _ _ _ _); by_contra! hpos
    have hev_k := (hχ_tend.eventually (eventually_nhdsWithin_iff.1 (lowerSemicontinuousOn_ccotLoss δ
      hΩ hΩ_cont HXn HYn (p₀, p₀') ⟨hp₀_semi, hp₀'_semi⟩ (L0 / 2) (by linarith)))).mono
      fun k hk ↦ hk ⟨hη_semi (χ k), hη'_semi (χ k)⟩
    have htend0 : Tendsto (fun k : ℕ ↦ M⁻¹ * (1 / ((χ k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_const_nhds (x := M⁻¹)).mul (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hχ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
    obtain ⟨k, hk1, hk2⟩ := (hev_k.and (htend0.eventually (gt_mem_nhds (half_pos hpos)))).exists
    have := (hγ (χ k)).isFiniteMeasure_fst; have := (hγ (χ k)).isFiniteMeasure_snd
    have := (hγ' (χ k)).isFiniteMeasure_fst; have := (hγ' (χ k)).isFiniteMeasure_snd
    have hlt_k : ccotLoss δ Ω HXn HYn (η₀ (χ k) : Measure _) (η₁ (χ k) : Measure _)
        (η₀' (χ k) : Measure _) (η₁' (χ k) : Measure _) < M⁻¹ * (1 / ((χ k : ℝ) + 1)) := by
      rw [hccot_eq]; change ccotLoss δ Ω HX HY (cX • γ₀ (χ k)) (cY • γ₁ (χ k))
        (cX' • γ₀' (χ k)) (cY' • γ₁' (χ k)) < _
      rw [ccotLoss_smul_eq hΩ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top hcXX' hcYY', ENNReal.toReal_ofReal (inv_pos.2 hM).le]
      exact mul_lt_mul_of_pos_left (hloss_lt (χ k)) (inv_pos.2 hM)
    linarith
  have hinv_mul : ∀ {r : ℝ} (_ : 0 < r), ENNReal.ofReal r * ENNReal.ofReal r⁻¹ = 1 :=
    fun {r} hr ↦ by rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
  refine ⟨ENNReal.ofReal mX • (p₀.1 : Measure _), ENNReal.ofReal mY • (p₀.2 : Measure _),
    ENNReal.ofReal mX' • (p₀'.1 : Measure _), ENNReal.ofReal mY' • (p₀'.2 : Measure _),
    by simpa [cX, cY, smul_smul, hinv_mul hmX, hinv_mul hmY] using
      isHeteroSemiCoupling_smul_pair hp₀_semi (ENNReal.ofReal mX) (ENNReal.ofReal mY),
    by simpa [cX', cY', smul_smul, hinv_mul hmX', hinv_mul hmY'] using
      isHeteroSemiCoupling_smul_pair hp₀'_semi (ENNReal.ofReal mX') (ENNReal.ofReal mY'), ?_⟩
  rw [ccotLoss_smul_eq hΩ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top (by rw [← ENNReal.ofReal_mul hmX.le])
    (by rw [← ENNReal.ofReal_mul hmY.le, hmass]), ← hccot_eq,
    show ccotLoss δ Ω HXn HYn _ _ _ _ = 0 from hloss_p0_zero, mul_zero]

/-- **Theorem 2 (`\label{thm:psuedometric2}`, repaired)**: Sharp vanishing characterization of
`ccotDist` on arbitrary Polish measure hypernetworks: `ccotDist δ Ω HX HY = 0` iff `HX` and `HY`
are projectively weakly isomorphic. -/
theorem ccotDist_eq_zero_iff_projectiveWeaklyIsomorphic {δ : ℝ} (hδ : 0 < δ)
    {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) (hΩ_cont : ContinuousOn Ω (Ici 0))
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'}) :
    ccotDist δ Ω HX HY = 0 ↔ HX.ProjectiveWeaklyIsomorphic HY := by
  refine ⟨fun h0 ↦ ?_, ccotDist_eq_zero_of_projectiveWeaklyIsomorphic hδ hΩ⟩
  have hsq0 : ∀ {r : ℝ}, 0 ≤ r → 2 * |δ| * Real.sqrt r = 0 → r = 0 := fun {r} hr h ↦ by
    have hs := congrArg (· ^ 2) ((mul_eq_zero.1 h).resolve_left (by positivity))
    rwa [Real.sq_sqrt hr, zero_pow two_ne_zero] at hs
  by_cases hX : HX.μ = 0 ∨ HX.μ' = 0
  · rw [ccotDist_eq_of_prod_zero_left δ hΩ hX] at h0
    exact Or.inl ⟨by rcases hX with h | h <;> simp [h, Measure.real], hsq0 (by positivity) h0⟩
  by_cases hY : HY.μ = 0 ∨ HY.μ' = 0
  · rw [ccotDist_eq_of_prod_zero_right δ hΩ hY] at h0
    exact Or.inl ⟨hsq0 (by positivity) h0, by rcases hY with h | h <;> simp [h, Measure.real]⟩
  push Not at hX hY
  obtain ⟨γ₀, γ₁, γ₀', γ₁', hγ, hγ', hloss⟩ :=
    exists_zero_ccotLoss_of_ccotDist_eq_zero hδ hΩ hΩ_cont HX HY hX.1 hX.2 hY.1 hY.2 h0
  exact projectiveWeaklyIsomorphic_of_ccotLoss_eq_zero hδ hΩ hγ hγ' hloss

/-- For hypernetworks with equal marginal masses `HX.μ univ = HY.μ univ` and
`HX.μ' univ = HY.μ' univ`, `ccotDist δ Ω HX HY = 0` holds iff `HX.WeaklyIsomorphic HY`. -/
theorem ccotDist_eq_zero_iff_weaklyIsomorphic_of_mass_eq {δ : ℝ} (hδ : 0 < δ)
    {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) (hΩ_cont : ContinuousOn Ω (Ici 0))
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}}
    (hμ : HX.μ univ = HY.μ univ) (hμ' : HX.μ' univ = HY.μ' univ) :
    ccotDist δ Ω HX HY = 0 ↔ HX.WeaklyIsomorphic HY := by
  rw [ccotDist_eq_zero_iff_projectiveWeaklyIsomorphic hδ hΩ hΩ_cont]
  have h1 : (HX.scaleMeasures 1 1).WeaklyIsomorphic HY ↔ HX.WeaklyIsomorphic HY := by
    simp only [MeasureHypernetwork.weaklyIsomorphic_iff_exists_couplings,
      MeasureHypernetwork.scaleMeasures_μ, MeasureHypernetwork.scaleMeasures_μ',
      MeasureHypernetwork.scaleMeasures_ω, ENNReal.coe_one, one_smul]; rfl
  have hzero_iso : HX.μ univ = 0 ∨ HX.μ' univ = 0 → HX.WeaklyIsomorphic HY := fun h0 ↦ by
    obtain ⟨π, hπ⟩ := (TauCeti.exists_isCoupling_iff).2 hμ
    obtain ⟨π', hπ'⟩ := (TauCeti.exists_isCoupling_iff).2 hμ'
    have hzero : π.prod π' = 0 := by
      rcases h0 with h | h
      · simp [show π = 0 by rw [← Measure.measure_univ_eq_zero, ← hπ.measure_univ_left, h]]
      · simp [show π' = 0 by rw [← Measure.measure_univ_eq_zero, ← hπ'.measure_univ_left, h]]
    exact (MeasureHypernetwork.weaklyIsomorphic_iff_exists_couplings).2
      ⟨π, π', hπ, hπ', by simp [Filter.EventuallyEq, hzero]⟩
  refine ⟨?_, fun hiso ↦ Or.inr ⟨1, zero_lt_one, by rw [inv_one]; exact h1.2 hiso⟩⟩
  rintro (⟨hX0, _⟩ | ⟨c, _, hiso⟩)
  · exact hzero_iso ((mul_eq_zero.1 hX0).imp
      (fun h ↦ ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (measure_ne_top _ _))
      (fun h ↦ ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (measure_ne_top _ _)))
  · rcases eq_or_ne (HX.μ univ) 0 with hX0 | hXne0
    · exact hzero_iso (Or.inl hX0)
    · obtain ⟨_, _, hπ, _, _⟩ := (MeasureHypernetwork.weaklyIsomorphic_iff_exists_couplings).1 hiso
      have hpos : 0 < HX.μ.real univ := ENNReal.toReal_pos hXne0 (measure_ne_top HX.μ _)
      have hmu_eq : (c : ℝ≥0∞) * HX.μ univ = HX.μ univ := by
        have hm := hπ.measure_univ_eq; change ((c : ℝ≥0∞) • HX.μ) univ = HY.μ univ at hm
        rwa [smul_apply, smul_eq_mul, ← hμ] at hm
      have hc_eq := congrArg ENNReal.toReal hmu_eq
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hc_eq
      have hc1 : c = 1 :=
        NNReal.coe_injective (mul_right_cancel₀ hpos.ne' (hc_eq.trans (one_mul _).symm))
      subst hc1; rw [inv_one] at hiso; exact h1.1 hiso

/-- For probability measure hypernetworks `HX` and `HY`, `ccotDist δ Ω HX HY = 0` iff
`HX.WeaklyIsomorphic HY`. -/
theorem ccotDist_eq_zero_iff_weaklyIsomorphic_of_isProbability {δ : ℝ} (hδ : 0 < δ)
    {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) (hΩ_cont : ContinuousOn Ω (Ici 0))
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}}
    (hX : HX.IsProbability) (hY : HY.IsProbability) :
    ccotDist δ Ω HX HY = 0 ↔ HX.WeaklyIsomorphic HY := by
  obtain ⟨hX1, hX2⟩ := MeasureHypernetwork.isProbability_iff.1 hX
  obtain ⟨hY1, hY2⟩ := MeasureHypernetwork.isProbability_iff.1 hY
  exact ccotDist_eq_zero_iff_weaklyIsomorphic_of_mass_eq hδ hΩ hΩ_cont
    (hX1.measure_univ.trans hY1.measure_univ.symm) (hX2.measure_univ.trans hY2.measure_univ.symm)

/-- Reflexivity of `MeasureHypernetwork.ProjectiveWeaklyIsomorphic`. -/
theorem MeasureHypernetwork.ProjectiveWeaklyIsomorphic.refl
    (HX : MeasureHypernetwork.{u, u'}) : HX.ProjectiveWeaklyIsomorphic HX :=
  (ccotDist_eq_zero_iff_projectiveWeaklyIsomorphic zero_lt_one isConeKernel_truncCos
    continuousOn_truncCosKernel HX HX).1 (ccotDist_self zero_lt_one isConeKernel_truncCos HX)

/-- Symmetry of `MeasureHypernetwork.ProjectiveWeaklyIsomorphic`. -/
theorem MeasureHypernetwork.ProjectiveWeaklyIsomorphic.symm
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}}
    (h : HX.ProjectiveWeaklyIsomorphic HY) : HY.ProjectiveWeaklyIsomorphic HX :=
  (ccotDist_eq_zero_iff_projectiveWeaklyIsomorphic zero_lt_one isConeKernel_truncCos
    continuousOn_truncCosKernel HY HX).1 <| (ccotDist_comm 1 isConeKernel_truncCos HY HX).trans <|
    (ccotDist_eq_zero_iff_projectiveWeaklyIsomorphic zero_lt_one isConeKernel_truncCos
      continuousOn_truncCosKernel HX HY).2 h

/-- Transitivity of `MeasureHypernetwork.ProjectiveWeaklyIsomorphic`. -/
theorem MeasureHypernetwork.ProjectiveWeaklyIsomorphic.trans
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}}
    {HZ : MeasureHypernetwork.{w, w'}} (h1 : HX.ProjectiveWeaklyIsomorphic HY)
    (h2 : HY.ProjectiveWeaklyIsomorphic HZ) : HX.ProjectiveWeaklyIsomorphic HZ :=
  (ccotDist_eq_zero_iff_projectiveWeaklyIsomorphic zero_lt_one isConeKernel_truncCos
    continuousOn_truncCosKernel HX HZ).1 <| le_antisymm (by
      linarith [ccotDist_eq_zero_of_projectiveWeaklyIsomorphic zero_lt_one isConeKernel_truncCos h1,
        ccotDist_eq_zero_of_projectiveWeaklyIsomorphic zero_lt_one isConeKernel_truncCos h2,
        ccotDist_triangle (isMetricConeKernel_truncCos zero_lt_one) HX HY HZ])
    (ccotDist_nonneg 1 truncCosKernel HX HZ)

private lemma ccotDist_le_of_projectiveIso {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsMetricConeKernel δ Ω)
    {A A' : MeasureHypernetwork.{u, u'}} {B B' : MeasureHypernetwork.{v, v'}}
    (hA : A.ProjectiveWeaklyIsomorphic A') (hB : B.ProjectiveWeaklyIsomorphic B') :
    ccotDist δ Ω A B ≤ ccotDist δ Ω A' B' := by
  have h1 := ccotDist_eq_zero_of_projectiveWeaklyIsomorphic hΩ.delta_pos hΩ.isConeKernel hA
  have h2 := (ccotDist_comm δ hΩ.isConeKernel B' B).trans
    (ccotDist_eq_zero_of_projectiveWeaklyIsomorphic hΩ.delta_pos hΩ.isConeKernel hB)
  linarith [ccotDist_triangle hΩ A A' B, ccotDist_triangle hΩ A' B' B]

/-- Well-definedness of `ccotDist` under projective weak isomorphism in both arguments. -/
theorem ccotDist_congr {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsMetricConeKernel δ Ω)
    {HX HX' : MeasureHypernetwork.{u, u'}} {HY HY' : MeasureHypernetwork.{v, v'}}
    (hX : HX.ProjectiveWeaklyIsomorphic HX') (hY : HY.ProjectiveWeaklyIsomorphic HY') :
    ccotDist δ Ω HX HY = ccotDist δ Ω HX' HY' :=
  le_antisymm (ccotDist_le_of_projectiveIso hΩ hX hY)
    (ccotDist_le_of_projectiveIso hΩ hX.symm hY.symm)

/-- Projective weak isomorphism is an equivalence relation on `MeasureHypernetwork.{u, u'}`. -/
@[expose] def measureHypernetworkProjSetoid : Setoid MeasureHypernetwork.{u, u'} where
  r := MeasureHypernetwork.ProjectiveWeaklyIsomorphic
  iseqv := ⟨.refl, .symm, .trans⟩

/-- Quotient of Polish measure hypernetworks modulo projective weak isomorphism. -/
@[expose] def MeasureHypernetworkProjQuot : Type (u + 1) :=
  Quotient measureHypernetworkProjSetoid.{u, u}

/-- Quotient of Polish measure hypernetworks modulo projective weak isomorphism, parameterized
by `(δ, Ω)`. -/
@[expose] def ConicHypernetworkQuot (_δ : ℝ) (_Ω : ℝ → ℝ) : Type (u + 1) :=
  Quotient measureHypernetworkProjSetoid.{u, u}

/-- **Theorem 2 (`\label{thm:psuedometric2}`, repaired)**: Quotient `MetricSpace` on
`ConicHypernetworkQuot.{u} δ Ω`. -/
@[instance_reducible] def ccotMetricSpaceQuot {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsMetricConeKernel δ Ω)
    (hΩ_cont : ContinuousOn Ω (Set.Ici 0)) : MetricSpace (ConicHypernetworkQuot.{u} δ Ω) where
  dist := Quotient.lift₂ (ccotDist δ Ω) fun _ _ _ _ h1 h2 ↦ ccotDist_congr hΩ h1 h2
  dist_self q := Quotient.inductionOn q fun H ↦ ccotDist_self hΩ.delta_pos hΩ.isConeKernel H
  dist_comm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun H₁ H₂ ↦ ccotDist_comm δ hΩ.isConeKernel H₁ H₂
  dist_triangle q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun H₁ H₂ H₃ ↦
    ccotDist_triangle hΩ H₁ H₂ H₃
  eq_of_dist_eq_zero {q₁ q₂} hq := Quotient.inductionOn₂ q₁ q₂ (fun H₁ H₂ h ↦
    Quotient.sound ((ccotDist_eq_zero_iff_projectiveWeaklyIsomorphic hΩ.delta_pos hΩ.isConeKernel
      hΩ_cont H₁ H₂).1 h)) hq

/-- Quotient `MetricSpace` instance on `ConicHypernetworkQuot.{u} δ Ω`. -/
instance instMetricSpaceConicHypernetworkQuot (δ : ℝ) (Ω : ℝ → ℝ)
    [hΩ : Fact (IsMetricConeKernel δ Ω)] [hΩc : Fact (ContinuousOn Ω (Set.Ici 0))] :
    MetricSpace (ConicHypernetworkQuot.{u} δ Ω) := ccotMetricSpaceQuot hΩ.out hΩc.out

end Papers.arxiv_2508_10888
