module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16039.MeanFieldDynamics

import PaperLib.Probability.BrownianMotion.EuclideanExit
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Kernel.Integral
import TauCeti.Probability.Process.Stopping

/-!
# Closed-Form Mean-Field Geometric Mean Wealth Identity

Section 3.1 of arXiv:2503.16039 (Bank & Sedrakjan):
conditional expectation of the representative investor's log-wealth given the null-augmented
common-noise filtration `\mathcal{F}^0_T` (`Lemma \label{lemma:mean_wealth_dynamics}`,
`\eqref{eq:closed_from_y}`), proved via product factorization, Mecke's formula for marginal
common-jump integration, and independence of idiosyncratic Brownian/Poisson drivers from the
common-noise `σ`-field.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

private lemma measurable_restrict_set_mf {α : Type*} [MeasurableSpace α] {W : Set α}
    (hW : MeasurableSet W) : Measurable (fun ξ : Measure α ↦ ξ.restrict W) := by
  rw [Measure.measurable_measure]
  intro B hB
  simp_rw [Measure.restrict_apply hB]
  exact Measure.measurable_coe (hB.inter hW)

private lemma stronglyMeasurable_integral_measure_of_ne_top {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : α → Measure β} (hμ : Measurable μ)
    (hμfin : ∀ a, μ a Set.univ ≠ ∞) {g : β → ℝ} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun a ↦ ∫ x, g x ∂μ a) := by
  have hm : Measurable fun a ↦ 1 + μ a Set.univ :=
    measurable_const.add ((Measure.measurable_coe .univ).comp hμ)
  have hf : StronglyMeasurable (Function.uncurry fun (_ : α) (x : β) ↦ g x) :=
    hg.comp_measurable measurable_snd
  have hκ := hf.integral_kernel_prod_right (κ := (Kernel.mk μ hμ).normalize)
  have heq : (fun a ↦ ∫ x, g x ∂μ a) =
      fun a ↦ (1 + μ a Set.univ).toReal • ∫ x, g x ∂(Kernel.mk μ hμ).normalize a := by
    ext a; exact (Kernel.mk μ hμ).integral_eq_smul_normalize (hμfin a) g
  rw [heq]; exact hm.ennreal_toReal.stronglyMeasurable.smul hκ

private lemma condExp_product_factor_of_indep {T Ω : Type*} [mT : MeasurableSpace T]
    {mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {𝕋 : Measure T} [IsProbabilityMeasure 𝕋]
    {P : Measure Ω} [IsProbabilityMeasure P] (hmC : mC ≤ mΩ)
    {f : T → ℝ} (hf : Integrable f 𝕋) {g : Ω → ℝ} (hg : Integrable g P) :
    (𝕋.prod P)[fun p : T × Ω ↦ f p.1 * g p.2 | mC.comap Prod.snd] =ᵐ[𝕋.prod P]
      fun p : T × Ω ↦ (∫ t, f t ∂𝕋) * P[g | mC] p.2 := by
  have hm_le : mC.comap Prod.snd ≤ mT.prod mΩ :=
    (MeasurableSpace.comap_mono hmC).trans measurable_snd.comap_le
  have hsm_rhs : StronglyMeasurable[mC.comap Prod.snd]
      (fun p : T × Ω ↦ (∫ t, f t ∂𝕋) * P[g | mC] p.2) :=
    (stronglyMeasurable_condExp (m₀ := mΩ) (m := mC) |>.comp_measurable
      (comap_measurable _)).const_mul _
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le (hf.mul_prod hg)
    (fun _ _ _ ↦ ((integrable_condExp.comp_snd 𝕋).const_mul _).integrableOn) ?_
    hsm_rhs.aestronglyMeasurable).symm
  rintro _ ⟨B, hB, rfl⟩ _
  rw [show (Prod.snd ⁻¹' B : Set (T × Ω)) = Set.univ ×ˢ B by ext ⟨_, _⟩; simp,
    setIntegral_prod_mul (fun _ : T ↦ ∫ t, f t ∂𝕋) P[g | mC] Set.univ B,
    setIntegral_prod_mul f g Set.univ B, setIntegral_univ, setIntegral_univ, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, setIntegral_condExp hmC hg hB]

private lemma setIntegral_mecke_marginal_common {Ω Ec Ei : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ec] [MeasurableSpace Ei] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ((lam : ℝ≥0∞) • νc.prod νi)))
    (t : ℝ≥0) {L : Ec × Ei → ℝ} (hL : Measurable L)
    (hL_int : Integrable L (νc.prod νi))
    {S : Set (Measure (ℝ≥0 × Ec))} (hS : MeasurableSet S) :
    ∫ ω in {ω | mfCommonPoisson N ω ∈ S},
      (∫ q in Set.Ioc 0 t ×ˢ Set.univ, L q.2 ∂(N ω)) ∂P =
    ∫ ω in {ω | mfCommonPoisson N ω ∈ S},
      (∫ q in Set.Ioc 0 t ×ˢ Set.univ, (∫ ei, L (q.2.1, ei) ∂νi) ∂(N ω)) ∂P := by
  have : IsFiniteMeasure ((lam : ℝ≥0∞) • νc.prod νi) :=
    ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.coe_lt_top⟩
  let πc : ℝ≥0 × (Ec × Ei) → ℝ≥0 × Ec := fun q ↦ (q.1, q.2.1)
  have hπc : Measurable πc := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hAS_meas : MeasurableSet {ω | mfCommonPoisson N ω ∈ S} := by
    have hmp : (fun ω ↦ mfCommonPoisson N ω) =
        (fun ξ : Measure (ℝ≥0 × (Ec × Ei)) ↦ ξ.map πc) ∘ N := by
      ext ω A _; simp [mfCommonPoisson_def, πc]
    rw [show {ω | mfCommonPoisson N ω ∈ S} = (fun ω ↦ mfCommonPoisson N ω) ⁻¹' S from rfl, hmp]
    exact ((Measure.measurable_map πc hπc).comp hN.measurable) hS
  let indS : Measure (ℝ≥0 × (Ec × Ei)) → ℝ≥0∞ :=
    {ξ : Measure (ℝ≥0 × (Ec × Ei)) | ξ.map πc ∈ S}.indicator 1
  have hindS_m : Measurable indS :=
    measurable_one.indicator (hS.preimage (Measure.measurable_map πc hπc))
  let B_t : Set (ℝ≥0 × (Ec × Ei)) := Set.Ioc 0 t ×ˢ Set.univ
  have hBt_m : MeasurableSet B_t := measurableSet_Ioc.prod MeasurableSet.univ
  have h_ind_on (g : Ec × Ei → ℝ) (hg : Integrable g (νc.prod νi)) :
      Integrable (B_t.indicator (fun q : ℝ≥0 × (Ec × Ei) ↦ g q.2))
        (nnvolume.prod ((lam : ℝ≥0∞) • νc.prod νi)) := by
    rw [integrable_indicator_iff hBt_m]; dsimp only [IntegrableOn, B_t]
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
      isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact (hg.smul_measure ENNReal.coe_ne_top).comp_snd _
  have h_lift_ind (g : ℝ≥0 × (Ec × Ei) → ℝ≥0∞) :
      (∫⁻ ω in {ω | mfCommonPoisson N ω ∈ S}, (∫⁻ q in B_t, g q ∂(N ω)) ∂P) =
        ∫⁻ ω, ∫⁻ q, indS (N ω) * B_t.indicator g q ∂(N ω) ∂P := by
    rw [← lintegral_indicator hAS_meas]; refine lintegral_congr fun ω ↦ ?_
    by_cases hω : mfCommonPoisson N ω ∈ S
    · have h1 : indS (N ω) = 1 :=
        Set.indicator_of_mem (s := {ξ : Measure (ℝ≥0 × (Ec × Ei)) | ξ.map πc ∈ S})
          (by simpa [mfCommonPoisson_def, πc] using hω) _
      rw [Set.indicator_of_mem (s := {ω | mfCommonPoisson N ω ∈ S}) hω]
      simp only [h1, one_mul, lintegral_indicator hBt_m]
    · have h0 : indS (N ω) = 0 :=
        Set.indicator_of_notMem (s := {ξ : Measure (ℝ≥0 × (Ec × Ei)) | ξ.map πc ∈ S})
          (by simpa [mfCommonPoisson_def, πc] using hω) _
      rw [Set.indicator_of_notMem (s := {ω | mfCommonPoisson N ω ∈ S}) hω]
      simp only [h0, zero_mul, lintegral_zero]
  have h_mecke (g' : ℝ≥0 × (Ec × Ei) → ℝ≥0∞) (hg' : Measurable g') :
      (∫⁻ ω, ∫⁻ q, indS (N ω) * g' q ∂(N ω) ∂P) =
        ∫⁻ q, ∫⁻ ω, indS (N ω + Measure.dirac q) * g' q ∂P
          ∂(nnvolume.prod ((lam : ℝ≥0∞) • νc.prod νi)) := by
    simpa only [Pi.mul_apply, Function.comp_apply] using
      hN.lintegral_mecke ((hindS_m.comp measurable_snd).mul (hg'.comp measurable_fst))
  have h_nonneg (u : Ec × Ei → ℝ≥0∞) (hu : Measurable u) :
      ∫⁻ ω in {ω | mfCommonPoisson N ω ∈ S}, (∫⁻ q in B_t, u q.2 ∂(N ω)) ∂P =
      ∫⁻ ω in {ω | mfCommonPoisson N ω ∈ S},
        (∫⁻ q in B_t, (∫⁻ ei, u (q.2.1, ei) ∂νi) ∂(N ω)) ∂P := by
    let f : ℝ≥0 × (Ec × Ei) → ℝ≥0∞ := B_t.indicator (fun q ↦ u q.2)
    let fbar : ℝ≥0 × (Ec × Ei) → ℝ≥0∞ := B_t.indicator (fun q ↦ ∫⁻ ei, u (q.2.1, ei) ∂νi)
    have hf_m : Measurable f := (hu.comp measurable_snd).indicator hBt_m
    have hfbar_m : Measurable fbar :=
      ((hu.lintegral_prod_right').comp (measurable_fst.comp measurable_snd)).indicator hBt_m
    rw [h_lift_ind, h_lift_ind, h_mecke f hf_m, h_mecke fbar hfbar_m]
    let Φ : ℝ≥0 × Ec → ℝ≥0∞ := fun r ↦
      ∫⁻ ω, {ω' | mfCommonPoisson N ω' + Measure.dirac r ∈ S}.indicator 1 ω ∂P
    have hΦ_m : Measurable Φ := by
      have hset : MeasurableSet
          {p : (ℝ≥0 × Ec) × Ω | mfCommonPoisson N p.2 + Measure.dirac p.1 ∈ S} := by
        have hpre : {p : (ℝ≥0 × Ec) × Ω | mfCommonPoisson N p.2 + Measure.dirac p.1 ∈ S} =
            (fun p : (ℝ≥0 × Ec) × Ω ↦ (N p.2).map πc + Measure.dirac p.1) ⁻¹' S := by
          ext p; simp [mfCommonPoisson_def, πc]
        rw [hpre]
        exact (Measure.measurable_add_measure.comp
          (((Measure.measurable_map πc hπc).comp (hN.measurable.comp measurable_snd)).prodMk
            (Measure.measurable_dirac.comp measurable_fst))) hS
      exact (measurable_one.indicator hset).lintegral_prod_right'
    have h_inner (g : ℝ≥0 × (Ec × Ei) → ℝ≥0∞) (q : ℝ≥0 × (Ec × Ei)) :
        (∫⁻ ω, indS (N ω + Measure.dirac q) * g q ∂P) = Φ (πc q) * g q := by
      have hm_ind : Measurable (fun ω ↦ indS (N ω + Measure.dirac q)) :=
        hindS_m.comp ((Measure.measurable_add_measure.comp
          (measurable_id.prodMk measurable_const)).comp hN.measurable)
      rw [lintegral_mul_const (g q) hm_ind]
      congr 1; refine lintegral_congr fun ω ↦ ?_
      have hmap : (N ω + Measure.dirac q).map πc = mfCommonPoisson N ω + Measure.dirac (πc q) := by
        rw [Measure.map_add _ _ hπc, Measure.map_dirac' hπc, mfCommonPoisson_def]
      by_cases hmem : mfCommonPoisson N ω + Measure.dirac (πc q) ∈ S <;>
        simp [indS, hmap, hmem]
    simp_rw [h_inner f, h_inner fbar]
    have hm_prod1 : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ Φ (πc q) * f q) :=
      (hΦ_m.comp hπc).mul hf_m
    have hm_prod2 : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ Φ (πc q) * fbar q) :=
      (hΦ_m.comp hπc).mul hfbar_m
    rw [lintegral_prod (fun q ↦ Φ (πc q) * f q) hm_prod1.aemeasurable,
      lintegral_prod (fun q ↦ Φ (πc q) * fbar q) hm_prod2.aemeasurable]
    refine lintegral_congr fun s ↦ ?_
    rw [lintegral_smul_measure, lintegral_smul_measure]; congr 1
    have hm_s1 : Measurable (fun e : Ec × Ei ↦ Φ (s, e.1) * f (s, e)) :=
      (hΦ_m.comp (measurable_const.prodMk measurable_fst)).mul
        (hf_m.comp (measurable_const.prodMk measurable_id))
    have hm_s2 : Measurable (fun e : Ec × Ei ↦ Φ (s, e.1) * fbar (s, e)) :=
      (hΦ_m.comp (measurable_const.prodMk measurable_fst)).mul
        (hfbar_m.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_prod (fun e ↦ Φ (s, e.1) * f (s, e)) hm_s1.aemeasurable,
      lintegral_prod (fun e ↦ Φ (s, e.1) * fbar (s, e)) hm_s2.aemeasurable]
    refine lintegral_congr fun ec ↦ ?_
    have hm_ec1 : Measurable (fun ei : Ei ↦ f (s, (ec, ei))) :=
      hf_m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hm_ec2 : Measurable (fun ei : Ei ↦ fbar (s, (ec, ei))) :=
      hfbar_m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    dsimp only
    rw [lintegral_const_mul (Φ (s, ec)) hm_ec1, lintegral_const_mul (Φ (s, ec)) hm_ec2]
    congr 1
    by_cases hs : s ∈ Set.Ioc 0 t
    · have hf_eq : (fun ei ↦ f (s, (ec, ei))) = fun ei ↦ u (ec, ei) := by
        ext ei; simp [f, B_t, hs]
      have hfbar_eq : (fun ei : Ei ↦ fbar (s, (ec, ei))) = fun _ ↦ ∫⁻ ei, u (ec, ei) ∂νi := by
        ext ei; simp [fbar, B_t, hs]
      rw [hf_eq, hfbar_eq, lintegral_const, measure_univ, mul_one]
    · have hf_eq : (fun ei ↦ f (s, (ec, ei))) = 0 := by
        ext ei; simp [f, B_t, hs]
      have hfbar_eq : (fun ei ↦ fbar (s, (ec, ei))) = 0 := by
        ext ei; simp [fbar, B_t, hs]
      simp [hf_eq, hfbar_eq]
  have h_part (u : Ec × Ei → ℝ) (hu : Measurable u) (hu0 : ∀ e, 0 ≤ u e)
      (huint : Integrable u (νc.prod νi)) :
      ∫ ω in {ω | mfCommonPoisson N ω ∈ S}, (∫ q in B_t, u q.2 ∂(N ω)) ∂P =
      ∫ ω in {ω | mfCommonPoisson N ω ∈ S},
        (∫ q in B_t, (∫ ei, u (q.2.1, ei) ∂νi) ∂(N ω)) ∂P := by
    let ubar : Ec → ℝ := fun ec ↦ ∫ ei, u (ec, ei) ∂νi
    have hubar_m : Measurable ubar := hu.stronglyMeasurable.integral_prod_right'.measurable
    have hubar0 : ∀ ec, 0 ≤ ubar ec := fun ec ↦ integral_nonneg fun ei ↦ hu0 (ec, ei)
    have h_ind_u := h_ind_on u huint
    have h_ind_ubar : Integrable (B_t.indicator (fun q : ℝ≥0 × (Ec × Ei) ↦ ubar q.2.1))
        (nnvolume.prod ((lam : ℝ≥0∞) • νc.prod νi)) :=
      h_ind_on (fun e ↦ ubar e.1) (huint.integral_prod_left.comp_fst νi)
    have hm_u_q : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ u q.2) := hu.comp measurable_snd
    have hm_ubar_q : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ ubar q.2.1) :=
      hubar_m.comp (measurable_fst.comp measurable_snd)
    have hae1 := hN.ae_integrable (hm_u_q.indicator hBt_m) h_ind_u
    have hae2 := hN.ae_integrable (hm_ubar_q.indicator hBt_m) h_ind_ubar
    have h1_eq : (fun ω ↦ ∫ q in B_t, u q.2 ∂(N ω)) =ᵐ[P]
        fun ω ↦ (∫⁻ q in B_t, ENNReal.ofReal (u q.2) ∂(N ω)).toReal :=
      hae1.mono fun ω _ ↦ integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q ↦ hu0 q.2)
        hm_u_q.aestronglyMeasurable
    have h2_eq : (fun ω ↦ ∫ q in B_t, ubar q.2.1 ∂(N ω)) =ᵐ[P]
        fun ω ↦ (∫⁻ q in B_t, ENNReal.ofReal (ubar q.2.1) ∂(N ω)).toReal :=
      hae2.mono fun ω _ ↦ integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q ↦ hubar0 q.2.1)
        hm_ubar_q.aestronglyMeasurable
    have h_ae_ec :
        ∀ᵐ ec ∂νc, ENNReal.ofReal (ubar ec) = ∫⁻ ei, ENNReal.ofReal (u (ec, ei)) ∂νi :=
      huint.prod_right_ae.mono fun ec hec ↦
        ofReal_integral_eq_lintegral_ofReal hec (ae_of_all _ fun ei ↦ hu0 (ec, ei))
    have h_ae_q : ∀ᵐ q : ℝ≥0 × (Ec × Ei) ∂(nnvolume.prod ((lam : ℝ≥0∞) • νc.prod νi)),
        ENNReal.ofReal (ubar q.2.1) = ∫⁻ ei, ENNReal.ofReal (u (q.2.1, ei)) ∂νi := by
      have hm_q1 : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ ENNReal.ofReal (ubar q.2.1)) :=
        hubar_m.ennreal_ofReal.comp (measurable_fst.comp measurable_snd)
      have hm_q2 : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦
          ∫⁻ ei, ENNReal.ofReal (u (q.2.1, ei)) ∂νi) :=
        hu.ennreal_ofReal.lintegral_prod_right'.comp (measurable_fst.comp measurable_snd)
      have hm_e1 : Measurable (fun e : Ec × Ei ↦ ENNReal.ofReal (ubar e.1)) :=
        hubar_m.ennreal_ofReal.comp measurable_fst
      have hm_e2 : Measurable (fun e : Ec × Ei ↦ ∫⁻ ei, ENNReal.ofReal (u (e.1, ei)) ∂νi) :=
        hu.ennreal_ofReal.lintegral_prod_right'.comp measurable_fst
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm_q1 hm_q2)]
      refine Filter.Eventually.of_forall fun _ ↦ ?_
      rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
        or_iff_right (ENNReal.coe_ne_zero.mpr hlam.ne'), ← ae_iff]
      change ∀ᵐ e : Ec × Ei ∂(νc.prod νi),
        ENNReal.ofReal (ubar e.1) = ∫⁻ ei, ENNReal.ofReal (u (e.1, ei)) ∂νi
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm_e1 hm_e2)]
      exact h_ae_ec.mono fun ec hec ↦ Filter.Eventually.of_forall fun _ ↦ hec
    have h_mecke_bar : ∫⁻ ω in {ω | mfCommonPoisson N ω ∈ S},
          (∫⁻ q in B_t, ENNReal.ofReal (ubar q.2.1) ∂(N ω)) ∂P =
        ∫⁻ ω in {ω | mfCommonPoisson N ω ∈ S},
          (∫⁻ q in B_t, (∫⁻ ei, ENNReal.ofReal (u (q.2.1, ei)) ∂νi) ∂(N ω)) ∂P := by
      let g₁ : ℝ≥0 × (Ec × Ei) → ℝ≥0∞ := B_t.indicator (fun q ↦ ENNReal.ofReal (ubar q.2.1))
      let g₂ : ℝ≥0 × (Ec × Ei) → ℝ≥0∞ :=
        B_t.indicator (fun q ↦ ∫⁻ ei, ENNReal.ofReal (u (q.2.1, ei)) ∂νi)
      have hg₁ : Measurable g₁ := hm_ubar_q.ennreal_ofReal.indicator hBt_m
      have hg₂ : Measurable g₂ :=
        (hu.ennreal_ofReal.lintegral_prod_right'.comp
          (measurable_fst.comp measurable_snd)).indicator hBt_m
      rw [h_lift_ind, h_lift_ind, h_mecke g₁ hg₁, h_mecke g₂ hg₂]
      refine lintegral_congr_ae ?_; filter_upwards [h_ae_q] with q hq
      congr 1; ext ω; dsimp [g₁, g₂, B_t]
      by_cases hqb : q ∈ Set.Ioc 0 t ×ˢ Set.univ <;> simp [hqb, hq]
    have h_lint_eq := (h_nonneg (fun e ↦ ENNReal.ofReal (u e)) hu.ennreal_ofReal).trans
      h_mecke_bar.symm
    have hm_of_u : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ ENNReal.ofReal (u q.2)) :=
      hm_u_q.ennreal_ofReal
    have hm_of_ubar : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ ENNReal.ofReal (ubar q.2.1)) :=
      hm_ubar_q.ennreal_ofReal
    have hfin1 : ∀ᵐ ω ∂P, ∫⁻ q in B_t, ENNReal.ofReal (u q.2) ∂(N ω) < ∞ :=
      hae1.mono fun ω hω ↦ by
        have hlt : ∫⁻ q in B_t, ‖u q.2‖ₑ ∂(N ω) < ∞ := by
          have h2 := hω.2; dsimp only [HasFiniteIntegral] at h2
          simp only [eNorm_indicator_eq_indicator_eNorm] at h2
          rwa [lintegral_indicator hBt_m] at h2
        exact (setLIntegral_mono hm_u_q.eNorm fun q _ ↦ Real.ofReal_le_eNorm (u q.2)).trans_lt hlt
    have hfin2 : ∀ᵐ ω ∂P, ∫⁻ q in B_t, ENNReal.ofReal (ubar q.2.1) ∂(N ω) < ∞ :=
      hae2.mono fun ω hω ↦ by
        have hlt : ∫⁻ q in B_t, ‖ubar q.2.1‖ₑ ∂(N ω) < ∞ := by
          have h2 := hω.2; dsimp only [HasFiniteIntegral] at h2
          simp only [eNorm_indicator_eq_indicator_eNorm] at h2
          rwa [lintegral_indicator hBt_m] at h2
        exact (setLIntegral_mono hm_ubar_q.eNorm fun q _ ↦
          Real.ofReal_le_eNorm (ubar q.2.1)).trans_lt hlt
    have hm1 : AEMeasurable (fun ω ↦ ∫⁻ q in B_t, ENNReal.ofReal (u q.2) ∂(N ω))
        (P.restrict {ω | mfCommonPoisson N ω ∈ S}) :=
      (Measure.measurable_lintegral hm_of_u |>.comp
        ((measurable_restrict_set_mf hBt_m).comp hN.measurable)).aemeasurable
    have hm2 : AEMeasurable (fun ω ↦ ∫⁻ q in B_t, ENNReal.ofReal (ubar q.2.1) ∂(N ω))
        (P.restrict {ω | mfCommonPoisson N ω ∈ S}) :=
      (Measure.measurable_lintegral hm_of_ubar |>.comp
        ((measurable_restrict_set_mf hBt_m).comp hN.measurable)).aemeasurable
    rw [setIntegral_congr_ae hAS_meas (h1_eq.mono fun _ h _ ↦ h),
      setIntegral_congr_ae hAS_meas (h2_eq.mono fun _ h _ ↦ h),
      integral_toReal hm1 (ae_restrict_of_ae hfin1),
      integral_toReal hm2 (ae_restrict_of_ae hfin2),
      h_lint_eq]
  let uPos : Ec × Ei → ℝ := fun e ↦ max (L e) 0
  let uNeg : Ec × Ei → ℝ := fun e ↦ max (-L e) 0
  have huPos_m : Measurable uPos := hL.max measurable_const
  have huNeg_m : Measurable uNeg := hL.neg.max measurable_const
  have h_split_sub (g gPos gNeg : Ec × Ei → ℝ) (hgP_m : Measurable gPos)
      (hgN_m : Measurable gNeg) (hgP_int : Integrable gPos (νc.prod νi))
      (hgN_int : Integrable gNeg (νc.prod νi)) (hsub : ∀ e, g e = gPos e - gNeg e) :
      ∫ ω in {ω | mfCommonPoisson N ω ∈ S}, (∫ q in B_t, g q.2 ∂(N ω)) ∂P =
        (∫ ω in {ω | mfCommonPoisson N ω ∈ S}, (∫ q in B_t, gPos q.2 ∂(N ω)) ∂P) -
        (∫ ω in {ω | mfCommonPoisson N ω ∈ S}, (∫ q in B_t, gNeg q.2 ∂(N ω)) ∂P) := by
    have hP_ind := h_ind_on gPos hgP_int
    have hN_ind := h_ind_on gNeg hgN_int
    have hmP : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ gPos q.2) := hgP_m.comp measurable_snd
    have hmN : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ gNeg q.2) := hgN_m.comp measurable_snd
    have hintP : IntegrableOn (fun ω ↦ ∫ q in B_t, gPos q.2 ∂(N ω))
        {ω | mfCommonPoisson N ω ∈ S} P := by
      simpa only [integral_indicator hBt_m] using
        (hN.integrable_integral (hmP.indicator hBt_m) hP_ind).integrableOn
    have hintN : IntegrableOn (fun ω ↦ ∫ q in B_t, gNeg q.2 ∂(N ω))
        {ω | mfCommonPoisson N ω ∈ S} P := by
      simpa only [integral_indicator hBt_m] using
        (hN.integrable_integral (hmN.indicator hBt_m) hN_ind).integrableOn
    rw [← integral_sub hintP hintN]; refine setIntegral_congr_ae hAS_meas ?_
    filter_upwards [hN.ae_integrable (hmP.indicator hBt_m) hP_ind,
      hN.ae_integrable (hmN.indicator hBt_m) hN_ind] with ω hPω hNω _
    rw [← integral_indicator hBt_m, ← integral_indicator hBt_m, ← integral_indicator hBt_m,
      ← integral_sub hPω hNω]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    by_cases hq : q ∈ B_t
    · simp only [Set.indicator_of_mem hq, hsub]
    · simp only [Set.indicator_of_notMem hq, sub_self]
  let Lbar : Ec → ℝ := fun ec ↦ ∫ ei, L (ec, ei) ∂νi
  let ubarP : Ec → ℝ := fun ec ↦ ∫ ei, uPos (ec, ei) ∂νi
  let ubarN : Ec → ℝ := fun ec ↦ ∫ ei, uNeg (ec, ei) ∂νi
  have hubarP_m : Measurable ubarP := huPos_m.stronglyMeasurable.integral_prod_right'.measurable
  have hubarN_m : Measurable ubarN := huNeg_m.stronglyMeasurable.integral_prod_right'.measurable
  have h_sub1 := h_split_sub L uPos uNeg huPos_m huNeg_m hL_int.pos_part hL_int.neg_part
    (fun e ↦ (max_zero_sub_max_neg_zero_eq_self (L e)).symm)
  have h_sub2 : (∫ ω in {ω | mfCommonPoisson N ω ∈ S},
        (∫ q in B_t, Lbar q.2.1 ∂(N ω)) ∂P) =
      (∫ ω in {ω | mfCommonPoisson N ω ∈ S}, (∫ q in B_t, ubarP q.2.1 ∂(N ω)) ∂P) -
      (∫ ω in {ω | mfCommonPoisson N ω ∈ S}, (∫ q in B_t, ubarN q.2.1 ∂(N ω)) ∂P) := by
    have h_ind_P := h_ind_on (fun e ↦ ubarP e.1) (hL_int.pos_part.integral_prod_left.comp_fst νi)
    have h_ind_N := h_ind_on (fun e ↦ ubarN e.1) (hL_int.neg_part.integral_prod_left.comp_fst νi)
    have hmP : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ ubarP q.2.1) :=
      hubarP_m.comp (measurable_fst.comp measurable_snd)
    have hmN : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ ubarN q.2.1) :=
      hubarN_m.comp (measurable_fst.comp measurable_snd)
    have hintP : IntegrableOn (fun ω ↦ ∫ q in B_t, ubarP q.2.1 ∂(N ω))
        {ω | mfCommonPoisson N ω ∈ S} P := by
      simpa only [integral_indicator hBt_m] using
        (hN.integrable_integral (hmP.indicator hBt_m) h_ind_P).integrableOn
    have hintN : IntegrableOn (fun ω ↦ ∫ q in B_t, ubarN q.2.1 ∂(N ω))
        {ω | mfCommonPoisson N ω ∈ S} P := by
      simpa only [integral_indicator hBt_m] using
        (hN.integrable_integral (hmN.indicator hBt_m) h_ind_N).integrableOn
    have hBadEc_m : MeasurableSet {ec : Ec | ¬ Integrable (fun ei ↦ L (ec, ei)) νi} := by
      have hasm (ec : Ec) : AEStronglyMeasurable (fun ei ↦ L (ec, ei)) νi :=
        (hL.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
      have heq : {ec : Ec | ¬ Integrable (fun ei ↦ L (ec, ei)) νi} =
          {ec : Ec | ∫⁻ ei, ‖L (ec, ei)‖ₑ ∂νi = ∞} := by
        ext ec; simp [Integrable, HasFiniteIntegral, hasm ec]
      rw [heq]; exact (hL.eNorm.lintegral_prod_right') (measurableSet_singleton ∞)
    have hBadEc_null : νc {ec : Ec | ¬ Integrable (fun ei ↦ L (ec, ei)) νi} = 0 :=
      ae_iff.mp ((integrable_prod_iff hL_int.aestronglyMeasurable).mp hL_int).1
    have hBad_N_zero : ∀ᵐ ω ∂P,
        N ω (Set.univ ×ˢ ({ec : Ec | ¬ Integrable (fun ei ↦ L (ec, ei)) νi} ×ˢ Set.univ)) = 0 := by
      let S_bad : Set (ℝ≥0 × (Ec × Ei)) :=
        Set.univ ×ˢ ({ec : Ec | ¬ Integrable (fun ei ↦ L (ec, ei)) νi} ×ˢ Set.univ)
      have hS_bad_m : MeasurableSet S_bad :=
        MeasurableSet.univ.prod (hBadEc_m.prod MeasurableSet.univ)
      have hb := congrArg (fun m ↦ m S_bad) hN.bind_eq
      rw [Measure.bind_apply hS_bad_m hN.measurable.aemeasurable, Measure.prod_prod, smul_apply,
        smul_eq_mul, Measure.prod_prod, hBadEc_null, zero_mul, mul_zero, mul_zero] at hb
      exact (lintegral_eq_zero_iff ((Measure.measurable_coe hS_bad_m).comp hN.measurable)).mp hb
    rw [← integral_sub hintP hintN]; refine setIntegral_congr_ae hAS_meas ?_
    filter_upwards [hN.ae_integrable (hmP.indicator hBt_m) h_ind_P,
      hN.ae_integrable (hmN.indicator hBt_m) h_ind_N, hBad_N_zero] with ω hPω hNω hbad _
    rw [← integral_indicator hBt_m, ← integral_indicator hBt_m, ← integral_indicator hBt_m,
      ← integral_sub hPω hNω]
    have h_ae_good : ∀ᵐ q ∂(N ω), q ∉ Set.univ ×ˢ
        ({ec : Ec | ¬ Integrable (fun ei ↦ L (ec, ei)) νi} ×ˢ Set.univ) :=
      compl_mem_ae_iff.mpr hbad
    refine integral_congr_ae (h_ae_good.mono fun q hq_good ↦ ?_)
    by_cases hq : q ∈ B_t
    · simp only [Set.indicator_of_mem hq, Lbar, ubarP, ubarN]
      have hint_ei : Integrable (fun ei ↦ L (q.2.1, ei)) νi :=
        by_contra fun hn ↦ hq_good ⟨trivial, hn, trivial⟩
      rw [← integral_sub hint_ei.pos_part hint_ei.neg_part]
      exact integral_congr_ae (ae_of_all _ fun ei ↦
        (max_zero_sub_max_neg_zero_eq_self (L (q.2.1, ei))).symm)
    · simp [hq]
  rw [h_sub1, h_sub2,
    h_part uPos huPos_m (fun _ ↦ le_max_right _ _) hL_int.pos_part,
    h_part uNeg huNeg_m (fun _ ↦ le_max_right _ _) hL_int.neg_part]

private lemma condExp_ambientNullAugmentation_comap_snd {T Ω : Type*} [mT : MeasurableSpace T]
    {mΩ : MeasurableSpace Ω} {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    [IsProbabilityMeasure P] (𝒢 : Filtration ℝ≥0 mΩ) (T_hor : ℝ≥0)
    {f : T × Ω → ℝ} (hf : Integrable f (𝕋.prod P)) :
    (𝕋.prod P)[f | (𝒢.ambientNullAugmentation P T_hor).comap (Prod.snd : T × Ω → Ω)] =ᵐ[𝕋.prod P]
      (𝕋.prod P)[f | (𝒢 T_hor).comap (Prod.snd : T × Ω → Ω)] := by
  have hm_raw : (𝒢 T_hor).comap (Prod.snd : T × Ω → Ω) ≤ mT.prod mΩ :=
    (MeasurableSpace.comap_mono (𝒢.le T_hor)).trans measurable_snd.comap_le
  have hm_aug : (𝒢.ambientNullAugmentation P T_hor).comap (Prod.snd : T × Ω → Ω) ≤ mT.prod mΩ :=
    (MeasurableSpace.comap_mono ((𝒢.ambientNullAugmentation P).le T_hor)).trans
      measurable_snd.comap_le
  have hle : (𝒢 T_hor).comap (Prod.snd : T × Ω → Ω) ≤
      (𝒢.ambientNullAugmentation P T_hor).comap (Prod.snd : T × Ω → Ω) :=
    MeasurableSpace.comap_mono (𝒢.le_ambientNullAugmentation P T_hor)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_aug hf
    (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.mono hle).aestronglyMeasurable).symm
  rintro _ ⟨A, hA, rfl⟩ _
  obtain ⟨_, B, hB, hAB⟩ := (𝒢.measurableSet_ambientNullAugmentation_iff P T_hor A).mp hA
  have hpre : (Prod.snd ⁻¹' A : Set (T × Ω)) =ᵐ[𝕋.prod P] Prod.snd ⁻¹' B :=
    (measurePreserving_snd (μ := 𝕋) (ν := P)).quasiMeasurePreserving.preimage_ae_eq hAB
  rw [setIntegral_congr_set hpre, setIntegral_congr_set hpre,
    setIntegral_condExp hm_raw hf ⟨B, hB, rfl⟩]

private lemma setIntegral_eq_of_indep_generate {Ω : Type*} {m1 m2 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (hm1 : m1 ≤ mΩ) (hm2 : m2 ≤ mΩ)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (h_inter : ∀ A B, MeasurableSet[m1] A → MeasurableSet[m2] B →
      ∫ ω in A ∩ B, f ω ∂P = ∫ ω in A ∩ B, g ω ∂P) :
    ∀ S, MeasurableSet[m1 ⊔ m2] S → ∫ ω in S, f ω ∂P = ∫ ω in S, g ω ∂P := by
  let R : Set (Set Ω) := {S | ∃ A B, MeasurableSet[m1] A ∧ MeasurableSet[m2] B ∧ S = A ∩ B}
  have hpi : IsPiSystem R := by
    rintro _ ⟨A1, B1, hA1, hB1, rfl⟩ _ ⟨A2, B2, hA2, hB2, rfl⟩ _
    exact ⟨A1 ∩ A2, B1 ∩ B2, hA1.inter hA2, hB1.inter hB2, by ext ω; simp; tauto⟩
  have hgen : m1 ⊔ m2 = MeasurableSpace.generateFrom R := by
    rw [MeasurableSpace.sup_eq_generateFrom_inter_measurableSet]
  refine MeasurableSpace.induction_on_inter (m := m1 ⊔ m2) hgen hpi (by simp)
    (fun _ ⟨A, B, hA, hB, h⟩ ↦ h ▸ h_inter A B hA hB) ?_ ?_
  · intro S hS ih
    have hSm : MeasurableSet S := (sup_le hm1 hm2) S hS
    have h_univ : ∫ ω in Set.univ, f ω ∂P = ∫ ω in Set.univ, g ω ∂P := by
      simpa using h_inter Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    have h1 := integral_add_compl hSm hf
    have h2 := integral_add_compl hSm hg
    rw [setIntegral_univ, setIntegral_univ] at h_univ; linarith
  · intro F hFd hFm ih
    have hFm' : ∀ n, MeasurableSet (F n) := fun n ↦ (sup_le hm1 hm2) (F n) (hFm n)
    rw [integral_iUnion hFm' hFd hf.integrableOn, integral_iUnion hFm' hFd hg.integrableOn]
    exact tsum_congr ih

/-- **Closed-form geometric mean wealth (`Lemma lemma:mean_wealth_dynamics`, `main.tex` L816–854)**:
for any signal-driven strategy `π ∈ \bar{\mathcal{A}}_{\mathrm{sig}}`, the conditional geometric
mean wealth `\exp \bar{\mathbb{E}}[\log X^\pi_t \mid \mathcal{F}^0_T]` equals
`mfGeometricMeanWealth` (`\eqref{eq:closed_from_y}`) almost surely under `𝕋.prod P`. -/
theorem mfGeometricMeanWealth_eq_exp_condExp_log {T Ω Ec Ei : Type*} [mT : MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hdrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    (T_hor : ℝ≥0) (τ : T → InvestorType (Ec × Ei)) (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf) π)
    (t : ℝ≥0) (ht : t ≤ T_hor) :
    (fun p : T × Ω ↦ mfCondGeomMeanWealth 𝕋 P
      ((mfCommonFiltration P (B true) N (hdrv.isFilteredIndepPreBrownian.2.2.1 true)
        (fun s A hA ↦ hdrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
          (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
          (Set.prod_mono_right (Set.subset_univ _))) T_hor).comap
        Prod.snd)
      (hdrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
      (hdrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
      N τ (mfSignalDrivenLift T Ω π) t p) =ᵐ[𝕋.prod P]
    fun p : T × Ω ↦ mfGeometricMeanWealth 𝕋 νi τ (B true) N π t p.2 := by
  have hP_prob : IsProbabilityMeasure P := hdrv.isProbabilityMeasure
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  have hadm' :=
    (isAdmissibleMFTypeDist_iff 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ).mp hadm
  have hπ' :=
    (isSignalDrivenMFStrategy_iff
      (mfBarPhi 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf) π).mp hπ
  have hN : IsPoissonRandomMeasure P N (nnvolume.prod ν) := hdrv.isPoissonRandomMeasure
  let hW := hdrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
  let hW0 := hdrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
  let hW0_adap : Adapted ℱ (B true) := hdrv.isFilteredIndepPreBrownian.2.2.1 true
  let hN_adap : ∀ s : ℝ≥0, ∀ A : Set Ec, MeasurableSet A →
      Measurable[ℱ s] (fun ω ↦ N ω (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))) :=
    fun s A hA ↦ hdrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
      (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
      (Set.prod_mono_right (Set.subset_univ _))
  let 𝒢 := mfCommonFiltrationRaw (B true) N hW0_adap hN_adap
  -- 1. Uniform boundedness of `|π t z| ≤ c₀⁻¹` and type parameters for `𝕋`-a.e. `t`.
  obtain ⟨c₀, hc₀_pos, hc₀_ae⟩ := hadm'.2.2.2.2.1
  obtain ⟨M_p, hM_p⟩ := hadm'.2.2.2.1.1
  have hπ_bdd : ∀ᵐ t₀ ∂𝕋, ∀ z : ℝ, |π t₀ z| ≤ c₀⁻¹ :=
    hc₀_ae.mono fun t₀ ht₀ z ↦ abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos ht₀ (hπ'.2 t₀ z)
  -- 2. Rewrite `Real.log (mfWealth ... t p)` a.e. into 5 terms.
  let hW_lift := mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW
  let hW0_lift := mfLiftIsFilteredPreBrownianReal (mT := mT) (𝕋 := 𝕋) hW0
  have hξ_m : Measurable[mT] (fun t₀ ↦ (τ t₀).σ * π t₀ 0) :=
    hτ.measurable_σ.mul (hπ'.1.comp (measurable_id.prodMk measurable_const))
  have hξ0_m : Measurable[mT] (fun t₀ ↦ (τ t₀).σ₀ * π t₀ 0) :=
    hτ.measurable_σ₀.mul (hπ'.1.comp (measurable_id.prodMk measurable_const))
  have hξ_sm : StronglyMeasurable[mfFullFiltration mT ℱ 0]
      (fun p : T × Ω ↦ (τ p.1).σ * π p.1 0) := by
    rw [mfFullFiltration_apply]
    exact (hξ_m.comp (@measurable_fst T Ω mT (ℱ 0))).stronglyMeasurable
  have hξ0_sm : StronglyMeasurable[mfFullFiltration mT ℱ 0]
      (fun p : T × Ω ↦ (τ p.1).σ₀ * π p.1 0) := by
    rw [mfFullFiltration_apply]
    exact (hξ0_m.comp (@measurable_fst T Ω mT (ℱ 0))).stronglyMeasurable
  have hItoW := hW_lift.localItoIntegral_const_indist
    (((measurePreserving_snd (μ := 𝕋) (ν := P)).quasiMeasurePreserving.ae
      (hdrv.ae_continuous false)).mono fun x hx ↦ by simpa only [mfLiftProcess_apply] using hx)
    hξ_sm
  have hItoW0 := hW0_lift.localItoIntegral_const_indist
    (((measurePreserving_snd (μ := 𝕋) (ν := P)).quasiMeasurePreserving.ae
      (hdrv.ae_continuous true)).mono fun x hx ↦ by simpa only [mfLiftProcess_apply] using hx)
    hξ0_sm
  let driftCoeff : T → ℝ := fun t₀ ↦ (τ t₀).r + π t₀ 0 * ((τ t₀).κ - (τ t₀).r) -
    (1 / 2 : ℝ) * ((τ t₀).σ ^ 2 + (τ t₀).σ₀ ^ 2) * (π t₀ 0) ^ 2
  let L_jump : T × (Ec × Ei) → ℝ := fun q ↦
    Real.log (1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2)
  let B_t : Set (ℝ≥0 × (Ec × Ei)) := Set.Ioc 0 t ×ˢ Set.univ
  have hBt_m : MeasurableSet B_t := measurableSet_Ioc.prod MeasurableSet.univ
  have hlog_ae : (fun p : T × Ω ↦
        Real.log (mfWealth 𝕋 hW hW0 N τ (mfSignalDrivenLift T Ω π) t p)) =ᵐ[𝕋.prod P]
      fun p : T × Ω ↦ Real.log (τ p.1).x₀ + driftCoeff p.1 * (t : ℝ) +
        ((τ p.1).σ * π p.1 0) * B false t p.2 + ((τ p.1).σ₀ * π p.1 0) * B true t p.2 +
        ∫ q in B_t, L_jump (p.1, q.2) ∂(N p.2) := by
    filter_upwards [hItoW, hItoW0, hW_lift.eval_zero_ae_eq_zero,
      hW0_lift.eval_zero_ae_eq_zero] with p hpW hpW0 hpW_z hpW0_z
    rw [mfWealth_def]
    have hx0 : 0 < (τ p.1).x₀ := (τ p.1).x₀_pos
    have hseW := hW_lift.stochasticExp_pos
      (fun s p' ↦ (τ p'.1).σ * mfSignalDrivenLift T Ω π ((s, p'), 0)) t p
    have hseW0 := hW0_lift.stochasticExp_pos
      (fun s p' ↦ (τ p'.1).σ₀ * mfSignalDrivenLift T Ω π ((s, p'), 0)) t p
    rw [Real.log_mul (mul_pos (mul_pos (mul_pos hx0 (Real.exp_pos _)) hseW) hseW0).ne'
        (Real.exp_pos _).ne',
      Real.log_mul (mul_pos (mul_pos hx0 (Real.exp_pos _)) hseW).ne' hseW0.ne',
      Real.log_mul (mul_pos hx0 (Real.exp_pos _)).ne' hseW.ne',
      Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    have hd : (∫ s in Set.Ioc 0 t, ((τ p.1).r + mfSignalDrivenLift T Ω π ((s, p), 0) *
          ((τ p.1).κ - (τ p.1).r)) ∂nnvolume) =
        ((τ p.1).r + π p.1 0 * ((τ p.1).κ - (τ p.1).r)) * (t : ℝ) := by
      simp [Measure.real_def, nnvolume_Ioc, mul_comm]
    have hsw : Real.log (hW_lift.stochasticExp
        (fun s p' ↦ (τ p'.1).σ * mfSignalDrivenLift T Ω π ((s, p'), 0)) t p) =
        ((τ p.1).σ * π p.1 0) * B false t p.2 -
          (1 / 2 : ℝ) * ((τ p.1).σ * π p.1 0) ^ 2 * (t : ℝ) := by
      simp only [mfSignalDrivenLift_apply]
      rw [hW_lift.stochasticExp_apply, Real.log_exp, hpW t,
        show itoQuadVar (fun _ (p' : T × Ω) ↦ (τ p'.1).σ * π p'.1 0) t p =
          ((τ p.1).σ * π p.1 0) ^ 2 * (t : ℝ) by
          rw [itoQuadVar_apply, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
            tsub_zero, ENNReal.coe_toReal, mul_comm], hpW_z]
      simp only [mfLiftProcess_apply, sub_zero]; ring
    have hsw0 : Real.log (hW0_lift.stochasticExp
        (fun s p' ↦ (τ p'.1).σ₀ * mfSignalDrivenLift T Ω π ((s, p'), 0)) t p) =
        ((τ p.1).σ₀ * π p.1 0) * B true t p.2 -
          (1 / 2 : ℝ) * ((τ p.1).σ₀ * π p.1 0) ^ 2 * (t : ℝ) := by
      simp only [mfSignalDrivenLift_apply]
      rw [hW0_lift.stochasticExp_apply, Real.log_exp, hpW0 t,
        show itoQuadVar (fun _ (p' : T × Ω) ↦ (τ p'.1).σ₀ * π p'.1 0) t p =
          ((τ p.1).σ₀ * π p.1 0) ^ 2 * (t : ℝ) by
          rw [itoQuadVar_apply, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
            tsub_zero, ENNReal.coe_toReal, mul_comm], hpW0_z]
      simp only [mfLiftProcess_apply, sub_zero]; ring
    rw [hd, hsw, hsw0]; simp only [mfSignalDrivenLift_apply]; dsimp [driftCoeff, L_jump, B_t]; ring
  -- 3. Integrability of all 5 pieces.
  have h_bdd_T : ∀ᵐ t₀ ∂𝕋, |driftCoeff t₀| ≤ M_p + c₀⁻¹ * (2 * M_p) +
      (1 / 2 : ℝ) * (M_p ^ 2 + M_p ^ 2) * (c₀⁻¹) ^ 2 ∧
      |(τ t₀).σ * π t₀ 0| ≤ M_p * c₀⁻¹ ∧ |(τ t₀).σ₀ * π t₀ 0| ≤ M_p * c₀⁻¹ := by
    filter_upwards [hM_p, hπ_bdd] with t₀ hM hπt
    have hr : |(τ t₀).r| ≤ M_p := by
      linarith [abs_nonneg (τ t₀).κ, (τ t₀).σ_nonneg, (τ t₀).σ₀_nonneg, (τ t₀).α_pos]
    have hκ : |(τ t₀).κ| ≤ M_p := by
      linarith [abs_nonneg (τ t₀).r, (τ t₀).σ_nonneg, (τ t₀).σ₀_nonneg, (τ t₀).α_pos]
    have hσ : (τ t₀).σ ≤ M_p := by
      linarith [abs_nonneg (τ t₀).r, abs_nonneg (τ t₀).κ, (τ t₀).σ₀_nonneg, (τ t₀).α_pos]
    have hσ₀ : (τ t₀).σ₀ ≤ M_p := by
      linarith [abs_nonneg (τ t₀).r, abs_nonneg (τ t₀).κ, (τ t₀).σ_nonneg, (τ t₀).α_pos]
    have hM0 : 0 ≤ M_p := hr.trans' (abs_nonneg _)
    have hπ0 := hπt 0
    refine ⟨?_, by rw [abs_mul, abs_of_nonneg (τ t₀).σ_nonneg]
                   exact mul_le_mul hσ hπ0 (abs_nonneg _) hM0,
      by rw [abs_mul, abs_of_nonneg (τ t₀).σ₀_nonneg]
         exact mul_le_mul hσ₀ hπ0 (abs_nonneg _) hM0⟩
    have hκr : |(τ t₀).κ - (τ t₀).r| ≤ 2 * M_p := (abs_sub _ _).trans (by linarith)
    have hsq_π : |π t₀ 0| ^ 2 ≤ (c₀⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hπ0 2
    have hsq_σ : (τ t₀).σ ^ 2 + (τ t₀).σ₀ ^ 2 ≤ M_p ^ 2 + M_p ^ 2 :=
      add_le_add (pow_le_pow_left₀ (τ t₀).σ_nonneg hσ 2)
        (pow_le_pow_left₀ (τ t₀).σ₀_nonneg hσ₀ 2)
    have h1 : |driftCoeff t₀| ≤ |(τ t₀).r| + |π t₀ 0| * |(τ t₀).κ - (τ t₀).r| +
        (1 / 2 : ℝ) * ((τ t₀).σ ^ 2 + (τ t₀).σ₀ ^ 2) * |π t₀ 0| ^ 2 := by
      dsimp [driftCoeff]
      calc |(τ t₀).r + π t₀ 0 * ((τ t₀).κ - (τ t₀).r) -
            (1 / 2 : ℝ) * ((τ t₀).σ ^ 2 + (τ t₀).σ₀ ^ 2) * (π t₀ 0) ^ 2|
        _ ≤ |(τ t₀).r + π t₀ 0 * ((τ t₀).κ - (τ t₀).r)| +
            |(1 / 2 : ℝ) * ((τ t₀).σ ^ 2 + (τ t₀).σ₀ ^ 2) * (π t₀ 0) ^ 2| := abs_sub _ _
        _ ≤ _ := by
          have ha1 := abs_add_le (τ t₀).r (π t₀ 0 * ((τ t₀).κ - (τ t₀).r))
          rw [abs_mul] at ha1
          rw [abs_mul, abs_mul, abs_pow,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (τ t₀).σ ^ 2 + (τ t₀).σ₀ ^ 2)]
          linarith [ha1]
    nlinarith [abs_nonneg (π t₀ 0), abs_nonneg ((τ t₀).κ - (τ t₀).r)]
  have hint_drift_T : Integrable (fun t₀ ↦ driftCoeff t₀ * (t : ℝ)) 𝕋 := by
    refine Integrable.of_bound
      ((hτ.measurable_r.add ((hπ'.1.comp (measurable_id.prodMk measurable_const)).mul
        (hτ.measurable_κ.sub hτ.measurable_r))).sub
        ((measurable_const.mul
          ((hτ.measurable_σ.pow_const 2).add (hτ.measurable_σ₀.pow_const 2))).mul
          ((hπ'.1.comp (measurable_id.prodMk measurable_const)).pow_const 2))
        |>.mul measurable_const).aestronglyMeasurable
      ((M_p + c₀⁻¹ * (2 * M_p) + (1 / 2 : ℝ) * (M_p ^ 2 + M_p ^ 2) * (c₀⁻¹) ^ 2) * (t : ℝ)) ?_
    filter_upwards [h_bdd_T] with t₀ ht₀
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg t)]
    exact mul_le_mul_of_nonneg_right ht₀.1 (NNReal.coe_nonneg t)
  have hint_ξ_T : Integrable (fun t₀ ↦ (τ t₀).σ * π t₀ 0) 𝕋 :=
    Integrable.of_bound hξ_m.aestronglyMeasurable (M_p * c₀⁻¹)
      (h_bdd_T.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h.2.1)
  have hint_ξ0_T : Integrable (fun t₀ ↦ (τ t₀).σ₀ * π t₀ 0) 𝕋 :=
    Integrable.of_bound hξ0_m.aestronglyMeasurable (M_p * c₀⁻¹)
      (h_bdd_T.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h.2.2)
  have hint_B (k : Bool) : Integrable (B k t) P := by
    have hlaw := (hdrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).hasLaw_eval t
    have hid : Integrable (id : ℝ → ℝ) (P.map (B k t)) := by
      rw [hlaw.map_eq]; exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
    exact (integrable_map_measure aestronglyMeasurable_id hlaw.aemeasurable).mp hid
  have hint_B0_mean : ∫ ω, B false t ω ∂P = 0 := by
    rw [← integral_id_gaussianReal (μ := 0) (v := t)]
    exact ((hdrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false).hasLaw_eval t
      |>.integral_eq)
  -- Integrability of `L_jump` under `𝕋.prod ν` and `𝕋.prod (νc.prod νi)`.
  have hL_m : Measurable L_jump :=
    Real.measurable_log.comp (measurable_const.add
      ((hπ'.1.comp (measurable_fst.prodMk hτ.measurable_ζ)).mul hτ.measurable_η))
  obtain ⟨c_low, hc_low_pos, hc_low_all⟩ :=
    mf_jump_return_lower_bound ℱ T_hor τ hτ.measurable_η hτ.measurable_ζ hadm
      haFin hbFin haInf hbInf
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hc_low_ae := hc_low_all (mfSignalDrivenLift T Ω π)
    (hπ.isAdmissibleMFStrategy_lift ℱ T_hor) 0 (zero_le : (0 : ℝ≥0) ≤ T_hor) ω₀
  have hη_pos_int : Integrable (fun q : T × (Ec × Ei) ↦ max 0 ((τ q.1).η q.2)) (𝕋.prod ν) := by
    by_cases hfin : HasFiniteMeasureSupport 𝕋
    · obtain ⟨S, hS, hS_mom⟩ := hadm'.2.2.2.2.2.1 hfin
      have h_slice : ∀ᵐ t₀ ∂𝕋, Integrable (fun e ↦ max 0 ((τ t₀).η e)) ν := by
        filter_upwards [ae_iff.mpr hS, hadm'.1] with t₀ htS hnn_t
        have h1 : Integrable (fun e ↦ 1 + (τ t₀).η e) ν := by
          simpa using hS_mom t₀ htS 1 zero_lt_one
        refine h1.mono' (measurable_const.max (τ t₀).η_meas).aestronglyMeasurable ?_
        have h_ge : ∀ᵐ e ∂ν, -1 ≤ (τ t₀).η e := by
          rw [ae_iff]; simpa only [not_le] using (nonnegJumpCond_iff ν (τ t₀).η).mp hnn_t
        filter_upwards [h_ge] with e he1
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le (by linarith) (by linarith)
      let B_S : ℝ := ∑ t₀ ∈ S, ∫ e, max 0 ((τ t₀).η e) ∂ν
      rw [show (fun q : T × (Ec × Ei) ↦ max 0 ((τ q.1).η q.2)) =
            fun q ↦ max 0 (Function.uncurry (fun t ↦ (τ t).η) q) from rfl,
        integrable_prod_iff (measurable_const.max hτ.measurable_η).aestronglyMeasurable]
      refine ⟨h_slice, Integrable.of_bound
        ((measurable_const.max hτ.measurable_η).stronglyMeasurable.norm.integral_prod_right'
          |>.aestronglyMeasurable) B_S ?_⟩
      filter_upwards [ae_iff.mpr hS] with t₀ htS
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      change (∫ e, ‖max 0 ((τ t₀).η e)‖ ∂ν) ≤ B_S
      have heq : (∫ e, ‖max 0 ((τ t₀).η e)‖ ∂ν) = ∫ e, max 0 ((τ t₀).η e) ∂ν :=
        integral_congr_ae (ae_of_all _ fun e ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)])
      rw [heq]; exact Finset.single_le_sum
        (fun u _ ↦ integral_nonneg_of_ae (ae_of_all _ fun e ↦ le_max_left (0 : ℝ) ((τ u).η e))) htS
    · obtain ⟨M_η, hM_η⟩ := hadm'.2.2.2.2.2.2 hfin
      refine Integrable.of_bound (measurable_const.max hτ.measurable_η).aestronglyMeasurable
        (max 0 M_η) ?_
      filter_upwards [hM_η] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le_max_left 0 hq
  have hL_int_ν : Integrable L_jump (𝕋.prod ν) := by
    have hdom : Integrable (fun q : T × (Ec × Ei) ↦
        |Real.log c_low| + c₀⁻¹ * (1 + max 0 ((τ q.1).η q.2))) (𝕋.prod ν) :=
      (integrable_const _).add (((integrable_const 1).add hη_pos_int).const_mul c₀⁻¹)
    refine hdom.mono' hL_m.aestronglyMeasurable ?_
    have hη_ge : ∀ᵐ q ∂(𝕋.prod ν), -1 ≤ (τ q.1).η q.2 := by
      have hm_le : MeasurableSet {q : T × (Ec × Ei) | -1 ≤ (τ q.1).η q.2} :=
        measurableSet_le measurable_const hτ.measurable_η
      rw [Measure.ae_prod_iff_ae_ae hm_le]
      exact hadm'.1.mono fun t₀ ht₀ ↦ by
        rw [ae_iff]; simpa only [not_le] using (nonnegJumpCond_iff ν (τ t₀).η).mp ht₀
    have hπ_prod : ∀ᵐ q ∂(𝕋.prod ν), |π q.1 ((τ q.1).ζ q.2)| ≤ c₀⁻¹ := by
      have hm_π : MeasurableSet {q : T × (Ec × Ei) | |π q.1 ((τ q.1).ζ q.2)| ≤ c₀⁻¹} :=
        measurableSet_le
          (continuous_abs.measurable.comp (hπ'.1.comp (measurable_fst.prodMk hτ.measurable_ζ)))
          measurable_const
      rw [Measure.ae_prod_iff_ae_ae hm_π]
      exact hπ_bdd.mono fun t₀ ht₀ ↦ ae_of_all _ fun e ↦ ht₀ ((τ t₀).ζ e)
    filter_upwards [hc_low_ae, hη_ge, hπ_prod] with q hlow _ hπq
    have hlow' : c_low ≤ 1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2 := by
      simpa only [mfSignalDrivenLift_apply] using hlow
    have h1_pos : 0 < 1 + π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2 := hc_low_pos.trans_le hlow'
    have hlog_lb : Real.log c_low ≤ L_jump q := Real.log_le_log hc_low_pos hlow'
    have hlog_ub : L_jump q ≤ c₀⁻¹ * (1 + max 0 ((τ q.1).η q.2)) := by
      have hle : L_jump q ≤ π q.1 ((τ q.1).ζ q.2) * (τ q.1).η q.2 := by
        simpa [L_jump] using Real.log_le_sub_one_of_pos h1_pos
      have habs_η : |(τ q.1).η q.2| ≤ 1 + max 0 ((τ q.1).η q.2) := by
        rw [abs_le]; constructor <;> linarith [le_max_left (0 : ℝ) ((τ q.1).η q.2),
          le_max_right (0 : ℝ) ((τ q.1).η q.2)]
      calc L_jump q ≤ |π q.1 ((τ q.1).ζ q.2)| * |(τ q.1).η q.2| :=
            hle.trans (by rw [← abs_mul]; exact le_abs_self _)
        _ ≤ c₀⁻¹ * (1 + max 0 ((τ q.1).η q.2)) :=
            mul_le_mul hπq habs_η (abs_nonneg _) (inv_nonneg.mpr hc₀_pos.le)
    rw [Real.norm_eq_abs, abs_le]
    have hnn : 0 ≤ c₀⁻¹ * (1 + max 0 ((τ q.1).η q.2)) :=
      mul_nonneg (inv_nonneg.mpr hc₀_pos.le) (by linarith [le_max_left (0 : ℝ) ((τ q.1).η q.2)])
    refine ⟨by linarith [neg_abs_le (Real.log c_low)], by linarith [abs_nonneg (Real.log c_low)]⟩
  have hL_int_prod : Integrable L_jump (𝕋.prod (νc.prod νi)) := by
    have hsm : 𝕋.prod ν = (lam : ℝ≥0∞) • 𝕋.prod (νc.prod νi) := by
      simp [ν, Measure.prod_smul_right]
    rw [hsm] at hL_int_ν
    exact (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hlam.ne') ENNReal.coe_ne_top).mp
      hL_int_ν
  -- Integrability of the jump integral term `J_jump(t₀, ω) = ∫ q in B_t, L_jump (t₀, q.2) ∂(N ω)`.
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
    isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  let J_jump : T × Ω → ℝ := fun p ↦ ∫ q in B_t, L_jump (p.1, q.2) ∂(N p.2)
  have hBt_fin : ∀ᵐ ω ∂P, N ω B_t < ∞ := by
    refine hN.ae_lt_top hBt_m ?_
    rw [Measure.prod_prod, nnvolume_Ioc, tsub_zero]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν _)
  have hJ_int : Integrable J_jump (𝕋.prod P) := by
    have h_aesm : AEStronglyMeasurable J_jump (𝕋.prod P) := by
      have hsm_fn : StronglyMeasurable
          (Function.uncurry fun (p : T × Ω) (q : ℝ≥0 × (Ec × Ei)) ↦ L_jump (p.1, q.2)) :=
        (hL_m.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))).stronglyMeasurable
      refine hsm_fn.aestronglyMeasurable_integral_measure
        (μ := fun p : T × Ω ↦ (N p.2).restrict B_t) (ν := 𝕋.prod P)
        ((measurable_restrict_set_mf hBt_m).comp (hN.measurable.comp measurable_snd)) ?_
      filter_upwards [(measurePreserving_snd (μ := 𝕋) (ν := P)).quasiMeasurePreserving.ae hBt_fin]
        with p hp
      simpa [Measure.restrict_apply_univ] using hp.ne
    rw [integrable_prod_iff h_aesm]
    have hL_slice : ∀ᵐ t₀ ∂𝕋, Integrable (fun e ↦ L_jump (t₀, e)) ν :=
      (integrable_prod_iff hL_int_ν.aestronglyMeasurable).mp hL_int_ν |>.1
    have hJ_slice : ∀ᵐ t₀ ∂𝕋, Integrable (fun ω ↦ J_jump (t₀, ω)) P ∧
        ∫ ω, ‖J_jump (t₀, ω)‖ ∂P ≤ (t : ℝ) * ∫ e, |L_jump (t₀, e)| ∂ν := by
      filter_upwards [hL_slice] with t₀ ht₀
      have h_ind_t : Integrable (B_t.indicator (fun q : ℝ≥0 × (Ec × Ei) ↦ L_jump (t₀, q.2)))
          (nnvolume.prod ν) := by
        rw [integrable_indicator_iff hBt_m]; dsimp only [IntegrableOn, B_t]
        rw [← Measure.prod_restrict, Measure.restrict_univ]; exact ht₀.comp_snd _
      have h_ind_abs : Integrable (B_t.indicator (fun q : ℝ≥0 × (Ec × Ei) ↦ |L_jump (t₀, q.2)|))
          (nnvolume.prod ν) := by
        rw [integrable_indicator_iff hBt_m]; dsimp only [IntegrableOn, B_t]
        rw [← Measure.prod_restrict, Measure.restrict_univ]; exact ht₀.abs.comp_snd _
      have hm_t : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ L_jump (t₀, q.2)) :=
        hL_m.comp (measurable_const.prodMk measurable_snd)
      have hm_t_abs : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ |L_jump (t₀, q.2)|) :=
        continuous_abs.measurable.comp hm_t
      have hint_t : Integrable (fun ω ↦ J_jump (t₀, ω)) P := by
        simpa only [J_jump, integral_indicator hBt_m] using
          hN.integrable_integral (hm_t.indicator hBt_m) h_ind_t
      refine ⟨hint_t, ?_⟩
      have hle : ∀ ω, ‖J_jump (t₀, ω)‖ ≤ ∫ q in B_t, |L_jump (t₀, q.2)| ∂(N ω) := fun ω ↦ by
        calc ‖J_jump (t₀, ω)‖ ≤ ∫ q in B_t, ‖L_jump (t₀, q.2)‖ ∂(N ω) :=
              norm_integral_le_integral_norm _
          _ = ∫ q in B_t, |L_jump (t₀, q.2)| ∂(N ω) := by simp_rw [Real.norm_eq_abs]
      have hint_abs := hN.integrable_integral (hm_t_abs.indicator hBt_m) h_ind_abs
      have heq_camp := hN.integral_integral_eq (hm_t_abs.indicator hBt_m) h_ind_abs
      simp only [integral_indicator hBt_m] at hint_abs heq_camp
      calc ∫ ω, ‖J_jump (t₀, ω)‖ ∂P ≤ ∫ ω, (∫ q in B_t, |L_jump (t₀, q.2)| ∂(N ω)) ∂P :=
            integral_mono hint_t.norm hint_abs hle
        _ = ∫ q in B_t, |L_jump (t₀, q.2)| ∂(nnvolume.prod ν) := heq_camp
        _ = (t : ℝ) * ∫ e, |L_jump (t₀, e)| ∂ν := by
            dsimp only [B_t]
            rw [← Measure.prod_restrict, Measure.restrict_univ,
              integral_fun_snd (fun e : Ec × Ei ↦ |L_jump (t₀, e)|), Measure.real_def,
              Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, smul_eq_mul]
    refine ⟨hJ_slice.mono fun _ h ↦ h.1, ?_⟩
    have hbound_int : Integrable (fun t₀ ↦ (t : ℝ) * ∫ e, |L_jump (t₀, e)| ∂ν) 𝕋 :=
      ((integrable_prod_iff hL_int_ν.aestronglyMeasurable).mp hL_int_ν |>.2.congr
        (ae_of_all _ fun t₀ ↦ integral_congr_ae (ae_of_all _ fun _ ↦
          Real.norm_eq_abs _))).const_mul _
    refine hbound_int.mono' h_aesm.norm.integral_prod_right' ?_
    filter_upwards [hJ_slice] with t₀ ht₀
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact ht₀.2
  -- 4. Reduce `mAug` to `mRaw` and split `condExp` into the 5 terms.
  let mRaw : MeasurableSpace Ω := 𝒢 T_hor
  let _ : MeasurableSpace Ω := mΩ
  have hmRaw_le : mRaw ≤ mΩ := 𝒢.le T_hor
  have hmRaw_snd : mRaw.comap (Prod.snd : T × Ω → Ω) ≤ mT.prod mΩ :=
    (MeasurableSpace.comap_mono hmRaw_le).trans measurable_snd.comap_le
  have hint_log : Integrable (fun p : T × Ω ↦
      Real.log (mfWealth 𝕋 hW hW0 N τ (mfSignalDrivenLift T Ω π) t p)) (𝕋.prod P) := by
    have hsum : Integrable (fun p : T × Ω ↦ Real.log (τ p.1).x₀ + driftCoeff p.1 * (t : ℝ) +
        ((τ p.1).σ * π p.1 0) * B false t p.2 + ((τ p.1).σ₀ * π p.1 0) * B true t p.2 +
        J_jump p) (𝕋.prod P) :=
      ((((hadm'.2.2.2.1.2.comp_fst P).add (hint_drift_T.comp_fst P)).add
        (hint_ξ_T.mul_prod (hint_B false))).add (hint_ξ0_T.mul_prod (hint_B true))).add hJ_int
    exact hsum.congr hlog_ae.symm
  suffices hcond :
      (𝕋.prod P)[fun p ↦ Real.log (mfWealth 𝕋 hW hW0 N τ (mfSignalDrivenLift T Ω π) t p) |
        mRaw.comap (Prod.snd : T × Ω → Ω)] =ᵐ[𝕋.prod P]
      fun p : T × Ω ↦ (∫ t₀, Real.log (τ t₀).x₀ ∂𝕋) + mfMeanDrift 𝕋 τ π * (t : ℝ) +
        mfMeanCommonVol 𝕋 τ π * B true t p.2 +
        ∫ r in Set.Ioc 0 t ×ˢ Set.univ, Real.log (mfMeanJump 𝕋 νi τ π r.2)
          ∂(mfCommonPoisson N p.2) by
    filter_upwards [condExp_ambientNullAugmentation_comap_snd 𝒢 T_hor hint_log, hcond]
      with p haug hc
    rw [mfCondGeomMeanWealth_def, mfGeometricMeanWealth_def, mfMeanX0_def]
    rw [show mfCommonFiltration P (B true) N hW0_adap hN_adap T_hor =
        𝒢.ambientNullAugmentation P T_hor by rw [mfCommonFiltration_def]]
    rw [haug, hc, ← Real.exp_add]; congr 1; ring
  -- Evaluate conditional expectations of the first 4 terms.
  have hterm1 : (𝕋.prod P)[fun p : T × Ω ↦ Real.log (τ p.1).x₀ |
        mRaw.comap (Prod.snd : T × Ω → Ω)] =ᵐ[𝕋.prod P]
      fun _ ↦ ∫ t₀, Real.log (τ t₀).x₀ ∂𝕋 := by
    have h := condExp_product_factor_of_indep (T := T) (Ω := Ω) (𝕋 := 𝕋) (P := P) hmRaw_le
      hadm'.2.2.2.1.2 (integrable_const (1 : ℝ))
    simpa [condExp_const hmRaw_le (1 : ℝ)] using h
  have hterm2 : (𝕋.prod P)[fun p : T × Ω ↦ driftCoeff p.1 * (t : ℝ) |
        mRaw.comap (Prod.snd : T × Ω → Ω)] =ᵐ[𝕋.prod P]
      fun _ ↦ mfMeanDrift 𝕋 τ π * (t : ℝ) := by
    have h := condExp_product_factor_of_indep (T := T) (Ω := Ω) (𝕋 := 𝕋) (P := P) hmRaw_le
      hint_drift_T (integrable_const (1 : ℝ))
    dsimp only [driftCoeff] at h ⊢
    simpa [condExp_const hmRaw_le (1 : ℝ), mfMeanDrift_def, integral_mul_const] using h
  have hterm3 : (𝕋.prod P)[fun p : T × Ω ↦ ((τ p.1).σ * π p.1 0) * B false t p.2 |
      mRaw.comap (Prod.snd : T × Ω → Ω)] =ᵐ[𝕋.prod P] fun _ ↦ (0 : ℝ) := by
    have h := condExp_product_factor_of_indep (T := T) (Ω := Ω) (𝕋 := 𝕋) (P := P) hmRaw_le
      hint_ξ_T (hint_B false)
    have hB_ind : Indep (MeasurableSpace.comap (B false t) inferInstance) mRaw P := by
      let B' : Bool → Ω → ℝ≥0 → ℝ := fun k ω s ↦ B k s ω
      have h0_indep := hdrv.isFilteredIndepPreBrownian.isIndepPreBrownian_shiftedBrownian
        hdrv.ae_continuous (isStoppingTime_const ℱ (0 : ℝ≥0))
        (ae_of_all _ fun _ ↦ WithTop.coe_ne_top)
      have hB01 : IndepFun (B' false) (B' true) P :=
        (h0_indep.iIndepFun.indepFun (by decide : (false : Bool) ≠ true)).congr
          (by filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0
              ext s; dsimp only [B']; rw [shiftedBrownian_const, add_zero, h0, sub_zero])
          (by filter_upwards [hW0.eval_zero_ae_eq_zero] with ω h0
              ext s; dsimp only [B']; rw [shiftedBrownian_const, add_zero, h0, sub_zero])
      have hB_pair : IndepFun (B' false) (fun ω ↦ (B' true ω, N ω)) P := by
        have hBm (k : Bool) : Measurable (B' k) :=
          Measurable.of_eval fun s ↦
            (hdrv.isFilteredIndepPreBrownian.2.2.1 k s).mono (ℱ.le s) le_rfl
        have hBN := hdrv.indepFun_BN
        rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A R hA hR
        let Rect : Set (Set ((ℝ≥0 → ℝ) × Measure (ℝ≥0 × (Ec × Ei)))) :=
          Set.image2 (· ×ˢ ·) {C | MeasurableSet C} {D | MeasurableSet D}
        have hpair_m : Measurable (fun ω ↦ (B' true ω, N ω)) := (hBm true).prodMk hN.measurable
        have heq : (P.restrict (B' false ⁻¹' A)).map (fun ω ↦ (B' true ω, N ω)) =
            P (B' false ⁻¹' A) • P.map (fun ω ↦ (B' true ω, N ω)) :=
          ext_of_generate_finite Rect generateFrom_prod.symm isPiSystem_prod
            (by
              rintro _ ⟨C, hC, D, hD, rfl⟩
              simp only [Measure.map_apply hpair_m (hC.prod hD),
                Measure.restrict_apply (hpair_m (hC.prod hD)),
                smul_apply, smul_eq_mul, Set.inter_comm _ (B' false ⁻¹' A)]
              have heq1 : B' false ⁻¹' A ∩ (fun ω ↦ (B' true ω, N ω)) ⁻¹' (C ×ˢ D) =
                  (fun ω k s ↦ B k s ω) ⁻¹'
                    ((fun f : Bool → ℝ≥0 → ℝ ↦ f false) ⁻¹' A ∩
                      (fun f : Bool → ℝ≥0 → ℝ ↦ f true) ⁻¹' C) ∩ N ⁻¹' D := by
                ext ω; simp [B', and_assoc]
              have heq2 : (fun ω ↦ (B' true ω, N ω)) ⁻¹' (C ×ˢ D) =
                  (fun ω k s ↦ B k s ω) ⁻¹' ((fun f : Bool → ℝ≥0 → ℝ ↦ f true) ⁻¹' C) ∩
                    N ⁻¹' D := by
                ext ω; simp [B']
              rw [heq1, heq2,
                hBN.measure_inter_preimage_eq_mul _ _
                  ((measurable_pi_apply (X := fun _ : Bool ↦ ℝ≥0 → ℝ) false hA).inter
                    (measurable_pi_apply (X := fun _ : Bool ↦ ℝ≥0 → ℝ) true hC)) hD,
                hBN.measure_inter_preimage_eq_mul _ _
                  (measurable_pi_apply (X := fun _ : Bool ↦ ℝ≥0 → ℝ) true hC) hD]
              change P (B' false ⁻¹' A ∩ B' true ⁻¹' C) * P (N ⁻¹' D) =
                P (B' false ⁻¹' A) * (P (B' true ⁻¹' C) * P (N ⁻¹' D))
              rw [hB01.measure_inter_preimage_eq_mul A C hA hC, mul_assoc])
            (by simp [Measure.map_apply hpair_m MeasurableSet.univ, smul_apply])
        simpa only [Measure.map_apply hpair_m hR, Measure.restrict_apply (hpair_m hR), smul_apply,
          smul_eq_mul, Set.inter_comm] using congrArg (fun m ↦ m R) heq
      have hmRaw_le_pair :
          mRaw ≤ MeasurableSpace.comap (fun ω ↦ (B' true ω, N ω)) inferInstance := by
        dsimp only [mRaw, 𝒢]
        rw [mfCommonFiltrationRaw_apply]
        refine sup_le (iSup₂_le fun s _ ↦ ?_) (iSup₂_le fun s _ ↦ iSup₂_le fun A hA ↦ ?_)
        · exact (((measurable_pi_apply (X := fun _ : ℝ≥0 ↦ ℝ) s).comp measurable_fst).comp
            (comap_measurable (fun ω ↦ (B' true ω, N ω)))).comap_le
        · have heq : (fun ω ↦ mfCommonPoisson N ω (Set.Ioc 0 s ×ˢ A)) =
              fun ω ↦ N ω (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ)) := by
            ext ω; rw [mfCommonPoisson_apply N ω (measurableSet_Ioc.prod hA)]
            congr 1; ext q; simp
          rw [heq]
          exact (((Measure.measurable_coe (s := Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
            (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))).comp measurable_snd).comp
            (comap_measurable (fun ω ↦ (B' true ω, N ω)))).comap_le
      exact indep_of_indep_of_le_left (indep_of_indep_of_le_right
        ((IndepFun_iff_Indep _ _ P).mp hB_pair) hmRaw_le_pair)
        ((measurable_pi_apply (X := fun _ : ℝ≥0 ↦ ℝ) t).comp (comap_measurable (B' false))).comap_le
    have hce_B0 : P[B false t | mRaw] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      have hce := condExp_indep_eq ((hW.adapted t).mono (ℱ.le t) le_rfl).comap_le hmRaw_le
        (comap_measurable (B false t)).stronglyMeasurable hB_ind
      filter_upwards [hce] with ω hω; rw [hω, hint_B0_mean]
    filter_upwards [h, (measurePreserving_snd (μ := 𝕋) (ν := P)).quasiMeasurePreserving.ae hce_B0]
      with p hp h0; rw [hp, h0, mul_zero]
  have hterm4 : (𝕋.prod P)[fun p : T × Ω ↦ ((τ p.1).σ₀ * π p.1 0) * B true t p.2 |
      mRaw.comap (Prod.snd : T × Ω → Ω)] =ᵐ[𝕋.prod P]
      fun p : T × Ω ↦ mfMeanCommonVol 𝕋 τ π * B true t p.2 := by
    have h := condExp_product_factor_of_indep (T := T) (Ω := Ω) (𝕋 := 𝕋) (P := P) hmRaw_le
      hint_ξ0_T (hint_B true)
    have hm_le_raw : MeasurableSpace.comap (B true t) inferInstance ≤ mRaw := by
      dsimp only [mRaw, 𝒢]
      rw [mfCommonFiltrationRaw_apply]
      exact le_sup_of_le_left (le_iSup₂_of_le t ht le_rfl)
    have hB1_m : StronglyMeasurable[mRaw] (B true t) :=
      (comap_measurable (B true t)).mono hm_le_raw le_rfl |>.stronglyMeasurable
    filter_upwards [h] with p hp
    rw [hp, condExp_of_stronglyMeasurable hmRaw_le hB1_m (hint_B true), mfMeanCommonVol_def]
  -- 5. Evaluate conditional expectation of the Poisson jump integral `J_jump`.
  let Lbar_T : Ec × Ei → ℝ := fun e ↦ ∫ t₀, L_jump (t₀, e) ∂𝕋
  let Lbar_c : Ec → ℝ := fun ec ↦ ∫ ei, Lbar_T (ec, ei) ∂νi
  have hLbar_T_m : Measurable Lbar_T := hL_m.stronglyMeasurable.integral_prod_left'.measurable
  have hLbar_c_m : Measurable Lbar_c := hLbar_T_m.stronglyMeasurable.integral_prod_right'.measurable
  have hLbar_T_int : Integrable Lbar_T (νc.prod νi) := hL_int_prod.integral_prod_right
  have hLbar_c_int : Integrable Lbar_c νc := hLbar_T_int.integral_prod_left
  let πc : ℝ≥0 × (Ec × Ei) → ℝ≥0 × Ec := fun q ↦ (q.1, q.2.1)
  have hπc : Measurable πc := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hLbar_c_ae_eq : ∀ᵐ ec ∂νc, Lbar_c ec = Real.log (mfMeanJump 𝕋 νi τ π ec) := by
    have hmp : MeasurePreserving
        (fun q : Ec × (T × Ei) ↦ (q.2.1, (q.1, q.2.2)))
        (νc.prod (𝕋.prod νi)) (𝕋.prod (νc.prod νi)) :=
      ((measurePreserving_prodAssoc 𝕋 νc νi).comp
        ((Measure.measurePreserving_swap (μ := νc) (ν := 𝕋)).prod (MeasurePreserving.id νi))).comp
        ((measurePreserving_prodAssoc νc 𝕋 νi).symm MeasurableEquiv.prodAssoc)
    have hswap : Integrable (fun q : Ec × (T × Ei) ↦ L_jump (q.2.1, (q.1, q.2.2)))
        (νc.prod (𝕋.prod νi)) := hmp.integrable_comp_of_integrable hL_int_prod
    filter_upwards [hswap.prod_right_ae] with ec hec
    dsimp [Lbar_c, Lbar_T]; rw [mfMeanJump_def, Real.log_exp]
    exact (integral_prod_symm (fun q : T × Ei ↦ L_jump (q.1, (ec, q.2))) hec).symm
  -- Measurability of `ω ↦ ∫ r in Ioc 0 t ×ˢ univ, Lbar_c r.2 ∂(mfCommonPoisson N ω)` in `mRaw`.
  let mW0 : MeasurableSpace Ω :=
    ⨆ s ∈ Set.Iic T_hor, MeasurableSpace.comap (B true s) inferInstance
  let mNc : MeasurableSpace Ω := ⨆ s ∈ Set.Iic T_hor, ⨆ (A : Set Ec) (_ : MeasurableSet A),
    MeasurableSpace.comap (fun ω ↦ mfCommonPoisson N ω (Set.Ioc 0 s ×ˢ A)) inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hmRaw_eq_sup : mRaw = mW0 ⊔ mNc := by
    dsimp only [mRaw, 𝒢]; rw [mfCommonFiltrationRaw_apply]
  have hmW0_le : mW0 ≤ mΩ := iSup₂_le fun s _ ↦ ((hW0_adap s).mono (ℱ.le s) le_rfl).comap_le
  have hmNc_le : mNc ≤ mΩ := iSup₂_le fun s _ ↦ iSup₂_le fun A hA ↦ by
    have heq : (fun ω ↦ mfCommonPoisson N ω (Set.Ioc 0 s ×ˢ A)) =
        fun ω ↦ N ω (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ)) := by
      ext ω; rw [mfCommonPoisson_apply N ω (measurableSet_Ioc.prod hA)]; congr 1; ext q; simp
    rw [heq]; exact ((hN_adap s A hA).mono (ℱ.le s) le_rfl).comap_le
  let B_tc : Set (ℝ≥0 × Ec) := Set.Ioc 0 t ×ˢ Set.univ
  have hBtc_m : MeasurableSet B_tc := measurableSet_Ioc.prod MeasurableSet.univ
  have hBt_pre : πc ⁻¹' B_tc = B_t := by ext q; simp [πc, B_tc, B_t]
  have hN_Btc_fin : ∀ᵐ ω ∂P, mfCommonPoisson N ω B_tc < ∞ := by
    filter_upwards [hBt_fin] with ω hω
    rwa [mfCommonPoisson_apply N ω hBtc_m, hBt_pre]
  let M_cut : Ω → Measure (ℝ≥0 × Ec) := fun ω ↦
    if mfCommonPoisson N ω B_tc < ∞ then (mfCommonPoisson N ω).restrict B_tc else 0
  have hM_cut_meas : Measurable[mNc] M_cut := by
    let C : Set (Set (ℝ≥0 × Ec)) :=
      Set.image2 (· ×ˢ ·) (Set.range Set.Iic) {A : Set Ec | MeasurableSet A}
    have hC_pi : IsPiSystem C := by
      rintro _ ⟨_, ⟨s1, rfl⟩, A1, hA1, rfl⟩ _ ⟨_, ⟨s2, rfl⟩, A2, hA2, rfl⟩ _
      exact ⟨Set.Iic (min s1 s2), ⟨min s1 s2, rfl⟩, A1 ∩ A2, hA1.inter hA2, by
        rw [← Set.Iic_inter_Iic, Set.prod_inter_prod]⟩
    have hC_gen :
        (inferInstance : MeasurableSpace (ℝ≥0 × Ec)) = MeasurableSpace.generateFrom C := by
      have h1 : (inferInstance : MeasurableSpace ℝ≥0) =
          MeasurableSpace.generateFrom (Set.range Set.Iic) :=
        BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0)
      have h2 : (inferInstance : MeasurableSpace Ec) =
          MeasurableSpace.generateFrom {A : Set Ec | MeasurableSet A} :=
        MeasurableSpace.generateFrom_measurableSet.symm
      have hcs1 : IsCountablySpanning (Set.range (Set.Iic : ℝ≥0 → Set ℝ≥0)) :=
        ⟨fun n : ℕ ↦ Set.Iic (n : ℝ≥0), fun n ↦ ⟨n, rfl⟩, by
          ext s; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
          obtain ⟨n, hn⟩ := exists_nat_ge (s : ℝ); exact ⟨n, by exact_mod_cast hn⟩⟩
      have hcs2 : IsCountablySpanning {A : Set Ec | MeasurableSet A} :=
        ⟨fun _ : ℕ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, by ext x; simp⟩
      change @Prod.instMeasurableSpace ℝ≥0 Ec inferInstance inferInstance = _
      rw [h1, h2]
      exact generateFrom_prod_eq hcs1 hcs2
    have hE_fin : MeasurableSet[mNc] {ω | mfCommonPoisson N ω B_tc < ∞} := by
      have hm_tot : Measurable[mNc] (fun ω ↦ mfCommonPoisson N ω B_tc) :=
        (comap_measurable _).mono
          (le_iSup₂_of_le t ht (le_iSup₂_of_le Set.univ MeasurableSet.univ le_rfl)) le_rfl
      exact hm_tot measurableSet_Iio
    refine @Measurable.measure_of_isPiSystem_of_iUnion Ω (ℝ≥0 × Ec) mNc _ M_cut C
      (fun n : ℕ ↦ Set.Iic (n : ℝ≥0) ×ˢ Set.univ) hC_gen hC_pi
      (fun n ↦ ⟨Set.Iic (n : ℝ≥0), ⟨n, rfl⟩, Set.univ, MeasurableSet.univ, rfl⟩)
      (by ext ⟨s, ec⟩; simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Iic, Set.mem_univ,
            and_true, iff_true]
          obtain ⟨n, hn⟩ := exists_nat_ge (s : ℝ); exact ⟨n, by exact_mod_cast hn⟩)
      (fun ω n ↦ by
        dsimp [M_cut]; split_ifs with hfin
        · exact ((measure_mono (Set.subset_univ _)).trans_lt
            (by rwa [Measure.restrict_apply_univ])).ne
        · simp) ?_
    rintro _ ⟨_, ⟨s, rfl⟩, A, hA, rfl⟩
    have heq_fn : (fun ω ↦ M_cut ω (Set.Iic s ×ˢ A)) = fun ω ↦
        if mfCommonPoisson N ω B_tc < ∞ then mfCommonPoisson N ω (Set.Ioc 0 (min s t) ×ˢ A)
        else 0 := by
      ext ω; dsimp [M_cut]; split_ifs
      · rw [Measure.restrict_apply (measurableSet_Iic.prod hA)]
        congr 1; ext ⟨u, ec⟩; simp only [B_tc, Set.mem_inter_iff, Set.mem_prod, Set.mem_Iic,
          Set.mem_Ioc, Set.mem_univ, and_true, le_min_iff]; tauto
      · rfl
    rw [heq_fn]
    exact Measurable.ite hE_fin
      ((comap_measurable _).mono (le_iSup₂_of_le (min s t) ((min_le_right s t).trans ht)
        (le_iSup₂_of_le A hA le_rfl)) le_rfl) measurable_const
  let J_cut : Ω → ℝ := fun ω ↦ ∫ r, Lbar_c r.2 ∂(M_cut ω)
  have hJ_cut_m : StronglyMeasurable[mNc] J_cut :=
    @stronglyMeasurable_integral_measure_of_ne_top Ω (ℝ≥0 × Ec) mNc _ M_cut hM_cut_meas
      (fun ω ↦ by
        dsimp [M_cut]; split_ifs with hfin
        · simpa [Measure.restrict_apply_univ] using hfin.ne
        · simp)
      (fun r ↦ Lbar_c r.2) (hLbar_c_m.comp measurable_snd).stronglyMeasurable
  have hJ_cut_eq_bar : J_cut =ᵐ[P] fun ω ↦ ∫ q in B_t, Lbar_c q.2.1 ∂(N ω) := by
    filter_upwards [hN_Btc_fin] with ω hfin
    dsimp [J_cut, M_cut]; rw [ite_eq_left hfin]
    have hrm : (mfCommonPoisson N ω).restrict B_tc = ((N ω).restrict B_t).map πc := by
      rw [mfCommonPoisson_def, Measure.restrict_map hπc hBtc_m, hBt_pre]
    rw [hrm]
    exact integral_map hπc.aemeasurable (f := fun r : ℝ≥0 × Ec ↦ Lbar_c r.2)
      (hLbar_c_m.comp measurable_snd).aestronglyMeasurable
  have hN_map_c : IsPoissonRandomMeasure P (mfCommonPoisson N)
      (nnvolume.prod ((lam : ℝ≥0∞) • νc)) := by
    have hmap := hN.map hπc
    have hmf_eq : mfCommonPoisson N = fun ω ↦ (N ω).map πc := by
      ext ω A _; simp [mfCommonPoisson_def, πc]
    have hmeas_eq : (nnvolume.prod ν).map πc = nnvolume.prod ((lam : ℝ≥0∞) • νc) := by
      have : IsFiniteMeasure ((lam : ℝ≥0∞) • νc) :=
        ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.coe_lt_top⟩
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      rw [Measure.map_apply hπc (hA.prod hB)]
      have hpre : πc ⁻¹' (A ×ˢ B) = A ×ˢ (B ×ˢ Set.univ) := by ext ⟨_, _, _⟩; simp [πc]
      rw [hpre, Measure.prod_prod]
      congr 1
      dsimp only [ν]
      simp [Measure.prod_prod]
    rw [hmf_eq, ← hmeas_eq]; exact hmap
  have hJ_cut_eq_rhs : J_cut =ᵐ[P] fun ω ↦
      ∫ r in B_tc, Real.log (mfMeanJump 𝕋 νi τ π r.2) ∂(mfCommonPoisson N ω) := by
    have hm_rhs : Measurable (fun ec : Ec ↦ Real.log (mfMeanJump 𝕋 νi τ π ec)) := by
      have : (fun ec ↦ Real.log (mfMeanJump 𝕋 νi τ π ec)) =
          fun ec ↦ ∫ q : T × Ei, L_jump (q.1, (ec, q.2)) ∂(𝕋.prod νi) := by
        ext ec; rw [mfMeanJump_def, Real.log_exp]
      rw [this]
      exact (hL_m.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
        |>.stronglyMeasurable.integral_prod_right'.measurable
    have h_null_set :
        MeasurableSet {r : ℝ≥0 × Ec | Lbar_c r.2 ≠ Real.log (mfMeanJump 𝕋 νi τ π r.2)} :=
      (measurableSet_eq_fun (hLbar_c_m.comp measurable_snd) (hm_rhs.comp measurable_snd)).compl
    have h_ae_r : (nnvolume.prod ((lam : ℝ≥0∞) • νc))
        {r : ℝ≥0 × Ec | Lbar_c r.2 ≠ Real.log (mfMeanJump 𝕋 νi τ π r.2)} = 0 := by
      have hprod_eq : {r : ℝ≥0 × Ec | Lbar_c r.2 ≠ Real.log (mfMeanJump 𝕋 νi τ π r.2)} =
          Set.univ ×ˢ {ec : Ec | Lbar_c ec ≠ Real.log (mfMeanJump 𝕋 νi τ π ec)} := by
        ext ⟨_, _⟩; simp
      rw [hprod_eq, Measure.prod_prod, smul_apply, smul_eq_mul, ae_iff.mp hLbar_c_ae_eq,
        mul_zero, mul_zero]
    have h_zero_ae : ∀ᵐ ω ∂P, mfCommonPoisson N ω
        {r : ℝ≥0 × Ec | Lbar_c r.2 ≠ Real.log (mfMeanJump 𝕋 νi τ π r.2)} = 0 := by
      have hb := congrArg
        (fun m : Measure (ℝ≥0 × Ec) ↦
          m {r : ℝ≥0 × Ec | Lbar_c r.2 ≠ Real.log (mfMeanJump 𝕋 νi τ π r.2)})
        hN_map_c.bind_eq
      rw [Measure.bind_apply h_null_set hN_map_c.measurable.aemeasurable, h_ae_r] at hb
      exact (lintegral_eq_zero_iff
        ((Measure.measurable_coe h_null_set).comp hN_map_c.measurable)).mp hb
    filter_upwards [hN_Btc_fin, h_zero_ae] with ω hfin h0
    dsimp [J_cut, M_cut]; rw [ite_eq_left hfin]
    exact integral_congr_ae (ae_restrict_of_ae (ae_iff.mpr (by simpa using h0)))
  have hJ_bar_int : Integrable (fun ω ↦ ∫ q in B_t, Lbar_T q.2 ∂(N ω)) P := by
    have h_ind : Integrable (B_t.indicator (fun q : ℝ≥0 × (Ec × Ei) ↦ Lbar_T q.2))
        (nnvolume.prod ν) := by
      rw [integrable_indicator_iff hBt_m]; dsimp only [IntegrableOn, B_t]
      rw [← Measure.prod_restrict, Measure.restrict_univ]
      exact (hLbar_T_int.smul_measure ENNReal.coe_ne_top).comp_snd _
    simpa only [integral_indicator hBt_m, Function.comp_apply] using
      hN.integrable_integral ((hLbar_T_m.comp measurable_snd).indicator hBt_m) h_ind
  have hJ_cut_int : Integrable J_cut P := by
    have h_ind : Integrable (B_t.indicator (fun q : ℝ≥0 × (Ec × Ei) ↦ Lbar_c q.2.1))
        (nnvolume.prod ν) := by
      rw [integrable_indicator_iff hBt_m]; dsimp only [IntegrableOn, B_t]
      rw [← Measure.prod_restrict, Measure.restrict_univ]
      exact ((hLbar_c_int.comp_fst νi).smul_measure ENNReal.coe_ne_top).comp_snd _
    have hi : Integrable (fun ω ↦ ∫ q in B_t, Lbar_c q.2.1 ∂(N ω)) P := by
      simpa only [integral_indicator hBt_m, Function.comp_apply] using
        hN.integrable_integral
          ((hLbar_c_m.comp (measurable_fst.comp measurable_snd)).indicator hBt_m) h_ind
    exact hi.congr hJ_cut_eq_bar.symm
  have hterm5 : (𝕋.prod P)[J_jump | mRaw.comap (Prod.snd : T × Ω → Ω)] =ᵐ[𝕋.prod P]
      fun p : T × Ω ↦ J_cut p.2 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmRaw_snd hJ_int
      (fun _ _ _ ↦ (hJ_cut_int.comp_snd 𝕋).integrableOn) ?_
      ((hJ_cut_m.mono (hmRaw_eq_sup ▸ le_sup_right)).comp_measurable
        (comap_measurable _)).aestronglyMeasurable).symm
    rintro _ ⟨A, hA, rfl⟩ _
    have hA_m : MeasurableSet A := hmRaw_le A hA
    have hlhs : ∫ p in (Prod.snd ⁻¹' A : Set (T × Ω)), J_jump p ∂(𝕋.prod P) =
        ∫ ω in A, (∫ q in B_t, Lbar_T q.2 ∂(N ω)) ∂P := by
      rw [show (Prod.snd ⁻¹' A : Set (T × Ω)) = Set.univ ×ˢ A from by ext ⟨_, _⟩; simp,
        ← Measure.prod_restrict, Measure.restrict_univ,
        integral_prod_symm J_jump (hJ_int.mono_measure (Measure.prod_mono le_rfl
          Measure.restrict_le_self))]
      refine setIntegral_congr_ae hA_m ?_
      have h_int_prod_ae : ∀ᵐ ω ∂P, Integrable (fun q : T × (ℝ≥0 × (Ec × Ei)) ↦ L_jump (q.1, q.2.2))
          (𝕋.prod ((N ω).restrict B_t)) := by
        have h_abs_ind : Integrable (B_t.indicator (fun q : ℝ≥0 × (Ec × Ei) ↦
            ∫ t₀, |L_jump (t₀, q.2)| ∂𝕋)) (nnvolume.prod ν) := by
          rw [integrable_indicator_iff hBt_m]; dsimp only [IntegrableOn, B_t]
          rw [← Measure.prod_restrict, Measure.restrict_univ]
          exact ((hL_int_ν.norm.integral_prod_right.congr
            (ae_of_all _ fun _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦
              Real.norm_eq_abs _)))).comp_snd _
        have hm_abs : Measurable (fun q : ℝ≥0 × (Ec × Ei) ↦ ∫ t₀, |L_jump (t₀, q.2)| ∂𝕋) :=
          ((continuous_abs.measurable.comp hL_m).stronglyMeasurable.integral_prod_left'.measurable)
            |>.comp measurable_snd
        let BadE : Set (Ec × Ei) := {e | ∫⁻ t₀, ‖L_jump (t₀, e)‖ₑ ∂𝕋 = ∞}
        have hBadE_m : MeasurableSet BadE :=
          (hL_m.eNorm.lintegral_prod_left') (measurableSet_singleton ∞)
        have hBadE_null : ν BadE = 0 := by
          have hae := ((integrable_prod_iff' hL_int_ν.aestronglyMeasurable).mp hL_int_ν).1
          have hsub : BadE ⊆ {e : Ec × Ei | ¬ Integrable (fun t₀ ↦ L_jump (t₀, e)) 𝕋} :=
            fun e he h_int ↦ h_int.2.ne he
          exact measure_mono_null hsub (ae_iff.mp hae)
        have hBad_N_zero : ∀ᵐ ω ∂P, N ω (Set.univ ×ˢ BadE) = 0 := by
          have hb := congrArg (fun m ↦ m (Set.univ ×ˢ BadE)) hN.bind_eq
          rw [Measure.bind_apply (MeasurableSet.univ.prod hBadE_m) hN.measurable.aemeasurable,
            Measure.prod_prod, hBadE_null, mul_zero] at hb
          exact (lintegral_eq_zero_iff
            ((Measure.measurable_coe (MeasurableSet.univ.prod hBadE_m)).comp hN.measurable)).mp hb
        filter_upwards [hBt_fin, hN.ae_integrable (hm_abs.indicator hBt_m) h_abs_ind, hBad_N_zero]
          with ω hfin h_ω hbad
        have : IsFiniteMeasure ((N ω).restrict B_t) := isFiniteMeasure_restrict.mpr hfin.ne
        have h_ae_int_T : ∀ᵐ q ∂((N ω).restrict B_t), Integrable (fun t₀ ↦ L_jump (t₀, q.2)) 𝕋 := by
          have hsub : {q : ℝ≥0 × (Ec × Ei) | ¬ Integrable (fun t₀ ↦ L_jump (t₀, q.2)) 𝕋} ⊆
              Set.univ ×ˢ BadE := fun q hq ↦ ⟨trivial, by
            by_contra hlt; exact hq ⟨(hL_m.comp (measurable_id.prodMk measurable_const))
              |>.aestronglyMeasurable, lt_top_iff_ne_top.mpr hlt⟩⟩
          exact ae_restrict_of_ae (ae_iff.mpr (measure_mono_null hsub hbad))
        refine (integrable_prod_iff' (f := fun q : T × (ℝ≥0 × (Ec × Ei)) ↦ L_jump (q.1, q.2.2))
          ((hL_m.comp (measurable_fst.prodMk
            (measurable_snd.comp measurable_snd))).aestronglyMeasurable)).mpr ⟨h_ae_int_T, ?_⟩
        rw [integrable_indicator_iff hBt_m] at h_ω
        exact h_ω.congr (ae_of_all _ fun q ↦ integral_congr_ae
          (ae_of_all _ fun t₀ ↦ (Real.norm_eq_abs _).symm))
      filter_upwards [hBt_fin, h_int_prod_ae] with ω hfin hω _
      have : IsFiniteMeasure ((N ω).restrict B_t) := isFiniteMeasure_restrict.mpr hfin.ne
      exact (integral_prod (fun q : T × (ℝ≥0 × (Ec × Ei)) ↦ L_jump (q.1, q.2.2)) hω).symm.trans
        (integral_prod_symm (fun q : T × (ℝ≥0 × (Ec × Ei)) ↦ L_jump (q.1, q.2.2)) hω)
    have hrhs : ∫ p in (Prod.snd ⁻¹' A : Set (T × Ω)), J_cut p.2 ∂(𝕋.prod P) =
        ∫ ω in A, J_cut ω ∂P := by
      rw [show (Prod.snd ⁻¹' A : Set (T × Ω)) = Set.univ ×ˢ A from by ext ⟨_, _⟩; simp,
        ← Measure.prod_restrict, Measure.restrict_univ, integral_fun_snd J_cut,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hlhs, hrhs]
    refine setIntegral_eq_of_indep_generate hmW0_le hmNc_le hJ_cut_int hJ_bar_int
      (fun A1 A2 hA1 hA2 ↦ ?_) A (hmRaw_eq_sup ▸ hA)
    have hA1_m : MeasurableSet A1 := hmW0_le A1 hA1
    have hA2_m : MeasurableSet A2 := hmNc_le A2 hA2
    have hInd_A1_N : Indep (MeasurableSpace.comap (A1.indicator (fun _ ↦ (1 : ℝ))) inferInstance)
        (MeasurableSpace.comap N inferInstance) P := by
      have hW0_le : mW0 ≤ MeasurableSpace.comap (fun ω k s ↦ B k s ω) inferInstance :=
        iSup₂_le fun s _ ↦
          (((measurable_pi_apply (X := fun _ : ℝ≥0 ↦ ℝ) s).comp
            (measurable_pi_apply (X := fun _ : Bool ↦ ℝ≥0 → ℝ) true)).comp
            (comap_measurable (fun ω k s ↦ B k s ω))).comap_le
      exact indep_of_indep_of_le_left
        ((IndepFun_iff_Indep _ _ P).mp hdrv.indepFun_BN)
        ((measurable_const.indicator hA1).mono hW0_le le_rfl).comap_le
    have hmNc_le_map : mNc ≤ MeasurableSpace.comap (mfCommonPoisson N) inferInstance :=
      iSup₂_le fun s _ ↦ iSup₂_le fun E_c hEc ↦
        ((Measure.measurable_coe (measurableSet_Ioc.prod hEc)).comp (comap_measurable _)).comap_le
    obtain ⟨S, hS, hA2_eq⟩ := hmNc_le_map A2 hA2
    have h_factor (Z : Ω → ℝ) (hZm : Measurable[MeasurableSpace.comap N inferInstance] Z)
        (hZint : Integrable Z P) :
        ∫ ω in A1 ∩ A2, Z ω ∂P = P.real A1 * ∫ ω in A2, Z ω ∂P := by
      rw [← integral_indicator (hA1_m.inter hA2_m), ← integral_indicator hA2_m]
      have hprod :
          (A1 ∩ A2).indicator Z = fun ω ↦ A1.indicator (1 : Ω → ℝ) ω * A2.indicator Z ω := by
        ext ω; by_cases h1 : ω ∈ A1 <;> by_cases h2 : ω ∈ A2 <;> simp [h1, h2]
      rw [hprod]
      have hA2_N : MeasurableSet[MeasurableSpace.comap N inferInstance] A2 := by
        rw [← hA2_eq]
        have hmp : mfCommonPoisson N =
            (fun ξ : Measure (ℝ≥0 × (Ec × Ei)) ↦ ξ.map πc) ∘ N := by
          ext ω A _; simp [mfCommonPoisson_def, πc]
        rw [show mfCommonPoisson N ⁻¹' S = N ⁻¹' ((fun ξ ↦ ξ.map πc) ⁻¹' S) by rw [hmp]; rfl]
        exact ⟨(fun ξ : Measure (ℝ≥0 × (Ec × Ei)) ↦ ξ.map πc) ⁻¹' S,
          (Measure.measurable_map πc hπc) hS, rfl⟩
      have hind_fn : IndepFun (A1.indicator (1 : Ω → ℝ)) (A2.indicator Z) P :=
        (IndepFun_iff_Indep _ _ P).mpr
          (indep_of_indep_of_le_right hInd_A1_N (hZm.indicator hA2_N).comap_le)
      rw [hind_fn.integral_fun_mul_eq_mul_integral
        (measurable_const.indicator hA1_m).aestronglyMeasurable
        (hZint.indicator hA2_m).aestronglyMeasurable]
      simp [integral_indicator_one hA1_m]
    have h1 := h_factor J_cut
      (hJ_cut_m.measurable.mono (hmNc_le_map.trans <| by
        have hmp : mfCommonPoisson N =
            (fun ξ : Measure (ℝ≥0 × (Ec × Ei)) ↦ ξ.map πc) ∘ N := by
          ext ω A _; simp [mfCommonPoisson_def, πc]
        rw [hmp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (Measure.measurable_map πc hπc).comap_le) le_rfl)
      hJ_cut_int
    have h2 : ∫ ω in A1 ∩ A2, (∫ q in B_t, Lbar_T q.2 ∂(N ω)) ∂P =
        P.real A1 * ∫ ω in A2, (∫ q in B_t, Lbar_T q.2 ∂(N ω)) ∂P := by
      let N_cut : Ω → Measure (ℝ≥0 × (Ec × Ei)) := fun ω ↦
        if N ω B_t < ∞ then (N ω).restrict B_t else 0
      have hN_cut_m : Measurable[MeasurableSpace.comap N inferInstance] N_cut :=
        Measurable.ite
          (((Measure.measurable_coe hBt_m).comp (comap_measurable N)) measurableSet_Iio)
          ((measurable_restrict_set_mf hBt_m).comp (comap_measurable N)) measurable_const
      let Z_cut : Ω → ℝ := fun ω ↦ ∫ q, Lbar_T q.2 ∂(N_cut ω)
      have hZ_cut_m : Measurable[MeasurableSpace.comap N inferInstance] Z_cut :=
        (@stronglyMeasurable_integral_measure_of_ne_top Ω (ℝ≥0 × (Ec × Ei))
          (MeasurableSpace.comap N inferInstance) _ N_cut hN_cut_m
          (fun ω ↦ by
            dsimp [N_cut]; split_ifs with hfin
            · simpa [Measure.restrict_apply_univ] using hfin.ne
            · simp)
          (fun q ↦ Lbar_T q.2) (hLbar_T_m.comp measurable_snd).stronglyMeasurable).measurable
      have hZ_ae : Z_cut =ᵐ[P] fun ω ↦ ∫ q in B_t, Lbar_T q.2 ∂(N ω) :=
        hBt_fin.mono fun ω hfin ↦ by dsimp [Z_cut, N_cut]; rw [ite_eq_left hfin]
      rw [setIntegral_congr_ae (hA1_m.inter hA2_m) (hZ_ae.symm.mono fun _ h _ ↦ h),
        setIntegral_congr_ae hA2_m (hZ_ae.symm.mono fun _ h _ ↦ h)]
      exact h_factor Z_cut hZ_cut_m (hJ_bar_int.congr hZ_ae.symm)
    rw [h1, h2]; congr 1
    rw [setIntegral_congr_ae hA2_m (hJ_cut_eq_bar.mono fun _ h _ ↦ h), ← hA2_eq]
    exact (setIntegral_mecke_marginal_common hlam hN t hLbar_T_m hLbar_T_int hS).symm
  -- 6. Combine all 5 conditional expectations.
  let f1 : T × Ω → ℝ := fun p ↦ Real.log (τ p.1).x₀
  let f2 : T × Ω → ℝ := fun p ↦ driftCoeff p.1 * (t : ℝ)
  let f3 : T × Ω → ℝ := fun p ↦ ((τ p.1).σ * π p.1 0) * B false t p.2
  let f4 : T × Ω → ℝ := fun p ↦ ((τ p.1).σ₀ * π p.1 0) * B true t p.2
  have hf1 : Integrable f1 (𝕋.prod P) := hadm'.2.2.2.1.2.comp_fst P
  have hf2 : Integrable f2 (𝕋.prod P) := hint_drift_T.comp_fst P
  have hf3 : Integrable f3 (𝕋.prod P) := hint_ξ_T.mul_prod (hint_B false)
  have hf4 : Integrable f4 (𝕋.prod P) := hint_ξ0_T.mul_prod (hint_B true)
  have h12 : Integrable (f1 + f2) (𝕋.prod P) := hf1.add hf2
  have h123 : Integrable (f1 + f2 + f3) (𝕋.prod P) := h12.add hf3
  have h1234 : Integrable (f1 + f2 + f3 + f4) (𝕋.prod P) := h123.add hf4
  have hlog_ae' : (fun p : T × Ω ↦
        Real.log (mfWealth 𝕋 hW hW0 N τ (mfSignalDrivenLift T Ω π) t p)) =ᵐ[𝕋.prod P]
      f1 + f2 + f3 + f4 + J_jump := hlog_ae
  have hce_congr := condExp_congr_ae (m := mRaw.comap (Prod.snd : T × Ω → Ω)) hlog_ae'
  have hadd4 := condExp_add h1234 hJ_int (mRaw.comap (Prod.snd : T × Ω → Ω))
  have hadd3 := condExp_add h123 hf4 (mRaw.comap (Prod.snd : T × Ω → Ω))
  have hadd2 := condExp_add h12 hf3 (mRaw.comap (Prod.snd : T × Ω → Ω))
  have hadd1 := condExp_add hf1 hf2 (mRaw.comap (Prod.snd : T × Ω → Ω))
  filter_upwards [hce_congr, hadd4, hadd3, hadd2, hadd1, hterm1, hterm2, hterm3, hterm4, hterm5,
    (measurePreserving_snd (μ := 𝕋) (ν := P)).quasiMeasurePreserving.ae hJ_cut_eq_rhs]
    with p hcg ha4 ha3 ha2 ha1 ht1 ht2 ht3 ht4 ht5 hjr
  dsimp only [f1, f2, f3, f4] at ha1 ha2 ha3 ha4
  rw [hcg, ha4, Pi.add_apply, ha3, Pi.add_apply, ha2, Pi.add_apply, ha1, Pi.add_apply,
    ht1, ht2, ht3, ht4, ht5, hjr]
  dsimp only [B_tc]; ring

end Papers.arxiv_2503_16039

end
