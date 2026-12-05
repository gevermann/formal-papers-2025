module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Le Corre, Julien Cardinal, Ana
   Bušić, "Moment Constrained Optimal Transport for Thermostatically Controlled Loads",
   arXiv:2508.20059, https://arxiv.org/abs/2508.20059. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20059.Defs
public import Papers.arxiv_2508_20059.DualCalculus
public import Papers.arxiv_2508_20059.DonskerVaradhan

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Optimal Dual Coupling and Rescaled Dual Equivalence for MCOT-C

Formalization of Proposition 1(i)–(ii) (`\label{t:MCOT-C}`, Eq. `\eqref{e:TlambdaFPR}`) and the
equivalence bridge to `rescaledDual` in Section 3.3 of `main.tex`
(`arXiv:2508.20059`).

## Main declarations

* `Papers.arxiv_2508_20059.regLogMGF_integrable`: `\mu_1`-integrability of
  `B_{\lambda,\varepsilon}`.
* `Papers.arxiv_2508_20059.gibbsCoupling_klDiv_ne_top`: finiteness of
  `D_{\mathrm{KL}}(\pi^\lambda \| \mu_1 \otimes \mu_2)`.
* `Papers.arxiv_2508_20059.dualObj_eq_klDiv_gibbsCoupling`: Csiszár identity along
  `\mathcal{U}(\mu_1)`.
* `Papers.arxiv_2508_20059.prop1_dualValue_eq_neg_integral_regLogMGF`: Proposition 1(i),
  `\varphi^*(\lambda) = -\langle \mu_1, B_{\lambda,\varepsilon} \rangle`.
* `Papers.arxiv_2508_20059.prop1_gibbsCoupling_isDualMinimizer`: Proposition 1(ii), unique
  attainment in `\mathcal{U}(\mu_1)` by `\pi^\lambda`.
* `Papers.arxiv_2508_20059.rescaledDual_convex`,
  `Papers.arxiv_2508_20059.hasFDerivAt_rescaledDual`, and
  `Papers.arxiv_2508_20059.rescaledDual_strictConvexOn_nonneg`: Proposition 2 transferred to
  `rescaledDual`.

## Formalization Notes

* `main.tex:335` writes "The maximizer is `\pi^\lambda`"; `\pi^\lambda` is the unique minimizer
  of `\eqref{e:DualMCOTC}`.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2508_20059

section Proposition1Parts1And2

variable {𝒳 𝒳₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒳₀] {A : ℕ}

/-- Integrability of `regLogMGF initState μ₂ c f ε lam` under `MCOTRegularity` and `hlog`. -/
theorem regLogMGF_integrable {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (lam : Fin A → ℝ) :
    Integrable (regLogMGF initState μ₂ c f ε lam) μ₁ := by
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst
  set M_c := hreg.cost_bdd.choose
  set M_f := hreg.feat_bdd.choose
  have hMc0 := hreg.cost_bdd.choose_spec.1
  have hMf0 := hreg.feat_bdd.choose_spec.1
  let B : ℝ := ε⁻¹ * ((∑ a : Fin A, |lam a|) * M_f + M_c)
  have hB0 : 0 ≤ B := mul_nonneg (inv_nonneg.mpr hreg.eps_pos.le)
    (add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hMf0) hMc0)
  have hbound : ∀ x, 0 < μ₂.real {y' | initState y' = initState x} →
      |regLogMGF initState μ₂ c f ε lam x| ≤
        ε * B + ε * |Real.log (μ₂.real {y' | initState y' = initState x})| := by
    intro x hx
    have hb := condPartition_bounds hreg lam x
    have hZpos : 0 < condPartition initState μ₂ c f ε lam x :=
      condPartition_pos hreg lam hx
    have hhi : Real.log (condPartition initState μ₂ c f ε lam x) ≤ B :=
      (Real.log_le_log hZpos hb.2.2).trans_eq (Real.log_exp _)
    have hlo : -B + Real.log (μ₂.real {y' | initState y' = initState x}) ≤
        Real.log (condPartition initState μ₂ c f ε lam x) :=
      (Real.log_le_log (mul_pos (Real.exp_pos _) hx) hb.2.1).trans'
        (by rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp])
    have habs_log : |Real.log (condPartition initState μ₂ c f ε lam x)| ≤
        B + |Real.log (μ₂.real {y' | initState y' = initState x})| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (μ₂.real {y' | initState y' = initState x}))],
        by linarith [abs_nonneg (Real.log (μ₂.real {y' | initState y' = initState x}))]⟩
    rw [regLogMGF_def, abs_mul, abs_of_pos hreg.eps_pos]
    calc ε * |Real.log (condPartition initState μ₂ c f ε lam x)|
        ≤ ε * (B + |Real.log (μ₂.real {y' | initState y' = initState x})|) :=
          mul_le_mul_of_nonneg_left habs_log hreg.eps_pos.le
      _ = ε * B + ε * |Real.log (μ₂.real {y' | initState y' = initState x})| := by ring
  refine ((integrable_const (ε * B)).add (hlog.norm.const_mul ε)).mono'
    (regLogMGF_measurable hreg lam).aestronglyMeasurable
    (hreg.ae_fiber_pos.mono fun x hx ↦ by
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact hbound x hx)

private lemma gibbsDensity_llr_ae {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) :
    llr (gibbsCoupling initState μ₁ μ₂ c f ε lam) (μ₁.prod μ₂) =ᵐ[μ₁.prod μ₂]
      {p : 𝒳 × 𝒳 | initState p.2 = initState p.1}.indicator
        (fun p ↦ gibbsLogRatio initState μ₂ c f ε lam p.1 p.2) := by
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  have hset : MeasurableSet {p : 𝒳 × 𝒳 | initState p.2 = initState p.1} := by
    have hswap : {p : 𝒳 × 𝒳 | initState p.2 = initState p.1} =
        Prod.swap ⁻¹' {p : 𝒳 × 𝒳 | initState p.1 = initState p.2} := by
      ext p; simp [eq_comm]
    rw [hswap]
    exact hreg.meas_eq_init.preimage measurable_swap
  let d : 𝒳 × 𝒳 → ℝ := {p : 𝒳 × 𝒳 | initState p.2 = initState p.1}.indicator
    (fun p ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam p.1 p.2))
  have hdm : Measurable d := ((gibbsLogRatio_measurable hreg lam).exp).indicator hset
  have hrn : ((μ₁.prod μ₂).withDensity (fun z ↦ ENNReal.ofReal (d z))).rnDeriv (μ₁.prod μ₂)
      =ᵐ[μ₁.prod μ₂] fun z ↦ ENNReal.ofReal (d z) :=
    Measure.rnDeriv_withDensity (μ₁.prod μ₂) (ENNReal.measurable_ofReal.comp hdm)
  filter_upwards [hrn] with p hp
  change Real.log (((gibbsCoupling initState μ₁ μ₂ c f ε lam).rnDeriv (μ₁.prod μ₂) p).toReal) = _
  have hp' : ((gibbsCoupling initState μ₁ μ₂ c f ε lam).rnDeriv (μ₁.prod μ₂) p) =
      ENNReal.ofReal (d p) := hp
  rw [hp']
  by_cases h : initState p.2 = initState p.1
  · have hd_pos : 0 ≤ d p := by simp [d, h, (Real.exp_pos _).le]
    rw [ENNReal.toReal_ofReal hd_pos]
    simp [d, h]
  · have hd_zero : d p = 0 := by simp [d, h]
    rw [hd_zero, ENNReal.ofReal_zero, ENNReal.toReal_zero, Real.log_zero,
      Set.indicator_of_notMem h]

private lemma gibbsCoupling_prod_ac {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    {lam : Fin A → ℝ} {γ : Measure (𝒳 × 𝒳)} (hγ : γ ∈ initPreservingPlans initState μ₁)
    (hγR : γ ≪ μ₁.prod μ₂) :
    γ ≪ gibbsCoupling initState μ₁ μ₂ c f ε lam := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  let E : Set (𝒳 × 𝒳) := {p | initState p.1 = initState p.2}
  have hE : MeasurableSet E := hreg.meas_eq_init
  have hzero_inter : (gibbsCoupling initState μ₁ μ₂ c f ε lam) (s ∩ E) = 0 :=
    measure_mono_null Set.inter_subset_left hzero
  have hR_inter : (μ₁.prod μ₂) (s ∩ E) = 0 := by
    change ((μ₁.prod μ₂).withDensity _) (s ∩ E) = 0 at hzero_inter
    rw [withDensity_apply _ (hs.inter hE)] at hzero_inter
    have hm : Measurable (fun z : 𝒳 × 𝒳 ↦
        ENNReal.ofReal ({p : 𝒳 × 𝒳 | initState p.2 = initState p.1}.indicator
          (fun p ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam p.1 p.2)) z)) := by
      have hset : MeasurableSet {p : 𝒳 × 𝒳 | initState p.2 = initState p.1} := by
        have hswap : {p : 𝒳 × 𝒳 | initState p.2 = initState p.1} =
            Prod.swap ⁻¹' E := by ext p; simp [E, eq_comm]
        rw [hswap]
        exact hE.preimage measurable_swap
      exact ENNReal.measurable_ofReal.comp
        (((gibbsLogRatio_measurable hreg lam).exp).indicator hset)
    have hae := (setLIntegral_eq_zero_iff (hs.inter hE) hm).mp hzero_inter
    have hnot : ∀ᵐ p ∂(μ₁.prod μ₂), p ∉ s ∩ E := by
      filter_upwards [hae] with p hp hps
      have hpe : initState p.2 = initState p.1 := hps.2.symm
      have hne : ENNReal.ofReal ({q : 𝒳 × 𝒳 | initState q.2 = initState q.1}.indicator
          (fun q ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam q.1 q.2)) p) ≠ 0 := by
        simp [hpe, Real.exp_pos]
      exact hne (hp hps)
    simpa using ae_iff.mp hnot
  have hγ_inter : γ (s ∩ E) = 0 := hγR hR_inter
  have hγ_diff : γ (s \ E) = 0 := measure_mono_null (fun p hp ↦ hp.2) hγ.2.2
  rw [← measure_sdiff_add_inter s hE, hγ_diff, hγ_inter, zero_add]

private lemma integrable_fst_regLogMGF {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (lam : Fin A → ℝ) {γ : Measure (𝒳 × 𝒳)} (hγ : γ ∈ initPreservingPlans initState μ₁) :
    Integrable (fun p : 𝒳 × 𝒳 ↦ regLogMGF initState μ₂ c f ε lam p.1) γ ∧
      ∫ p : 𝒳 × 𝒳, regLogMGF initState μ₂ c f ε lam p.1 ∂γ =
        ∫ x, regLogMGF initState μ₂ c f ε lam x ∂μ₁ := by
  have hmp : MeasurePreserving Prod.fst γ μ₁ := ⟨measurable_fst, hγ.2.1⟩
  have hint := regLogMGF_integrable hreg hlog lam
  refine ⟨hmp.integrable_comp_of_integrable hint, ?_⟩
  have hmap_eq : Measure.map Prod.fst γ = μ₁ := hγ.2.1
  have hmap := integral_map (μ := γ) measurable_fst.aemeasurable
    (hmap_eq.symm ▸ hint.aestronglyMeasurable)
  rw [hmap_eq] at hmap
  exact hmap.symm

private lemma gibbsCoupling_llr_eq_ae_plan {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) {γ : Measure (𝒳 × 𝒳)}
    (hγ : γ ∈ initPreservingPlans initState μ₁) (hγR : γ ≪ μ₁.prod μ₂) :
    llr (gibbsCoupling initState μ₁ μ₂ c f ε lam) (μ₁.prod μ₂) =ᵐ[γ]
      fun p : 𝒳 × 𝒳 ↦ gibbsLogRatio initState μ₂ c f ε lam p.1 p.2 := by
  have hae1 := (gibbsDensity_llr_ae hreg lam).filter_mono hγR.ae_le
  have hae2 : ∀ᵐ p ∂γ, initState p.2 = initState p.1 := by
    rw [ae_iff]
    simpa [ne_comm] using hγ.2.2
  filter_upwards [hae1, hae2] with p hp1 hp2
  rw [hp1, Set.indicator_of_mem hp2]

/-- Finiteness of the relative entropy `D_{\mathrm{KL}}(\pi^\lambda \| \mu_1 \otimes \mu_2)`. -/
theorem gibbsCoupling_klDiv_ne_top {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (lam : Fin A → ℝ) :
    klDiv (gibbsCoupling initState μ₁ μ₂ c f ε lam) (μ₁.prod μ₂) ≠ ∞ := by
  let πL := gibbsCoupling initState μ₁ μ₂ c f ε lam
  have hπL_mem := gibbsCoupling_mem_initPreservingPlans hreg lam
  have hπL_prob := hπL_mem.1
  have hπL_ac : πL ≪ μ₁.prod μ₂ := withDensity_absolutelyContinuous _ _
  obtain ⟨M_c, _, hMc⟩ := hreg.cost_bdd
  obtain ⟨M_f, _, hMf⟩ := hreg.feat_bdd
  have htilt_int :=
    dualTilt_integrable hreg.cost_nonneg hreg.meas_cost hMc hreg.meas_feat hMf lam πL
  have hB_int := (integrable_fst_regLogMGF hreg hlog lam hπL_mem).1
  have hL_int : Integrable (fun p : 𝒳 × 𝒳 ↦ gibbsLogRatio initState μ₂ c f ε lam p.1 p.2) πL :=
    (htilt_int.sub hB_int).const_mul ε⁻¹
  have hae := gibbsCoupling_llr_eq_ae_plan hreg lam hπL_mem hπL_ac
  exact klDiv_ne_top hπL_ac (hL_int.congr hae.symm)

/-- Csiszár identity for the MCOT-C dual objective (`main.tex`, Proposition 1):
for any `\gamma \in \mathcal{U}(\mu_1)` with finite relative entropy,
`\mathrm{dualObj}(\gamma) = \varepsilon D_{\mathrm{KL}}(\gamma \| \pi^\lambda) -
\int B_{\lambda,\varepsilon}(x) \, d\mu_1(x)`. -/
theorem dualObj_eq_klDiv_gibbsCoupling {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (lam : Fin A → ℝ) {γ : Measure (𝒳 × 𝒳)}
    (hγ : γ ∈ initPreservingPlans initState μ₁) (hkl : klDiv γ (μ₁.prod μ₂) ≠ ∞) :
    dualObj μ₁ μ₂ c f ε lam γ =
      ε * (klDiv γ (gibbsCoupling initState μ₁ μ₂ c f ε lam)).toReal -
        ∫ x, regLogMGF initState μ₂ c f ε lam x ∂μ₁ := by
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  have : IsProbabilityMeasure γ := hγ.1
  let πL := gibbsCoupling initState μ₁ μ₂ c f ε lam
  have : IsProbabilityMeasure πL := gibbsCoupling_isProbabilityMeasure hreg lam
  let R := μ₁.prod μ₂
  have hγR : γ ≪ R := (klDiv_ne_top_iff.mp hkl).1
  have hγR_int : Integrable (llr γ R) γ := (klDiv_ne_top_iff.mp hkl).2
  have hγπ : γ ≪ πL := gibbsCoupling_prod_ac hreg hγ hγR
  obtain ⟨M_c, _, hMc⟩ := hreg.cost_bdd
  obtain ⟨M_f, _, hMf⟩ := hreg.feat_bdd
  have htilt_int := dualTilt_integrable hreg.cost_nonneg hreg.meas_cost hMc hreg.meas_feat hMf lam γ
  obtain ⟨hB_int, hB_eq⟩ := integrable_fst_regLogMGF hreg hlog lam hγ
  have hL_int : Integrable (fun p : 𝒳 × 𝒳 ↦ gibbsLogRatio initState μ₂ c f ε lam p.1 p.2) γ :=
    (htilt_int.sub hB_int).const_mul ε⁻¹
  have hae_πL := gibbsCoupling_llr_eq_ae_plan hreg lam hγ hγR
  have hllr_πL_int : Integrable (llr πL R) γ := hL_int.congr hae_πL.symm
  have hchain := TauCeti.llr_add_llr hγπ hγR
  have hγπ_int : Integrable (llr γ πL) γ := by
    refine (hγR_int.sub hllr_πL_int).congr ?_
    filter_upwards [hchain] with p hp
    dsimp only [Pi.sub_apply]
    rw [← hp, Pi.add_apply]
    ring
  have hkl_sum : (klDiv γ R).toReal = (klDiv γ πL).toReal +
      (ε⁻¹ * (∫ z, dualTilt c f lam z.1 z.2 ∂γ - ∫ x, regLogMGF initState μ₂ c f ε lam x ∂μ₁)) := by
    rw [toReal_klDiv_of_measure_eq hγR (by simp), toReal_klDiv_of_measure_eq hγπ (by simp),
      ← integral_congr_ae hchain, Pi.add_def, integral_add hγπ_int hllr_πL_int,
      integral_congr_ae hae_πL]
    have hL_eq : ∫ z : 𝒳 × 𝒳, gibbsLogRatio initState μ₂ c f ε lam z.1 z.2 ∂γ =
        ε⁻¹ * (∫ z, dualTilt c f lam z.1 z.2 ∂γ - ∫ x, regLogMGF initState μ₂ c f ε lam x ∂μ₁) := by
      simp only [gibbsLogRatio_def, integral_const_mul]
      rw [integral_sub htilt_int hB_int, hB_eq]
    rw [hL_eq]
  rw [dualObj_def, hkl_sum, mul_add, ← mul_assoc, mul_inv_cancel₀ hreg.eps_pos.ne', one_mul]
  ring

/-- Proposition 1(i) (`main.tex`): `\varphi^*(\lambda) = -\langle \mu_1,
B_{\lambda,\varepsilon} \rangle`. -/
theorem prop1_dualValue_eq_neg_integral_regLogMGF {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (lam : Fin A → ℝ) :
    dualValue initState μ₁ μ₂ c f ε lam = -∫ x, regLogMGF initState μ₂ c f ε lam x ∂μ₁ := by
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  let S := {v : ℝ | ∃ γ ∈ initPreservingPlans initState μ₁,
    klDiv γ (μ₁.prod μ₂) ≠ ∞ ∧ Integrable (fun z : 𝒳 × 𝒳 ↦ dualTilt c f lam z.1 z.2) γ ∧
    v = dualObj μ₁ μ₂ c f ε lam γ}
  let πL := gibbsCoupling initState μ₁ μ₂ c f ε lam
  have hπL_mem := gibbsCoupling_mem_initPreservingPlans hreg lam
  have hπL_kl := gibbsCoupling_klDiv_ne_top hreg hlog lam
  have : IsProbabilityMeasure πL := hπL_mem.1
  obtain ⟨M_c, _, hMc⟩ := hreg.cost_bdd
  obtain ⟨M_f, _, hMf⟩ := hreg.feat_bdd
  have hπL_tilt := dualTilt_integrable hreg.cost_nonneg hreg.meas_cost hMc hreg.meas_feat hMf lam πL
  have hπL_val : dualObj μ₁ μ₂ c f ε lam πL = -∫ x, regLogMGF initState μ₂ c f ε lam x ∂μ₁ := by
    rw [dualObj_eq_klDiv_gibbsCoupling hreg hlog lam hπL_mem hπL_kl, klDiv_self,
      ENNReal.toReal_zero, mul_zero, zero_sub]
  have hmem : (-∫ x, regLogMGF initState μ₂ c f ε lam x ∂μ₁) ∈ S :=
    ⟨πL, hπL_mem, hπL_kl, hπL_tilt, hπL_val.symm⟩
  have hlb : ∀ v ∈ S, -∫ x, regLogMGF initState μ₂ c f ε lam x ∂μ₁ ≤ v := by
    rintro v ⟨γ, hγ, hkl, _, rfl⟩
    rw [dualObj_eq_klDiv_gibbsCoupling hreg hlog lam hγ hkl]
    linarith [mul_nonneg hreg.eps_pos.le (ENNReal.toReal_nonneg (a := klDiv γ πL))]
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- Equivalence of `rescaledDual` and `rescaledDualIntegral` via Proposition 1(i). -/
theorem rescaledDual_eq_rescaledDualIntegral {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (zeta : Fin A → ℝ) :
    rescaledDual initState μ₁ μ₂ c f ε zeta =
      rescaledDualIntegral initState μ₁ μ₂ c f ε zeta := by
  rw [rescaledDual_def, prop1_dualValue_eq_neg_integral_regLogMGF hreg hlog,
    rescaledDualIntegral_def, ← integral_neg, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- Proposition 1(ii) (`main.tex`, Eq. `\eqref{e:TlambdaFPR}`):
`\pi^\lambda` is the unique minimizer in `\mathcal{U}(\mu_1)` achieving `\varphi^*(\lambda)`. -/
theorem prop1_gibbsCoupling_isDualMinimizer {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (lam : Fin A → ℝ) :
    gibbsCoupling initState μ₁ μ₂ c f ε lam ∈ initPreservingPlans initState μ₁ ∧
    klDiv (gibbsCoupling initState μ₁ μ₂ c f ε lam) (μ₁.prod μ₂) ≠ ∞ ∧
    dualObj μ₁ μ₂ c f ε lam (gibbsCoupling initState μ₁ μ₂ c f ε lam) =
      dualValue initState μ₁ μ₂ c f ε lam ∧
    ∀ γ ∈ initPreservingPlans initState μ₁, klDiv γ (μ₁.prod μ₂) ≠ ∞ →
      dualValue initState μ₁ μ₂ c f ε lam ≤ dualObj μ₁ μ₂ c f ε lam γ ∧
      (dualObj μ₁ μ₂ c f ε lam γ = dualValue initState μ₁ μ₂ c f ε lam ↔
        γ = gibbsCoupling initState μ₁ μ₂ c f ε lam) := by
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  let πL := gibbsCoupling initState μ₁ μ₂ c f ε lam
  have hπL_mem := gibbsCoupling_mem_initPreservingPlans hreg lam
  have : IsProbabilityMeasure πL := hπL_mem.1
  have hπL_kl := gibbsCoupling_klDiv_ne_top hreg hlog lam
  have hval := prop1_dualValue_eq_neg_integral_regLogMGF hreg hlog lam
  have hπL_obj : dualObj μ₁ μ₂ c f ε lam πL = dualValue initState μ₁ μ₂ c f ε lam := by
    rw [hval, dualObj_eq_klDiv_gibbsCoupling hreg hlog lam hπL_mem hπL_kl, klDiv_self,
      ENNReal.toReal_zero, mul_zero, zero_sub]
  refine ⟨hπL_mem, hπL_kl, hπL_obj, fun γ hγ hkl ↦ ⟨?_, ?_⟩⟩
  · rw [hval, dualObj_eq_klDiv_gibbsCoupling hreg hlog lam hγ hkl]
    linarith [mul_nonneg hreg.eps_pos.le (ENNReal.toReal_nonneg (a := klDiv γ πL))]
  · refine ⟨fun heq ↦ ?_, fun heq ↦ heq ▸ hπL_obj⟩
    have : IsProbabilityMeasure γ := hγ.1
    have hγR : γ ≪ μ₁.prod μ₂ := (klDiv_ne_top_iff.mp hkl).1
    have hγR_int : Integrable (llr γ (μ₁.prod μ₂)) γ := (klDiv_ne_top_iff.mp hkl).2
    have hγπ : γ ≪ πL := gibbsCoupling_prod_ac hreg hγ hγR
    obtain ⟨M_c, _, hMc⟩ := hreg.cost_bdd
    obtain ⟨M_f, _, hMf⟩ := hreg.feat_bdd
    have htilt_int :=
      dualTilt_integrable hreg.cost_nonneg hreg.meas_cost hMc hreg.meas_feat hMf lam γ
    have hB_int := (integrable_fst_regLogMGF hreg hlog lam hγ).1
    have hL_int : Integrable (fun p : 𝒳 × 𝒳 ↦ gibbsLogRatio initState μ₂ c f ε lam p.1 p.2) γ :=
      (htilt_int.sub hB_int).const_mul ε⁻¹
    have hllr_πL_int : Integrable (llr πL (μ₁.prod μ₂)) γ :=
      hL_int.congr (gibbsCoupling_llr_eq_ae_plan hreg lam hγ hγR).symm
    have hchain := TauCeti.llr_add_llr hγπ hγR
    have hγπ_int : Integrable (llr γ πL) γ := by
      refine (hγR_int.sub hllr_πL_int).congr ?_
      filter_upwards [hchain] with p hp
      dsimp only [Pi.sub_apply]
      rw [← hp, Pi.add_apply]
      ring
    have hγπ_kl : klDiv γ πL ≠ ∞ := klDiv_ne_top hγπ hγπ_int
    rw [hval, dualObj_eq_klDiv_gibbsCoupling hreg hlog lam hγ hkl] at heq
    have hmul0 : ε * (klDiv γ πL).toReal = 0 := by linarith
    have hto0 : (klDiv γ πL).toReal = 0 := (mul_eq_zero.mp hmul0).resolve_left hreg.eps_pos.ne'
    have hkl0 : klDiv γ πL = 0 := (ENNReal.toReal_eq_zero_iff _).mp hto0 |>.resolve_right hγπ_kl
    exact (klDiv_eq_zero_iff (μ := γ) (ν := πL)).mp hkl0

end Proposition1Parts1And2

section RescaledDualBridge

variable {𝒳 𝒳₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒳₀] {A : ℕ}

/-- Convexity of `rescaledDual` on `\mathbb{R}^A` (Proposition 2). -/
theorem rescaledDual_convex {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁) :
    ConvexOn ℝ Set.univ (rescaledDual initState μ₁ μ₂ c f ε) := by
  have heq : rescaledDual initState μ₁ μ₂ c f ε = rescaledDualIntegral initState μ₁ μ₂ c f ε :=
    funext fun zeta ↦ rescaledDual_eq_rescaledDualIntegral hreg hlog zeta
  rw [heq]
  exact rescaledDualIntegral_convex hreg

/-- Fréchet differentiability of `rescaledDual` with gradient `rescaledDualGrad`
(Proposition 2). -/
theorem hasFDerivAt_rescaledDual {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (zeta : Fin A → ℝ) :
    HasFDerivAt (rescaledDual initState μ₁ μ₂ c f ε)
      (rescaledDualGrad initState μ₁ μ₂ c f ε zeta) zeta := by
  have heq : rescaledDual initState μ₁ μ₂ c f ε = rescaledDualIntegral initState μ₁ μ₂ c f ε :=
    funext fun z ↦ rescaledDual_eq_rescaledDualIntegral hreg hlog z
  rw [heq]
  exact hasFDerivAt_rescaledDualIntegral hreg hlog zeta

/-- Strict convexity of `rescaledDual` on `\mathbb{R}_{\ge 0}^A` under `CovNonDegenerate`
(Proposition 2). -/
theorem rescaledDual_strictConvexOn_nonneg {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (hcov : CovNonDegenerate initState μ₁ μ₂ c f ε) :
    StrictConvexOn ℝ {zeta : Fin A → ℝ | ∀ a, 0 ≤ zeta a}
      (rescaledDual initState μ₁ μ₂ c f ε) := by
  have heq : rescaledDual initState μ₁ μ₂ c f ε = rescaledDualIntegral initState μ₁ μ₂ c f ε :=
    funext fun z ↦ rescaledDual_eq_rescaledDualIntegral hreg hlog z
  rw [heq]
  exact rescaledDualIntegral_strictConvexOn_nonneg hreg hlog hcov

end RescaledDualBridge

end Papers.arxiv_2508_20059
