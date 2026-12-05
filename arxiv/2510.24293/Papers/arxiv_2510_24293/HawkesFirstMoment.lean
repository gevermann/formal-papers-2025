module

/- Source paper attribution (adapted work):
   Title: "Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked
     Hawkes Processes"
   Authors: Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk
   Source: arXiv:2510.24293 (arXiv:2510.24293v1), https://arxiv.org/abs/2510.24293
   Copyright © 2025 Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and
     Anatoliy Swishchuk.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code (including Section 5 disclaimer of warranties, provided without warranties):
     https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
     from the source preprint above. No endorsement by the original authors is implied. -/

public import Papers.arxiv_2510_24293.HawkesMeanIntensity
public import Papers.arxiv_2510_24293.ScalingAsymptotics

import Mathlib.MeasureTheory.Integral.Prod

/-!
# First-Moment Volterra Equation and Renewal Scaling for Marked Hawkes Counts

Derives the first-moment compensator formula `(3.11)` / `(3.15)` for $\mathbb{E}[N(t, A)]$,
establishes the Volterra convolution equation of Lemma 3.1 (`\label{lem:0}`, `(3.10)`), solves
it explicitly via the resolvent in Lemma 3.2 (`\label{lem:1}`, `(3.14)`), and proves uniform
first-moment functional LLN scaling in Lemma 3.3 (`\label{lem:2}`, `(3.16)`) and Remark 3.4
(`\label{Lem2-lambda}`, `(3.19)`) of `arXiv:2510.24293v1` (Section 3).

## Main declarations

- `IsMarkedHawkesThinning.integrable_count`,
  `IsMarkedHawkesThinning.integral_count_eq_Q_mul_integral_intensity`:
  integrability and compensator identity
  $\mathbb{E}[N(t, A)] = Q(A) \int_0^t \mathbb{E}[\lambda(s)]\,ds$.
- `IsMarkedHawkesThinning.integral_count_eq_volterra`: Lemma 3.1 (`\label{lem:0}`, `(3.10)`).
- `IsMarkedHawkesThinning.integral_count_eq_resolvent`: Lemma 3.2 (`\label{lem:1}`, `(3.14)`).
- `IsMarkedHawkesThinning.tendsto_sSup_inv_mul_integral_count_sub`:
  Lemma 3.3 (`\label{lem:2}`, `(3.16)`).
- `IsMarkedHawkesThinning.tendsto_sSup_inv_mul_integral_intensity_sub`:
  Remark 3.4 (`\label{Lem2-lambda}`, `(3.19)`).

## Source correspondence

`arXiv:2510.24293v1`, Section 3:
- `(3.11)` / `(3.15)`: `integral_count_eq_Q_mul_integral_intensity`.
- Lemma 3.1 (`\label{lem:0}`, `(3.10)`): `integral_count_eq_volterra`.
- Lemma 3.2 (`\label{lem:1}`, `(3.14)`): `integral_count_eq_resolvent`.
- Lemma 3.3 (`\label{lem:2}`, `(3.16)`): `tendsto_sSup_inv_mul_integral_count_sub`.
- Remark 3.4 (`\label{Lem2-lambda}`, `(3.19)`): `tendsto_sSup_inv_mul_integral_intensity_sub`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_24293

section FirstMoment

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} {Q : Measure 𝒳} {m : ℝ} {f : ℝ × 𝒳 → ℝ}
  {N : MarkedPointProcess Ω 𝒳} {𝒩 : Ω → Measure (ℝ × (𝒳 × ℝ))}

namespace IsMarkedHawkesThinning

/-- First-moment compensator identity
$\mathbb{E}[N(t, A)] = Q(A) \int_0^t \mathbb{E}[\lambda(s)] ds$ for $t \ge 0$
(`(3.11)` / `(3.15)`). -/
theorem integrable_and_integral_count_eq_Q_mul_integral_intensity [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ N.count t A ω) P ∧
    ∫ ω, N.count t A ω ∂P =
      Q.real A * ∫ s in Ioc 0 t, ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P := by
  let g : ℝ × 𝒳 → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2
  have hg : Measurable g := measurable_const.indicator (measurable_snd hA)
  have hC : ∀ s x, |g (s, x)| ≤ 1 := fun s x ↦ by
    dsimp only [g]; by_cases hx : x ∈ A <;> simp [hx]
  have hcamp := h.integral_pointMeasure_eq hm hf hf₀ hbdd ht
    (fun s _ ↦ h.integrable_hawkesIntensity hm hf hf₀ hbdd hFi hFlt s)
    (fun s _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s) hg hC
  have hcount_eq (ω : Ω) :
      N.count t A ω = ∫ p in Ioc 0 t ×ˢ univ, g p ∂(N.pointMeasure ω) := by
    rw [MarkedPointProcess.count_def,
      ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
      ← integral_indicator_one (MeasurableSet.prod measurableSet_Ioc hA)]
    congr 1
    ext ⟨s, x⟩
    dsimp only [g]
    by_cases hs : s ∈ Ioc 0 t <;> by_cases hx : x ∈ A <;> simp [hs, hx]
  have hcount_meas : Measurable (fun ω ↦ N.count t A ω) := by
    simp_rw [MarkedPointProcess.count_def]
    exact ((Measure.measurable_coe (MeasurableSet.prod measurableSet_Ioc hA)).comp
      N.measurable_pointMeasure).ennreal_toReal
  have hint_count : Integrable (fun ω ↦ N.count t A ω) P := by
    refine ⟨hcount_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
    let I_ind : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) → ℝ := fun q ↦
      if 0 < q.1.1 ∧ q.1.1 ≤ t ∧ 0 < q.1.2.2 ∧
        q.1.2.2 ≤ hawkesIntensityCfg m f q.2 q.1.1 then 1 else 0
    have hI_pred : IsPredictableConfigIntegrand I_ind := by
      have hgm : Measurable (fun p : ℝ × (𝒳 × ℝ) ↦ if p.1 ≤ t then (1 : ℝ) else 0) :=
        measurable_const.ite (measurableSet_le measurable_fst measurable_const) measurable_const
      have heq : I_ind = fun q ↦
          if 0 < q.1.1 ∧ 0 < q.1.2.2 ∧ q.1.2.2 ≤ hawkesIntensityCfg m f q.2 q.1.1 then
            (if q.1.1 ≤ t then (1 : ℝ) else 0)
          else 0 := by
        ext ⟨p, μ⟩; dsimp only [I_ind]; split_ifs <;> tauto
      rw [heq]
      exact isPredictableConfigIntegrand_hawkesThinned m hf hf₀ hgm
    have hproj : Measurable (fun p : ℝ × (𝒳 × ℝ) ↦ (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h𝒩_m : Measurable 𝒩 := h.isPoissonRandomMeasure.measurable
    have hae_enorm : (fun ω ↦ ‖N.count t A ω‖ₑ) ≤ᵐ[P]
        fun ω ↦ ∫⁻ p, ENNReal.ofReal (I_ind (p, 𝒩 ω)) ∂(𝒩 ω) := by
      filter_upwards [h.ae_explosionTime_eq_top, h.ae_pointMeasure_eq_thinning_map,
        h.ae_hawkesIntensity_eq_hawkesIntensityCfg] with ω hexp hfix hlam
      have hnn : 0 ≤ N.count t A ω := by
        rw [MarkedPointProcess.count_def]; exact measureReal_nonneg
      have hfin : (N.pointMeasure ω) (Ioc 0 t ×ˢ A) < ⊤ :=
        (measure_mono (prod_mono Subset.rfl (subset_univ A))).trans_lt
          (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top t univ hexp)
      rw [Real.eNorm_eq_ofReal hnn, MarkedPointProcess.count_def]
      dsimp only [Measure.real]
      rw [ENNReal.ofReal_toReal hfin.ne]
      classical
      have : SFinite (N.pointMeasure ω) :=
        ⟨⟨_, fun n ↦ by
          cases N.mark n ω with
          | none => dsimp; infer_instance
          | some x => dsimp; split_ifs <;> infer_instance, N.pointMeasure_def ω⟩⟩
      rcases hbdd with ⟨B, hB⟩
      have hfin_Ioo (s : ℝ) (_ : 0 ≤ s) : (N.pointMeasure ω) (Ioo 0 s ×ˢ univ) < ⊤ :=
        (measure_mono (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)).trans_lt
          (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top s univ hexp)
      calc
        (N.pointMeasure ω) (Ioc 0 t ×ˢ A)
            ≤ (N.pointMeasure ω) (Ioc 0 t ×ˢ univ) :=
              measure_mono (prod_mono Subset.rfl (subset_univ A))
        _ = ((𝒩 ω).restrict (hawkesAcceptSet m f (N.pointMeasure ω)))
              ((fun p : ℝ × (𝒳 × ℝ) ↦ (p.1, p.2.1)) ⁻¹' (Ioc 0 t ×ˢ univ)) := by
              conv_lhs => rw [hfix]
              rw [Measure.map_apply hproj (measurableSet_Ioc.prod MeasurableSet.univ)]
        _ = ∫⁻ p, ENNReal.ofReal (I_ind (p, 𝒩 ω)) ∂(𝒩 ω) := by
              rw [Measure.restrict_apply' (measurableSet_hawkesAcceptSet m hf _),
                ← lintegral_indicator_one
                  ((hproj (measurableSet_Ioc.prod MeasurableSet.univ)).inter
                    (measurableSet_hawkesAcceptSet m hf _))]
              refine lintegral_congr fun p ↦ ?_
              rw [hawkesAcceptSet_eq_of_bdd hm hf hf₀ hB hfin_Ioo]
              dsimp only [I_ind]
              rw [Set.indicator_apply]
              simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, mem_univ, and_true,
                mem_ofPred_eq]
              rw [hlam p.1]
              by_cases h1 : (0 < p.1 ∧ p.1 ≤ t) ∧ 0 < p.1 ∧ 0 < p.2.2 ∧
                  p.2.2 ≤ hawkesIntensityCfg m f (𝒩 ω) p.1
              · have h2 : 0 < p.1 ∧ p.1 ≤ t ∧ 0 < p.2.2 ∧
                    p.2.2 ≤ hawkesIntensityCfg m f (𝒩 ω) p.1 :=
                  ⟨h1.1.1, h1.1.2, h1.2.2.1, h1.2.2.2⟩
                simp [h1]
              · have h2 : ¬(0 < p.1 ∧ p.1 ≤ t ∧ 0 < p.2.2 ∧
                    p.2.2 ≤ hawkesIntensityCfg m f (𝒩 ω) p.1) := fun h2 ↦
                  h1 ⟨⟨h2.1, h2.2.1⟩, h2.1, h2.2.2.1, h2.2.2.2⟩
                simp [h1, h2]
    have hmecke := h.isPoissonRandomMeasure.lintegral_mecke
      (ENNReal.measurable_ofReal.comp hI_pred.measurable)
    have hshift_pair (p : ℝ × (𝒳 × ℝ)) (ω : Ω) :
        I_ind (p, 𝒩 ω + Measure.dirac p) = I_ind (p, 𝒩 ω) :=
      eq_of_measurable_productLeftHistory_add_dirac le_rfl p.2
        (hI_pred.measurable_apply p) (𝒩 ω)
    dsimp only [Function.comp_apply] at hmecke
    rw [lintegral_congr fun p ↦ lintegral_congr fun ω ↦
      congrArg ENNReal.ofReal (hshift_pair p ω)] at hmecke
    have hMlam : ∀ s ∈ Ioc 0 t, ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P ≤
        m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) := fun s _ ↦
      h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s
    have hlint_I :
        ∫⁻ q : (ℝ × (𝒳 × ℝ)) × Ω, ENNReal.ofReal (I_ind (q.1, 𝒩 q.2)) ∂(Λ.prod P) < ⊤ := by
      let J : (ℝ × (𝒳 × ℝ)) × Ω → ℝ≥0∞ := fun q ↦
        if 0 < q.1.1 ∧ q.1.1 ≤ t ∧ 0 < q.1.2.2 ∧
          q.1.2.2 ≤ hawkesIntensityCfg m f (𝒩 q.2) q.1.1 then 1 else 0
      have hJ_eq : (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ ENNReal.ofReal (I_ind (q.1, 𝒩 q.2))) = J := by
        ext q; dsimp only [I_ind, J]; split_ifs <;> simp
      have hJ_m : Measurable J := by
        rw [← hJ_eq]
        exact (ENNReal.measurable_ofReal.comp hI_pred.measurable).comp
          (measurable_fst.prodMk (h𝒩_m.comp measurable_snd))
      have hinner (ω : Ω) : (∫⁻ p : ℝ × (𝒳 × ℝ), J (p, ω) ∂Λ) =
          ∫⁻ s in Ioc 0 t, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) := by
        dsimp only [Λ]
        rw [lintegral_prod (fun p : ℝ × (𝒳 × ℝ) ↦ J (p, ω))
          (hJ_m.comp (measurable_id.prodMk measurable_const)).aemeasurable,
          ← lintegral_indicator measurableSet_Ioc]
        have hcongr : (∫⁻ s in Ioi (0 : ℝ),
            ∫⁻ yz : 𝒳 × ℝ, J ((s, yz), ω) ∂(Q.prod (volume.restrict (Ioi (0 : ℝ))))) =
            ∫⁻ s in Ioi (0 : ℝ), (Ioc 0 t).indicator
              (fun s ↦ ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s)) s := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          by_cases hst : s ≤ t
          · rw [indicator_of_mem (mem_Ioc.mpr ⟨hs, hst⟩)]
            have hm_s : Measurable (fun yz : 𝒳 × ℝ ↦ J ((s, yz), ω)) :=
              hJ_m.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
            rw [lintegral_prod _ hm_s.aemeasurable]
            have hz_eq (x : 𝒳) : (∫⁻ z in Ioi (0 : ℝ), J ((s, (x, z)), ω)) =
                ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) := by
              rw [← lintegral_indicator measurableSet_Ioi]
              have hind : (Ioi (0 : ℝ)).indicator (fun z ↦ J ((s, (x, z)), ω)) =
                  (Ioc 0 (hawkesIntensityCfg m f (𝒩 ω) s)).indicator (fun _ ↦ 1) := by
                ext z
                by_cases hz0 : 0 < z
                · rw [indicator_of_mem (mem_Ioi.mpr hz0)]
                  dsimp only [J]
                  by_cases hz : z ≤ hawkesIntensityCfg m f (𝒩 ω) s
                  · rw [indicator_of_mem (mem_Ioc.mpr ⟨hz0, hz⟩),
                      ite_eq_left_iff.mpr (by tauto)]
                  · have hnot : z ∉ Ioc 0 (hawkesIntensityCfg m f (𝒩 ω) s) := fun h ↦ hz h.2
                    rw [indicator_of_notMem hnot, ite_eq_right_iff.mpr (by tauto)]
                · have hnot : z ∉ Ioc 0 (hawkesIntensityCfg m f (𝒩 ω) s) := fun h ↦ hz0 h.1
                  simp [indicator_of_notMem (mem_Ioi.not.mpr hz0), indicator_of_notMem hnot]
              rw [hind, lintegral_indicator_const measurableSet_Ioc, one_mul,
                Real.volume_Ioc, sub_zero]
            simp_rw [hz_eq, lintegral_const, measure_univ, mul_one]
          · have hs_not : s ∉ Ioc 0 t := fun h ↦ hst h.2
            rw [indicator_of_notMem hs_not]
            have hzero : ∀ yz : 𝒳 × ℝ, J ((s, yz), ω) = 0 := fun yz ↦ by
              dsimp [J]; simp [hst]
            simp_rw [hzero]; exact lintegral_zero
        rw [hcongr, ← lintegral_indicator measurableSet_Ioi]
        congr 1; ext x; rw [indicator_indicator, inter_eq_right.mpr Ioc_subset_Ioi_self]
      rw [hJ_eq, lintegral_prod_symm _ hJ_m.aemeasurable, lintegral_congr fun ω ↦ hinner ω]
      have hmeas_cfg :
          Measurable (fun q : Ω × ℝ ↦ ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 q.1) q.2)) :=
        ENNReal.measurable_ofReal.comp
          (@Measurable.comp (Ω × ℝ) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
            inferInstance inferInstance inferInstance
            (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
            (fun q ↦ (𝒩 q.1, q.2))
            (measurable_hawkesIntensityCfg m hf hf₀)
            (Measurable.prodMk (h𝒩_m.comp measurable_fst) measurable_snd))
      have hswap :
          (∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s)) ∂P) =
            ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ ω, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) ∂P :=
        lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioc (0 : ℝ) t))
          hmeas_cfg.aemeasurable
      refine hswap.trans_lt ?_
      have hae_s : ∀ s ∈ Ioc 0 t,
          (∫⁻ ω, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) ∂P) ≤
            ENNReal.ofReal (m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)) := by
        intro s hs
        have hae_eq : (fun ω ↦ ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s)) =ᵐ[P]
            fun ω ↦ ENNReal.ofReal (hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) := by
          filter_upwards [h.ae_hawkesIntensity_eq_hawkesIntensityCfg] with ω hω
          rw [hω s]
        rw [lintegral_congr_ae hae_eq,
          ← ofReal_integral_eq_lintegral_ofReal
            (h.integrable_hawkesIntensity hm hf hf₀ hbdd hFi hFlt s)
            (Eventually.of_forall fun ω ↦ hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
        exact ENNReal.ofReal_le_ofReal (hMlam s hs)
      calc
        ∫⁻ s in Ioc 0 t, ∫⁻ ω, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) ∂P
            ≤ ∫⁻ _ in Ioc 0 t,
                ENNReal.ofReal (m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)) :=
              setLIntegral_mono' measurableSet_Ioc hae_s
        _ = ENNReal.ofReal (m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)) * ENNReal.ofReal t := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    rw [← lintegral_prod (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ ENNReal.ofReal (I_ind (q.1, 𝒩 q.2)))
      ((ENNReal.measurable_ofReal.comp hI_pred.measurable).comp
        (measurable_fst.prodMk (h𝒩_m.comp measurable_snd))).aemeasurable] at hmecke
    exact (lintegral_mono_ae hae_enorm).trans_lt (hmecke.trans_lt hlint_I)
  refine ⟨hint_count, ?_⟩
  simp_rw [hcount_eq]
  rw [hcamp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have hg_int : (∫ x, g (s, x) ∂Q) = Q.real A := by
    dsimp only [g]
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  rw [hg_int]

theorem integrable_count [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ N.count t A ω) P :=
  (h.integrable_and_integral_count_eq_Q_mul_integral_intensity hm hf hf₀ hbdd hFi hFlt hA ht).1

theorem integral_count_eq_Q_mul_integral_intensity [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, N.count t A ω ∂P =
      Q.real A * ∫ s in Ioc 0 t, ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P :=
  (h.integrable_and_integral_count_eq_Q_mul_integral_intensity hm hf hf₀ hbdd hFi hFlt hA ht).2

/-- **Lemma 3.1** (`\label{lem:0}`, `(3.10)`): Volterra convolution equation for the expected
marked count $\mathbb{E}[N(t, A)] = Q(A) t m + \int_0^t F(t - s) \mathbb{E}[N(s, A)] ds$ for
$t \ge 0$. -/
theorem integral_count_eq_volterra [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, N.count t A ω ∂P =
      Q.real A * t * m +
        halfLineConv (hawkesMeanKernel Q f) (fun s ↦ ∫ ω, N.count s A ω ∂P) t := by
  let F := hawkesMeanKernel Q f
  have hF₀ : ∀ u ≥ 0, 0 ≤ F u := fun u _ ↦ hawkesMeanKernel_nonneg Q hf₀ u
  have h𝒩_m : Measurable 𝒩 := h.isPoissonRandomMeasure.measurable
  rcases hbdd with ⟨B, hB⟩
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ t x, f (t, x) ≤ B₀ := fun t x ↦ (hB t x).trans (le_max_left B 0)
  let Mlam : ℝ := m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)
  let elam : ℝ → ℝ := fun u ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u ∂P
  have hcfg_m : Measurable (fun q : Ω × ℝ ↦ hawkesIntensityCfg m f (𝒩 q.1) q.2) :=
    @Measurable.comp (Ω × ℝ) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
      inferInstance inferInstance inferInstance
      (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
      (fun q ↦ (𝒩 q.1, q.2))
      (measurable_hawkesIntensityCfg m hf hf₀)
      (Measurable.prodMk (h𝒩_m.comp measurable_fst) measurable_snd)
  have helam_aesm : AEStronglyMeasurable elam volume :=
    (hcfg_m.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable.congr
      (Eventually.of_forall fun s ↦ integral_congr_ae
        (h.ae_hawkesIntensity_eq_hawkesIntensityCfg.mono fun ω hω ↦ (hω s).symm))
  have helam_int (r : ℝ) : IntegrableOn elam (Icc 0 r) := by
    unfold IntegrableOn
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Mlam)).mono'
      helam_aesm.restrict
      ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω ↦
          hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
        exact h.integral_hawkesIntensity_le hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt s)
  have hconv_elam_int : IntegrableOn (halfLineConv F elam) (Icc 0 t) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
      (C := B₀ * Mlam * max t 0)).mono' ?_ ?_
    · have haesm_hc : AEStronglyMeasurable (halfLineConv F elam) volume := by
        have heq : halfLineConv F elam =
            (Ici (0 : ℝ)).indicator (fun u ↦ elam u - m) := by
          ext u
          by_cases hu : 0 ≤ u
          · rw [indicator_of_mem (mem_Ici.mpr hu)]
            linarith [h.integral_hawkesIntensity_eq_volterra hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt hu]
          · rw [indicator_of_notMem (mem_Ici.not.mpr hu),
              halfLineConv_apply, Icc_eq_empty_of_lt (not_le.mp hu), Measure.restrict_empty,
              integral_zero_measure]
        rw [heq]
        exact (helam_aesm.sub (measurable_const.aestronglyMeasurable (μ := volume))).indicator
          measurableSet_Ici
      exact haesm_hc.restrict
    · refine (ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ ?_
      rw [halfLineConv_comm (hawkesMeanKernel Q f) elam u, halfLineConv_apply, Real.norm_eq_abs,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun s hs ↦
          mul_nonneg (integral_nonneg fun ω ↦ hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)
            (hF₀ (u - s) (sub_nonneg.mpr hs.2)))]
      calc
        ∫ s in Icc 0 u, elam s * F (u - s)
            ≤ ∫ _ in Icc 0 u, Mlam * B₀ :=
              setIntegral_mono_on
                ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := Mlam * B₀)).mono'
                  (helam_aesm.mul ((measurable_hawkesMeanKernel hf).comp
                    (measurable_const.sub measurable_id)).aestronglyMeasurable).restrict
                  ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
                      (integral_nonneg fun ω ↦ hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)
                      (hF₀ (u - s) (sub_nonneg.mpr hs.2)))]
                    exact mul_le_mul
                      (h.integral_hawkesIntensity_le hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt s)
                      (hawkesMeanKernel_le_of_bdd hB₀ hB' _)
                      (hF₀ (u - s) (sub_nonneg.mpr hs.2))
                      (mul_nonneg hm (add_nonneg zero_le_one
                        (setIntegral_nonneg measurableSet_Ici fun r _ ↦
                          hawkesResolvent_nonneg Q f r)))))
                (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
                fun s hs ↦ mul_le_mul
                  (h.integral_hawkesIntensity_le hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt s)
                  (hawkesMeanKernel_le_of_bdd hB₀ hB' _)
                  (hF₀ (u - s) (sub_nonneg.mpr hs.2))
                  (mul_nonneg hm (add_nonneg zero_le_one
                    (setIntegral_nonneg measurableSet_Ici fun r _ ↦
                      hawkesResolvent_nonneg Q f r)))
        _ = B₀ * Mlam * u := by
              rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
                ENNReal.toReal_ofReal hu.1, smul_eq_mul]
              ring
        _ ≤ B₀ * Mlam * max t 0 :=
              mul_le_mul_of_nonneg_left (hu.2.trans (le_max_left t 0))
                (mul_nonneg hB₀ (mul_nonneg hm (add_nonneg zero_le_one
                  (setIntegral_nonneg measurableSet_Ici fun r _ ↦ hawkesResolvent_nonneg Q f r))))
  have hF_bnd : ∀ s ∈ Icc 0 t, |F s| ≤ B₀ := fun s hs ↦ by
    rw [abs_of_nonneg (hF₀ s hs.1)]
    exact hawkesMeanKernel_le_of_bdd hB₀ hB' s
  have hassoc1 := halfLineConv_assoc (measurable_const (a := (1 : ℝ))) ⟨1, fun _ _ ↦ by simp⟩
    (measurable_hawkesMeanKernel hf) ⟨B₀, hF_bnd⟩ (helam_int t) (le_rfl : t ≤ t)
  have hassoc2 := halfLineConv_assoc (measurable_hawkesMeanKernel hf) ⟨B₀, hF_bnd⟩
    (measurable_const (a := (1 : ℝ))) ⟨1, fun _ _ ↦ by simp⟩ (helam_int t) (le_rfl : t ≤ t)
  have h1F : halfLineConv (fun _ ↦ (1 : ℝ)) F = halfLineConv F (fun _ ↦ 1) :=
    funext fun s ↦ halfLineConv_comm _ _ s
  have h1_conv_elam :
      halfLineConv (fun _ ↦ (1 : ℝ)) elam = fun s ↦ ∫ u in Ioc 0 s, elam u := by
    ext s
    rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_one _
  have h1_conv_hc :
      halfLineConv (fun _ ↦ (1 : ℝ)) (halfLineConv F elam) t =
        ∫ u in Ioc 0 t, halfLineConv F elam u := by
    rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_one _
  have hstep_int :
      (∫ u in Ioc 0 t, elam u) =
        t * m + halfLineConv F (fun s ↦ ∫ u in Ioc 0 s, elam u) t := by
    have hcongr : (∫ u in Ioc 0 t, elam u) = ∫ u in Ioc 0 t, (m + halfLineConv F elam u) :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
        h.integral_hawkesIntensity_eq_volterra hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt hu.1.le
    have hswap_conv :
        ∫ u in Ioc 0 t, halfLineConv F elam u =
          halfLineConv F (fun s ↦ ∫ u in Ioc 0 s, elam u) t := by
      rw [← h1_conv_hc, ← hassoc1, h1F, hassoc2, h1_conv_elam]
    rw [hcongr, integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hconv_elam_int.mono_set Ioc_subset_Icc_self),
      setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht,
      smul_eq_mul, hswap_conv]
  rw [h.integral_count_eq_Q_mul_integral_intensity hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt hA ht,
    hstep_int, mul_add]
  congr 1
  · ring
  · rw [halfLineConv_comm, halfLineConv_apply, halfLineConv_comm F, halfLineConv_apply,
      mul_comm (Q.real A), ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    rw [h.integral_count_eq_Q_mul_integral_intensity hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt hA hs.1]
    ring

/-- **Lemma 3.2** (`\label{lem:1}`, `(3.14)`): Explicit resolvent formula for the expected marked
count $\mathbb{E}[N(t, A)] = Q(A) (t m + m \int_0^t s R(t - s) ds)$ for $t \ge 0$. -/
theorem integral_count_eq_resolvent [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, N.count t A ω ∂P =
      Q.real A * (t * m + m * ∫ s in Icc 0 t, s * hawkesResolvent Q f (t - s)) := by
  let F := hawkesMeanKernel Q f
  have hF₀ : ∀ u ≥ 0, 0 ≤ F u := fun u _ ↦ hawkesMeanKernel_nonneg Q hf₀ u
  rcases hbdd with ⟨B, hB⟩
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ t x, f (t, x) ≤ B₀ := fun t x ↦ (hB t x).trans (le_max_left B 0)
  have hR_m : Measurable (hawkesResolvent Q f) := measurable_hawkesResolvent hf
  have hR_bdd : ∀ s ∈ Icc 0 t, ‖hawkesResolvent Q f s‖ ≤
      B₀ / (1 - ∫ r in Ici 0, F r) := fun s _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hawkesResolvent_nonneg Q f s)]
    exact hawkesResolvent_le_of_bdd hf hf₀ hFi hFlt hB' s
  have hinner_m : Measurable (fun u : ℝ ↦ ∫ r in Icc 0 u, hawkesResolvent Q f (u - r)) := by
    have heq : (fun u : ℝ ↦ ∫ r in Icc 0 u, hawkesResolvent Q f (u - r)) =
        halfLineConv (fun _ ↦ 1) (hawkesResolvent Q f) := by
      ext u
      by_cases hu : 0 ≤ u
      · rw [halfLineConv_apply]
        exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ (one_mul _).symm
      · rw [Icc_eq_empty_of_lt (not_le.mp hu), Measure.restrict_empty, integral_zero_measure,
          halfLineConv_apply, Icc_eq_empty_of_lt (not_le.mp hu), Measure.restrict_empty,
          integral_zero_measure]
    rw [heq]
    have h1_conv_R (u : ℝ) :
        halfLineConv (fun _ ↦ (1 : ℝ)) (hawkesResolvent Q f) u =
          if 0 ≤ u then ∫ r in Icc 0 u, hawkesResolvent Q f r else 0 := by
      by_cases hu : 0 ≤ u
      · simp only [hu, ↓reduceIte]
        rw [halfLineConv_comm, halfLineConv_apply]
        exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_one _
      · simp only [hu, ↓reduceIte]
        rw [halfLineConv_apply, Icc_eq_empty_of_lt (not_le.mp hu), Measure.restrict_empty,
          integral_zero_measure]
    rw [funext h1_conv_R]
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    have hmono : Monotone (fun u : ℝ ↦ ∫ r in Icc 0 u, hawkesResolvent Q f r) := by
      intro u₁ u₂ hu₁₂
      by_cases hu₂ : u₂ < 0
      · simp [Icc_eq_empty_of_lt (hu₁₂.trans_lt hu₂), Icc_eq_empty_of_lt hu₂]
      · push Not at hu₂
        by_cases hu₁ : u₁ < 0
        · simp only [Icc_eq_empty_of_lt hu₁, Measure.restrict_empty, integral_zero_measure]
          exact setIntegral_nonneg measurableSet_Icc fun r _ ↦ hawkesResolvent_nonneg Q f r
        · push Not at hu₁
          exact setIntegral_mono_set
            ((integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt).mono_set Icc_subset_Ici_self)
            (ae_restrict_of_forall_mem measurableSet_Icc fun r _ ↦ hawkesResolvent_nonneg Q f r)
            (Eventually.of_forall (Icc_subset_Icc_right hu₁₂))
    exact hmono.measurable
  have hinner_int :
      IntegrableOn (fun u ↦ ∫ r in Icc 0 u, hawkesResolvent Q f (u - r)) (Icc 0 t) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
      (C := (B₀ / (1 - ∫ r in Ici 0, F r)) * max t 0)).mono'
      hinner_m.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun r _ ↦
      hawkesResolvent_nonneg Q f _)]
    calc
      ∫ r in Icc 0 u, hawkesResolvent Q f (u - r)
          ≤ ∫ _ in Icc 0 u, B₀ / (1 - ∫ r in Ici 0, F r) :=
            setIntegral_mono_on
              ((integrableOn_const (hs := measure_Icc_lt_top.ne)).mono'
                (hR_m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
                ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦
                  hR_bdd _ ⟨sub_nonneg.mpr hr.2, (sub_le_self u hr.1).trans hu.2⟩))
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
              fun r _ ↦ hawkesResolvent_le_of_bdd hf hf₀ hFi hFlt hB' _
      _ = (B₀ / (1 - ∫ r in Ici 0, F r)) * u := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal hu.1, smul_eq_mul, mul_comm]
      _ ≤ (B₀ / (1 - ∫ r in Ici 0, F r)) * max t 0 :=
            mul_le_mul_of_nonneg_left (hu.2.trans (le_max_left t 0))
              (div_nonneg hB₀ (sub_nonneg.mpr hFlt.le))
  rw [h.integral_count_eq_Q_mul_integral_intensity hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt hA ht,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  congr 1
  have hcongr : (∫ u in Icc 0 t, ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u ∂P) =
      ∫ u in Icc 0 t, (m + m * ∫ r in Icc 0 u, hawkesResolvent Q f (u - r)) :=
    setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
      rw [h.integral_hawkesIntensity_eq_resolvent hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt hu.1]; ring
  rw [hcongr, integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (hinner_int.const_mul m), setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal ht, smul_eq_mul, integral_const_mul,
    setIntegral_Icc_setIntegral_Icc_sub_eq
      ((integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt).mono_set Icc_subset_Ici_self)]

/-- **Lemma 3.3** (`\label{lem:2}`, `(3.16)`): Uniform first-moment functional LLN scaling
$\lim_{T \to \infty} \sup_{v \in [0, b]}
|T^{-1} \mathbb{E}[N(Tv, A)] - v m Q(A) (\|R\|_{L^1} + 1)| = 0$
for every $b \ge 0$. -/
theorem tendsto_sSup_inv_mul_integral_count_sub [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (hFm : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0))
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {b : ℝ} (hb : 0 ≤ b) :
    Tendsto
      (fun T : ℝ ↦ sSup ((fun v ↦
        |T⁻¹ * (∫ ω, N.count (T * v) A ω ∂P) -
          v * m * Q.real A * ((∫ s in Ici 0, hawkesResolvent Q f s) + 1)|) '' Icc 0 b))
      atTop (𝓝 0) := by
  have hlim := tendsto_sSup_abs_hawkesScaling_remainder hf hf₀ hFi hFlt hFm m (Q.real A) hb
  refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT ↦ ?_)
  congr 1
  ext y
  simp only [mem_image]
  refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  rw [h.integral_count_eq_resolvent hm hf hf₀ hbdd hFi hFlt hA
    (mul_nonneg hT.le hv.1)]

/-- **Remark 3.4** (`\label{Lem2-lambda}`, `(3.19)`): Equivalent cumulative mean-intensity form
$\lim_{T \to \infty} \sup_{v \in [0, b]}
|T^{-1} \int_0^{Tv} \mathbb{E}[\lambda(t)] dt - v m (\|R\|_{L^1} + 1)| = 0$
for every $b \ge 0$. -/
theorem tendsto_sSup_inv_mul_integral_intensity_sub [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (hFm : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0))
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto
      (fun T : ℝ ↦ sSup ((fun v ↦
        |T⁻¹ * (∫ s in Ioc 0 (T * v),
            ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P) -
          v * m * ((∫ s in Ici 0, hawkesResolvent Q f s) + 1)|) '' Icc 0 b))
      atTop (𝓝 0) := by
  have huniv := h.tendsto_sSup_inv_mul_integral_count_sub hm hf hf₀ hbdd hFi hFlt hFm
    MeasurableSet.univ hb
  refine huniv.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT ↦ ?_)
  congr 1
  ext y
  simp only [mem_image]
  refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  rw [h.integral_count_eq_Q_mul_integral_intensity hm hf hf₀ hbdd hFi hFlt
    MeasurableSet.univ (mul_nonneg hT.le hv.1), probReal_univ, one_mul, mul_one]

end IsMarkedHawkesThinning

end FirstMoment

end Papers.arxiv_2510_24293
