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

public import Papers.arxiv_2510_24293.HawkesKabanov
public import Papers.arxiv_2510_24293.ScalingAsymptotics
public import Papers.arxiv_2510_24293.VolterraRenewal

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mean Intensity Volterra Equation and Uniform First-Moment Bound

Establishes the uniform $L^1(P)$ bound on the marked Hawkes intensity via Mecke–Picard induction
(`(3.9)`) and derives the convolution Volterra equation `(3.3)` and explicit resolvent
representation `(3.5)` for $\mathbb{E}[\lambda(t)]$ in `arXiv:2510.24293v1` (Section 3).

## Main declarations

- `IsMarkedHawkesThinning.integrable_hawkesIntensity`,
  `IsMarkedHawkesThinning.integral_hawkesIntensity_le`:
  integrability and uniform bound $\sup_{t \ge 0} \mathbb{E}[\lambda(t)] < \infty$ (`(3.9)`).
- `IsMarkedHawkesThinning.integral_hawkesIntensity_eq_volterra`:
  mean intensity Volterra equation `(3.3)`.
- `IsMarkedHawkesThinning.integral_hawkesIntensity_eq_resolvent`:
  explicit resolvent solution `(3.5)`.

## Source correspondence

`arXiv:2510.24293v1`, Section 3:
- `(3.3)`–`(3.5)`, `(3.9)`:
  `integral_hawkesIntensity_eq_volterra`, `integral_hawkesIntensity_eq_resolvent`,
  `integral_hawkesIntensity_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_24293

section MeanIntensity

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} {Q : Measure 𝒳} {m : ℝ} {f : ℝ × 𝒳 → ℝ}
  {N : MarkedPointProcess Ω 𝒳} {𝒩 : Ω → Measure (ℝ × (𝒳 × ℝ))}

private lemma volume_Ioi_ofReal_le (c : ℝ≥0∞) :
    volume {z : ℝ | 0 < z ∧ ENNReal.ofReal z ≤ c} = c := by
  by_cases hc : c = ⊤
  · subst hc
    have heq : {z : ℝ | 0 < z ∧ ENNReal.ofReal z ≤ ⊤} = Ioi 0 := by ext z; simp
    rw [heq, Real.volume_Ioi]
  · have hcr : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc
    have heq : {z : ℝ | 0 < z ∧ ENNReal.ofReal z ≤ c} = Ioc 0 c.toReal := by
      ext z
      change 0 < z ∧ ENNReal.ofReal z ≤ c ↔ 0 < z ∧ z ≤ c.toReal
      exact and_congr_right fun _ ↦
        ⟨fun h ↦ (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (hcr.symm ▸ h),
         fun h ↦ hcr ▸ (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mpr h⟩
    rw [heq, Real.volume_Ioc, sub_zero, hcr]

private lemma integral_Ioc_kernelIter_conv_eq [IsProbabilityMeasure Q] {B : ℝ}
    (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x)) (hB : ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0)) (j : ℕ) {t : ℝ} (_ht : 0 ≤ t) :
    ∫ s in Ioc 0 t,
      hawkesMeanKernel Q f (t - s) *
        (∫ r in Ioc 0 s, hawkesKernelIter (hawkesMeanKernel Q f) j r) =
      ∫ r in Ioc 0 t, hawkesKernelIter (hawkesMeanKernel Q f) (j + 1) r := by
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (by rw [measure_univ (μ := Q)]; exact one_ne_zero)
  let F := hawkesMeanKernel Q f
  have hB₀ : 0 ≤ B := (hf₀ 0 x₀).trans (hB 0 x₀)
  have hFm : Measurable F := measurable_hawkesMeanKernel hf
  have hF₀ : ∀ u ≥ 0, 0 ≤ F u := fun u _ ↦ hawkesMeanKernel_nonneg Q hf₀ u
  have hFB : ∀ u ≥ 0, F u ≤ B := fun u _ ↦ hawkesMeanKernel_le_of_bdd hB₀ hB u
  have hF_abs : ∀ s ∈ Icc 0 t, |F s| ≤ B := fun s hs ↦ by
    rw [abs_of_nonneg (hF₀ s hs.1)]; exact hFB s hs.1
  let B_j : ℝ := B * (∫ u in Ici 0, F u) ^ j
  have hFj_abs : ∀ s ∈ Icc 0 t, |hawkesKernelIter F j s| ≤ B_j := fun s hs ↦ by
    rw [abs_of_nonneg (hawkesKernelIter_nonneg hF₀ j hs.1)]
    exact hawkesKernelIter_le_of_bdd hFm hF₀ hFi hFB j hs.1
  have hassoc := halfLineConv_assoc hFm ⟨B, hF_abs⟩ (measurable_hawkesKernelIter hFm j)
    ⟨B_j, hFj_abs⟩ (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)) le_rfl
  have hRHS_eq : halfLineConv (halfLineConv F (hawkesKernelIter F j)) (fun _ ↦ 1) t =
      ∫ r in Ioc 0 t, hawkesKernelIter (hawkesMeanKernel Q f) (j + 1) r := by
    rw [halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    rw [mul_one, halfLineConv_comm F (hawkesKernelIter F j) r, ← hawkesKernelIter_succ]
  have hLHS_conv : halfLineConv F (halfLineConv (hawkesKernelIter F j) (fun _ ↦ 1)) t =
      ∫ s in Ioc 0 t, F (t - s) * ∫ r in Ioc 0 s, hawkesKernelIter F j r := by
    rw [halfLineConv_comm F (halfLineConv (hawkesKernelIter F j) (fun _ ↦ 1)) t,
      halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, mul_comm]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ mul_one _
  exact hLHS_conv.symm.trans (hassoc.symm.trans hRHS_eq)

private lemma lintegral_hawkesIntensityENN_hawkesThinIter_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    ∀ (k : ℕ) {t : ℝ}, 0 ≤ t →
      (∫⁻ ω, hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) t ∂P) ≤
        ENNReal.ofReal (m * (1 + ∑ j ∈ Finset.range k,
          ∫ s in Ioc 0 t, hawkesKernelIter (hawkesMeanKernel Q f) j s)) := by
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (by rw [measure_univ (μ := Q)]; exact one_ne_zero)
  let F := hawkesMeanKernel Q f
  have hF₀ : ∀ u ≥ 0, 0 ≤ F u := fun u _ ↦ hawkesMeanKernel_nonneg Q hf₀ u
  have hproj : Measurable (fun p : ℝ × (𝒳 × ℝ) ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h𝒩_m : Measurable 𝒩 := h.isPoissonRandomMeasure.measurable
  intro k
  induction k with
  | zero =>
      intro t ht
      simp [hawkesIntensityENN_of_nonneg m f _ ht, hawkesThinIter_zero]
  | succ k ih =>
      intro t ht
      rcases hbdd with ⟨B, hB⟩
      have hB₀ : 0 ≤ B := (hf₀ 0 x₀).trans (hB 0 x₀)
      let hlam_m := measurable_hawkesIntensityENN_hawkesThinIter m hf
      have hm_iter : Measurable
          (fun ω ↦ hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) (k + 1)) t) :=
        (hlam_m (k + 1)).comp (h𝒩_m.prodMk measurable_const)
      let u : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) → ℝ≥0∞ := fun q ↦
        if 0 < q.1.1 ∧ q.1.1 < t ∧ 0 < q.1.2.2 ∧
            ENNReal.ofReal q.1.2.2 ≤ hawkesIntensityENN m f (hawkesThinIter m f q.2 k) q.1.1
        then ENNReal.ofReal (f (t - q.1.1, q.1.2.1)) else 0
      have hu_m : Measurable u := by
        have hset : MeasurableSet {q : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) |
            0 < q.1.1 ∧ q.1.1 < t ∧ 0 < q.1.2.2 ∧
              ENNReal.ofReal q.1.2.2 ≤
                hawkesIntensityENN m f (hawkesThinIter m f q.2 k) q.1.1} :=
          (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
            ((measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const).inter
              ((measurableSet_lt measurable_const
                  (measurable_snd.comp (measurable_snd.comp measurable_fst))).inter
                (measurableSet_le (ENNReal.measurable_ofReal.comp
                    (measurable_snd.comp (measurable_snd.comp measurable_fst)))
                  ((hlam_m k).comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))))
        exact (ENNReal.measurable_ofReal.comp
          (hf.comp ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_fst))))).ite
          hset measurable_const
      have hpt (ω : Ω) :
          hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) (k + 1)) t ≤
            ENNReal.ofReal m + ∫⁻ p : ℝ × (𝒳 × ℝ), u (p, 𝒩 ω) ∂(𝒩 ω) := by
        rw [hawkesIntensityENN_of_nonneg m f _ ht]
        refine add_le_add le_rfl ?_
        have htrunc_sf : SFinite (truncCfg (𝒩 ω)) := by
          have : ∀ j : ℕ, IsFiniteMeasure ((𝒩 ω).restrict (cfgDisjointCell 𝒳 j (𝒩 ω))) := fun j ↦
            ⟨by
              rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
              exact ((measure_mono sdiff_subset).trans
                (measure_cfgOpenSublevel_le 𝒳 _ _ (𝒩 ω))).trans_lt ENNReal.coe_lt_top⟩
          rw [truncCfg_def]; infer_instance
        have hiter_sf : SFinite (hawkesThinIter m f (𝒩 ω) k) :=
          sFinite_hawkesThinIter m hf (𝒩 ω) k
        have hstep_sf : SFinite (hawkesThinIter m f (𝒩 ω) (k + 1)) :=
          sFinite_hawkesThinIter m hf (𝒩 ω) (k + 1)
        let g₀ : ℝ × 𝒳 → ℝ≥0∞ :=
          (Ioo 0 t ×ˢ (univ : Set 𝒳)).indicator (fun q ↦ ENNReal.ofReal (f (t - q.1, q.2)))
        have hg₀ : Measurable g₀ :=
          (ENNReal.measurable_ofReal.comp
            (hf.comp ((measurable_const.sub measurable_fst).prodMk
              measurable_snd))).indicator (measurableSet_Ioo.prod MeasurableSet.univ)
        calc
          ∫⁻ q in Ioo 0 t ×ˢ univ, ENNReal.ofReal (f (t - q.1, q.2))
              ∂(hawkesThinIter m f (𝒩 ω) (k + 1))
              = ∫⁻ p : ℝ × (𝒳 × ℝ), u (p, 𝒩 ω) ∂(truncCfg (𝒩 ω)) := by
                change ∫⁻ q in Ioo 0 t ×ˢ univ, ENNReal.ofReal (f (t - q.1, q.2))
                    ∂(hawkesThinStep m f (truncCfg (𝒩 ω)) (hawkesThinIter m f (𝒩 ω) k)) = _
                rw [hawkesThinStep_def,
                  ← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
                  lintegral_map' hg₀.aemeasurable hproj.aemeasurable,
                  ← lintegral_indicator (measurableSet_hawkesAcceptSet m hf _)]
                refine lintegral_congr fun p ↦ ?_
                dsimp only [u, g₀]
                rw [hawkesAcceptSet_def, Set.indicator_apply, Set.indicator_apply]
                simp only [mem_ofPred_eq, mem_prod, mem_Ioo, mem_univ, and_true]
                split_ifs <;> tauto
          _ ≤ ∫⁻ p : ℝ × (𝒳 × ℝ), u (p, 𝒩 ω) ∂(𝒩 ω) :=
                lintegral_mono' (truncCfg_le (𝒩 ω)) le_rfl
      have hmecke := h.isPoissonRandomMeasure.lintegral_mecke hu_m
      have hshift (p : ℝ × (𝒳 × ℝ)) (ω : Ω) :
          u (p, 𝒩 ω + Measure.dirac p) = u (p, 𝒩 ω) := by
        dsimp only [u]
        rw [hawkesIntensityENN_hawkesThinIter_add_dirac m hf (𝒩 ω) p k]
      simp_rw [hshift] at hmecke
      let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
      have hinner_Λ (ω : Ω) : (∫⁻ p : ℝ × (𝒳 × ℝ), u (p, 𝒩 ω) ∂Λ) =
          ∫⁻ s in Ioo 0 t,
            ENNReal.ofReal (F (t - s)) * hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) s := by
        dsimp only [Λ]
        rw [lintegral_prod (fun p : ℝ × (𝒳 × ℝ) ↦ u (p, 𝒩 ω))
          (hu_m.comp (measurable_id.prodMk measurable_const)).aemeasurable,
          ← lintegral_indicator measurableSet_Ioo]
        have hcongr : (∫⁻ s in Ioi (0 : ℝ),
            ∫⁻ yz : 𝒳 × ℝ, u ((s, yz), 𝒩 ω) ∂(Q.prod (volume.restrict (Ioi (0 : ℝ))))) =
            ∫⁻ s in Ioi (0 : ℝ), (Ioo 0 t).indicator
              (fun s ↦ ENNReal.ofReal (F (t - s)) *
                hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) s) s := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          by_cases hst : s < t
          · rw [indicator_of_mem (mem_Ioo.mpr ⟨hs, hst⟩)]
            have hm_s : Measurable (fun yz : 𝒳 × ℝ ↦ u ((s, yz), 𝒩 ω)) :=
              hu_m.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
            rw [lintegral_prod _ hm_s.aemeasurable]
            have hz_eq (x : 𝒳) : (∫⁻ z in Ioi (0 : ℝ), u ((s, (x, z)), 𝒩 ω)) =
                ENNReal.ofReal (f (t - s, x)) *
                  hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) s := by
              rw [← lintegral_indicator measurableSet_Ioi]
              let S_z : Set ℝ := {z : ℝ | 0 < z ∧
                ENNReal.ofReal z ≤ hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) s}
              have hSz_m : MeasurableSet S_z :=
                (measurableSet_lt measurable_const measurable_id).inter
                  (measurableSet_le ENNReal.measurable_ofReal measurable_const)
              have hind : (Ioi (0 : ℝ)).indicator (fun z ↦ u ((s, (x, z)), 𝒩 ω)) =
                  S_z.indicator (fun _ ↦ ENNReal.ofReal (f (t - s, x))) := by
                ext z
                by_cases hz0 : 0 < z
                · rw [indicator_of_mem (mem_Ioi.mpr hz0)]
                  dsimp only [u, S_z]
                  by_cases hz : ENNReal.ofReal z ≤
                      hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) s
                  · have hz_mem : z ∈ S_z := ⟨hz0, hz⟩
                    rw [indicator_of_mem hz_mem,
                      ite_eq_left_iff.mpr (fun hnot ↦
                        False.elim (hnot ⟨mem_Ioi.mp hs, hst, hz0, hz⟩))]
                  · have hz_not : z ∉ S_z := fun h ↦ hz h.2
                    rw [indicator_of_notMem hz_not, ite_eq_right_iff.mpr (by tauto)]
                · have hz_not : z ∉ S_z := fun h ↦ hz0 h.1
                  simp [indicator_of_notMem (mem_Ioi.not.mpr hz0), indicator_of_notMem hz_not]
              rw [hind, lintegral_indicator_const hSz_m, volume_Ioi_ofReal_le]
            simp_rw [hz_eq]
            rw [lintegral_mul_const'' (μ := Q) (f := fun x ↦ ENNReal.ofReal (f (t - s, x)))
              (hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) s)
              (ENNReal.measurable_ofReal.comp
                (hf.comp (measurable_const.prodMk measurable_id))).aemeasurable]
            congr 1
            dsimp only [F]
            rw [hawkesMeanKernel_of_nonneg Q f (sub_nonneg.mpr hst.le),
              ofReal_integral_eq_lintegral_ofReal (integrable_hawkesSlice_of_bdd hf hf₀ hB (t - s))
                (Eventually.of_forall fun x ↦ hf₀ (t - s) x)]
          · have hs_not : s ∉ Ioo 0 t := fun h ↦ hst h.2
            rw [indicator_of_notMem hs_not]
            have hzero : ∀ yz : 𝒳 × ℝ, u ((s, yz), 𝒩 ω) = 0 := fun yz ↦ by
              dsimp [u]; simp [hst]
            simp_rw [hzero]
            exact lintegral_zero
        rw [hcongr, ← lintegral_indicator measurableSet_Ioi]
        congr 1
        ext x
        rw [indicator_indicator, inter_eq_right.mpr Ioo_subset_Ioi_self]
      have hlam_k_m :
          Measurable (fun q : Ω × ℝ ↦ hawkesIntensityENN m f (hawkesThinIter m f (𝒩 q.1) k) q.2) :=
        (hlam_m k).comp ((h𝒩_m.comp measurable_fst).prodMk measurable_snd)
      have hmeas_k : Measurable (fun q : Ω × ℝ ↦
          ENNReal.ofReal (F (t - q.2)) *
            hawkesIntensityENN m f (hawkesThinIter m f (𝒩 q.1) k) q.2) :=
        (ENNReal.measurable_ofReal.comp
          ((measurable_hawkesMeanKernel hf).comp (measurable_const.sub measurable_snd))).mul
          hlam_k_m
      have hswap := lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioo (0 : ℝ) t))
        (show AEMeasurable (Function.uncurry fun ω s ↦
          ENNReal.ofReal (F (t - s)) *
            hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) s) _ from hmeas_k.aemeasurable)
      have h_ih_step :
          (∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (F (t - s)) *
            ∫⁻ ω, hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) s ∂P) ≤
            ENNReal.ofReal (m * ∑ j ∈ Finset.range (k + 1),
              ∫ r in Ioc 0 t, hawkesKernelIter F j r) := by
        calc
          ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (F (t - s)) *
              ∫⁻ ω, hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) s ∂P
              ≤ ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (F (t - s)) *
                  ENNReal.ofReal (m * (1 + ∑ j ∈ Finset.range k,
                    ∫ r in Ioc 0 s, hawkesKernelIter F j r)) := by
                  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
                  exact mul_le_mul_of_nonneg_left (ih hs.1.le) zero_le
          _ = ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (F (t - s) *
                (m * (1 + ∑ j ∈ Finset.range k, ∫ r in Ioc 0 s, hawkesKernelIter F j r))) := by
                rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
                refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
                have hnn1 : 0 ≤ F (t - s) := hF₀ (t - s) (sub_nonneg.mpr hs.2)
                have hnn2 : 0 ≤ m * (1 + ∑ j ∈ Finset.range k,
                    ∫ r in Ioc 0 s, hawkesKernelIter F j r) :=
                  mul_nonneg hm (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦
                    setIntegral_nonneg measurableSet_Ioc fun r hr ↦
                      hawkesKernelIter_nonneg hF₀ j hr.1.le))
                rw [← ENNReal.ofReal_mul hnn1]
          _ = ENNReal.ofReal (∫ s in Ioc 0 t, F (t - s) *
                (m * (1 + ∑ j ∈ Finset.range k, ∫ r in Ioc 0 s, hawkesKernelIter F j r))) := by
                have hF_int_Ioc : IntegrableOn (fun s ↦ F (t - s)) (Ioc 0 t) := by
                  have hFB : ∀ u ≥ 0, F u ≤ B := fun u _ ↦ hawkesMeanKernel_le_of_bdd hB₀ hB u
                  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B)).mono'
                    ((measurable_hawkesMeanKernel hf).comp
                      (measurable_const.sub measurable_id)).aestronglyMeasurable
                    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
                      rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ (t - s) (sub_nonneg.mpr hs.2))]
                      exact hFB (t - s) (sub_nonneg.mpr hs.2))
                have hbound_s : ∀ s ∈ Ioc 0 t,
                    |m * (1 + ∑ j ∈ Finset.range k, ∫ r in Ioc 0 s, hawkesKernelIter F j r)| ≤
                      m * (1 + ∑ j ∈ Finset.range k, ∫ r in Ioc 0 t, hawkesKernelIter F j r) := by
                  intro s hs
                  have hnn_s : 0 ≤ m * (1 + ∑ j ∈ Finset.range k,
                      ∫ r in Ioc 0 s, hawkesKernelIter F j r) :=
                    mul_nonneg hm (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦
                      setIntegral_nonneg measurableSet_Ioc fun r hr ↦
                        hawkesKernelIter_nonneg hF₀ j hr.1.le))
                  rw [abs_of_nonneg hnn_s]
                  refine mul_le_mul_of_nonneg_left
                    (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)) hm
                  exact setIntegral_mono_set
                    ((integrableOn_hawkesKernelIter_Ici (measurable_hawkesMeanKernel hf)
                      hF₀ hFi j).mono_set fun _ hr ↦ hr.1.le)
                    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
                      hawkesKernelIter_nonneg hF₀ j hr.1.le)
                    (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))
                have hmono_j :
                    ∀ j : ℕ, Monotone (fun s : ℝ ↦ ∫ r in Ioc 0 s, hawkesKernelIter F j r) := by
                  intro j s₁ s₂ hs₁₂
                  by_cases hs₂ : s₂ ≤ 0
                  · have hs₁ : s₁ ≤ 0 := hs₁₂.trans hs₂
                    simp [Ioc_eq_empty_of_le hs₁, Ioc_eq_empty_of_le hs₂]
                  · push Not at hs₂
                    by_cases hs₁ : s₁ ≤ 0
                    · simp only [Ioc_eq_empty_of_le hs₁, Measure.restrict_empty,
                        integral_zero_measure]
                      exact setIntegral_nonneg measurableSet_Ioc fun r hr ↦
                        hawkesKernelIter_nonneg hF₀ j hr.1.le
                    · push Not at hs₁
                      exact setIntegral_mono_set
                        ((integrableOn_hawkesKernelIter_Ici (measurable_hawkesMeanKernel hf)
                          hF₀ hFi j).mono_set fun _ hr ↦ hr.1.le)
                        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
                          hawkesKernelIter_nonneg hF₀ j hr.1.le)
                        (Eventually.of_forall (Ioc_subset_Ioc_right hs₁₂))
                have hint_prod : IntegrableOn (fun s ↦ F (t - s) *
                    (m * (1 + ∑ j ∈ Finset.range k,
                      ∫ r in Ioc 0 s, hawkesKernelIter F j r))) (Ioc 0 t) :=
                  hF_int_Ioc.mul_bdd
                    ((measurable_const.mul (measurable_const.add
                      (Finset.measurable_sum _ fun j _ ↦
                        (hmono_j j).measurable))).aestronglyMeasurable)
                    ((ae_restrict_mem measurableSet_Ioc).mono hbound_s)
                exact (ofReal_integral_eq_lintegral_ofReal hint_prod
                  (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
                    mul_nonneg (hF₀ (t - s) (sub_nonneg.mpr hs.2))
                      (mul_nonneg hm (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦
                        setIntegral_nonneg measurableSet_Ioc fun r hr ↦
                          hawkesKernelIter_nonneg hF₀ j hr.1.le))))).symm
          _ ≤ ENNReal.ofReal (m * ∑ j ∈ Finset.range (k + 1),
                ∫ r in Ioc 0 t, hawkesKernelIter F j r) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hF_int_Ioc : IntegrableOn (fun s ↦ F (t - s)) (Ioc 0 t) := by
                  have hFB : ∀ u ≥ 0, F u ≤ B := fun u _ ↦ hawkesMeanKernel_le_of_bdd hB₀ hB u
                  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B)).mono'
                    ((measurable_hawkesMeanKernel hf).comp
                      (measurable_const.sub measurable_id)).aestronglyMeasurable
                    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
                      rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ (t - s) (sub_nonneg.mpr hs.2))]
                      exact hFB (t - s) (sub_nonneg.mpr hs.2))
                have hterm_int (j : ℕ) : IntegrableOn (fun s ↦ F (t - s) *
                    ∫ r in Ioc 0 s, hawkesKernelIter F j r) (Ioc 0 t) := by
                  refine hF_int_Ioc.mul_bdd (c := ∫ r in Ioc 0 t, hawkesKernelIter F j r) ?_
                    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
                  · have hmono : Monotone (fun s : ℝ ↦ ∫ r in Ioc 0 s, hawkesKernelIter F j r) := by
                      intro s₁ s₂ hs₁₂
                      by_cases hs₂ : s₂ ≤ 0
                      · simp [Ioc_eq_empty_of_le (hs₁₂.trans hs₂), Ioc_eq_empty_of_le hs₂]
                      · push Not at hs₂
                        by_cases hs₁ : s₁ ≤ 0
                        · simp only [Ioc_eq_empty_of_le hs₁, Measure.restrict_empty,
                            integral_zero_measure]
                          exact setIntegral_nonneg measurableSet_Ioc fun r hr ↦
                            hawkesKernelIter_nonneg hF₀ j hr.1.le
                        · push Not at hs₁
                          exact setIntegral_mono_set
                            ((integrableOn_hawkesKernelIter_Ici (measurable_hawkesMeanKernel hf)
                              hF₀ hFi j).mono_set fun _ hr ↦ hr.1.le)
                            (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
                              hawkesKernelIter_nonneg hF₀ j hr.1.le)
                            (Eventually.of_forall (Ioc_subset_Ioc_right hs₁₂))
                    exact hmono.measurable.aestronglyMeasurable
                  · rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
                      fun r hr ↦ hawkesKernelIter_nonneg hF₀ j hr.1.le)]
                    exact setIntegral_mono_set
                      ((integrableOn_hawkesKernelIter_Ici (measurable_hawkesMeanKernel hf)
                        hF₀ hFi j).mono_set fun _ hr ↦ hr.1.le)
                      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
                        hawkesKernelIter_nonneg hF₀ j hr.1.le)
                      (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))
                have hsum_term (S : Finset ℕ) :
                    IntegrableOn (fun s ↦ ∑ j ∈ S,
                      m * (F (t - s) * ∫ r in Ioc 0 s, hawkesKernelIter F j r)) (Ioc 0 t) ∧
                    (∫ s in Ioc 0 t, ∑ j ∈ S,
                      m * (F (t - s) * ∫ r in Ioc 0 s, hawkesKernelIter F j r)) =
                      ∑ j ∈ S, ∫ s in Ioc 0 t,
                        m * (F (t - s) * ∫ r in Ioc 0 s, hawkesKernelIter F j r) := by
                  classical
                  induction S using Finset.induction_on with
                  | empty => simp
                  | insert a s ha ih =>
                      simp_rw [Finset.sum_insert ha]
                      have ha_i := (hterm_int a).const_mul m
                      exact ⟨ha_i.add ih.1, (integral_add ha_i ih.1).trans (congrArg _ ih.2)⟩
                have hrew : (fun s ↦ F (t - s) * (m * (1 + ∑ j ∈ Finset.range k,
                    ∫ r in Ioc 0 s, hawkesKernelIter F j r))) =
                    fun s ↦ m * F (t - s) + ∑ j ∈ Finset.range k,
                      m * (F (t - s) * ∫ r in Ioc 0 s, hawkesKernelIter F j r) := by
                  ext s; dsimp only [F]
                  simp only [mul_add, Finset.mul_sum, mul_one]
                  exact congrArg₂ (· + ·) (mul_comm _ _)
                    (Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)
                rw [hrew, integral_add (hF_int_Ioc.const_mul m) (hsum_term (Finset.range k)).1,
                  (hsum_term (Finset.range k)).2]
                dsimp only [F]
                simp_rw [integral_const_mul,
                  integral_Ioc_kernelIter_conv_eq hf hf₀ hB hFi _ ht]
                have hF0_eq : ∫ s in Ioc 0 t, hawkesMeanKernel Q f (t - s) =
                    ∫ r in Ioc 0 t, hawkesKernelIter (hawkesMeanKernel Q f) 0 r := by
                  have h1 : halfLineConv (hawkesMeanKernel Q f) (fun _ ↦ 1) t =
                      ∫ r in Ioc 0 t, hawkesKernelIter (hawkesMeanKernel Q f) 0 r := by
                    rw [halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
                    exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
                      rw [mul_one, hawkesKernelIter_zero]
                  have h2 : halfLineConv (fun _ ↦ 1) (hawkesMeanKernel Q f) t =
                      ∫ s in Ioc 0 t, hawkesMeanKernel Q f (t - s) := by
                    rw [halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
                    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ one_mul _
                  exact h2.symm.trans
                    ((halfLineConv_comm (fun _ ↦ 1) (hawkesMeanKernel Q f) t).trans h1)
                rw [hF0_eq, ← Finset.mul_sum, ← mul_add, add_comm,
                  ← Finset.sum_range_succ'
                    (f := fun j ↦ ∫ r in Ioc 0 t, hawkesKernelIter (hawkesMeanKernel Q f) j r)]
      calc
        ∫⁻ ω, hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) (k + 1)) t ∂P
            ≤ ∫⁻ ω, (ENNReal.ofReal m + ∫⁻ p : ℝ × (𝒳 × ℝ), u (p, 𝒩 ω) ∂(𝒩 ω)) ∂P :=
              lintegral_mono hpt
        _ = ENNReal.ofReal m + ∫⁻ ω, (∫⁻ p : ℝ × (𝒳 × ℝ), u (p, 𝒩 ω) ∂(𝒩 ω)) ∂P := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ = ENNReal.ofReal m + ∫⁻ ω, (∫⁻ p : ℝ × (𝒳 × ℝ), u (p, 𝒩 ω) ∂Λ) ∂P := by
              rw [hmecke]
              congr 1
              exact lintegral_lintegral_swap
                (show AEMeasurable (Function.uncurry fun p ω ↦ u (p, 𝒩 ω)) _ from
                  (hu_m.comp (measurable_fst.prodMk (h𝒩_m.comp measurable_snd))).aemeasurable)
        _ = ENNReal.ofReal m + ∫⁻ ω, (∫⁻ s in Ioo 0 t, ENNReal.ofReal (F (t - s)) *
              hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) s) ∂P := by
              simp_rw [hinner_Λ]
        _ = ENNReal.ofReal m + ∫⁻ s in Ioo 0 t, ENNReal.ofReal (F (t - s)) *
              ∫⁻ ω, hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) s ∂P := by
              congr 1
              rw [hswap]
              refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal m + ENNReal.ofReal (m * ∑ j ∈ Finset.range (k + 1),
              ∫ r in Ioc 0 t, hawkesKernelIter F j r) :=
              add_le_add le_rfl h_ih_step
        _ = ENNReal.ofReal (m * (1 + ∑ j ∈ Finset.range (k + 1),
              ∫ r in Ioc 0 t, hawkesKernelIter F j r)) := by
              rw [← ENNReal.ofReal_add hm (mul_nonneg hm (Finset.sum_nonneg fun j _ ↦
                setIntegral_nonneg measurableSet_Ioc fun r hr ↦
                  hawkesKernelIter_nonneg hF₀ j hr.1.le))]
              congr 1; ring

private lemma hawkesIntensityENN_hawkesThinnedMeasureCfg_eq_iSup
    (m : ℝ) {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (_hf₀ : ∀ t x, 0 ≤ f (t, x))
    (μ : Measure (ℝ × (𝒳 × ℝ))) (t : ℝ) :
    hawkesIntensityENN m f (hawkesThinnedMeasureCfg m f μ) t =
      ⨆ k : ℕ, hawkesIntensityENN m f (hawkesThinIter m f μ k) t := by
  by_cases ht : t < 0
  · simp [ht]
  · have ht0 : 0 ≤ t := not_lt.mp ht
    simp_rw [hawkesIntensityENN_of_nonneg m f _ ht0]
    rw [← ENNReal.add_iSup]
    congr 1
    let g : ℝ × 𝒳 → ℝ≥0∞ :=
      (Ioo 0 t ×ˢ (univ : Set 𝒳)).indicator (fun p ↦ ENNReal.ofReal (f (t - p.1, p.2)))
    have hg : Measurable g :=
      (ENNReal.measurable_ofReal.comp
        (hf.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))).indicator
        (measurableSet_Ioo.prod MeasurableSet.univ)
    have hint_eq (η : Measure (ℝ × 𝒳)) :
        (∫⁻ q in Ioo 0 t ×ˢ univ, ENNReal.ofReal (f (t - q.1, q.2)) ∂η) = ∫⁻ q, g q ∂η := by
      rw [← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
    simp_rw [hint_eq]
    rw [lintegral_eq_iSup_eapprox_lintegral hg]
    have hterm_eapprox (k : ℕ) : (∫⁻ q, g q ∂(hawkesThinIter m f μ k)) =
        ⨆ n : ℕ, (SimpleFunc.eapprox g n).lintegral (hawkesThinIter m f μ k) :=
      lintegral_eq_iSup_eapprox_lintegral hg
    simp_rw [hterm_eapprox]
    rw [iSup_comm]
    refine iSup_congr fun n ↦ ?_
    simp only [SimpleFunc.lintegral, hawkesThinnedMeasureCfg_apply m f μ
      ((SimpleFunc.eapprox g n).measurableSet_preimage _), ENNReal.mul_iSup]
    have hsum_eq (a : ℝ≥0∞ → ℝ≥0∞) :
        (∑ c ∈ (SimpleFunc.eapprox g n).range, c * a c) =
          ∫⁻ c, ((SimpleFunc.eapprox g n).range : Set ℝ≥0∞).indicator
            (fun c ↦ c * a c) c ∂Measure.count := by
      rw [lintegral_count, tsum_eq_sum (s := (SimpleFunc.eapprox g n).range)]
      · refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [indicator_of_mem (Finset.mem_coe.mpr hc)]
      · intro c hc; rw [indicator_of_notMem (by simpa using hc)]
    have hlhs : (∑ c ∈ (SimpleFunc.eapprox g n).range,
        ⨆ i, c * hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {c})) =
        ∑ c ∈ (SimpleFunc.eapprox g n).range,
          c * ⨆ i, hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {c}) :=
      Finset.sum_congr rfl fun c _ ↦ by rw [ENNReal.mul_iSup]
    rw [hlhs, hsum_eq (fun c ↦ ⨆ i, hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {c}))]
    simp_rw [hsum_eq]
    have hcomm_ind :
        (∫⁻ c, ((SimpleFunc.eapprox g n).range : Set ℝ≥0∞).indicator
          (fun c ↦ c * ⨆ i, hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {c})) c
          ∂Measure.count) =
        ∫⁻ c, ⨆ i, ((SimpleFunc.eapprox g n).range : Set ℝ≥0∞).indicator
          (fun c ↦ c * hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {c})) c
          ∂Measure.count := by
      refine lintegral_congr fun c ↦ ?_
      by_cases hc : c ∈ ((SimpleFunc.eapprox g n).range : Set ℝ≥0∞)
      · rw [indicator_of_mem hc, ENNReal.mul_iSup]
        exact iSup_congr fun i ↦ (indicator_of_mem hc
          (fun x ↦ x * hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {x}))).symm
      · rw [indicator_of_notMem hc]; symm
        simp only [ENNReal.iSup_eq_zero]
        exact fun i ↦ indicator_of_notMem hc _
    rw [hcomm_ind]
    have hind_sum (i : ℕ) (c : ℝ≥0∞) :
        ((SimpleFunc.eapprox g n).range : Set ℝ≥0∞).indicator
          (fun x ↦ x * hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {x})) c =
          ∑ d ∈ (SimpleFunc.eapprox g n).range,
            ({d} : Set ℝ≥0∞).indicator
              (fun _ ↦ d * hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {d})) c := by
      by_cases hc : c ∈ ((SimpleFunc.eapprox g n).range : Set ℝ≥0∞)
      · rw [indicator_of_mem hc, Finset.sum_eq_single c]
        · simp
        · intro d _ hdc; rw [indicator_of_notMem (by simp [Ne.symm hdc])]
        · intro hnot; exact False.elim (hnot (Finset.mem_coe.mp hc))
      · rw [indicator_of_notMem hc]; symm
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hdc : c ≠ d := fun h ↦ hc (h ▸ Finset.mem_coe.mpr hd)
        rw [indicator_of_notMem (by simp [hdc])]
    simp_rw [hind_sum]
    refine lintegral_iSup
      (f := fun i c ↦ ∑ d ∈ (SimpleFunc.eapprox g n).range,
        ({d} : Set ℝ≥0∞).indicator
          (fun _ ↦ d * hawkesThinIter m f μ i ((SimpleFunc.eapprox g n) ⁻¹' {d})) c)
      (fun i ↦ Finset.measurable_sum _ fun d _ ↦
        measurable_const.indicator (measurableSet_singleton d))
      fun i j hij c ↦ Finset.sum_le_sum fun d _ ↦ ?_
    by_cases hcd : c = d
    · subst hcd; simp only [mem_singleton_iff, indicator_of_mem]
      have hmon := monotone_hawkesThinIter m f μ hij ((SimpleFunc.eapprox g n) ⁻¹' {c})
      gcongr
    · simp [hcd]

private lemma setIntegral_eq_toReal_setLIntegral_of_nonneg {α : Type*} [MeasurableSpace α]
    (η : Measure α) {s : Set α} (hs : MeasurableSet s) {g : α → ℝ} (hg : Measurable g)
    (hg₀ : ∀ x, 0 ≤ g x) :
    ∫ x in s, g x ∂η = (∫⁻ x in s, ENNReal.ofReal (g x) ∂η).toReal := by
  by_cases hi : IntegrableOn g s η
  · have h1 := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hg₀)
    rw [← h1, ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ hg₀ x)]
  · have htop : (∫⁻ x in s, ENNReal.ofReal (g x) ∂η) = ⊤ := by
      by_contra hne
      apply hi
      refine ⟨hg.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ x in s, ‖g x‖ₑ ∂η) = ∫⁻ x in s, ENNReal.ofReal (g x) ∂η :=
        setLIntegral_congr_fun hs fun x _ ↦ Real.eNorm_eq_ofReal (hg₀ x)
      rw [heq]
      exact lt_top_iff_ne_top.mpr hne
    rw [integral_undef hi, htop, ENNReal.toReal_top]

namespace IsMarkedHawkesThinning

/-- Integrability and uniform $L^1(P)$ bound
$\mathbb{E}[\lambda(t)] \le m (1 + \|R\|_{L^1})$ for all $t \ge 0$ (`(3.9)`). -/
theorem integrable_and_integral_hawkesIntensity_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) (t : ℝ) :
    Integrable (fun ω ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) t) P ∧
    ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) t ∂P ≤
      m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) := by
  let F := hawkesMeanKernel Q f
  have hF₀ : ∀ u ≥ 0, 0 ≤ F u := fun u _ ↦ hawkesMeanKernel_nonneg Q hf₀ u
  have hR_int : IntegrableOn (hawkesResolvent Q f) (Ici 0) :=
    integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt
  have hM_nn : 0 ≤ m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) :=
    mul_nonneg hm (add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ici
      fun r _ ↦ hawkesResolvent_nonneg Q f r))
  have h𝒩_m : Measurable 𝒩 := h.isPoissonRandomMeasure.measurable
  by_cases ht : t < 0
  · simp [ht, hM_nn]
  · have ht0 : 0 ≤ t := not_lt.mp ht
    have hterm_m (k : ℕ) :
        Measurable (fun ω ↦ hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) t) :=
      (measurable_hawkesIntensityENN_hawkesThinIter m hf k).comp (h𝒩_m.prodMk measurable_const)
    have hlint_le : (∫⁻ ω, hawkesIntensityENN m f (hawkesThinnedMeasureCfg m f (𝒩 ω)) t ∂P) ≤
        ENNReal.ofReal (m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)) := by
      simp_rw [hawkesIntensityENN_hawkesThinnedMeasureCfg_eq_iSup m hf hf₀ _ t]
      rw [lintegral_iSup hterm_m
        (fun i j hij ω ↦ hawkesIntensityENN_mono m f (monotone_hawkesThinIter m f (𝒩 ω) hij) t)]
      refine iSup_le fun k ↦
        (lintegral_hawkesIntensityENN_hawkesThinIter_le hm hf hf₀ hbdd hFi h k ht0).trans ?_
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hm)
      have hsum_iter (S : Finset ℕ) :
          IntegrableOn (fun r ↦ ∑ j ∈ S, hawkesKernelIter F j r) (Ici 0) ∧
          (∫ r in Ici 0, ∑ j ∈ S, hawkesKernelIter F j r) =
            ∑ j ∈ S, ∫ r in Ici 0, hawkesKernelIter F j r := by
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            have ha_i :=
              integrableOn_hawkesKernelIter_Ici (measurable_hawkesMeanKernel hf) hF₀ hFi a
            exact ⟨ha_i.add ih.1, (integral_add ha_i ih.1).trans (congrArg _ ih.2)⟩
      calc
        ∑ j ∈ Finset.range k, ∫ r in Ioc 0 t, hawkesKernelIter F j r
            ≤ ∑ j ∈ Finset.range k, ∫ r in Ici 0, hawkesKernelIter F j r :=
              Finset.sum_le_sum fun j _ ↦ setIntegral_mono_set
                (integrableOn_hawkesKernelIter_Ici (measurable_hawkesMeanKernel hf) hF₀ hFi j)
                (ae_restrict_of_forall_mem measurableSet_Ici fun r hr ↦
                  hawkesKernelIter_nonneg hF₀ j hr)
                (Eventually.of_forall fun _ hr ↦ hr.1.le)
        _ = ∫ r in Ici 0, ∑ j ∈ Finset.range k, hawkesKernelIter F j r :=
              (hsum_iter (Finset.range k)).2.symm
        _ ≤ ∫ r in Ici 0, hawkesResolvent Q f r := by
              refine setIntegral_mono_on (hsum_iter (Finset.range k)).1
                hR_int measurableSet_Ici fun r hr ↦ ?_
              have hsum := hasSum_hawkesKernelIter hf hf₀ hFi hFlt hbdd r
              exact sum_le_hasSum (Finset.range k)
                (fun j _ ↦ hawkesKernelIter_nonneg hF₀ j hr) hsum
    have hlint_N : (∫⁻ ω, hawkesIntensityENN m f (N.pointMeasure ω) t ∂P) ≤
        ENNReal.ofReal (m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)) := by
      have hae : (fun ω ↦ hawkesIntensityENN m f (N.pointMeasure ω) t) =ᵐ[P]
          fun ω ↦ hawkesIntensityENN m f (hawkesThinnedMeasureCfg m f (𝒩 ω)) t := by
        filter_upwards [h.ae_pointMeasure_eq_hawkesThinnedMeasureCfg] with ω hω
        rw [hω]
      rwa [lintegral_congr_ae hae]
    have hae_fin : ∀ᵐ ω ∂P, hawkesIntensityENN m f (N.pointMeasure ω) t < ⊤ := by
      have hae : (fun ω ↦ hawkesIntensityENN m f (N.pointMeasure ω) t) =ᵐ[P]
          fun ω ↦ ⨆ k : ℕ, hawkesIntensityENN m f (hawkesThinIter m f (𝒩 ω) k) t := by
        filter_upwards [h.ae_pointMeasure_eq_hawkesThinnedMeasureCfg] with ω hω
        rw [hω, hawkesIntensityENN_hawkesThinnedMeasureCfg_eq_iSup m hf hf₀ _ t]
      exact ae_lt_top' ((Measurable.iSup hterm_m).aemeasurable.congr hae.symm)
        (hlint_N.trans_lt ENNReal.ofReal_lt_top).ne
    have hae_ofReal : (fun ω ↦ ENNReal.ofReal
        (hawkesIntensityOfMeasure m f (N.pointMeasure ω) t)) =ᵐ[P]
        fun ω ↦ hawkesIntensityENN m f (N.pointMeasure ω) t := by
      filter_upwards [hae_fin] with ω hω
      rw [hawkesIntensityENN_of_nonneg m f _ ht0] at hω ⊢
      rw [hawkesIntensityOfMeasure_of_nonneg m f _ ht0]
      have hsub_lt : (∫⁻ q in Ioo 0 t ×ˢ univ, ENNReal.ofReal (f (t - q.1, q.2))
          ∂(N.pointMeasure ω)) < ⊤ := (le_add_self.trans_lt hω)
      rw [ENNReal.ofReal_add hm (setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ)
        fun p _ ↦ hf₀ (t - p.1) p.2),
        setIntegral_eq_toReal_setLIntegral_of_nonneg (N.pointMeasure ω)
          (measurableSet_Ioo.prod MeasurableSet.univ)
          (by fun_prop : Measurable fun p : ℝ × 𝒳 ↦ f (t - p.1, p.2))
          (fun p ↦ hf₀ (t - p.1) p.2),
        ENNReal.ofReal_toReal hsub_lt.ne]
    have hae_meas : AEStronglyMeasurable
        (fun ω ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) t) P := by
      have hae : (fun ω ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) t) =ᵐ[P]
          fun ω ↦ hawkesIntensityCfg m f (𝒩 ω) t := h.ae_hawkesIntensity_eq_hawkesIntensityCfg.mono
        fun ω hω ↦ hω t
      have hm_cfg : Measurable (fun ω ↦ hawkesIntensityCfg m f (𝒩 ω) t) :=
        @Measurable.comp Ω (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
          inferInstance inferInstance inferInstance
          (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
          (fun ω ↦ (𝒩 ω, t))
          (measurable_hawkesIntensityCfg m hf hf₀)
          (h𝒩_m.prodMk measurable_const)
      exact hm_cfg.aestronglyMeasurable.congr hae.symm
    have h_int : Integrable (fun ω ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) t) P := by
      refine ⟨hae_meas, ?_⟩
      rw [HasFiniteIntegral]
      have hae_enorm : (fun ω ↦ ‖hawkesIntensityOfMeasure m f (N.pointMeasure ω) t‖ₑ) =ᵐ[P]
          fun ω ↦ hawkesIntensityENN m f (N.pointMeasure ω) t := by
        filter_upwards [hae_ofReal] with ω hω
        rw [Real.eNorm_eq_ofReal (hawkesIntensityOfMeasure_nonneg hm hf₀ _ t), hω]
      rw [lintegral_congr_ae hae_enorm]
      exact hlint_N.trans_lt ENNReal.ofReal_lt_top
    refine ⟨h_int, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hM_nn,
      ofReal_integral_eq_lintegral_ofReal h_int
        (Eventually.of_forall fun ω ↦ hawkesIntensityOfMeasure_nonneg hm hf₀ _ t),
      lintegral_congr_ae hae_ofReal]
    exact hlint_N

theorem integrable_hawkesIntensity [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) (t : ℝ) :
    Integrable (fun ω ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) t) P :=
  (h.integrable_and_integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt t).1

theorem integral_hawkesIntensity_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) (t : ℝ) :
    ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) t ∂P ≤
      m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) :=
  (h.integrable_and_integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt t).2

/-- Mean intensity Volterra convolution equation `(3.3)`:
$\mathbb{E}[\lambda(t)] = m + (F * \mathbb{E}[\lambda])(t)$ for $t \ge 0$. -/
theorem integral_hawkesIntensity_eq_volterra [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) t ∂P =
      m + halfLineConv (hawkesMeanKernel Q f)
        (fun s ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P) t := by
  rcases hbdd with ⟨B, hB⟩
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ t x, f (t, x) ≤ B₀ := fun t x ↦ (hB t x).trans (le_max_left B 0)
  let g : ℝ × 𝒳 → ℝ := fun p ↦ if p.1 < t then f (t - p.1, p.2) else 0
  have hg : Measurable g :=
    (hf.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).ite
      (measurableSet_lt measurable_fst measurable_const) measurable_const
  have hC : ∀ s x, |g (s, x)| ≤ B₀ := fun s x ↦ by
    dsimp only [g]
    split_ifs
    · rw [abs_of_nonneg (hf₀ _ _)]; exact hB' _ _
    · simp [hB₀]
  have hcamp := h.integral_pointMeasure_eq hm hf hf₀ ⟨B₀, hB'⟩ ht
    (fun s _ ↦ h.integrable_hawkesIntensity hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt s)
    (fun s _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt s) hg hC
  have hlhs_pt (ω : Ω) :
      hawkesIntensityOfMeasure m f (N.pointMeasure ω) t =
        m + ∫ p in Ioc 0 t ×ˢ univ, g p ∂(N.pointMeasure ω) := by
    rw [hawkesIntensityOfMeasure_of_nonneg m f _ ht,
      ← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
      ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    congr 2
    ext ⟨s, x⟩
    dsimp only [g]
    by_cases hs : s ∈ Ioc 0 t
    · by_cases hst : s < t
      · simp [mem_Ioo.mpr ⟨hs.1, hst⟩, hs, hst]
      · have hs_not : s ∉ Ioo 0 t := fun h ↦ hst h.2
        simp [hs_not, hs, hst]
    · have hs_not : s ∉ Ioo 0 t := fun h ↦ hs (Ioo_subset_Ioc_self h)
      simp [hs_not, hs]
  simp_rw [hlhs_pt]
  rw [integral_add (integrable_const m) (by
    have hint_g : Integrable (fun ω ↦ ∫ p in Ioc 0 t ×ˢ univ, g p ∂(N.pointMeasure ω)) P := by
      have hint_lam := h.integrable_hawkesIntensity hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt t
      refine (hint_lam.sub (integrable_const m)).congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.sub_apply]; linarith [hlhs_pt ω]
    exact hint_g), integral_const, probReal_univ, one_smul, hcamp]
  congr 1
  rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hg_s : (∫ x, g (s, x) ∂Q) = hawkesMeanKernel Q f (t - s) := by
    rw [hawkesMeanKernel_of_nonneg Q f (sub_nonneg.mpr hs.2.le)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]; simp [hs.2]
  rw [hg_s, mul_comm]

/-- Explicit resolvent solution `(3.5)` for the mean intensity:
$\mathbb{E}[\lambda(t)] = m (1 + \int_0^t R(t - s) ds)$ for $t \ge 0$. -/
theorem integral_hawkesIntensity_eq_resolvent [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) t ∂P =
      m * (1 + ∫ s in Icc 0 t, hawkesResolvent Q f (t - s)) := by
  let F := hawkesMeanKernel Q f
  have hF₀ : ∀ u ≥ 0, 0 ≤ F u := fun u _ ↦ hawkesMeanKernel_nonneg Q hf₀ u
  rcases hbdd with ⟨B, hB⟩
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ t x, f (t, x) ≤ B₀ := fun t x ↦ (hB t x).trans (le_max_left B 0)
  let Mlam : ℝ := m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)
  have h𝒩_m : Measurable 𝒩 := h.isPoissonRandomMeasure.measurable
  have hcfg_m : Measurable (fun q : Ω × ℝ ↦ hawkesIntensityCfg m f (𝒩 q.1) q.2) :=
    @Measurable.comp (Ω × ℝ) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
      inferInstance inferInstance inferInstance
      (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
      (fun q ↦ (𝒩 q.1, q.2))
      (measurable_hawkesIntensityCfg m hf hf₀)
      (Measurable.prodMk (h𝒩_m.comp measurable_fst) measurable_snd)
  have helam_aesm :
      AEStronglyMeasurable (fun s ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P)
        volume :=
    (hcfg_m.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable.congr
      (Eventually.of_forall fun s ↦ integral_congr_ae
        (h.ae_hawkesIntensity_eq_hawkesIntensityCfg.mono fun ω hω ↦ (hω s).symm))
  have hsol := eq_mul_one_add_setIntegral_of_const_volterra (measurable_hawkesMeanKernel hf)
    hF₀ ⟨B₀, fun s _ ↦ hawkesMeanKernel_le_of_bdd hB₀ hB' s⟩ hFi hFlt
    (u := fun s ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P) (m := m) (T := t)
    (by
      have hint_Ioc : IntegrableOn
          (fun s ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P) (Ioc 0 t) :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Mlam)).mono'
          helam_aesm.restrict
          ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω ↦
              hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
            exact h.integral_hawkesIntensity_le hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt s)
      rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hint_Ioc
      exact hint_Ioc)
    (fun s hs ↦ h.integral_hawkesIntensity_eq_volterra hm hf hf₀ ⟨B₀, hB'⟩ hFi hFlt hs.1)
    ⟨ht, le_rfl⟩
  simpa only [hawkesResolvent_eq_halfLineResolvent] using hsol

end IsMarkedHawkesThinning

end MeanIntensity

end Papers.arxiv_2510_24293
