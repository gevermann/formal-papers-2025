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

public import Papers.arxiv_2510_24293.HawkesMartingale

import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.PointProcess.ClarkOcone.ItoIsometry
import Papers.arxiv_2510_24293.HawkesPredictableL2
import Papers.arxiv_2510_24293.HawkesThinningMeasurability

/-!
# Renewal Decomposition and $L^2$ Convergence of Centered Marked Hawkes Counts (Lemma 3.6)

Formalizes the centered counting process $n(t, A) = N(t, A) - \mathbb{E}[N(t, A)]$, the innovation
process $J(t, A)$ (`(3.28)`), the samplewise Volterra renewal equation `(3.27)` and
its resolvent representation $n(t, A) = J(t, A) + (R * J(\cdot, A))(t)$ (`(3.29)`), and the
$L^2(\mathbb{P})$ convergence
$T^{-1}|N(T, A) - \mathbb{E}[N(T, A)]| \to 0$ as $T \to \infty$ of Lemma 3.6 (`(3.24)`)
in `arXiv:2510.24293v1` (Section 3).

## Main declarations

- `centeredCount`: the centered marked counting process
  $n(t, A) = N(t, A) - \mathbb{E}[N(t, A)]$.
- `hawkesInnovation`: the innovation process $J(t, A)$ (`(3.28)`).
- `centeredCount_eq_innovation_add_volterra`: samplewise Volterra equation `(3.27)`.
- `centeredCount_eq_innovation_add_resolvent`: resolvent representation `(3.29)`.
- `IsMarkedHawkesThinning.integral_sq_centeredCount_le`: linear-in-$T$ second-moment bound
  $\mathbb{E}[n(T, A)^2] \le C_A T$.
- `IsMarkedHawkesThinning.tendsto_integral_sq_inv_mul_centeredCount`: Lemma 3.6 (`(3.24)`).

## Source correspondence

`arXiv:2510.24293v1`, Section 3:
- `(3.27)`: `centeredCount_eq_innovation_add_volterra`.
- `(3.28)`: `hawkesInnovation`.
- `(3.29)`: `centeredCount_eq_innovation_add_resolvent`.
- Lemma 3.6 (`(3.24)`): `tendsto_integral_sq_inv_mul_centeredCount`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_24293

section L2Convergence

private lemma setIntegral_Icc_reflect_self {g : ℝ → ℝ} (t : ℝ) :
    ∫ s in Icc 0 t, g (t - s) = ∫ s in Icc 0 t, g s := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_sub_left_eq_self ((Icc 0 t).indicator g) volume t]
  congr 1; ext s
  by_cases hs : s ∈ Icc 0 t
  · have hts : t - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
    simp [indicator_of_mem hs, indicator_of_mem hts]
  · have hts : t - s ∉ Icc 0 t := fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [indicator_of_notMem hs, indicator_of_notMem hts]

private lemma integrableOn_Icc_comp_sub_left {g : ℝ → ℝ} {t : ℝ}
    (hg : IntegrableOn g (Icc 0 t)) :
    IntegrableOn (fun s ↦ g (t - s)) (Icc 0 t) := by
  have hi : Integrable (fun s ↦ (Icc 0 t).indicator g (t - s)) volume :=
    ((integrable_indicator_iff measurableSet_Icc).mpr hg).comp_sub_left t
  rw [← integrable_indicator_iff measurableSet_Icc]
  refine hi.congr (Eventually.of_forall fun s ↦ ?_)
  by_cases hs : s ∈ Icc 0 t
  · have hts : t - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
    simp [indicator_of_mem hs, indicator_of_mem hts]
  · have hts : t - s ∉ Icc 0 t := fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [indicator_of_notMem hs, indicator_of_notMem hts]

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} {Q : Measure 𝒳} {m : ℝ} {f : ℝ × 𝒳 → ℝ}
  {N : MarkedPointProcess Ω 𝒳} {𝒩 : Ω → Measure (ℝ × (𝒳 × ℝ))}

/-- Centered marked counting process $n(t, A) = N(t, A) - \mathbb{E}[N(t, A)]$ (Section 3). -/
def centeredCount (P : Measure Ω) (N : MarkedPointProcess Ω 𝒳)
    (t : ℝ) (A : Set 𝒳) (ω : Ω) : ℝ :=
  N.count t A ω - ∫ ω', N.count t A ω' ∂P

/-- Definitional unfolding of `centeredCount`. -/
theorem centeredCount_def (P : Measure Ω) (N : MarkedPointProcess Ω 𝒳)
    (t : ℝ) (A : Set 𝒳) (ω : Ω) :
    centeredCount P N t A ω = N.count t A ω - ∫ ω', N.count t A ω' ∂P := by rfl

/-- `centeredCount` vanishes for $t \le 0$. -/
theorem centeredCount_of_nonpos (P : Measure Ω) (N : MarkedPointProcess Ω 𝒳)
    {t : ℝ} (ht : t ≤ 0) (A : Set 𝒳) (ω : Ω) :
    centeredCount P N t A ω = 0 := by
  rw [centeredCount_def]
  have hz : ∀ ω', N.count t A ω' = 0 := fun ω' ↦ by
    rw [MarkedPointProcess.count_def, Ioc_eq_empty (not_lt.mpr ht), empty_prod]
    simp
  simp [hz]

/-- Innovation process $J(t, A)$ (`(3.28)`):
$$J(t, A) = M(t, A) + Q(A)\int_0^t \int_{\mathcal{X}}\left(\int_0^{t-u} f(s, x)\,ds\right)\,
  \widetilde{N}(du, dx) - \int_0^t \left(\int_0^{t-s} F(w)\,dw\right)\,dM(s, A).$$ -/
def hawkesInnovation (Q : Measure 𝒳) (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (A : Set 𝒳) (ω : Ω) : ℝ :=
  compensatedCount Q m f N t A ω +
    Q.real A *
      ((∫ p in Ioc 0 t ×ˢ univ, (∫ s in Ioc 0 (t - p.1), f (s, p.2)) ∂(N.pointMeasure ω)) -
        ∫ u in Ioc 0 t, (∫ x, (∫ s in Ioc 0 (t - u), f (s, x)) ∂Q) *
          hawkesIntensityOfMeasure m f (N.pointMeasure ω) u) -
    ((∫ p in Ioc 0 t ×ˢ univ,
        A.indicator (fun _ ↦ (1 : ℝ)) p.2 *
          (∫ w in Ioc 0 (t - p.1), hawkesMeanKernel Q f w) ∂(N.pointMeasure ω)) -
      Q.real A * ∫ s in Ioc 0 t,
        (∫ w in Ioc 0 (t - s), hawkesMeanKernel Q f w) *
          hawkesIntensityOfMeasure m f (N.pointMeasure ω) s)

/-- Definitional unfolding of `hawkesInnovation`. -/
theorem hawkesInnovation_def (Q : Measure 𝒳) (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (A : Set 𝒳) (ω : Ω) :
    hawkesInnovation Q m f N t A ω =
      compensatedCount Q m f N t A ω +
        Q.real A *
          ((∫ p in Ioc 0 t ×ˢ univ, (∫ s in Ioc 0 (t - p.1), f (s, p.2)) ∂(N.pointMeasure ω)) -
            ∫ u in Ioc 0 t, (∫ x, (∫ s in Ioc 0 (t - u), f (s, x)) ∂Q) *
              hawkesIntensityOfMeasure m f (N.pointMeasure ω) u) -
        ((∫ p in Ioc 0 t ×ˢ univ,
            A.indicator (fun _ ↦ (1 : ℝ)) p.2 *
              (∫ w in Ioc 0 (t - p.1), hawkesMeanKernel Q f w) ∂(N.pointMeasure ω)) -
          Q.real A * ∫ s in Ioc 0 t,
            (∫ w in Ioc 0 (t - s), hawkesMeanKernel Q f w) *
              hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) := by rfl

/-- `hawkesInnovation` vanishes for $t \le 0$. -/
theorem hawkesInnovation_of_nonpos (Q : Measure 𝒳) (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (N : MarkedPointProcess Ω 𝒳) {t : ℝ} (ht : t ≤ 0) (A : Set 𝒳) (ω : Ω) :
    hawkesInnovation Q m f N t A ω = 0 := by
  rw [hawkesInnovation_def, compensatedCount_def]
  have hz_cnt : N.count t A ω = 0 := by
    rw [MarkedPointProcess.count_def, Ioc_eq_empty (not_lt.mpr ht), empty_prod]; simp
  rw [Ioc_eq_empty (not_lt.mpr ht), empty_prod]
  simp [hz_cnt]

private lemma integrable_finset_sum_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_mem s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma setIntegral_Ioc_intensity_sub_baseline
    (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (N : MarkedPointProcess Ω 𝒳) {t : ℝ} (ht : 0 ≤ t)
    {ω : Ω} (hexp : N.explosionTime ω = ⊤) :
    ∫ s in Ioc 0 t, (hawkesIntensityOfMeasure m f (N.pointMeasure ω) s - m) =
      ∫ p in Ioc 0 t ×ˢ univ, (∫ u in Ioc 0 (t - p.1), f (u, p.2)) ∂(N.pointMeasure ω) := by
  rcases hbdd with ⟨B, hB⟩
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ a b, f (a, b) ≤ B₀ := fun a b ↦ (hB a b).trans (le_max_left B 0)
  have hm_intF : Measurable (fun a : ℝ × 𝒳 ↦ ∫ u in Ioc 0 (t - a.1), f (u, a.2)) := by
    have h_ind : Measurable (fun q : ℝ × (ℝ × 𝒳) ↦
        if 0 < q.1 ∧ q.1 ≤ t - q.2.1 then f (q.1, q.2.2) else 0) :=
      Measurable.ite
        ((measurableSet_Ioi.preimage measurable_fst).inter
          (measurableSet_le measurable_fst
            (measurable_const.sub (measurable_fst.comp measurable_snd))))
        (hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
        measurable_const
    have heq : (fun a : ℝ × 𝒳 ↦ ∫ u in Ioc 0 (t - a.1), f (u, a.2)) =
        fun a ↦ ∫ u, (if 0 < u ∧ u ≤ t - a.1 then f (u, a.2) else 0) ∂volume := by
      ext a; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext u
      simp [indicator_apply, mem_Ioc]
    rw [heq]; exact h_ind.stronglyMeasurable.integral_prod_left'.measurable
  rw [N.setIntegral_Ioc_pointMeasure_eq_sum_range ht hm_intF hexp]
  have hrew : (∫ s in Ioc 0 t, (hawkesIntensityOfMeasure m f (N.pointMeasure ω) s - m)) =
      ∫ s in Ioc 0 t, ∑ k ∈ Finset.range (N.totalCountNat t ω),
        (N.mark k ω).elim 0 fun x ↦
          if (N.jumpTime k ω).toReal < s then f (s - (N.jumpTime k ω).toReal, x) else 0 := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hawkesIntensityOfMeasure_of_nonneg m f _ hs.1.le, add_sub_cancel_left,
      N.restrict_Ioo_prod_univ_eq_sum_range_of_le hs.1.le hs.2 hexp, integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases N.mark k ω with
      | none => simp
      | some x =>
        simp only [Option.elim_some]
        split_ifs with hlt
        · exact integral_dirac' (fun a : ℝ × 𝒳 ↦ f (s - a.1, a.2)) ((N.jumpTime k ω).toReal, x)
            (hf.comp ((measurable_const.sub measurable_fst).prodMk
              measurable_snd)).stronglyMeasurable
        · simp
    · intro k _
      cases N.mark k ω with
      | none => simp
      | some x =>
        simp only [Option.elim_some]; split_ifs
        · exact integrable_dirac'
            (hf.comp ((measurable_const.sub measurable_fst).prodMk
              measurable_snd)).stronglyMeasurable
            (by simp)
        · exact integrable_zero_measure
  rw [hrew, integral_finset_sum_mem]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only
    have hk_le : N.jumpTime k ω ≤ ENNReal.ofReal t :=
      (N.jumpTime_le_ofReal_iff_lt_totalCountNat t hexp k).mpr (Finset.mem_range.mp hk)
    have hk_lt : N.jumpTime k ω < ⊤ := hk_le.trans_lt ENNReal.ofReal_lt_top
    have htk_le : (N.jumpTime k ω).toReal ≤ t := ENNReal.toReal_le_of_le_ofReal ht hk_le
    cases N.mark k ω with
    | none => simp
    | some x =>
      simp only [Option.elim_some]
      set tk := (N.jumpTime k ω).toReal
      have hsub_eq : (∫ s in Ioc 0 t, if tk < s then f (s - tk, x) else 0) =
          ∫ s in Ioc tk t, f (s - tk, x) := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        congr 1; ext s
        by_cases h1 : s ∈ Ioc 0 t <;> by_cases h2 : s ∈ Ioc tk t
        · simp [indicator_of_mem h1, indicator_of_mem h2, h2.1]
        · have hnot : ¬ (tk < s) := fun hlt ↦ h2 ⟨hlt, h1.2⟩
          simp [indicator_of_mem h1, hnot]
        · have htk_pos : 0 < tk := ENNReal.toReal_pos (N.jumpTime_ne_zero k ω) hk_lt.ne
          exact absurd ⟨htk_pos.trans h2.1, h2.2⟩ h1
        · simp [indicator_of_notMem h1, indicator_of_notMem h2]
      rw [hsub_eq, ← integral_indicator measurableSet_Ioc,
        ← integral_add_left_eq_self (fun u ↦ (Ioc tk t).indicator (fun s ↦ f (s - tk, x)) u) tk,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext w
      by_cases hw : w ∈ Ioc 0 (t - tk)
      · have hw' : tk + w ∈ Ioc tk t := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        simp [indicator_of_mem hw, indicator_of_mem hw']
      · have hw' : tk + w ∉ Ioc tk t := fun h ↦ hw ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [indicator_of_notMem hw, indicator_of_notMem hw']
  · intro k _
    cases N.mark k ω with
    | none => exact integrableOn_zero
    | some x =>
      simp only [Option.elim_some]
      have hm_k : Measurable (fun s : ℝ ↦
          if (N.jumpTime k ω).toReal < s then f (s - (N.jumpTime k ω).toReal, x) else 0) :=
        Measurable.ite (measurableSet_Ioi.preimage measurable_id)
          (hf.comp ((measurable_id.sub measurable_const).prodMk measurable_const))
          measurable_const
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B₀)).mono'
        hm_k.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
      rw [Real.norm_eq_abs]; split_ifs
      · rw [abs_of_nonneg (hf₀ _ _)]; exact hB' _ _
      · simp [hB₀]

private lemma halfLineConv_meanKernel_count_eq [IsProbabilityMeasure Q]
    (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (N : MarkedPointProcess Ω 𝒳) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) {ω : Ω} (hexp : N.explosionTime ω = ⊤) :
    halfLineConv (hawkesMeanKernel Q f) (fun s ↦ N.count s A ω) t =
      ∫ p in Ioc 0 t ×ˢ univ,
        A.indicator (fun _ ↦ (1 : ℝ)) p.2 *
          (∫ w in Ioc 0 (t - p.1), hawkesMeanKernel Q f w) ∂(N.pointMeasure ω) := by
  classical
  rcases hbdd with ⟨B, hB⟩
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ a b, f (a, b) ≤ B₀ := fun a b ↦ (hB a b).trans (le_max_left B 0)
  let F := hawkesMeanKernel Q f
  have hF₀ : ∀ u ≥ 0, 0 ≤ F u := fun u _ ↦ hawkesMeanKernel_nonneg Q hf₀ u
  have hm_F : Measurable F := measurable_hawkesMeanKernel hf
  have hm_intF : Measurable (fun a : ℝ × 𝒳 ↦
      A.indicator (fun _ ↦ (1 : ℝ)) a.2 * ∫ w in Ioc 0 (t - a.1), F w) := by
    have h_ind : Measurable (fun q : ℝ × ℝ ↦ if 0 < q.1 ∧ q.1 ≤ t - q.2 then F q.1 else 0) :=
      Measurable.ite
        ((measurableSet_Ioi.preimage measurable_fst).inter
          (measurableSet_le measurable_fst (measurable_const.sub measurable_snd)))
        (hm_F.comp measurable_fst) measurable_const
    have heq : (fun u : ℝ ↦ ∫ w in Ioc 0 (t - u), F w) =
        fun u ↦ ∫ w, (if 0 < w ∧ w ≤ t - u then F w else 0) ∂volume := by
      ext u; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext w
      simp [indicator_apply, mem_Ioc]
    have hm2 : Measurable (fun u : ℝ ↦ ∫ w in Ioc 0 (t - u), F w) := by
      rw [heq]; exact h_ind.stronglyMeasurable.integral_prod_left'.measurable
    exact (measurable_const.indicator (measurable_snd hA)).mul (hm2.comp measurable_fst)
  rw [N.setIntegral_Ioc_pointMeasure_eq_sum_range ht hm_intF hexp,
    halfLineConv_apply, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  dsimp only
  have hcnt_s {s : ℝ} (hs : s ∈ Ioc 0 t) :
      N.count s A ω = ∑ k ∈ Finset.range (N.totalCountNat t ω),
        (N.mark k ω).elim 0 fun x ↦ if (N.jumpTime k ω).toReal ≤ s ∧ x ∈ A then 1 else 0 := by
    rw [MarkedPointProcess.count_def,
      ← integral_indicator_one (MeasurableSet.prod measurableSet_Ioc hA)]
    have hsub : Ioc 0 s ×ˢ A ⊆ Ioc 0 t ×ˢ univ :=
      prod_mono (Ioc_subset_Ioc_right hs.2) (subset_univ A)
    have hrestrict_eq :
        (∫ x, (Ioc 0 s ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) x ∂(N.pointMeasure ω)) =
        ∫ x in Ioc 0 t ×ˢ univ,
          (Ioc 0 s ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) x ∂(N.pointMeasure ω) := by
      rw [setIntegral_indicator (measurableSet_Ioc.prod hA), inter_eq_self_of_subset_right hsub,
        integral_indicator (measurableSet_Ioc.prod hA)]
    change (∫ x, (Ioc 0 s ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) x ∂(N.pointMeasure ω)) = _
    rw [hrestrict_eq, N.setIntegral_Ioc_pointMeasure_eq_sum_range ht
        (measurable_const.indicator (MeasurableSet.prod measurableSet_Ioc hA)) hexp]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : N.jumpTime k ω ≤ ENNReal.ofReal t :=
      (N.jumpTime_le_ofReal_iff_lt_totalCountNat t hexp k).mpr (Finset.mem_range.mp hk)
    have hk_lt : N.jumpTime k ω < ⊤ := hk_le.trans_lt ENNReal.ofReal_lt_top
    have hpos : 0 < (N.jumpTime k ω).toReal :=
      ENNReal.toReal_pos (N.jumpTime_ne_zero k ω) hk_lt.ne
    cases N.mark k ω with
    | none => simp
    | some x =>
      simp only [Option.elim_some, indicator_apply, mem_prod, mem_Ioc, hpos, true_and]
  have hrew : (∫ y in Ioo 0 t, hawkesMeanKernel Q f y * N.count (t - y) A ω) =
      ∫ y in Ioo 0 t, ∑ k ∈ Finset.range (N.totalCountNat t ω),
        (N.mark k ω).elim 0 fun x ↦
          if (N.jumpTime k ω).toReal ≤ t - y ∧ x ∈ A then F y else 0 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy_sub : t - y ∈ Ioc 0 t := ⟨sub_pos.mpr hy.2, sub_le_self t hy.1.le⟩
    rw [hcnt_s hy_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases N.mark k ω with
    | none => simp
    | some x => simp only [Option.elim_some]; split_ifs <;> ring
  rw [hrew, integral_finset_sum_mem]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : N.jumpTime k ω ≤ ENNReal.ofReal t :=
      (N.jumpTime_le_ofReal_iff_lt_totalCountNat t hexp k).mpr (Finset.mem_range.mp hk)
    have hk_lt : N.jumpTime k ω < ⊤ := hk_le.trans_lt ENNReal.ofReal_lt_top
    have htk_pos : 0 < (N.jumpTime k ω).toReal :=
      ENNReal.toReal_pos (N.jumpTime_ne_zero k ω) hk_lt.ne
    cases N.mark k ω with
    | none => simp
    | some x =>
      simp only [Option.elim_some]
      by_cases hx : x ∈ A
      · simp only [hx, and_true, indicator_of_mem, one_mul]
        set tk := (N.jumpTime k ω).toReal
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioc]
        congr 1; ext y
        by_cases h1 : y ∈ Ioo 0 t <;> by_cases h2 : y ∈ Ioc 0 (t - tk)
        · simp [indicator_of_mem h1, indicator_of_mem h2, show tk ≤ t - y by linarith [h2.2]]
        · have hnot : ¬ (tk ≤ t - y) := fun hle ↦ h2 ⟨h1.1, by linarith⟩
          simp [indicator_of_mem h1, indicator_of_notMem h2, hnot]
        · exact absurd ⟨h2.1, by linarith [h2.2, htk_pos]⟩ h1
        · simp [indicator_of_notMem h1, indicator_of_notMem h2]
      · simp [hx]
  · intro k _
    cases N.mark k ω with
    | none => exact integrableOn_zero
    | some x =>
      simp only [Option.elim_some]
      by_cases hx : x ∈ A
      · simp only [hx, and_true]
        have hm_k : Measurable (fun y : ℝ ↦
            if (N.jumpTime k ω).toReal ≤ t - y then F y else 0) :=
          Measurable.ite
            (measurableSet_le measurable_const (measurable_const.sub measurable_id))
            hm_F measurable_const
        refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := B₀)).mono'
          hm_k.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_)
        rw [Real.norm_eq_abs]; split_ifs
        · rw [abs_of_nonneg (hF₀ _ hy.1.le)]
          exact hawkesMeanKernel_le_of_bdd hf hf₀ hB₀ hB' y
        · simp [hB₀]
      · simp [hx]

/-- **Samplewise Volterra renewal equation** (`(3.27)`):
$$n(t, A) = J(t, A) + \int_0^t F(t - s)\,n(s, A)\,ds$$
for every non-explosive sample path $\omega$ and all $t \ge 0$. -/
theorem centeredCount_eq_innovation_add_volterra [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) {ω : Ω} (hexp : N.explosionTime ω = ⊤) :
    centeredCount P N t A ω =
      hawkesInnovation Q m f N t A ω +
        halfLineConv (hawkesMeanKernel Q f) (fun s ↦ centeredCount P N s A ω) t := by
  let F := hawkesMeanKernel Q f
  have hF₀ : ∀ u ≥ 0, 0 ≤ F u := fun u _ ↦ hawkesMeanKernel_nonneg Q hf₀ u
  have ⟨B, hB⟩ := hbdd
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ a b, f (a, b) ≤ B₀ := fun a b ↦ (hB a b).trans (le_max_left B 0)
  have hfin_T : (N.pointMeasure ω) (Ioc 0 t ×ˢ univ) < ⊤ :=
    N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top t univ hexp
  let Mlam := m + B₀ * (N.pointMeasure ω).real (Ioc 0 t ×ˢ univ)
  have hlam_int : IntegrableOn (hawkesIntensityOfMeasure m f (N.pointMeasure ω)) (Ioc 0 t) := by
    have : SFinite (N.pointMeasure ω) := ⟨⟨_, fun n ↦ by
      cases N.mark n ω <;> dsimp <;> first | infer_instance | split_ifs <;> infer_instance,
      N.pointMeasure_def ω⟩⟩
    have hm_lam : Measurable (hawkesIntensityOfMeasure m f (N.pointMeasure ω)) :=
      (measurable_hawkesIntensityOfKernel m hf hf₀
        (ProbabilityTheory.Kernel.const Unit (N.pointMeasure ω))).comp
        ((measurable_const (a := ())).prodMk measurable_id)
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Mlam)).mono'
      hm_lam.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
    have hsub : Ioo 0 s ×ˢ (univ : Set 𝒳) ⊆ Ioc 0 t ×ˢ univ :=
      prod_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hs.2)) Subset.rfl
    have hfin_s : (N.pointMeasure ω) (Ioo 0 s ×ˢ univ) < ⊤ := (measure_mono hsub).trans_lt hfin_T
    have hle1 := hawkesIntensityOfMeasure_le_of_bdd m hf hf₀ hB' hs.1.le hfin_s
    have hmul := mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin_T.ne) hB₀
    linarith
  have hsub_lam : (∫ s in Ioc 0 t, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) - t * m =
      ∫ s in Ioc 0 t, (hawkesIntensityOfMeasure m f (N.pointMeasure ω) s - m) := by
    rw [integral_sub hlam_int (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht,
      smul_eq_mul]
  have hfub_Q (u : ℝ) :
      (∫ x, (∫ s in Ioc 0 (t - u), f (s, x)) ∂Q) = ∫ s in Ioc 0 (t - u), F s := by
    have hint_prod : Integrable (fun q : 𝒳 × ℝ ↦ f (q.2, q.1))
        (Measure.prod Q (volume.restrict (Ioc 0 (t - u)))) := by
      refine (integrable_const B₀).mono'
        (hf.comp (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ _ _)]; exact hB' _ _
    have hF_eq : (∫ y in Ioc 0 (t - u), ∫ x, f (y, x) ∂Q) = ∫ s in Ioc 0 (t - u), F s :=
      setIntegral_congr_fun measurableSet_Ioc fun y hy ↦
        (hawkesMeanKernel_of_nonneg Q f hy.1.le).symm
    exact (MeasureTheory.integral_integral_swap (f := fun x s ↦ f (s, x)) hint_prod).trans hF_eq
  have hconv_sub : halfLineConv F (fun s ↦ centeredCount P N s A ω) t =
      halfLineConv F (fun s ↦ N.count s A ω) t -
        halfLineConv F (fun s ↦ ∫ ω', N.count s A ω' ∂P) t := by
    rw [halfLineConv_apply, halfLineConv_apply, halfLineConv_apply]
    have hF_Icc : IntegrableOn F (Icc 0 t) := hFi.mono_set Icc_subset_Ici_self
    have hFN_int : IntegrableOn (fun y ↦ F y * N.count (t - y) A ω) (Icc 0 t) := by
      have hm_cnt : Measurable (fun y ↦ N.count (t - y) A ω) := by
        have hm_cnt0 : Measurable (fun s ↦ N.count s A ω) := by
          have heq : (fun s ↦ N.count s A ω) = fun s ↦ ∑' n : ℕ,
              @ite _ (N.jumpTime n ω ≤ ENNReal.ofReal s ∧ N.mark n ω ∈ some '' A)
                (@instDecidableAnd _ _ inferInstance (Classical.propDecidable _)) (1 : ℝ) 0 :=
            funext fun s ↦ N.count_eq_tsum s hA hexp
          rw [heq]; refine Measurable.tsum fun n ↦ ?_
          have hm_set : MeasurableSet
              {s : ℝ | N.jumpTime n ω ≤ ENNReal.ofReal s ∧ N.mark n ω ∈ some '' A} := by
            by_cases hmark : N.mark n ω ∈ some '' A
            · simp only [hmark, and_true]
              exact measurableSet_Ici.preimage ENNReal.measurable_ofReal
            · simp [hmark]
          exact measurable_const.ite hm_set measurable_const
        exact hm_cnt0.comp (measurable_const.sub measurable_id)
      have hfin_A : (N.pointMeasure ω) (Ioc 0 t ×ˢ A) ≠ ⊤ :=
        ((measure_mono (prod_mono Subset.rfl (subset_univ A))).trans_lt hfin_T).ne
      refine (hF_Icc.mul_const (N.count t A ω)).mono'
        (((measurable_hawkesMeanKernel hf).aestronglyMeasurable).mul
          hm_cnt.aestronglyMeasurable).restrict
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF₀ y hy.1),
        abs_of_nonneg (by simp [MarkedPointProcess.count_def])]
      refine mul_le_mul_of_nonneg_left ?_ (hF₀ y hy.1)
      simp only [MarkedPointProcess.count_def]
      exact measureReal_mono (prod_mono (Ioc_subset_Ioc_right (sub_le_self t hy.1)) Subset.rfl)
        hfin_A
    have hFE_int : IntegrableOn (fun y ↦ F y * ∫ ω', N.count (t - y) A ω' ∂P) (Icc 0 t) := by
      let ME := Q.real A * (t * m + m * ∫ r in Icc 0 t, r * hawkesResolvent Q f (t - r))
      have hm_E : Measurable (fun y ↦ ∫ ω', N.count (t - y) A ω' ∂P) := by
        have heq : (fun y ↦ ∫ ω', N.count (t - y) A ω' ∂P) = fun y ↦
            if 0 ≤ t - y then Q.real A * ((t - y) * m + m *
              ∫ r in Icc 0 (t - y), r * hawkesResolvent Q f ((t - y) - r)) else 0 := by
          ext y; by_cases hy : 0 ≤ t - y
          · simp [hy, h.integral_count_eq_resolvent hm hf hf₀ hbdd hFi hFlt hA hy]
          · have h0 : ∀ ω', N.count (t - y) A ω' = 0 := fun ω' ↦ by
              rw [MarkedPointProcess.count_def, Ioc_eq_empty (by linarith), empty_prod]; simp
            simp [hy, h0]
        rw [heq]
        have h_ind : Measurable (fun q : ℝ × ℝ ↦
            if 0 ≤ q.1 ∧ q.1 ≤ t - q.2 then q.1 * hawkesResolvent Q f ((t - q.2) - q.1) else 0) :=
          Measurable.ite
            ((measurableSet_Ici.preimage measurable_fst).inter
              (measurableSet_le measurable_fst (measurable_const.sub measurable_snd)))
            (measurable_fst.mul ((measurable_hawkesResolvent hf).comp
              ((measurable_const.sub measurable_snd).sub measurable_fst)))
            measurable_const
        have heq2 : (fun y : ℝ ↦ ∫ r in Icc 0 (t - y), r * hawkesResolvent Q f ((t - y) - r)) =
            fun y ↦ ∫ r,
              (if 0 ≤ r ∧ r ≤ t - y then r * hawkesResolvent Q f ((t - y) - r) else 0) ∂volume := by
          ext y; rw [← integral_indicator measurableSet_Icc]; congr 1; ext r
          simp [indicator_apply, mem_Icc]
        refine Measurable.ite (measurableSet_Ici.preimage (measurable_const.sub measurable_id))
          (measurable_const.mul (((measurable_const.sub measurable_id).mul measurable_const).add
            (measurable_const.mul ?_))) measurable_const
        rw [heq2]; exact h_ind.stronglyMeasurable.integral_prod_left'.measurable
      refine (hF_Icc.mul_const ME).mono'
        (((measurable_hawkesMeanKernel hf).aestronglyMeasurable).mul
          hm_E.aestronglyMeasurable).restrict
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ ?_)
      have hty : 0 ≤ t - y := sub_nonneg.mpr hy.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF₀ y hy.1),
        abs_of_nonneg (integral_nonneg fun ω' ↦ by simp [MarkedPointProcess.count_def])]
      refine mul_le_mul_of_nonneg_left ?_ (hF₀ y hy.1)
      rw [h.integral_count_eq_resolvent hm hf hf₀ hbdd hFi hFlt hA hty]
      dsimp only [ME]
      refine mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (sub_le_self t hy.1) hm)
        (mul_le_mul_of_nonneg_left ?_ hm)) measureReal_nonneg
      rw [← setIntegral_Icc_setIntegral_Icc_sub_eq
            ((integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt).mono_set Icc_subset_Ici_self),
          ← setIntegral_Icc_setIntegral_Icc_sub_eq
            ((integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt).mono_set Icc_subset_Ici_self)]
      have hinner_nn (s : ℝ) : 0 ≤ ∫ r in Icc 0 s, hawkesResolvent Q f (s - r) :=
        setIntegral_nonneg measurableSet_Icc fun r _ ↦ hawkesResolvent_nonneg Q f (s - r)
      have hint_out :
          IntegrableOn (fun s ↦ ∫ r in Icc 0 s, hawkesResolvent Q f (s - r)) (Icc 0 t) := by
        have hm_out : Measurable (fun s : ℝ ↦ ∫ r in Icc 0 s, hawkesResolvent Q f (s - r)) := by
          have heq3 : (fun s : ℝ ↦ ∫ r in Icc 0 s, hawkesResolvent Q f (s - r)) =
              fun s ↦ ∫ r, (if 0 ≤ r ∧ r ≤ s then hawkesResolvent Q f (s - r) else 0) ∂volume := by
            ext s; rw [← integral_indicator measurableSet_Icc]; congr 1; ext r
            simp [indicator_apply, mem_Icc]
          have h_ind3 : Measurable (fun q : ℝ × ℝ ↦
              if 0 ≤ q.1 ∧ q.1 ≤ q.2 then hawkesResolvent Q f (q.2 - q.1) else 0) :=
            Measurable.ite
              ((measurableSet_Ici.preimage measurable_fst).inter
                (measurableSet_le measurable_fst measurable_snd))
              ((measurable_hawkesResolvent hf).comp (measurable_snd.sub measurable_fst))
              measurable_const
          rw [heq3]; exact h_ind3.stronglyMeasurable.integral_prod_left'.measurable
        refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
          (C := ∫ r in Ici 0, hawkesResolvent Q f r)).mono' hm_out.aestronglyMeasurable.restrict
          ((ae_restrict_mem measurableSet_Icc).mono fun s _ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hinner_nn s), setIntegral_Icc_reflect_self]
        exact setIntegral_mono_set (integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt)
          (ae_restrict_of_forall_mem measurableSet_Ici fun r _ ↦ hawkesResolvent_nonneg Q f r)
          (Eventually.of_forall Icc_subset_Ici_self)
      exact setIntegral_mono_set hint_out
        (ae_restrict_of_forall_mem measurableSet_Icc fun s _ ↦ hinner_nn s)
        (Eventually.of_forall (Icc_subset_Icc_right (sub_le_self t hy.1)))
    have hfun : (fun y ↦ F y * centeredCount P N (t - y) A ω) =
        fun y ↦ F y * N.count (t - y) A ω - F y * ∫ ω', N.count (t - y) A ω' ∂P := by
      ext y; rw [centeredCount_def]; ring
    rw [hfun, integral_sub hFN_int hFE_int]
  have hvol_E : ∫ ω, N.count t A ω ∂P =
      Q.real A * t * m + halfLineConv F (fun s ↦ ∫ ω', N.count s A ω' ∂P) t :=
    h.integral_count_eq_volterra hm hf hf₀ hbdd hFi hFlt hA ht
  have hsub_lam' : Q.real A * ∫ s in Ioc 0 t, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s =
      Q.real A * (t * m) + Q.real A * ∫ s in Ioc 0 t,
        (hawkesIntensityOfMeasure m f (N.pointMeasure ω) s - m) := by
    rw [← mul_add, ← hsub_lam]; ring
  rw [centeredCount_def, hawkesInnovation_def, compensatedCount_def, hconv_sub, hvol_E,
    hsub_lam', setIntegral_Ioc_intensity_sub_baseline hf hf₀ hbdd N ht hexp,
    halfLineConv_meanKernel_count_eq hf hf₀ hbdd N hA ht hexp]
  simp_rw [hfub_Q]
  ring

/-- **Resolvent representation of the centered count** (`(3.29)`):
$$n(t, A) = J(t, A) + \int_0^t R(t - s)\,J(s, A)\,ds$$
for every non-explosive sample path $\omega$ and all $t \ge 0$. -/
theorem centeredCount_eq_innovation_add_resolvent [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) {ω : Ω} (hexp : N.explosionTime ω = ⊤) :
    centeredCount P N t A ω =
      hawkesInnovation Q m f N t A ω +
        halfLineConv (hawkesResolvent Q f) (fun s ↦ hawkesInnovation Q m f N s A ω) t := by
  let F := hawkesMeanKernel Q f
  have hF₀ : ∀ u ≥ 0, 0 ≤ F u := fun u _ ↦ hawkesMeanKernel_nonneg Q hf₀ u
  have ⟨B, hB⟩ := hbdd
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ a b, f (a, b) ≤ B₀ := fun a b ↦ (hB a b).trans (le_max_left B 0)
  have hfin_T : (N.pointMeasure ω) (Ioc 0 t ×ˢ univ) < ⊤ :=
    N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top t univ hexp
  have hm_cnt : Measurable (fun s ↦ N.count s A ω) := by
    have heq : (fun s ↦ N.count s A ω) = fun s ↦ ∑' n : ℕ,
        @ite _ (N.jumpTime n ω ≤ ENNReal.ofReal s ∧ N.mark n ω ∈ some '' A)
          (@instDecidableAnd _ _ inferInstance (Classical.propDecidable _)) (1 : ℝ) 0 :=
      funext fun s ↦ N.count_eq_tsum s hA hexp
    rw [heq]
    refine Measurable.tsum fun n ↦ ?_
    have hm_set :
        MeasurableSet {s : ℝ | N.jumpTime n ω ≤ ENNReal.ofReal s ∧ N.mark n ω ∈ some '' A} := by
      by_cases hmark : N.mark n ω ∈ some '' A
      · simp only [hmark, and_true]
        exact measurableSet_Ici.preimage ENNReal.measurable_ofReal
      · simp [hmark]
    exact measurable_const.ite hm_set measurable_const
  have hm_E : Measurable (fun s ↦ ∫ ω', N.count s A ω' ∂P) := by
    have heq : (fun s ↦ ∫ ω', N.count s A ω' ∂P) = fun s ↦
        if 0 ≤ s then Q.real A * (s * m + m * ∫ r in Icc 0 s, r * hawkesResolvent Q f (s - r))
        else 0 := by
      ext s; by_cases hs : 0 ≤ s
      · simp [hs, h.integral_count_eq_resolvent hm hf hf₀ hbdd hFi hFlt hA hs]
      · have h0 : ∀ ω', N.count s A ω' = 0 := fun ω' ↦ N.count_of_nonpos (not_le.mp hs).le A ω'
        simp [hs, h0]
    rw [heq]
    have h_ind : Measurable (fun q : ℝ × ℝ ↦
        if 0 ≤ q.1 ∧ q.1 ≤ q.2 then q.1 * hawkesResolvent Q f (q.2 - q.1) else 0) :=
      Measurable.ite
        ((measurableSet_Ici.preimage measurable_fst).inter
          (measurableSet_le measurable_fst measurable_snd))
        (measurable_fst.mul
          ((measurable_hawkesResolvent hf).comp (measurable_snd.sub measurable_fst)))
        measurable_const
    have heq2 : (fun s : ℝ ↦ ∫ r in Icc 0 s, r * hawkesResolvent Q f (s - r)) =
        fun s ↦ ∫ r, (if 0 ≤ r ∧ r ≤ s then r * hawkesResolvent Q f (s - r) else 0) ∂volume := by
      ext s; rw [← integral_indicator measurableSet_Icc]; congr 1; ext r
      simp [indicator_apply, mem_Icc]
    refine Measurable.ite (measurableSet_Ici.preimage measurable_id)
      (measurable_const.mul ((measurable_id.mul measurable_const).add (measurable_const.mul ?_)))
      measurable_const
    rw [heq2]; exact h_ind.stronglyMeasurable.integral_prod_left'.measurable
  have hm_u : Measurable (fun s ↦ centeredCount P N s A ω) := by
    simp_rw [centeredCount_def]; exact hm_cnt.sub hm_E
  let M_u := N.count t A ω +
    Q.real A * (t * m + m * ∫ r in Icc 0 t, r * hawkesResolvent Q f (t - r))
  have hbnd_u : ∀ s ∈ Icc 0 t, |centeredCount P N s A ω| ≤ M_u := by
    intro s hs
    rw [centeredCount_def]
    have h1_nn : 0 ≤ N.count s A ω := N.count_nonneg s A ω
    have h2_nn : 0 ≤ ∫ ω', N.count s A ω' ∂P := integral_nonneg fun ω' ↦ N.count_nonneg s A ω'
    have hfin_A : (N.pointMeasure ω) (Ioc 0 t ×ˢ A) ≠ ⊤ :=
      ((measure_mono (prod_mono Subset.rfl (subset_univ A))).trans_lt hfin_T).ne
    have h1_le : N.count s A ω ≤ N.count t A ω := by
      simp only [MarkedPointProcess.count_def]
      exact measureReal_mono (prod_mono (Ioc_subset_Ioc_right hs.2) Subset.rfl) hfin_A
    have h2_le : (∫ ω', N.count s A ω' ∂P) ≤
        Q.real A * (t * m + m * ∫ r in Icc 0 t, r * hawkesResolvent Q f (t - r)) := by
      rw [h.integral_count_eq_resolvent hm hf hf₀ hbdd hFi hFlt hA hs.1]
      refine mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hs.2 hm)
        (mul_le_mul_of_nonneg_left ?_ hm)) measureReal_nonneg
      rw [← setIntegral_Icc_setIntegral_Icc_sub_eq
            ((integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt).mono_set Icc_subset_Ici_self),
          ← setIntegral_Icc_setIntegral_Icc_sub_eq
            ((integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt).mono_set Icc_subset_Ici_self)]
      have hinner_nn (u : ℝ) : 0 ≤ ∫ r in Icc 0 u, hawkesResolvent Q f (u - r) :=
        setIntegral_nonneg measurableSet_Icc fun r _ ↦ hawkesResolvent_nonneg Q f (u - r)
      have hint_out :
          IntegrableOn (fun u ↦ ∫ r in Icc 0 u, hawkesResolvent Q f (u - r)) (Icc 0 t) := by
        have hm_out : Measurable (fun u : ℝ ↦ ∫ r in Icc 0 u, hawkesResolvent Q f (u - r)) := by
          have heq3 : (fun u : ℝ ↦ ∫ r in Icc 0 u, hawkesResolvent Q f (u - r)) =
              fun u ↦ ∫ r, (if 0 ≤ r ∧ r ≤ u then hawkesResolvent Q f (u - r) else 0) ∂volume := by
            ext u; rw [← integral_indicator measurableSet_Icc]; congr 1; ext r
            simp [indicator_apply, mem_Icc]
          have h_ind3 : Measurable (fun q : ℝ × ℝ ↦
              if 0 ≤ q.1 ∧ q.1 ≤ q.2 then hawkesResolvent Q f (q.2 - q.1) else 0) :=
            Measurable.ite
              ((measurableSet_Ici.preimage measurable_fst).inter
                (measurableSet_le measurable_fst measurable_snd))
              ((measurable_hawkesResolvent hf).comp (measurable_snd.sub measurable_fst))
              measurable_const
          rw [heq3]; exact h_ind3.stronglyMeasurable.integral_prod_left'.measurable
        refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
          (C := ∫ r in Ici 0, hawkesResolvent Q f r)).mono' hm_out.aestronglyMeasurable.restrict
          ((ae_restrict_mem measurableSet_Icc).mono fun u _ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hinner_nn u), setIntegral_Icc_reflect_self]
        exact setIntegral_mono_set (integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt)
          (ae_restrict_of_forall_mem measurableSet_Ici fun r _ ↦ hawkesResolvent_nonneg Q f r)
          (Eventually.of_forall Icc_subset_Ici_self)
      exact setIntegral_mono_set hint_out
        (ae_restrict_of_forall_mem measurableSet_Icc fun u _ ↦ hinner_nn u)
        (Eventually.of_forall (Icc_subset_Icc_right hs.2))
    calc
      |N.count s A ω - ∫ ω', N.count s A ω' ∂P|
          ≤ |N.count s A ω| + |∫ ω', N.count s A ω' ∂P| := abs_sub _ _
      _ = N.count s A ω + ∫ ω', N.count s A ω' ∂P := by
          rw [abs_of_nonneg h1_nn, abs_of_nonneg h2_nn]
      _ ≤ M_u := add_le_add h1_le h2_le
  have hu_int : IntegrableOn (fun s ↦ centeredCount P N s A ω) (Icc 0 t) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M_u)).mono'
      hm_u.aestronglyMeasurable.restrict ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact hbnd_u s hs)
  have hFu_int : IntegrableOn (halfLineConv F (fun s ↦ centeredCount P N s A ω)) (Icc 0 t) :=
    integrableOn_halfLineConv_Icc_of_bdd_left (measurable_hawkesMeanKernel hf)
      (fun s hs ↦ by
        rw [abs_of_nonneg (hF₀ s hs.1)]; exact hawkesMeanKernel_le_of_bdd hf hf₀ hB₀ hB' s)
      hu_int
  have hg_int : IntegrableOn (fun s ↦ hawkesInnovation Q m f N s A ω) (Icc 0 t) :=
    (hu_int.sub hFu_int).congr_fun (fun s hs ↦ sub_eq_of_eq_add
      (centeredCount_eq_innovation_add_volterra hm hf hf₀ hbdd hFi hFlt h hA hs.1 hexp))
      measurableSet_Icc
  rw [hawkesResolvent_def]
  exact eq_add_halfLineConv_resolvent_of_volterra (measurable_hawkesMeanKernel hf)
    (fun s _ ↦ hawkesMeanKernel_nonneg Q hf₀ s)
    ⟨B₀, fun s _ ↦ hawkesMeanKernel_le_of_bdd hf hf₀ hB₀ hB' s⟩ hFi hFlt hu_int hg_int
    (fun s hs ↦ centeredCount_eq_innovation_add_volterra hm hf hf₀ hbdd hFi hFlt h hA hs.1 hexp)
    ⟨ht, le_rfl⟩

namespace IsMarkedHawkesThinning

private lemma integrable_sq_hawkesInnovation_components [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ (hawkesInnovation Q m f N s A ω) ^ 2) P ∧
      Integrable (fun ω ↦ (compensatedCount Q m f N s A ω) ^ 2) P ∧
      Integrable (fun ω ↦ (Q.real A *
        ((∫ p in Ioc 0 s ×ˢ univ, (∫ u in Ioc 0 (s - p.1), f (u, p.2)) ∂(N.pointMeasure ω)) -
          ∫ u in Ioc 0 s, (∫ x, (∫ r in Ioc 0 (s - u), f (r, x)) ∂Q) *
            hawkesIntensityOfMeasure m f (N.pointMeasure ω) u)) ^ 2) P ∧
      Integrable (fun ω ↦ ((∫ p in Ioc 0 s ×ˢ univ,
        A.indicator (fun _ ↦ (1 : ℝ)) p.2 *
          (∫ w in Ioc 0 (s - p.1), hawkesMeanKernel Q f w) ∂(N.pointMeasure ω)) -
        Q.real A * ∫ u in Ioc 0 s,
          (∫ w in Ioc 0 (s - u), hawkesMeanKernel Q f w) *
            hawkesIntensityOfMeasure m f (N.pointMeasure ω) u) ^ 2) P := by
  rcases hbdd with ⟨B, hB⟩
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ a b, f (a, b) ≤ B₀ := fun a b ↦ (hB a b).trans (le_max_left B 0)
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  let M1 := fun ω ↦ compensatedCount Q m f N s A ω
  let M2 := fun ω ↦ Q.real A *
    ((∫ p in Ioc 0 s ×ˢ univ, (∫ u in Ioc 0 (s - p.1), f (u, p.2)) ∂(N.pointMeasure ω)) -
      ∫ u in Ioc 0 s, (∫ x, (∫ r in Ioc 0 (s - u), f (r, x)) ∂Q) *
        hawkesIntensityOfMeasure m f (N.pointMeasure ω) u)
  let M3 := fun ω ↦
    ((∫ p in Ioc 0 s ×ˢ univ,
        A.indicator (fun _ ↦ (1 : ℝ)) p.2 *
          (∫ w in Ioc 0 (s - p.1), hawkesMeanKernel Q f w) ∂(N.pointMeasure ω)) -
      Q.real A * ∫ u in Ioc 0 s,
        (∫ w in Ioc 0 (s - u), hawkesMeanKernel Q f w) *
          hawkesIntensityOfMeasure m f (N.pointMeasure ω) u)
  have hM1_lp : MemLp M1 2 P :=
    (h.integrable_and_memLp_compensatedCount hm hf hf₀ ⟨B, hB⟩ hFi hFlt hA hs).2
  have hM2_lp : MemLp M2 2 P := by
    let g₂ : ℝ × 𝒳 → ℝ := fun p ↦
      if 0 < p.1 ∧ p.1 ≤ s then ∫ u in Ioc 0 (s - p.1), f (u, p.2) else 0
    have h_ind2 : Measurable (fun q : ℝ × (ℝ × 𝒳) ↦
        if 0 < q.1 ∧ q.1 ≤ s - q.2.1 then f (q.1, q.2.2) else 0) :=
      Measurable.ite
        ((measurableSet_Ioi.preimage measurable_fst).inter
          (measurableSet_le measurable_fst
            (measurable_const.sub (measurable_fst.comp measurable_snd))))
        (hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
        measurable_const
    have heq_g2 : g₂ = fun p ↦ if 0 < p.1 ∧ p.1 ≤ s then
        ∫ u, (if 0 < u ∧ u ≤ s - p.1 then f (u, p.2) else 0) ∂volume else 0 := by
      ext p; dsimp only [g₂]; split_ifs
      · rw [← integral_indicator measurableSet_Ioc]; congr 1; ext u
        simp [indicator_apply, mem_Ioc]
      · rfl
    have hg₂ : Measurable g₂ := by
      rw [heq_g2]
      exact Measurable.ite
        ((measurableSet_Ioi.preimage measurable_fst).inter
          (measurableSet_le measurable_fst measurable_const))
        h_ind2.stronglyMeasurable.integral_prod_left'.measurable measurable_const
    have hC₂ : ∀ u x, |g₂ (u, x)| ≤ B₀ * s := fun u x ↦ by
      dsimp only [g₂]; split_ifs with hu
      · have hnn : 0 ≤ ∫ r in Ioc 0 (s - u), f (r, x) :=
          setIntegral_nonneg measurableSet_Ioc fun r _ ↦ hf₀ r x
        rw [abs_of_nonneg hnn]
        have hle : ∫ r in Ioc 0 (s - u), f (r, x) ≤ ∫ _ in Ioc 0 (s - u), B₀ :=
          setIntegral_mono_on
            ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B₀)).mono'
              (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict
              ((ae_restrict_mem measurableSet_Ioc).mono fun r _ ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ r x)]; exact hB' r x))
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun r _ ↦ hB' r x
        refine hle.trans ?_
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2), mul_comm]
        exact mul_le_mul_of_nonneg_left (sub_le_self s hu.1.le) hB₀
      · simp [mul_nonneg hB₀ hs]
    let U₂ := hawkesLiftedIntegrand m f g₂ s
    have hU₂_pred : IsPredictableConfigIntegrand U₂ :=
      isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg₂ s
    obtain ⟨hL1₂, hL2₂⟩ := h.integrable_and_memLp_hawkesLiftedIntegrand hm hf hf₀
      (fun u _ ↦ h.integrable_hawkesIntensity hm hf hf₀ ⟨B, hB⟩ hFi hFlt u)
      (fun u _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ ⟨B, hB⟩ hFi hFlt u) hg₂ hC₂
    have hae₂ : (fun ω ↦ Q.real A * poissonKabanovInt Λ U₂ (𝒩 ω)) =ᵐ[P] M2 := by
      filter_upwards [h.ae_compensated_integral_eq_poissonKabanovInt hm hf hf₀ ⟨B, hB⟩ hg₂ hC₂ s]
        with ω hω
      dsimp only [M2]; rw [← hω]; congr 2
      · refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp ↦ ?_
        dsimp only [g₂]; simp [hp.1.1, hp.1.2]
      · refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [g₂]; simp [hu.1, hu.2]
    exact ((h.isPoissonRandomMeasure.memLp_poissonKabanovInt_two hU₂_pred hL1₂ hL2₂).const_mul
      (Q.real A)).ae_eq hae₂
  have hM3_lp : MemLp M3 2 P := by
    let F := hawkesMeanKernel Q f
    let F1 := ∫ w in Ici 0, F w
    have hF₀ : ∀ w ≥ 0, 0 ≤ F w := fun w _ ↦ hawkesMeanKernel_nonneg Q hf₀ w
    have hF1_nn : 0 ≤ F1 := setIntegral_nonneg measurableSet_Ici hF₀
    have h_ind3 : Measurable (fun q : ℝ × ℝ ↦ if 0 < q.1 ∧ q.1 ≤ s - q.2 then F q.1 else 0) :=
      Measurable.ite
        ((measurableSet_Ioi.preimage measurable_fst).inter
          (measurableSet_le measurable_fst (measurable_const.sub measurable_snd)))
        ((measurable_hawkesMeanKernel hf).comp measurable_fst) measurable_const
    have hm_intF : Measurable (fun u : ℝ ↦ ∫ w in Ioc 0 (s - u), F w) := by
      have heq3 : (fun u : ℝ ↦ ∫ w in Ioc 0 (s - u), F w) =
          fun u ↦ ∫ w, (if 0 < w ∧ w ≤ s - u then F w else 0) ∂volume := by
        ext u; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext w
        simp [indicator_apply, mem_Ioc]
      rw [heq3]; exact h_ind3.stronglyMeasurable.integral_prod_left'.measurable
    let g₃ : ℝ × 𝒳 → ℝ := fun p ↦
      A.indicator (fun _ ↦ (1 : ℝ)) p.2 * ∫ w in Ioc 0 (s - p.1), F w
    have hg₃ : Measurable g₃ :=
      (measurable_const.indicator (measurable_snd hA)).mul (hm_intF.comp measurable_fst)
    have hC₃ : ∀ u x, |g₃ (u, x)| ≤ F1 := fun u x ↦ by
      dsimp only [g₃]
      have hnn : 0 ≤ ∫ w in Ioc 0 (s - u), F w :=
        setIntegral_nonneg measurableSet_Ioc fun w hw ↦ hF₀ w hw.1.le
      have hle : ∫ w in Ioc 0 (s - u), F w ≤ F1 :=
        setIntegral_mono_set hFi (ae_restrict_of_forall_mem measurableSet_Ici fun w hw ↦ hF₀ w hw)
          (Eventually.of_forall fun w hw ↦ hw.1.le)
      by_cases hx : x ∈ A <;> simp [hx, abs_of_nonneg hnn, hle, hF1_nn]
    let U₃ := hawkesLiftedIntegrand m f g₃ s
    have hU₃_pred : IsPredictableConfigIntegrand U₃ :=
      isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg₃ s
    obtain ⟨hL1₃, hL2₃⟩ := h.integrable_and_memLp_hawkesLiftedIntegrand hm hf hf₀
      (fun u _ ↦ h.integrable_hawkesIntensity hm hf hf₀ ⟨B, hB⟩ hFi hFlt u)
      (fun u _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ ⟨B, hB⟩ hFi hFlt u) hg₃ hC₃
    have hae₃ : (fun ω ↦ poissonKabanovInt Λ U₃ (𝒩 ω)) =ᵐ[P] M3 := by
      filter_upwards [h.ae_compensated_integral_eq_poissonKabanovInt hm hf hf₀ ⟨B, hB⟩ hg₃ hC₃ s]
        with ω hω
      dsimp only [M3]; rw [← hω]; congr 2
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      have hg_int : (∫ x, g₃ (u, x) ∂Q) = Q.real A * ∫ w in Ioc 0 (s - u), F w := by
        dsimp only [g₃]
        rw [integral_mul_const, integral_indicator_const _ hA, smul_eq_mul, mul_one]
      rw [hg_int, mul_assoc]
    exact (h.isPoissonRandomMeasure.memLp_poissonKabanovInt_two hU₃_pred hL1₃ hL2₃).ae_eq hae₃
  have haesm : AEStronglyMeasurable (fun ω ↦ (hawkesInnovation Q m f N s A ω) ^ 2) P :=
    ((hM1_lp.aestronglyMeasurable.add hM2_lp.aestronglyMeasurable).sub
      hM3_lp.aestronglyMeasurable).pow 2
  have hint_J : Integrable (fun ω ↦ (hawkesInnovation Q m f N s A ω) ^ 2) P := by
    refine Integrable.mono'
      (((hM1_lp.integrable_sq.add hM2_lp.integrable_sq).add hM3_lp.integrable_sq).const_mul 3)
      haesm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hawkesInnovation_def]
    change (M1 ω + M2 ω - M3 ω) ^ 2 ≤ 3 * ((M1 ω) ^ 2 + (M2 ω) ^ 2 + (M3 ω) ^ 2)
    nlinarith [sq_nonneg (M1 ω - M2 ω), sq_nonneg (M2 ω + M3 ω), sq_nonneg (M1 ω + M3 ω)]
  exact ⟨hint_J, hM1_lp.integrable_sq, hM2_lp.integrable_sq, hM3_lp.integrable_sq⟩

private lemma integrable_sq_hawkesInnovation_at [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ (hawkesInnovation Q m f N s A ω) ^ 2) P :=
  (h.integrable_sq_hawkesInnovation_components hm hf hf₀ hbdd hFi hFlt hA hs).1

private lemma integral_sq_hawkesInnovation_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (_hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (_hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    ∫ ω, (hawkesInnovation Q m f N s A ω) ^ 2 ∂P ≤
      3 * (Q.real A + Q.real A ^ 2 * ∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q +
        Q.real A * (∫ w in Ici 0, hawkesMeanKernel Q f w) ^ 2) *
        m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T := by
  let M1 := fun ω ↦ compensatedCount Q m f N s A ω
  let M2 := fun ω ↦ Q.real A *
    ((∫ p in Ioc 0 s ×ˢ univ, (∫ u in Ioc 0 (s - p.1), f (u, p.2)) ∂(N.pointMeasure ω)) -
      ∫ u in Ioc 0 s, (∫ x, (∫ r in Ioc 0 (s - u), f (r, x)) ∂Q) *
        hawkesIntensityOfMeasure m f (N.pointMeasure ω) u)
  let M3 := fun ω ↦
    ((∫ p in Ioc 0 s ×ˢ univ,
        A.indicator (fun _ ↦ (1 : ℝ)) p.2 *
          (∫ w in Ioc 0 (s - p.1), hawkesMeanKernel Q f w) ∂(N.pointMeasure ω)) -
      Q.real A * ∫ u in Ioc 0 s,
        (∫ w in Ioc 0 (s - u), hawkesMeanKernel Q f w) *
          hawkesIntensityOfMeasure m f (N.pointMeasure ω) u)
  obtain ⟨hJ_int, hM1_int, hM2_int, hM3_int⟩ :=
    h.integrable_sq_hawkesInnovation_components hm hf hf₀ hbdd hFi hFlt hA hs
  have h1_le : ∫ ω, (M1 ω) ^ 2 ∂P ≤
      Q.real A * m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T :=
    (h.integral_sq_compensatedCount_le hm hf hf₀ hbdd hFi hFlt hA hs).trans
      (mul_le_mul_of_nonneg_left hsT
        (mul_nonneg (mul_nonneg measureReal_nonneg hm) (add_nonneg zero_le_one
          (setIntegral_nonneg measurableSet_Ici fun r _ ↦ hawkesResolvent_nonneg Q f r))))
  have h2_le : ∫ ω, (M2 ω) ^ 2 ∂P ≤
      Q.real A ^ 2 * (∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q) *
        m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T := by
    have heq2 : (fun ω ↦ (M2 ω) ^ 2) = fun ω ↦ Q.real A ^ 2 *
        ((∫ p in Ioc 0 s ×ˢ univ, (∫ u in Ioc 0 (s - p.1), f (u, p.2)) ∂(N.pointMeasure ω)) -
          ∫ u in Ioc 0 s, (∫ x, (∫ r in Ioc 0 (s - u), f (r, x)) ∂Q) *
            hawkesIntensityOfMeasure m f (N.pointMeasure ω) u) ^ 2 := by
      ext ω; dsimp only [M2]; ring
    rw [heq2, integral_const_mul]
    have h2' := h.integral_sq_predict_kernel_at_le hm hf hf₀ hbdd _hf_int hFi hFlt _hH_int hs hsT
    exact (mul_le_mul_of_nonneg_left h2' (sq_nonneg _)).trans_eq (by ring)
  have h3_le : ∫ ω, (M3 ω) ^ 2 ∂P ≤
      Q.real A * (∫ w in Ici 0, hawkesMeanKernel Q f w) ^ 2 *
        m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T :=
    h.integral_sq_predict_meanKernel_at_le hm hf hf₀ hbdd hFi hFlt hA hs hsT
  have hpt : ∀ ω, (hawkesInnovation Q m f N s A ω) ^ 2 ≤
      3 * ((M1 ω) ^ 2 + (M2 ω) ^ 2 + (M3 ω) ^ 2) := fun ω ↦ by
    rw [hawkesInnovation_def]
    change (M1 ω + M2 ω - M3 ω) ^ 2 ≤ 3 * ((M1 ω) ^ 2 + (M2 ω) ^ 2 + (M3 ω) ^ 2)
    nlinarith [sq_nonneg (M1 ω - M2 ω), sq_nonneg (M2 ω + M3 ω), sq_nonneg (M1 ω + M3 ω)]
  calc
    ∫ ω, (hawkesInnovation Q m f N s A ω) ^ 2 ∂P
        ≤ ∫ ω, 3 * ((M1 ω) ^ 2 + (M2 ω) ^ 2 + (M3 ω) ^ 2) ∂P :=
          integral_mono_ae hJ_int (((hM1_int.add hM2_int).add hM3_int).const_mul 3)
            (Eventually.of_forall hpt)
    _ = 3 * ((∫ ω, (M1 ω) ^ 2 ∂P) + (∫ ω, (M2 ω) ^ 2 ∂P) + (∫ ω, (M3 ω) ^ 2 ∂P)) := by
          rw [integral_const_mul]; congr 1
          rw [integral_add (f := fun ω ↦ (M1 ω) ^ 2 + (M2 ω) ^ 2)
                (g := fun ω ↦ (M3 ω) ^ 2) (hM1_int.add hM2_int) hM3_int,
              integral_add (f := fun ω ↦ (M1 ω) ^ 2) (g := fun ω ↦ (M2 ω) ^ 2) hM1_int hM2_int]
    _ ≤ 3 * (Q.real A + Q.real A ^ 2 * ∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q +
          Q.real A * (∫ w in Ici 0, hawkesMeanKernel Q f w) ^ 2) *
          m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T := by
          linarith [h1_le, h2_le, h3_le]

/-- Integrability and linear-in-$T$ second-moment bound for the centered marked Hawkes count
$\mathbb{E}[(N(T, A) - \mathbb{E}[N(T, A)])^2] \le C_A T$. -/
theorem integrable_and_integral_sq_centeredCount_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ω ↦ (centeredCount P N T A ω) ^ 2) P ∧
      ∫ ω, (centeredCount P N T A ω) ^ 2 ∂P ≤
        2 * (1 + (∫ r in Ici 0, hawkesResolvent Q f r) ^ 2) *
          (3 * (Q.real A + Q.real A ^ 2 * ∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q +
            Q.real A * (∫ w in Ici 0, hawkesMeanKernel Q f w) ^ 2) *
            m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)) * T := by
  classical
  let R := hawkesResolvent Q f
  let R1 := ∫ r in Ici 0, R r
  let C_A := 3 * (Q.real A + Q.real A ^ 2 * ∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q +
      Q.real A * (∫ w in Ici 0, hawkesMeanKernel Q f w) ^ 2) * m * (1 + R1)
  have hR₀ : ∀ r ≥ 0, 0 ≤ R r := fun r _ ↦ hawkesResolvent_nonneg Q f r
  have hRi : IntegrableOn R (Ici 0) := integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt
  have hR1_nn : 0 ≤ R1 := setIntegral_nonneg measurableSet_Ici hR₀
  have hCA_nn : 0 ≤ C_A := by
    dsimp only [C_A]
    refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ?_) hm) (add_nonneg zero_le_one hR1_nn)
    exact add_nonneg (add_nonneg measureReal_nonneg
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun x ↦ sq_nonneg _)))
      (mul_nonneg measureReal_nonneg (sq_nonneg _))
  -- Jointly measurable configuration-based representative of `hawkesInnovation Q m f N s A ω`.
  have hm_int_f : Measurable (fun p : ℝ × 𝒳 ↦ ∫ r in Ioc 0 p.1, f (r, p.2)) := by
    have heq : (fun p : ℝ × 𝒳 ↦ ∫ r in Ioc 0 p.1, f (r, p.2)) =
        fun p ↦ ∫ r, (if 0 < r ∧ r ≤ p.1 then f (r, p.2) else 0) ∂volume := by
      ext p; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext r
      simp [indicator_apply, mem_Ioc]
    have hind : Measurable (fun q : ℝ × (ℝ × 𝒳) ↦
        if 0 < q.1 ∧ q.1 ≤ q.2.1 then f (q.1, q.2.2) else 0) :=
      Measurable.ite
        ((measurableSet_Ioi.preimage measurable_fst).inter
          (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)))
        (hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
        measurable_const
    rw [heq]; exact hind.stronglyMeasurable.integral_prod_left'.measurable
  have hm_int_F : Measurable (fun u : ℝ ↦ ∫ w in Ioc 0 u, hawkesMeanKernel Q f w) := by
    have heq : (fun u : ℝ ↦ ∫ w in Ioc 0 u, hawkesMeanKernel Q f w) =
        fun u ↦ ∫ w, (if 0 < w ∧ w ≤ u then hawkesMeanKernel Q f w else 0) ∂volume := by
      ext u; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext w
      simp [indicator_apply, mem_Ioc]
    have hind : Measurable (fun q : ℝ × ℝ ↦
        if 0 < q.1 ∧ q.1 ≤ q.2 then hawkesMeanKernel Q f q.1 else 0) :=
      Measurable.ite
        ((measurableSet_Ioi.preimage measurable_fst).inter
          (measurableSet_le measurable_fst measurable_snd))
        ((measurable_hawkesMeanKernel hf).comp measurable_fst) measurable_const
    rw [heq]; exact hind.stronglyMeasurable.integral_prod_left'.measurable
  let J_aux : ℝ → Ω → ℝ := fun s ω ↦
    (∑' k : ℕ, if N.jumpTime k ω ≤ ENNReal.ofReal s ∧ N.mark k ω ∈ some '' A then (1 : ℝ) else 0) -
      Q.real A * (∫ u, (if 0 < u ∧ u ≤ s then hawkesIntensityCfg m f (𝒩 ω) u else 0) ∂volume) +
      Q.real A *
        ((∑' k : ℕ, Option.elim (N.mark k ω) 0 fun x ↦
          if N.jumpTime k ω ≤ ENNReal.ofReal s then
            ∫ r in Ioc 0 (s - (N.jumpTime k ω).toReal), f (r, x) else 0) -
          ∫ u, (if 0 < u ∧ u ≤ s then
            (∫ x, (∫ r in Ioc 0 (s - u), f (r, x)) ∂Q) * hawkesIntensityCfg m f (𝒩 ω) u
          else 0) ∂volume) -
      ((∑' k : ℕ, Option.elim (N.mark k ω) 0 fun x ↦
        if N.jumpTime k ω ≤ ENNReal.ofReal s then
          A.indicator (fun _ ↦ (1 : ℝ)) x *
            (∫ w in Ioc 0 (s - (N.jumpTime k ω).toReal), hawkesMeanKernel Q f w) else 0) -
        Q.real A * ∫ u, (if 0 < u ∧ u ≤ s then
          (∫ w in Ioc 0 (s - u), hawkesMeanKernel Q f w) * hawkesIntensityCfg m f (𝒩 ω) u
        else 0) ∂volume)
  have hJ_aux_m : Measurable (Function.uncurry J_aux) := by
    have hm_opt_prod {g : 𝒳 × (ℝ × ℝ≥0∞) → ℝ} (hg : Measurable g) :
        Measurable (fun p : Option 𝒳 × (ℝ × ℝ≥0∞) ↦ Option.elim p.1 0 fun x ↦ g (x, p.2)) := by
      rcases isEmpty_or_nonempty 𝒳 with hempty | hne
      · have heq : (fun p : Option 𝒳 × (ℝ × ℝ≥0∞) ↦ Option.elim p.1 0 fun x ↦ g (x, p.2)) =
            fun _ ↦ 0 := by
          ext ⟨o, r⟩; cases o with | none => rfl | some x => exact hempty.elim x
        rw [heq]; exact measurable_const
      · let x₀ : 𝒳 := Classical.choice hne
        have hget : Measurable (fun o : Option 𝒳 ↦ o.getD x₀) :=
          Option.measurable_iff.mpr measurable_id
        have hset : MeasurableSet ((some '' (univ : Set 𝒳)) ×ˢ (univ : Set (ℝ × ℝ≥0∞))) :=
          (Option.measurableEmbedding_some.measurableSet_image.mpr MeasurableSet.univ).prod
            MeasurableSet.univ
        have heq : (fun p : Option 𝒳 × (ℝ × ℝ≥0∞) ↦ Option.elim p.1 0 fun x ↦ g (x, p.2)) =
            fun p ↦ if p ∈ (some '' (univ : Set 𝒳)) ×ˢ (univ : Set (ℝ × ℝ≥0∞)) then
              g (p.1.getD x₀, p.2) else 0 := by
          ext ⟨o, r⟩; cases o <;> simp
        rw [heq]
        exact (hg.comp ((hget.comp measurable_fst).prodMk measurable_snd)).ite hset measurable_const
    have hm1 : Measurable (fun q : ℝ × Ω ↦ ∑' k : ℕ,
        if N.jumpTime k q.2 ≤ ENNReal.ofReal q.1 ∧ N.mark k q.2 ∈ some '' A then (1 : ℝ) else 0) :=
      Measurable.tsum fun k ↦ measurable_const.ite
        ((measurableSet_le ((N.measurable_jumpTime k).comp measurable_snd)
            (ENNReal.measurable_ofReal.comp measurable_fst)).inter
          (((N.measurable_mark k).comp measurable_snd)
            (Option.measurableEmbedding_some.measurableSet_image.mpr hA)))
        measurable_const
    have hm2 : Measurable (fun q : ℝ × Ω ↦
        ∫ u, (if 0 < u ∧ u ≤ q.1 then hawkesIntensityCfg m f (𝒩 q.2) u else 0) ∂volume) := by
      have hind : Measurable (fun w : ℝ × (ℝ × Ω) ↦
          if 0 < w.1 ∧ w.1 ≤ w.2.1 then hawkesIntensityCfg m f (𝒩 w.2.2) w.1 else 0) :=
        Measurable.ite
          ((measurableSet_Ioi.preimage measurable_fst).inter
            (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)))
          (@Measurable.comp (ℝ × (ℝ × Ω)) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
            inferInstance inferInstance inferInstance
            (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
            (fun w ↦ (𝒩 w.2.2, w.1))
            (measurable_hawkesIntensityCfg m hf hf₀)
            ((h.isPoissonRandomMeasure.measurable.comp
              (measurable_snd.comp measurable_snd)).prodMk measurable_fst))
          measurable_const
      exact hind.stronglyMeasurable.integral_prod_left'.measurable
    have hm3 : Measurable (fun q : ℝ × Ω ↦ ∑' k : ℕ, Option.elim (N.mark k q.2) 0 fun x ↦
        if N.jumpTime k q.2 ≤ ENNReal.ofReal q.1 then
          ∫ r in Ioc 0 (q.1 - (N.jumpTime k q.2).toReal), f (r, x) else 0) := by
      refine Measurable.tsum fun k ↦ ?_
      have h_opt : Measurable (fun p : Option 𝒳 × (ℝ × ℝ≥0∞) ↦ Option.elim p.1 0 fun x ↦
          if p.2.2 ≤ ENNReal.ofReal p.2.1 then
            ∫ r in Ioc 0 (p.2.1 - ENNReal.toReal p.2.2), f (r, x) else 0) :=
        hm_opt_prod
          (Measurable.ite
            (measurableSet_le (measurable_snd.comp measurable_snd)
              (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)))
            (hm_int_f.comp (((measurable_fst.comp measurable_snd).sub
              (ENNReal.measurable_toReal.comp
                (measurable_snd.comp measurable_snd))).prodMk
              measurable_fst))
            measurable_const)
      exact h_opt.comp (((N.measurable_mark k).comp measurable_snd).prodMk
        (measurable_fst.prodMk ((N.measurable_jumpTime k).comp measurable_snd)))
    have hm4 : Measurable (fun q : ℝ × Ω ↦ ∫ u, (if 0 < u ∧ u ≤ q.1 then
        (∫ x, (∫ r in Ioc 0 (q.1 - u), f (r, x)) ∂Q) * hawkesIntensityCfg m f (𝒩 q.2) u
        else 0) ∂volume) := by
      have hm_inner : Measurable (fun p : ℝ × ℝ ↦ ∫ x, (∫ r in Ioc 0 (p.2 - p.1), f (r, x)) ∂Q) :=
        ((hm_int_f.comp (((measurable_snd.comp measurable_snd).sub
          (measurable_fst.comp measurable_snd)).prodMk
            measurable_fst)).stronglyMeasurable.integral_prod_left' (μ := Q)).measurable
      have hind : Measurable (fun w : ℝ × (ℝ × Ω) ↦ if 0 < w.1 ∧ w.1 ≤ w.2.1 then
          (∫ x, (∫ r in Ioc 0 (w.2.1 - w.1), f (r, x)) ∂Q) *
            hawkesIntensityCfg m f (𝒩 w.2.2) w.1 else 0) :=
        Measurable.ite
          ((measurableSet_Ioi.preimage measurable_fst).inter
            (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)))
          ((hm_inner.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
            (@Measurable.comp (ℝ × (ℝ × Ω)) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
              inferInstance inferInstance inferInstance
              (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
              (fun w ↦ (𝒩 w.2.2, w.1))
              (measurable_hawkesIntensityCfg m hf hf₀)
              ((h.isPoissonRandomMeasure.measurable.comp
                (measurable_snd.comp measurable_snd)).prodMk measurable_fst)))
          measurable_const
      exact hind.stronglyMeasurable.integral_prod_left'.measurable
    have hm5 : Measurable (fun q : ℝ × Ω ↦ ∑' k : ℕ, Option.elim (N.mark k q.2) 0 fun x ↦
        if N.jumpTime k q.2 ≤ ENNReal.ofReal q.1 then
          A.indicator (fun _ ↦ (1 : ℝ)) x *
            (∫ w in Ioc 0 (q.1 - (N.jumpTime k q.2).toReal), hawkesMeanKernel Q f w) else 0) := by
      refine Measurable.tsum fun k ↦ ?_
      have h_opt : Measurable (fun p : Option 𝒳 × (ℝ × ℝ≥0∞) ↦ Option.elim p.1 0 fun x ↦
          if p.2.2 ≤ ENNReal.ofReal p.2.1 then A.indicator (fun _ ↦ (1 : ℝ)) x *
            (∫ w in Ioc 0 (p.2.1 - ENNReal.toReal p.2.2), hawkesMeanKernel Q f w) else 0) :=
        hm_opt_prod
          (Measurable.ite
            (measurableSet_le (measurable_snd.comp measurable_snd)
              (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)))
            ((measurable_const.indicator (measurable_fst hA)).mul
              (hm_int_F.comp ((measurable_fst.comp measurable_snd).sub
                (ENNReal.measurable_toReal.comp
                  (measurable_snd.comp measurable_snd)))))
            measurable_const)
      exact h_opt.comp (((N.measurable_mark k).comp measurable_snd).prodMk
        (measurable_fst.prodMk ((N.measurable_jumpTime k).comp measurable_snd)))
    have hm6 : Measurable (fun q : ℝ × Ω ↦ ∫ u, (if 0 < u ∧ u ≤ q.1 then
        (∫ w in Ioc 0 (q.1 - u), hawkesMeanKernel Q f w) *
          hawkesIntensityCfg m f (𝒩 q.2) u else 0) ∂volume) := by
      have hind : Measurable (fun w : ℝ × (ℝ × Ω) ↦ if 0 < w.1 ∧ w.1 ≤ w.2.1 then
          (∫ w', (if 0 < w' ∧ w' ≤ w.2.1 - w.1 then hawkesMeanKernel Q f w' else 0) ∂volume) *
            hawkesIntensityCfg m f (𝒩 w.2.2) w.1 else 0) := by
        have hm_F' : Measurable (fun w : ℝ × (ℝ × Ω) ↦
            ∫ w', (if 0 < w' ∧ w' ≤ w.2.1 - w.1 then hawkesMeanKernel Q f w' else 0) ∂volume) := by
          have heq : (fun w : ℝ × (ℝ × Ω) ↦
              ∫ w', (if 0 < w' ∧ w' ≤ w.2.1 - w.1 then hawkesMeanKernel Q f w' else 0) ∂volume) =
              fun w ↦ ∫ w' in Ioc 0 (w.2.1 - w.1), hawkesMeanKernel Q f w' := by
            ext w; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext w'
            simp [indicator_apply, mem_Ioc]
          rw [heq]
          exact hm_int_F.comp ((measurable_fst.comp measurable_snd).sub measurable_fst)
        exact Measurable.ite
          ((measurableSet_Ioi.preimage measurable_fst).inter
            (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)))
          (hm_F'.mul
            (@Measurable.comp (ℝ × (ℝ × Ω)) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
              inferInstance inferInstance inferInstance
              (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
              (fun w ↦ (𝒩 w.2.2, w.1))
              (measurable_hawkesIntensityCfg m hf hf₀)
              ((h.isPoissonRandomMeasure.measurable.comp
                (measurable_snd.comp measurable_snd)).prodMk measurable_fst)))
          measurable_const
      have hm6' : Measurable (fun q : ℝ × Ω ↦ ∫ u : ℝ,
          (if 0 < (u, q).1 ∧ (u, q).1 ≤ (u, q).2.1 then
            (∫ w', (if 0 < w' ∧ w' ≤ (u, q).2.1 - (u, q).1 then hawkesMeanKernel Q f w' else 0)
              ∂volume) * hawkesIntensityCfg m f (𝒩 (u, q).2.2) (u, q).1 else 0) ∂volume) :=
        (hind.stronglyMeasurable.integral_prod_left' (μ := volume)).measurable
      dsimp only at hm6'
      have hm6_eq : (fun q : ℝ × Ω ↦ ∫ u : ℝ,
          (if 0 < u ∧ u ≤ q.1 then
            (∫ w', (if 0 < w' ∧ w' ≤ q.1 - u then hawkesMeanKernel Q f w' else 0) ∂volume) *
              hawkesIntensityCfg m f (𝒩 q.2) u else 0) ∂volume) =
          fun q : ℝ × Ω ↦ ∫ u, (if 0 < u ∧ u ≤ q.1 then
            (∫ w in Ioc 0 (q.1 - u), hawkesMeanKernel Q f w) *
              hawkesIntensityCfg m f (𝒩 q.2) u else 0) ∂volume := by
        ext q; congr 1; ext u; split_ifs with hu
        · congr 1; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext w'
          simp [indicator_apply, mem_Ioc]
        · rfl
      rw [← hm6_eq]; exact hm6'
    exact ((hm1.sub (measurable_const.mul hm2)).add
      (measurable_const.mul (hm3.sub hm4))).sub
      (hm5.sub (measurable_const.mul hm6))
  have hae_J_aux : ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s → J_aux s ω = hawkesInnovation Q m f N s A ω := by
    filter_upwards [h.ae_explosionTime_eq_top, h.ae_hawkesIntensity_eq_hawkesIntensityCfg]
      with ω hexp hlam s hs
    dsimp only [J_aux, hawkesInnovation]
    rw [compensatedCount_def]
    have hcnt : N.count s A ω = ∑' k : ℕ,
        if N.jumpTime k ω ≤ ENNReal.ofReal s ∧ N.mark k ω ∈ some '' A then (1 : ℝ) else 0 :=
      N.count_eq_tsum s hA hexp
    have hlam_iv : (∫ u in Ioc 0 s, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u) =
        ∫ u, (if 0 < u ∧ u ≤ s then hawkesIntensityCfg m f (𝒩 ω) u else 0) ∂volume := by
      rw [← integral_indicator measurableSet_Ioc]; congr 1; ext u
      simp [indicator_apply, mem_Ioc, hlam u]
    have hpm1 : (∫ p in Ioc 0 s ×ˢ univ, (∫ r in Ioc 0 (s - p.1), f (r, p.2)) ∂(N.pointMeasure ω)) =
        ∑' k : ℕ, Option.elim (N.mark k ω) 0 fun x ↦
          if N.jumpTime k ω ≤ ENNReal.ofReal s then
            ∫ r in Ioc 0 (s - (N.jumpTime k ω).toReal), f (r, x) else 0 := by
      have hg1 : Measurable (fun p : ℝ × 𝒳 ↦ ∫ r in Ioc 0 (s - p.1), f (r, p.2)) :=
        hm_int_f.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
      rw [N.setIntegral_Ioc_pointMeasure_eq_sum_range hs hg1 hexp,
        tsum_eq_sum (s := Finset.range (N.totalCountNat s ω))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hle :=
          (N.jumpTime_le_ofReal_iff_lt_totalCountNat s hexp k).mpr (Finset.mem_range.mp hk)
        cases N.mark k ω <;> simp [hle]
      · intro k hk
        have hgt := (N.jumpTime_le_ofReal_iff_lt_totalCountNat s hexp k).not.mpr
          (Finset.mem_range.not.mp hk)
        cases N.mark k ω <;> simp [hgt]
    have hint2 : (∫ u in Ioc 0 s, (∫ x, (∫ r in Ioc 0 (s - u), f (r, x)) ∂Q) *
          hawkesIntensityOfMeasure m f (N.pointMeasure ω) u) =
        ∫ u, (if 0 < u ∧ u ≤ s then
          (∫ x, (∫ r in Ioc 0 (s - u), f (r, x)) ∂Q) * hawkesIntensityCfg m f (𝒩 ω) u
        else 0) ∂volume := by
      rw [← integral_indicator measurableSet_Ioc]; congr 1; ext u
      simp [indicator_apply, mem_Ioc, hlam u]
    have hpm2 : (∫ p in Ioc 0 s ×ˢ univ, A.indicator (fun _ ↦ (1 : ℝ)) p.2 *
          (∫ w in Ioc 0 (s - p.1), hawkesMeanKernel Q f w) ∂(N.pointMeasure ω)) =
        ∑' k : ℕ, Option.elim (N.mark k ω) 0 fun x ↦
          if N.jumpTime k ω ≤ ENNReal.ofReal s then
            A.indicator (fun _ ↦ (1 : ℝ)) x *
              (∫ w in Ioc 0 (s - (N.jumpTime k ω).toReal), hawkesMeanKernel Q f w) else 0 := by
      have hg2 : Measurable (fun p : ℝ × 𝒳 ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2 *
          ∫ w in Ioc 0 (s - p.1), hawkesMeanKernel Q f w) :=
        (measurable_const.indicator (measurable_snd hA)).mul
          (hm_int_F.comp (measurable_const.sub measurable_fst))
      rw [N.setIntegral_Ioc_pointMeasure_eq_sum_range hs hg2 hexp,
        tsum_eq_sum (s := Finset.range (N.totalCountNat s ω))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hle :=
          (N.jumpTime_le_ofReal_iff_lt_totalCountNat s hexp k).mpr (Finset.mem_range.mp hk)
        cases N.mark k ω <;> simp [hle]
      · intro k hk
        have hgt := (N.jumpTime_le_ofReal_iff_lt_totalCountNat s hexp k).not.mpr
          (Finset.mem_range.not.mp hk)
        cases N.mark k ω <;> simp [hgt]
    have hint3 : (∫ u in Ioc 0 s, (∫ w in Ioc 0 (s - u), hawkesMeanKernel Q f w) *
          hawkesIntensityOfMeasure m f (N.pointMeasure ω) u) =
        ∫ u, (if 0 < u ∧ u ≤ s then
          (∫ w in Ioc 0 (s - u), hawkesMeanKernel Q f w) * hawkesIntensityCfg m f (𝒩 ω) u
        else 0) ∂volume := by
      rw [← integral_indicator measurableSet_Ioc]; congr 1; ext u
      simp [indicator_apply, mem_Ioc, hlam u]
    rw [hcnt, hlam_iv, hpm1, hint2, hpm2, hint3]
  have hJ_aux_le {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
      ∫ ω, (J_aux s ω) ^ 2 ∂P ≤ C_A * T := by
    have hae_s : (fun ω ↦ (J_aux s ω) ^ 2) =ᵐ[P] fun ω ↦ (hawkesInnovation Q m f N s A ω) ^ 2 :=
      hae_J_aux.mono fun ω hω ↦ congrArg (· ^ 2) (hω s hs)
    rw [integral_congr_ae hae_s]
    exact h.integral_sq_hawkesInnovation_le hm hf hf₀ hbdd hf_int hFi hFlt hH_int hA hs hsT
  let Φ : ℝ × Ω → ℝ := fun q ↦ R (T - q.1) * (J_aux q.1 q.2) ^ 2
  have hΦ_m : Measurable Φ :=
    ((measurable_hawkesResolvent hf).comp (measurable_const.sub measurable_fst)).mul
      (hJ_aux_m.pow_const 2)
  have hΦ_int : Integrable Φ ((volume.restrict (Icc 0 T)).prod P) := by
    refine ⟨hΦ_m.aestronglyMeasurable, ?_⟩
    have hton : (∫⁻ q, ‖Φ q‖ₑ ∂((volume.restrict (Icc 0 T)).prod P)) < ⊤ := by
      have hprod_eq : (∫⁻ q, ‖Φ q‖ₑ ∂((volume.restrict (Icc 0 T)).prod P)) =
          ∫⁻ s in Icc 0 T, ∫⁻ ω, ‖Φ (s, ω)‖ₑ ∂P :=
        MeasureTheory.lintegral_prod (μ := volume.restrict (Icc 0 T)) (ν := P)
          (fun q ↦ ‖Φ q‖ₑ) hΦ_m.eNorm.aemeasurable
      rw [hprod_eq]
      have hinner (s : ℝ) (hs : s ∈ Icc 0 T) :
          (∫⁻ ω, ‖Φ (s, ω)‖ₑ ∂P) ≤ ENNReal.ofReal (R (T - s) * (C_A * T)) := by
        have hnn_ω (ω : Ω) : 0 ≤ Φ (s, ω) :=
          mul_nonneg (hR₀ (T - s) (sub_nonneg.mpr hs.2)) (sq_nonneg _)
        have hint_ω : Integrable (fun ω ↦ Φ (s, ω)) P :=
          ((h.integrable_sq_hawkesInnovation_at hm hf hf₀ hbdd hFi hFlt hA hs.1).congr
            (hae_J_aux.mono fun ω hω ↦ congrArg (· ^ 2) (hω s hs.1).symm)).const_mul (R (T - s))
        have hen_eq : (∫⁻ ω, ‖Φ (s, ω)‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (Φ (s, ω)) ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hnn_ω ω)]
        rw [hen_eq, ← ofReal_integral_eq_lintegral_ofReal hint_ω (Eventually.of_forall hnn_ω)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [Φ]; rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hJ_aux_le hs.1 hs.2) (hR₀ (T - s) (sub_nonneg.mpr hs.2))
      refine (setLIntegral_mono' measurableSet_Icc hinner).trans_lt ?_
      have hR_Icc : IntegrableOn (fun s ↦ R (T - s) * (C_A * T)) (Icc 0 T) :=
        (integrableOn_Icc_comp_sub_left (hRi.mono_set Icc_subset_Ici_self)).mul_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hR_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
          mul_nonneg (hR₀ (T - s) (sub_nonneg.mpr hs.2)) (mul_nonneg hCA_nn hT))]
      exact ENNReal.ofReal_lt_top
    exact hton
  have hconv_int_le :
      (∫ ω, (∫ s in Icc 0 T, R (T - s) * (J_aux s ω) ^ 2) ∂P) ≤ R1 * (C_A * T) := by
    have hswap : (∫ ω, (∫ s in Icc 0 T, R (T - s) * (J_aux s ω) ^ 2) ∂P) =
        ∫ s in Icc 0 T, ∫ ω, Φ (s, ω) ∂P :=
      (MeasureTheory.integral_integral_swap (f := fun s ω ↦ Φ (s, ω)) hΦ_int).symm
    rw [hswap]
    have hinner_le (s : ℝ) (hs : s ∈ Icc 0 T) :
        (∫ ω, Φ (s, ω) ∂P) ≤ R (T - s) * (C_A * T) := by
      dsimp only [Φ]; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hJ_aux_le hs.1 hs.2) (hR₀ (T - s) (sub_nonneg.mpr hs.2))
    have hint_s : IntegrableOn (fun s ↦ ∫ ω, Φ (s, ω) ∂P) (Icc 0 T) :=
      hΦ_int.integral_prod_left
    have hR_Icc : IntegrableOn (fun s ↦ R (T - s) * (C_A * T)) (Icc 0 T) :=
      (integrableOn_Icc_comp_sub_left (hRi.mono_set Icc_subset_Ici_self)).mul_const _
    calc
      ∫ s in Icc 0 T, ∫ ω, Φ (s, ω) ∂P
          ≤ ∫ s in Icc 0 T, R (T - s) * (C_A * T) :=
            setIntegral_mono_on hint_s hR_Icc measurableSet_Icc hinner_le
      _ = (∫ s in Icc 0 T, R (T - s)) * (C_A * T) := integral_mul_const _ _
      _ ≤ R1 * (C_A * T) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCA_nn hT)
            dsimp only [R1]; rw [setIntegral_Icc_reflect_self]
            exact setIntegral_mono_set hRi (ae_restrict_of_forall_mem measurableSet_Ici hR₀)
              (Eventually.of_forall Icc_subset_Ici_self)
  have hJT_int : Integrable (fun ω ↦ (J_aux T ω) ^ 2) P :=
    (h.integrable_sq_hawkesInnovation_at hm hf hf₀ hbdd hFi hFlt hA hT).congr
      (hae_J_aux.mono fun ω hω ↦ congrArg (· ^ 2) (hω T hT).symm)
  have hΦ_right : Integrable (fun ω ↦ ∫ s in Icc 0 T, R (T - s) * (J_aux s ω) ^ 2) P :=
    hΦ_int.integral_prod_right
  have hrhs_int : Integrable (fun ω ↦
      2 * (J_aux T ω) ^ 2 + 2 * R1 * ∫ s in Icc 0 T, R (T - s) * (J_aux s ω) ^ 2) P :=
    (hJT_int.const_mul 2).add (hΦ_right.const_mul (2 * R1))
  have hae_pw : ∀ᵐ ω ∂P, (centeredCount P N T A ω) ^ 2 ≤
      2 * (J_aux T ω) ^ 2 + 2 * R1 * ∫ s in Icc 0 T, R (T - s) * (J_aux s ω) ^ 2 := by
    filter_upwards [h.ae_explosionTime_eq_top, hae_J_aux, hΦ_int.prod_left_ae]
      with ω hexp hJω hΦω
    have hres := centeredCount_eq_innovation_add_resolvent hm hf hf₀ hbdd hFi hFlt h hA hT hexp
    have hres' : centeredCount P N T A ω = J_aux T ω + halfLineConv R (fun s ↦ J_aux s ω) T := by
      rw [hres, hJω T hT, halfLineConv_apply, halfLineConv_apply]; congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      rw [hJω (T - s) (sub_nonneg.mpr hs.2)]
    exact sq_add_halfLineConv_le (u := fun s ↦ centeredCount P N s A ω) (J := fun s ↦ J_aux s ω)
      hR₀ hRi (hJ_aux_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict
      hΦω hres'
  have hcnt_aesm : AEStronglyMeasurable (fun ω ↦ (centeredCount P N T A ω) ^ 2) P :=
    ((h.integrable_count hm hf hf₀ hbdd hFi hFlt hA hT).sub
      (integrable_const _)).aestronglyMeasurable.pow 2
  have hcnt_int : Integrable (fun ω ↦ (centeredCount P N T A ω) ^ 2) P :=
    hrhs_int.mono' hcnt_aesm (hae_pw.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
  exact And.intro hcnt_int (by
    calc
      ∫ ω, (centeredCount P N T A ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * (J_aux T ω) ^ 2 + 2 * R1 * ∫ s in Icc 0 T, R (T - s) * (J_aux s ω) ^ 2) ∂P :=
            integral_mono_ae hcnt_int hrhs_int hae_pw
      _ = 2 * (∫ ω, (J_aux T ω) ^ 2 ∂P) +
            2 * R1 * ∫ ω, (∫ s in Icc 0 T, R (T - s) * (J_aux s ω) ^ 2) ∂P := by
            rw [integral_add
                  (f := fun ω ↦ 2 * (J_aux T ω) ^ 2)
                  (g := fun ω ↦ 2 * R1 * ∫ s in Icc 0 T, R (T - s) * (J_aux s ω) ^ 2)
                  (hJT_int.const_mul 2) (hΦ_right.const_mul (2 * R1)),
                integral_const_mul, integral_const_mul]
      _ ≤ 2 * (C_A * T) + 2 * R1 * (R1 * (C_A * T)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hJ_aux_le hT le_rfl) (by norm_num))
              (mul_le_mul_of_nonneg_left hconv_int_le (mul_nonneg (by norm_num) hR1_nn))
      _ = 2 * (1 + R1 ^ 2) * C_A * T := by ring)

/-- Square-integrability of the centered marked Hawkes count `centeredCount P N T A`. -/
theorem integrable_sq_centeredCount [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ω ↦ (centeredCount P N T A ω) ^ 2) P :=
  (h.integrable_and_integral_sq_centeredCount_le hm hf hf₀ hbdd hf_int hFi hFlt hH_int hA hT).1

/-- Linear-in-$T$ second-moment bound for the centered marked Hawkes count
$\mathbb{E}[(N(T, A) - \mathbb{E}[N(T, A)])^2] \le C_A T$. -/
theorem integral_sq_centeredCount_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω, (centeredCount P N T A ω) ^ 2 ∂P ≤
      2 * (1 + (∫ r in Ici 0, hawkesResolvent Q f r) ^ 2) *
        (3 * (Q.real A + Q.real A ^ 2 * ∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q +
          Q.real A * (∫ w in Ici 0, hawkesMeanKernel Q f w) ^ 2) *
          m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)) * T :=
  (h.integrable_and_integral_sq_centeredCount_le hm hf hf₀ hbdd hf_int hFi hFlt hH_int hA hT).2

/-- **Lemma 3.6** (`(3.24)`):
$$T^{-1}\bigl|N(T, A) - \mathbb{E}[N(T, A)]\bigr| \longrightarrow 0 \quad \text{in } L^2(\mathbb{P})
  \text{ as } T \to \infty.$$ -/
theorem tendsto_integral_sq_inv_mul_centeredCount [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A) :
    Tendsto (fun T : ℝ ↦ ∫ ω, |T⁻¹ * (N.count T A ω - ∫ ω', N.count T A ω' ∂P)| ^ 2 ∂P)
      atTop (𝓝 0) := by
  let K := 2 * (1 + (∫ r in Ici 0, hawkesResolvent Q f r) ^ 2) *
    (3 * (Q.real A + Q.real A ^ 2 * ∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q +
      Q.real A * (∫ w in Ici 0, hawkesMeanKernel Q f w) ^ 2) *
      m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r))
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    have hR1 : 0 ≤ ∫ r in Ici 0, hawkesResolvent Q f r :=
      setIntegral_nonneg measurableSet_Ici fun r _ ↦ hawkesResolvent_nonneg Q f r
    refine mul_nonneg (mul_nonneg (by norm_num)
        (add_nonneg zero_le_one (sq_nonneg (∫ r in Ici 0, hawkesResolvent Q f r))))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ?_) hm) (add_nonneg zero_le_one hR1))
    exact add_nonneg (add_nonneg measureReal_nonneg
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun x ↦ sq_nonneg _)))
      (mul_nonneg measureReal_nonneg (sq_nonneg _))
  have h_upper : Tendsto (fun T : ℝ ↦ K * T⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · refine Eventually.of_forall fun T ↦ integral_nonneg fun ω ↦ sq_nonneg _
  · refine (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_
    have heq : (fun ω ↦ |T⁻¹ * (N.count T A ω - ∫ ω', N.count T A ω' ∂P)| ^ 2) =
        fun ω ↦ (T⁻¹) ^ 2 * (centeredCount P N T A ω) ^ 2 := by
      ext ω; rw [sq_abs, mul_pow, centeredCount_def]
    rw [heq, integral_const_mul]
    have hle := h.integral_sq_centeredCount_le hm hf hf₀ hbdd hf_int hFi hFlt hH_int hA hT.le
    calc
      (T⁻¹) ^ 2 * ∫ ω, (centeredCount P N T A ω) ^ 2 ∂P
          ≤ (T⁻¹) ^ 2 * (K * T) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = K * T⁻¹ := by field_simp [hT.ne']

end IsMarkedHawkesThinning

end L2Convergence

end Papers.arxiv_2510_24293

