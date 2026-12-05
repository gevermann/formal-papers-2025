module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messoud Efendiev, Vitali Vougalter, "On the
   well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical
   Biology", arXiv:2503.06811, https://arxiv.org/abs/2503.06811. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.06811/README.md.
-/

public import Papers.arxiv_2503_06811.CutoffCalculus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Duhamel Integral Regularity, Fubini Identity, and Lipschitz Slice Estimates

This module establishes the Bochner-integral measurability, continuity, Fubini-type cutoff
commutation, and `L²` Lipschitz bounds for Duhamel integrals built from the spatial bi-Laplacian
semigroup `semigroupCLM` (`\label{duh}`, `\label{aux}`) in Efendiev and Vougalter
(`arXiv:2503.06811`, Section 2):

1. **Integrability and `timeMeasure` embedding**:
   * `integrableOn_nonlocalReaction_slice`, `integrableOn_nonlocalReactionDx4_slice`, and
     `memLp_timeMeasure_of_continuousOn`.
2. **Duhamel integral regularity and cutoff commutation**:
   * `intervalIntegrable_semigroup_comp`, `continuousOn_duhamelIntegral`, and
     `fubini_cutoffSymb_duhamel`.
3. **Pointwise and `L²([0, T]; L²(ℝ))` Lipschitz bounds**:
   * `norm_duhamel_sub_le_of_lipschitz` and `norm_tauSlice_sub_sq_le`.

## Main declarations

* `Papers.«arxiv-2503.06811».integrableOn_nonlocalReaction_slice`,
  `Papers.«arxiv-2503.06811».integrableOn_nonlocalReactionDx4_slice`
* `Papers.«arxiv-2503.06811».memLp_timeMeasure_of_continuousOn`
* `Papers.«arxiv-2503.06811».intervalIntegrable_semigroup_comp`,
  `Papers.«arxiv-2503.06811».continuousOn_duhamelIntegral`
* `Papers.«arxiv-2503.06811».fubini_cutoffSymb_duhamel`
* `Papers.«arxiv-2503.06811».norm_duhamel_sub_le_of_lipschitz`,
  `Papers.«arxiv-2503.06811».norm_tauSlice_sub_sq_le`

## Source correspondence

* `main.tex` (Sections 1–2, `\label{duh}`, `\label{aux}`,
  `\label{u1u2l2v1v2}`, `\label{u1u2l2v1v22}`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_06811

private instance instIsFiniteMeasureTime (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by rw [timeMeasure_eq_restrict_Ioo]; simp [Real.volume_Ioo]⟩

/-- The finite-horizon time measure `timeMeasure T` is a finite measure on `ℝ`. -/
theorem isFiniteMeasure_timeMeasure (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  instIsFiniteMeasureTime T

/-- Time-slice integrability of `s ↦ nonlocalReactionLp G hF (parabolicValSlice T v s)` on
`(0, T)`. -/
theorem integrableOn_nonlocalReaction_slice {T : ℝ}
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (v : ParabolicW142 T) :
    IntegrableOn (fun t : ℝ ↦ nonlocalReactionLp G hF (parabolicValSlice T v t))
      (Set.Ioo 0 T) (volume : Measure ℝ) :=
  ((memLp_nonlocalReactionBochner T G hF (parabolicValSlice T v)).integrable
    (by norm_num)).mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)

/-- Time-slice integrability of `s ↦ nonlocalReactionDx4Lp G hF (parabolicValSlice T v s)` on
`(0, T)`. -/
theorem integrableOn_nonlocalReactionDx4_slice {T : ℝ}
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (v : ParabolicW142 T) :
    IntegrableOn (fun t : ℝ ↦ nonlocalReactionDx4Lp G hF (parabolicValSlice T v t))
      (Set.Ioo 0 T) (volume : Measure ℝ) := by
  let V := parabolicValSlice T v
  have hmeas := (continuous_nonlocalReactionDx4Lp G hF).comp_aestronglyMeasurable
    (MeasureTheory.Lp.aestronglyMeasurable V)
  have hdom : MemLp (fun t : ℝ ↦ (∫ x : ℝ, |kernelFourthDeriv G x|) *
      (k * ‖V t‖ + ‖hF.h_memLp.toLp h‖)) 2 (timeMeasure T) :=
    (((MeasureTheory.Lp.memLp V).norm.const_mul k).add (memLp_const _)).const_mul _
  exact ((hdom.mono' hmeas (.of_forall fun t ↦ norm_nonlocalReactionDx4Lp_le G hF (V t))).integrable
    (by norm_num)).mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)

/-- Every function continuous on `[0, T]` belongs to `L²(timeMeasure T; L²(ℝ; ℝ))`. -/
theorem memLp_timeMeasure_of_continuousOn {T : ℝ}
    {f : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (hf : ContinuousOn f (Set.Icc 0 T)) : MemLp f 2 (timeMeasure T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hf
  refine (memLp_const C).mono' ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc) ?_
  rw [timeMeasure_eq_restrict_Ioo, ae_restrict_iff' measurableSet_Ioo]
  exact .of_forall fun t ht ↦ hC t (Ioo_subset_Icc_self ht)

private lemma aesm_semigroup_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (ha : 0 ≤ a) {μ : Measure ℝ}
    (L : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] E)
    {W : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)} (hW : AEStronglyMeasurable W μ)
    {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {ν : Measure α} (tMap : α → ℝ) (htMap : Continuous tMap)
    (sMap : α → ℝ) (hsMap : Continuous sMap) (hqs : QuasiMeasurePreserving sMap ν μ) :
    AEStronglyMeasurable (fun q : α ↦ L (semigroupCLM a b ha (tMap q - sMap q) (W (sMap q))))
      ν := by
  have hsm := hW.stronglyMeasurable_mk; let s := hsm.approx
  have hs_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun q : α ↦ L (semigroupCLM a b ha (tMap q - sMap q) (s n (sMap q)))) ν := fun n ↦ by
    have hsum : (fun q : α ↦ L (semigroupCLM a b ha (tMap q - sMap q) (s n (sMap q)))) =
        fun q : α ↦ ∑ c ∈ (s n).range, (sMap ⁻¹' ((s n) ⁻¹' {c})).indicator
          (fun p ↦ L (semigroupCLM a b ha (tMap p - sMap p) c)) q := by
      funext q; rw [Finset.sum_eq_single (s n (sMap q))]
      · simp
      · intro c _ hc
        have hnot : q ∉ sMap ⁻¹' ((s n) ⁻¹' {c}) := fun hm ↦
          hc (Set.mem_singleton_iff.mp hm).symm
        simp [hnot]
      · intro hn; exact False.elim (hn (SimpleFunc.mem_range_self (s n) (sMap q)))
    rw [hsum]
    refine Finset.aestronglyMeasurable_fun_sum (s n).range fun c _ ↦ ?_
    exact (L.continuous.comp ((continuous_semigroupCLM_apply a b ha c).comp
      (htMap.sub hsMap))).aestronglyMeasurable.indicator
      (((s n).measurableSet_fiber c).preimage hsMap.measurable)
  refine (aestronglyMeasurable_of_tendsto_ae atTop hs_meas (.of_forall fun q ↦
    (L.continuous.comp (semigroupCLM a b ha (tMap q - sMap q)).continuous).continuousAt.tendsto
      |>.comp (hsm.tendsto_approx (sMap q)))).congr ?_
  filter_upwards [hqs.ae_eq_comp hW.ae_eq_mk] with q hq
  exact congrArg (fun x ↦ L (semigroupCLM a b ha (tMap q - sMap q) x)) hq.symm

private lemma aesm_semigroup_comp (a b : ℝ) (ha : 0 ≤ a) (t : ℝ) {T : ℝ}
    {W : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (hW : IntegrableOn W (Set.Ioo 0 T) (volume : Measure ℝ)) :
    AEStronglyMeasurable (fun s : ℝ ↦ semigroupCLM a b ha (t - s) (W s))
      ((volume : Measure ℝ).restrict (Set.Ioo 0 T)) :=
  aesm_semigroup_prod a b ha (ContinuousLinearMap.id ℝ _) hW.aestronglyMeasurable
    (fun _ ↦ t) continuous_const id continuous_id (QuasiMeasurePreserving.id _)

/-- Interval integrability of `s ↦ semigroupCLM a b ha (t - s) (W s)` on `0..t` for any
`t ∈ [0, T]` when `W` is integrable on `(0, T)`. -/
theorem intervalIntegrable_semigroup_comp (a b : ℝ) (ha : 0 ≤ a)
    {T : ℝ} (hT : 0 ≤ T) {W : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (hW : IntegrableOn W (Set.Ioo 0 T) (volume : Measure ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s : ℝ ↦ semigroupCLM a b ha (t - s) (W s)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
  refine ((hW.mono_set (Set.Ioo_subset_Ioo_right ht.2)).norm.const_mul
    (Real.exp (a * T))).mono' ((aesm_semigroup_comp a b ha t hW).mono_measure
      (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2) le_rfl)) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact .of_forall fun s hs ↦
    norm_semigroupCLM_le_of_le ha hT (by linarith [hs.1, ht.2]) (W s)

/-- Continuity on `[0, T]` of the Duhamel integral
`t ↦ ∫ s in 0..t, semigroupCLM a b ha (t - s) (W s)` in `L²(ℝ; ℝ)` for `W` integrable on
`(0, T)`. -/
theorem continuousOn_duhamelIntegral (a b : ℝ) (ha : 0 ≤ a)
    {T : ℝ} (hT : 0 ≤ T) {W : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (hW : IntegrableOn W (Set.Ioo 0 T) (volume : Measure ℝ)) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, semigroupCLM a b ha (t - s) (W s))
      (Set.Icc 0 T) := by
  intro t₀ ht₀
  let μ := (volume : Measure ℝ).restrict (Set.Ioo 0 T)
  let F : ℝ → ℝ → MeasureTheory.Lp ℝ 2 volume := fun t s ↦
    (Set.Ioo 0 t).indicator (fun r ↦ semigroupCLM a b ha (t - r) (W r)) s
  have hval_eq : ∀ t ∈ Set.Icc 0 T,
      ∫ s in (0 : ℝ)..t, semigroupCLM a b ha (t - s) (W s) = ∫ s : ℝ, F t s ∂μ := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    dsimp only [μ, F]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right ht.2)]
  have hmeas : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀, AEStronglyMeasurable (F t) μ :=
    .of_forall fun t ↦ (aesm_semigroup_comp a b ha t hW).indicator measurableSet_Ioo
  have hbound : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀, ∀ᵐ s ∂μ, ‖F t s‖ ≤ Real.exp (a * T) * ‖W s‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ae_restrict_iff' measurableSet_Ioo]; refine .of_forall fun s hs ↦ ?_
    dsimp only [F]; by_cases hst : s ∈ Set.Ioo 0 t
    · rw [Set.indicator_of_mem hst]
      exact norm_semigroupCLM_le_of_le ha hT (by linarith [hs.1, ht.2]) (W s)
    · rw [Set.indicator_of_notMem hst, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hlim_pt : ∀ᵐ s ∂μ, Tendsto (fun t : ℝ ↦ F t s) (𝓝[Set.Icc 0 T] t₀) (𝓝 (F t₀ s)) := by
    have hne : ∀ᵐ s ∂μ, s ≠ t₀ := by
      rw [ae_iff, show {s : ℝ | ¬s ≠ t₀} = {t₀} from by ext; simp]
      exact le_bot_iff.mp ((Measure.restrict_apply_le (Set.Ioo 0 T) {t₀}).trans_eq
        (measure_singleton t₀))
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioo] with s hs_ne hs_mem
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · have hev : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀, F t s = semigroupCLM a b ha (t - s) (W s) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hlt)] with t ht_s
        exact Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hs_mem.1, ht_s⟩) _
      dsimp only [F]; rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hs_mem.1, hlt⟩)]
      exact (((continuous_semigroupCLM_apply a b ha (W s)).comp
        (continuous_id.sub continuous_const)).continuousWithinAt).congr'
        (hev.mono fun t ht ↦ ht.symm)
    · have hev : ∀ᶠ t in 𝓝[Set.Icc 0 T] t₀, F t s = 0 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hgt)] with t ht_s
        exact Set.indicator_of_notMem (fun (hm : s ∈ Set.Ioo 0 t) ↦ not_lt.mpr hm.2.le ht_s) _
      dsimp only [F]
      rw [Set.indicator_of_notMem (fun (hm : s ∈ Set.Ioo 0 t₀) ↦ not_lt.mpr hm.2.le hgt)]
      exact tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ht.symm)
  have htend := tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ Real.exp (a * T) * ‖W s‖) hmeas hbound (hW.norm.const_mul (Real.exp (a * T)))
    hlim_pt
  rw [ContinuousWithinAt, hval_eq t₀ ht₀]
  exact htend.congr'
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hval_eq t ht).symm)

/-- Fubini commutation identity between `cutoffProj R` and the Duhamel integral, reducing to
`cutoffSymbProj a b R` applied to the Duhamel integral plus `cutoffProj R (W r)`. -/
theorem fubini_cutoffSymb_duhamel (a b : ℝ) (ha : 0 ≤ a) (R : ℝ)
    {T : ℝ} (hT : 0 ≤ T) {W : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (hW : IntegrableOn W (Set.Ioo 0 T) (volume : Measure ℝ)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    cutoffProj R (∫ s in (0 : ℝ)..t, semigroupCLM a b ha (t - s) (W s)) =
      ∫ r in (0 : ℝ)..t,
        (cutoffSymbProj a b R (∫ s in (0 : ℝ)..r, semigroupCLM a b ha (r - s) (W s)) +
          cutoffProj R (W r)) := by
  let μt : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  have : IsFiniteMeasure μt := ⟨by simp [μt, Real.volume_Ioc]⟩
  have hW_t : Integrable W μt := by
    change IntegrableOn W (Set.Ioc 0 t) volume
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hW.mono_set (Set.Ioo_subset_Ioo_right ht.2)
  let B := cutoffSymbProj a b R; let P := cutoffProj R
  let tri : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≤ q.1}
  let Gfun : ℝ × ℝ → MeasureTheory.Lp ℂ 2 volume :=
    fun q ↦ tri.indicator (fun p ↦ B (semigroupCLM a b ha (p.1 - p.2) (W p.2))) q
  have hG_meas : AEStronglyMeasurable Gfun (μt.prod μt) :=
    (aesm_semigroup_prod a b ha B hW_t.aestronglyMeasurable Prod.fst continuous_fst
      Prod.snd continuous_snd Measure.quasiMeasurePreserving_snd).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have hG_int : Integrable Gfun (μt.prod μt) := by
    have hprod : Integrable (fun q : ℝ × ℝ ↦ ‖B‖ * Real.exp (a * T) * ‖W q.2‖) (μt.prod μt) := by
      have hc : Integrable (fun _ : ℝ ↦ ‖B‖ * Real.exp (a * T)) μt := integrable_const _
      simpa only [mul_assoc] using hc.mul_prod hW_t.norm
    refine hprod.mono' hG_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ := volume) measurableSet_Ioc : ∀ᵐ r ∂μt, r ∈ Set.Ioc 0 t),
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ := volume) measurableSet_Ioc : ∀ᵐ s ∂μt, s ∈ Set.Ioc 0 t)]
      with q h1 h2
    dsimp only [Gfun]; by_cases hqt : q ∈ tri
    · rw [Set.indicator_of_mem hqt]
      exact (B.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (norm_semigroupCLM_le_of_le ha hT
        (by linarith [h1.2, h2.1, ht.2]) (W q.2)) (norm_nonneg B)).trans_eq (by ring))
    · rw [Set.indicator_of_notMem hqt, norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg B) (Real.exp_pos _).le) (norm_nonneg _)
  have hord1 : ∫ q : ℝ × ℝ, Gfun q ∂(μt.prod μt) =
      ∫ r in (0 : ℝ)..t, B (∫ s in (0 : ℝ)..r, semigroupCLM a b ha (r - s) (W s)) := by
    rw [integral_prod Gfun hG_int, intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hint_r := intervalIntegrable_semigroup_comp a b ha hT hW ⟨hr.1.le, hr.2.trans ht.2⟩
    have hinter_r : Set.Ioc 0 t ∩ Set.Ioc 0 r = Set.Ioc 0 r :=
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hr.2)
    change ∫ s in Set.Ioc 0 t, Gfun (r, s) = _
    rw [← B.intervalIntegral_comp_comm hint_r, intervalIntegral.integral_of_le hr.1.le,
      ← hinter_r, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [Gfun]; by_cases hsr : s ≤ r
    · rw [Set.indicator_of_mem (show (r, s) ∈ tri from hsr),
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs.1, hsr⟩)]
    · rw [Set.indicator_of_notMem (show (r, s) ∉ tri from hsr),
        Set.indicator_of_notMem (fun (hm : s ∈ Set.Ioc 0 r) ↦ hsr hm.2)]
  have hord2 : ∫ q : ℝ × ℝ, Gfun q ∂(μt.prod μt) =
      P (∫ s in (0 : ℝ)..t, semigroupCLM a b ha (t - s) (W s)) -
        ∫ s in (0 : ℝ)..t, P (W s) := by
    rw [integral_prod_symm Gfun hG_int]
    have hinner : ∀ s ∈ Set.Ioc 0 t,
        (∫ r : ℝ, Gfun (r, s) ∂μt) = P (semigroupCLM a b ha (t - s) (W s)) - P (W s) := by
      intro s hs
      have hinter : Set.Ioc 0 t ∩ Set.Icc s t = Set.Icc s t :=
        Set.inter_eq_right.mpr fun r hr ↦ ⟨lt_of_lt_of_le hs.1 hr.1, hr.2⟩
      have heq_ind : (∫ r in Set.Ioc 0 t, Gfun (r, s)) =
          ∫ r in Set.Icc s t, B (semigroupCLM a b ha (r - s) (W s)) := by
        rw [← hinter, ← setIntegral_indicator isClosed_Icc.measurableSet]
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        dsimp only [Gfun]; by_cases hsr : s ≤ r
        · rw [Set.indicator_of_mem (show (r, s) ∈ tri from hsr),
            Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hsr, hr.2⟩)]
        · rw [Set.indicator_of_notMem (show (r, s) ∉ tri from hsr),
            Set.indicator_of_notMem (fun (hm : r ∈ Set.Icc s t) ↦ hsr hm.1)]
      change (∫ r in Set.Ioc 0 t, Gfun (r, s)) = _
      rw [heq_ind, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le hs.2]
      have hshift : (∫ r in s..t, B (semigroupCLM a b ha (r - s) (W s))) =
          ∫ τ in (0 : ℝ)..(t - s), B (semigroupCLM a b ha τ (W s)) := by
        simpa [sub_self] using intervalIntegral.integral_comp_sub_right
          (fun τ ↦ B (semigroupCLM a b ha τ (W s))) s (a := s) (b := t)
      rw [hshift]; exact (integral_cutoffSymb_semigroup a b ha R (sub_nonneg.mpr hs.2) (W s)).symm
    change (∫ s in Set.Ioc 0 t, ∫ r : ℝ, Gfun (r, s) ∂μt) = _
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le ht.1]
    have hint_sg := intervalIntegrable_semigroup_comp a b ha hT hW ht
    have hint_W : IntervalIntegrable W volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hW_t
    rw [intervalIntegral.integral_sub ⟨P.integrable_comp hint_sg.1, P.integrable_comp hint_sg.2⟩
      ⟨P.integrable_comp hint_W.1, P.integrable_comp hint_W.2⟩,
      P.intervalIntegral_comp_comm hint_sg]
  have hint_B : IntervalIntegrable
      (fun r ↦ B (∫ s in (0 : ℝ)..r, semigroupCLM a b ha (r - s) (W s))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le ht.1]
    exact B.continuous.comp_continuousOn
      ((continuousOn_duhamelIntegral a b ha hT hW).mono (Set.Icc_subset_Icc_right ht.2))
  have hint_W : IntervalIntegrable W volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hW_t
  rw [sub_eq_iff_eq_add.mp hord2.symm, hord1, ← intervalIntegral.integral_add hint_B
    ⟨P.integrable_comp hint_W.1, P.integrable_comp hint_W.2⟩]

/-- Pointwise-in-time `L²(ℝ; ℝ)` Lipschitz bound for the difference of two Duhamel integrals driven
by Lipschitz nonlinearities `W₁`, `W₂` (`\label{u1u2l2v1v2}`). -/
theorem norm_duhamel_sub_le_of_lipschitz {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (b : ℝ)
    {W₁ W₂ : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (hW₁ : IntegrableOn W₁ (Set.Ioo 0 T) (volume : Measure ℝ))
    (hW₂ : IntegrableOn W₂ (Set.Ioo 0 T) (volume : Measure ℝ))
    (v₁ v₂ : ParabolicW142 T) {LW : ℝ} (hLW : 0 ≤ LW)
    (hLip : ∀ s : ℝ,
      ‖W₁ s - W₂ s‖ ≤ LW * ‖parabolicValSlice T v₁ s - parabolicValSlice T v₂ s‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖(∫ s in (0 : ℝ)..t, semigroupCLM a b ha (t - s) (W₁ s)) -
      (∫ s in (0 : ℝ)..t, semigroupCLM a b ha (t - s) (W₂ s))‖ ≤
      Real.exp (a * T) * LW * Real.sqrt T * ‖(v₁ - v₂).val‖ := by
  have hint1 := intervalIntegrable_semigroup_comp a b ha hT.le hW₁ ht
  have hint2 := intervalIntegrable_semigroup_comp a b ha hT.le hW₂ ht
  rw [← intervalIntegral.integral_sub hint1 hint2]; simp_rw [← map_sub]
  let Vdiff : BochnerTimeL2 T := parabolicValSlice T (v₁ - v₂)
  have hnorm_le : ‖∫ s in (0 : ℝ)..t, semigroupCLM a b ha (t - s) (W₁ s - W₂ s)‖ ≤
      ∫ s in (0 : ℝ)..t, Real.exp (a * T) * LW * ‖Vdiff s‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    refine setIntegral_mono_ae_restrict
      ((hint1.sub hint2).congr fun s _ ↦ (map_sub _ _ _).symm).norm.1
      ((((MeasureTheory.Lp.memLp Vdiff).integrable (by norm_num)).mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)).norm.const_mul _) ?_
    have hsub : (Vdiff : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[volume.restrict (Set.Ioc 0 t)]
        ⇑(parabolicValSlice T v₁) - ⇑(parabolicValSlice T v₂) := by
      dsimp only [Vdiff]; rw [parabolicValSlice_sub]
      exact (MeasureTheory.Lp.coeFn_sub _ _).filter_mono
        (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl))
    filter_upwards [hsub, ae_restrict_mem measurableSet_Ioc] with s hs hm
    have hV : ‖parabolicValSlice T v₁ s - parabolicValSlice T v₂ s‖ = ‖Vdiff s‖ := by
      rw [hs, Pi.sub_apply]
    exact ((norm_semigroupCLM_le_of_le ha hT.le (by linarith [hm.1, ht.2]) _).trans
      (mul_le_mul_of_nonneg_left ((hLip s).trans_eq (by rw [hV]))
        (Real.exp_pos _).le)).trans_eq (by ring)
  have hcs : ∫ s in (0 : ℝ)..t, ‖Vdiff s‖ ≤ Real.sqrt T * ‖(v₁ - v₂).val‖ := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine (setIntegral_mono_set ((MeasureTheory.Lp.memLp Vdiff).integrable (by norm_num)).norm
      (.of_forall fun _ ↦ norm_nonneg _)
      (ae_of_all _ (Set.Ioc_subset_Ioc_right ht.2))).trans ?_
    have hl1 := MeasureTheory.Lp.integral_norm_le_mul_norm Vdiff
    have hm : ((timeMeasure T Set.univ) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
        Real.sqrt T := by
      have hvol : timeMeasure T Set.univ = ENNReal.ofReal T := by
        rw [timeMeasure_eq_restrict_Ioo]; simp [Real.volume_Ioo]
      rw [hvol, ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT.le, Real.sqrt_eq_rpow]
    rwa [hm, norm_parabolicValSlice] at hl1
  exact (hnorm_le.trans_eq (intervalIntegral.integral_const_mul _ _)).trans
    ((mul_le_mul_of_nonneg_left hcs (mul_nonneg (Real.exp_pos _).le hLW)).trans_eq (by ring))

/-- `L²([0, T]; L²(ℝ; ℝ))` squared-norm bound on the difference of two Bochner slices given by a
common semigroup term plus Lipschitz Duhamel integrals (`\label{u1u2l2v1v2}`,
`\label{u1u2l2v1v22}`). -/
theorem norm_tauSlice_sub_sq_le {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (b : ℝ)
    {S₁ S₂ : BochnerTimeL2 T} {c₀ : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    {W₁ W₂ : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (hW₁ : IntegrableOn W₁ (Set.Ioo 0 T) (volume : Measure ℝ))
    (hW₂ : IntegrableOn W₂ (Set.Ioo 0 T) (volume : Measure ℝ))
    (v₁ v₂ : ParabolicW142 T) {LW : ℝ} (hLW : 0 ≤ LW)
    (hLip : ∀ s : ℝ,
      ‖W₁ s - W₂ s‖ ≤ LW * ‖parabolicValSlice T v₁ s - parabolicValSlice T v₂ s‖)
    (hS₁ : (S₁ : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[timeMeasure T] fun t ↦
      c₀ t + ∫ s in (0 : ℝ)..t, semigroupCLM a b ha (t - s) (W₁ s))
    (hS₂ : (S₂ : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[timeMeasure T] fun t ↦
      c₀ t + ∫ s in (0 : ℝ)..t, semigroupCLM a b ha (t - s) (W₂ s)) :
    ‖S₁ - S₂‖ ^ 2 ≤ Real.exp (2 * a * T) * LW ^ 2 * T ^ 2 * ‖(v₁ - v₂).val‖ ^ 2 := by
  let M : ℝ := Real.exp (a * T) * LW * Real.sqrt T * ‖(v₁ - v₂).val‖
  rw [norm_sq_bochnerTimeL2_eq]
  have hae : ∀ᵐ t ∂timeMeasure T, ‖(S₁ - S₂) t‖ ^ 2 ≤ M ^ 2 := by
    filter_upwards [MeasureTheory.Lp.coeFn_sub S₁ S₂, hS₁, hS₂,
      ae_restrict_mem measurableSet_Ioc] with t hsub hu1 hu2 ht
    rw [hsub, Pi.sub_apply, hu1, hu2, add_sub_add_left_eq_sub]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_duhamel_sub_le_of_lipschitz hT ha b hW₁ hW₂ v₁ v₂ hLW hLip ⟨ht.1.le, ht.2⟩) 2
  refine (setIntegral_mono_ae_restrict (MeasureTheory.Lp.memLp (S₁ - S₂)).norm.integrable_sq
    (integrableOn_const (C := M ^ 2) (hs := by simp [Real.volume_Ioc])) hae).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul]
  dsimp only [M]
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hT.le, ← Real.exp_nat_mul, Nat.cast_ofNat,
    show 2 * (a * T) = 2 * a * T by ring]; ring

end Papers.arxiv_2503_06811
