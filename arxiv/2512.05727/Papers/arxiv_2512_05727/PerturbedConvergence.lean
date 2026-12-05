module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Ruderman, Denis Efimov, "Modified global finite-time quasi-continuous second-order
robust feedback control", arXiv:2512.05727 (v1), https://arxiv.org/abs/2512.05727. Original
paper copyright (c) 2025 Michael Ruderman and Denis Efimov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_05727.PerturbedSolutions

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Forward Invariance of `C ∪ {0}` and Uniform Global Finite-Time Attractiveness

Formalization of the finite-time convergence theorem from Section 4.1 of Ruderman and Efimov
(`arXiv:2512.05727v1`, lines 318–375):

1. **Forward invariance and uniform finite-time convergence on `quadrantC ∪ {0}`**
   (`perturbed_quadrantC_invariant_and_finite_time`): for `0 ≤ D` and `gammaOldThreshold D < γ`,
   `quadrantC ∪ {0}` is positively invariant under every `IsBoundedMeasurableDisturbance D d`, and
   every Filippov solution starting in `quadrantC ∪ {0}` reaches the origin in a finite time
   bounded uniformly by `2 * Real.sqrt (α₂ ‖x 0‖) / c`.
2. **Uniform global finite-time attractiveness on `ℝ × ℝ`**
   (`perturbed_uniform_global_finite_time_attractive`): combining the finite-time exit from
   `quadrantU` (`perturbed_exits_quadrantU_finite_time`) with forward invariance and finite-time
   convergence on `quadrantC ∪ {0}` yields `ODE.IsUniformGlobalFiniteTimeAttractiveFrom` for the
   entire perturbed inclusion family `d ↦ modifiedQCInclusion γ d.1`.

## Main declarations

- `Papers.«arxiv-2512.05727».perturbed_quadrantC_invariant_and_finite_time`,
  `Papers.«arxiv-2512.05727».perturbed_uniform_global_finite_time_attractive`.

## Source correspondence

- `IFACWC26_paperA_v1.tex` (`arXiv:2512.05727v1`):
  - `\label{sec:4}` (Section 4.1, lines 318–336): `perturbed_quadrantC_invariant_and_finite_time`.
  - `\label{sec:4}` (Section 4.1, lines 368–375):
    `perturbed_uniform_global_finite_time_attractive`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2512_05727

section PerturbedConvergence

private lemma isACOn_switchedLyapunovV_on_quadrantC_Icc {γ ε : ℝ} {d : ℝ → ℝ}
    {x : ℝ → ℝ × ℝ} (hx : IsModifiedQCSol γ d x) {u w : ℝ} (hu0 : 0 ≤ u) (huw : u < w)
    (hC_all : ∀ s ∈ Set.Icc u w, x s ∈ quadrantC) :
    ODE.IsAbsolutelyContinuousOn (fun s ↦ switchedLyapunovV γ 0 ε (x s)) u w := by
  have hx_uw := ((isModifiedQCSol_iff.mp hx).2 w (hu0.trans_lt huw)).mono hu0 huw.le le_rfl
    |>.isAbsolutelyContinuousOn
  let sg : ℝ := ODE.scalarSgn (x u).1
  have hsame : ∀ s ∈ Set.Icc u w, ODE.scalarSgn (x s).1 = sg := by
    intro s hs
    have hsC := hC_all s hs
    have huC := hC_all u ⟨le_rfl, huw.le⟩
    have hcont1 : ContinuousOn (fun r ↦ (x r).1) (Set.Icc u s) :=
      (continuous_fst.comp_continuousOn hx.continuousOn).mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hu0))
    rcases lt_or_gt_of_ne (fst_ne_zero_of_mem_quadrantC huC) with hn | hp
    · have hsn : (x s).1 < 0 := by
        by_contra hge; push Not at hge
        have hsp : 0 < (x s).1 := lt_of_le_of_ne hge
          (Ne.symm (fst_ne_zero_of_mem_quadrantC hsC))
        obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (f := fun r ↦ (x r).1) hs.1 hcont1
          ⟨hn.le, hsp.le⟩
        exact fst_ne_zero_of_mem_quadrantC (hC_all r ⟨hr.1, hr.2.trans hs.2⟩) hr0
      dsimp only [sg]; rw [ODE.scalarSgn_of_neg hsn, ODE.scalarSgn_of_neg hn]
    · have hsp : 0 < (x s).1 := by
        by_contra hle; push Not at hle
        have hsn : (x s).1 < 0 := lt_of_le_of_ne hle (fst_ne_zero_of_mem_quadrantC hsC)
        obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (f := fun r ↦ -(x r).1) hs.1
          hcont1.fun_neg ⟨neg_nonpos.mpr hp.le, neg_nonneg.mpr hsn.le⟩
        exact fst_ne_zero_of_mem_quadrantC (hC_all r ⟨hr.1, hr.2.trans hs.2⟩)
          (neg_eq_zero.mp hr0)
      dsimp only [sg]; rw [ODE.scalarSgn_of_pos hsp, ODE.scalarSgn_of_pos hp]
  have hpos_sg : ∀ s ∈ Set.Icc u w, 0 < sg * (x s).1 := by
    intro s hs; rw [← hsame s hs]
    rcases lt_or_gt_of_ne (fst_ne_zero_of_mem_quadrantC (hC_all s hs)) with hn | hp
    · rw [ODE.scalarSgn_of_neg hn]; nlinarith
    · rw [ODE.scalarSgn_of_pos hp]; nlinarith
  have habs_sg : ∀ s ∈ Set.Icc u w, |(x s).1| = sg * (x s).1 := by
    intro s hs; rw [← hsame s hs]
    rcases lt_or_gt_of_ne (fst_ne_zero_of_mem_quadrantC (hC_all s hs)) with hn | hp
    · rw [ODE.scalarSgn_of_neg hn, abs_of_neg hn]; ring
    · rw [ODE.scalarSgn_of_pos hp, abs_of_pos hp]; ring
  have h1_ac := acInt_const_mul_p γ (acInt_const_mul_p sg
    (acInt_clm_p (ContinuousLinearMap.fst ℝ ℝ ℝ) huw.le hx_uw))
  have hsq_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.sqrt (sg * (x s).1)) u w :=
    acInt_sqrt_of_pos_p huw.le
      (acInt_const_mul_p sg (acInt_clm_p (ContinuousLinearMap.fst ℝ ℝ ℝ) huw.le hx_uw))
      hpos_sg
  have h2_ac := ((acInt_const_mul_p ε (acInt_const_mul_p sg hsq_ac)).mul
    (acInt_clm_p (ContinuousLinearMap.snd ℝ ℝ ℝ) huw.le hx_uw))
  have h3_ac := acInt_const_mul_p (1 / 2)
    ((acInt_clm_p (ContinuousLinearMap.snd ℝ ℝ ℝ) huw.le hx_uw).mul
     (acInt_clm_p (ContinuousLinearMap.snd ℝ ℝ ℝ) huw.le hx_uw))
  refine isACOn_of_acInt_p huw.le (((h1_ac.add h2_ac).add h3_ac).congr fun s hs ↦ ?_)
  rw [uIcc_of_le huw.le] at hs
  dsimp only [Pi.add_apply, Pi.mul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  rw [switchedLyapunovV_eq_of_mem_quadrantC γ 0 ε (hC_all s hs), habs_sg s hs, hsame s hs]
  ring

private lemma perturbed_quadrantC_stay_of_ne_zero {γ D : ℝ} (hD : 0 ≤ D) (hγ : D < γ)
    {d : ℝ → ℝ} (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) {q r : ℝ} (hq0 : 0 ≤ q) (hqr : q ≤ r)
    (hqC : x q ∈ quadrantC) (hne0 : ∀ w ∈ Set.Icc q r, x w ≠ 0) :
    ∀ w ∈ Set.Icc q r, x w ∈ quadrantC := by
  rcases eq_or_lt_of_le hqr with rfl | hqr_lt
  · intro w hw; rw [Set.Icc_self, Set.mem_singleton_iff] at hw; subst hw; exact hqC
  · by_contra hnot
    let S : Set ℝ := {t ∈ Set.Icc q r | ∀ w ∈ Set.Icc q t, x w ∈ quadrantC}
    have hqS : q ∈ S := ⟨⟨le_rfl, hqr_lt.le⟩, fun w hw ↦ by
      rw [Set.Icc_self, Set.mem_singleton_iff] at hw; subst hw; exact hqC⟩
    have hS_ne : S.Nonempty := ⟨q, hqS⟩
    have hS_bdd : BddAbove S := ⟨r, fun _ ht ↦ ht.1.2⟩
    let t₀ : ℝ := sSup S
    have hqt₀ : q ≤ t₀ := le_csSup hS_bdd hqS
    have ht₀r : t₀ ≤ r := csSup_le hS_ne fun _ ht ↦ ht.1.2
    have hbefore : ∀ w ∈ Set.Ico q t₀, x w ∈ quadrantC := by
      intro w hw
      obtain ⟨s, hsS, hws⟩ := exists_lt_of_lt_csSup hS_ne hw.2
      exact hsS.2 w ⟨hw.1, hws.le⟩
    have hqt₀_lt : q < t₀ := by
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hx.continuousOn q (mem_Ici.mpr hq0)).eventually (isOpen_quadrantC.mem_nhds hqC))
      have hmemS : min r (q + δ / 2) ∈ S := by
        refine ⟨⟨le_min hqr_lt.le (by linarith), min_le_left _ _⟩,
          fun w hw ↦ hsub ⟨?_, hq0.trans hw.1⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw.1)]
        linarith [hw.2, min_le_right r (q + δ / 2), half_lt_self hδ]
      exact (lt_min hqr_lt (by linarith)).trans_le (le_csSup hS_bdd hmemS)
    have hprod_t₀ : (x t₀).1 * (x t₀).2 ≤ 0 := by
      have hcont : ContinuousWithinAt (fun w ↦ (x w).1 * (x w).2) (Set.Ico q t₀) t₀ :=
        ((continuous_fst.mul continuous_snd).continuousAt.comp_continuousWithinAt
          (hx.continuousOn t₀ (mem_Ici.mpr (hq0.trans hqt₀)))).mono
          (Set.Ico_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hq0))
      have hev : ∀ᶠ w in 𝓝[Set.Ico q t₀] t₀, (x w).1 * (x w).2 ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (mem_quadrantC_iff.mp (hbefore w hw)).le
      have hneBot : (𝓝[Set.Ico q t₀] t₀).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ico hqt₀_lt.ne]; exact right_mem_Icc.mpr hqt₀_lt.le)
      exact le_of_tendsto hcont hev
    have ht₀_not_C : x t₀ ∉ quadrantC := by
      intro ht₀C
      rcases eq_or_lt_of_le ht₀r with ht₀_eq | ht₀r_lt
      · exact hnot fun w hw ↦ by
          rcases eq_or_lt_of_le (ht₀_eq ▸ hw.2) with rfl | hwt₀
          · exact ht₀C
          · exact hbefore w ⟨hw.1, hwt₀⟩
      · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
          ((hx.continuousOn t₀ (mem_Ici.mpr (hq0.trans hqt₀))).eventually
            (isOpen_quadrantC.mem_nhds ht₀C))
        have hmemS : min r (t₀ + δ / 2) ∈ S := by
          refine ⟨⟨le_min hqr_lt.le (by linarith), min_le_left _ _⟩, fun w hw ↦ ?_⟩
          rcases lt_or_ge w t₀ with hlt | hge
          · exact hbefore w ⟨hw.1, hlt⟩
          · refine hsub ⟨?_, hq0.trans hw.1⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
            linarith [hw.2, min_le_right r (t₀ + δ / 2), half_lt_self hδ]
        linarith [le_csSup hS_bdd hmemS, lt_min ht₀r_lt (show t₀ < t₀ + δ / 2 by linarith)]
    have ht₀_ne : x t₀ ≠ 0 := hne0 t₀ ⟨hqt₀, ht₀r⟩
    rcases mul_eq_zero.mp
        (le_antisymm hprod_t₀ (not_lt.mp (fun h ↦ ht₀_not_C (mem_quadrantC_iff.mpr h))))
      with hx1_0 | hx2_0
    · exact no_hit_x2_axis_from_quadrantC hD hγ hd hx hq0 hqt₀_lt hbefore hx1_0
        (fun h2 ↦ ht₀_ne (Prod.ext hx1_0 h2))
    · exact no_hit_x1_axis_from_quadrantC hγ hd hx hq0 hqt₀_lt hbefore hx2_0
        (fun h1 ↦ ht₀_ne (Prod.ext h1 hx2_0))

private lemma perturbed_quadrantU_zero_stay {γ D : ℝ} (hγ : D < γ)
    {d : ℝ → ℝ} (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) {u s : ℝ} (hu0 : 0 ≤ u) (hus : u ≤ s) (hxu0 : x u = 0)
    (hU : ∀ q ∈ Set.Ioc u s, x q ∈ quadrantU) : x s = 0 := by
  rcases eq_or_lt_of_le hus with rfl | hus_lt
  · exact hxu0
  · let g : ℝ × ℝ → ℝ := fun y ↦ (γ - D) * |y.1| + y.2 ^ 2 / 2
    have hx_ac :=
      ((isModifiedQCSol_iff.mp hx).2 s (hu0.trans_lt hus_lt)).mono hu0 hus_lt.le le_rfl
        |>.isAbsolutelyContinuousOn
    have h1_ac := acInt_clm_p (ContinuousLinearMap.fst ℝ ℝ ℝ) hus_lt.le hx_ac
    have h2_ac := acInt_clm_p (ContinuousLinearMap.snd ℝ ℝ ℝ) hus_lt.le hx_ac
    have hlip_abs : LipschitzOnWith 1 abs Set.univ :=
      LipschitzOnWith.of_dist_le_mul fun a' _ b' _ ↦ by
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
        exact abs_abs_sub_abs_le_abs_sub a' b'
    have hg_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ g (x t)) u s := by
      refine isACOn_of_acInt_p hus_lt.le
        (((acInt_const_mul_p (γ - D)
            (hlip_abs.comp_absolutelyContinuousOnInterval (fun _ _ ↦ Set.mem_univ _) h1_ac)).add
          (acInt_const_mul_p (1 / 2) (h2_ac.mul h2_ac))).congr fun t _ ↦ ?_)
      dsimp only [g, Function.comp_apply, Pi.add_apply, Pi.mul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      ring
    let S_cross : Set ℝ := {q ∈ Set.Ioc u s | (x q).1 = 0 ∧ (x q).2 ≠ 0}
    have hSc_count : S_cross.Countable := by
      have hex : ∀ q : S_cross, ∃ r : ℚ, q.1 < (r : ℝ) ∧
          ∀ w ∈ Set.Ioo q.1 (r : ℝ), 0 < (x w).1 * (x w).2 := by
        intro q
        have hq0 : 0 ≤ q.1 := hu0.trans q.2.1.1.le
        obtain ⟨δ, hδ, hpos⟩ := perturbed_instantaneous_entry_from_x2_axis
          (hd.shift hq0) (hx.shift hq0)
          (by simpa [IsModifiedQCSol.shift] using q.2.2.1)
          (by simpa [IsModifiedQCSol.shift] using q.2.2.2)
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right q.1 hδ)
        refine ⟨r, hr1, fun w hw ↦ ?_⟩
        have h := hpos (w - q.1) ⟨sub_pos.mpr hw.1, by linarith [hw.2]⟩
        simpa [IsModifiedQCSol.shift, add_sub_cancel] using h
      choose f hf_gt hf_pos using hex
      refine (Function.Injective.countable (f := f) fun q₁ q₂ heq ↦ ?_)
      by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
      · have hmem : q₂.1 ∈ Set.Ioo q₁.1 (f q₁ : ℝ) := ⟨hlt, by rw [heq]; exact hf_gt q₂⟩
        have hpos := hf_pos q₁ q₂.1 hmem
        rw [q₂.2.2.1, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      · have hmem : q₁.1 ∈ Set.Ioo q₂.1 (f q₂ : ℝ) := ⟨hgt, by rw [← heq]; exact hf_gt q₁⟩
        have hpos := hf_pos q₂ q₁.1 hmem
        rw [q₁.2.2.1, zero_mul] at hpos
        exact lt_irrefl 0 hpos
    have hae_not_cross : ∀ᵐ t ∂(volume.restrict (Set.Icc u s)), t ∉ S_cross := by
      rw [ae_iff]; simp only [not_not]
      rw [Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null Set.inter_subset_left (hSc_count.measure_zero volume)
    have hae_ioc : ∀ᵐ t ∂(volume.restrict (Set.Icc u s)), t ∈ Set.Ioc u s := by
      rw [← ae_restrict_congr_set Ioc_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioc
    have hae_deriv : ∀ᵐ t ∂(volume.restrict (Set.Icc u s)),
        deriv (fun r ↦ g (x r)) t ≤ 0 := by
      have hsub_cc : Set.Icc u s ⊆ Set.Icc 0 s := Set.Icc_subset_Icc_left hu0
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_cc
          (hx.ae_hasDerivAt_mem (hu0.trans hus_lt.le)),
        ae_restrict_of_ae_restrict_of_subset hsub_cc (hd.ae_abs_le_Icc (T := s)),
        hae_ioc, hae_not_cross] with t ⟨hdt, hmem⟩ hd_le htioc hnot_c
      by_cases hx1_0 : (x t).1 = 0
      · have hx2_0 : (x t).2 = 0 := by
          by_contra hx2_ne
          exact hnot_c ⟨htioc, hx1_0, hx2_ne⟩
        have hxt0 : x t = 0 := Prod.ext hx1_0 hx2_0
        refine deriv_nonneg_fn_at_zero_le_zero (fun r _ ↦ ?_) (hu0.trans_lt htioc.1) ?_
        · dsimp only [g]; positivity
        · simp [g, hxt0]
      · have htU : x t ∈ quadrantU := hU t htioc
        rw [modifiedQCInclusion_of_fst_ne_zero (γ := γ) (d := d) (t := t) hx1_0,
          Set.mem_singleton_iff] at hmem
        have hdt' : HasDerivAt x ((x t).2, controlLaw γ (x t) + d t) t := hmem ▸ hdt
        have hd1 : HasDerivAt (fun r ↦ (x r).1) (x t).2 t := hdt'.fst
        have hd2 : HasDerivAt (fun r ↦ (x r).2) (controlLaw γ (x t) + d t) t := hdt'.snd
        have hdamp : dampingTerm (x t) = 0 := by
          rw [dampingTerm_def, ite_eq_right (not_lt.mpr (mem_quadrantU_iff.mp htU))]
        rcases lt_or_gt_of_ne hx1_0 with hn | hp
        · have hx2_np : (x t).2 ≤ 0 := nonpos_of_mul_nonneg_right (mem_quadrantU_iff.mp htU) hn
          have hev_abs : (fun r ↦ |(x r).1|) =ᶠ[𝓝 t] fun r ↦ -(x r).1 :=
            (hd1.continuousAt.eventually (isOpen_Iio.mem_nhds hn)).mono fun r hr ↦
              abs_of_neg hr
          have hdabs : HasDerivAt (fun r ↦ |(x r).1|) (-(x t).2) t :=
            hd1.neg.congr_of_eventuallyEq hev_abs
          have hdg : HasDerivAt (fun r ↦ g (x r))
              ((γ - D) * (-(x t).2) + (x t).2 * (controlLaw γ (x t) + d t)) t := by
            have hsq := hd2.pow 2
            have hdiv : HasDerivAt (fun r ↦ (x r).2 ^ 2 / 2)
                ((2 * (x t).2 ^ 1 * (controlLaw γ (x t) + d t)) / 2) t := hsq.div_const 2
            convert (hdabs.const_mul (γ - D)).add hdiv using 1
            ring
          rw [hdg.deriv, controlLaw_def, hdamp, ODE.scalarSgn_of_neg hn]
          have hd_lb : -D ≤ d t := (abs_le.mp hd_le).1
          nlinarith
        · have hx2_nn : 0 ≤ (x t).2 := nonneg_of_mul_nonneg_right (mem_quadrantU_iff.mp htU) hp
          have hev_abs : (fun r ↦ |(x r).1|) =ᶠ[𝓝 t] fun r ↦ (x r).1 :=
            (hd1.continuousAt.eventually (isOpen_Ioi.mem_nhds hp)).mono fun r hr ↦
              abs_of_pos hr
          have hdabs : HasDerivAt (fun r ↦ |(x r).1|) (x t).2 t :=
            hd1.congr_of_eventuallyEq hev_abs
          have hdg : HasDerivAt (fun r ↦ g (x r))
              ((γ - D) * (x t).2 + (x t).2 * (controlLaw γ (x t) + d t)) t := by
            have hsq := hd2.pow 2
            have hdiv : HasDerivAt (fun r ↦ (x r).2 ^ 2 / 2)
                ((2 * (x t).2 ^ 1 * (controlLaw γ (x t) + d t)) / 2) t := hsq.div_const 2
            convert (hdabs.const_mul (γ - D)).add hdiv using 1
            ring
          rw [hdg.deriv, controlLaw_def, hdamp, ODE.scalarSgn_of_pos hp]
          have hd_ub : d t ≤ D := (abs_le.mp hd_le).2
          nlinarith
    have hle := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hus_lt.le hg_ac hae_deriv
    dsimp only [g] at hle
    rw [hxu0] at hle
    simp only [Prod.fst_zero, abs_zero, mul_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, add_zero] at hle
    have hγD_pos : 0 < γ - D := sub_pos.mpr hγ
    have h1_0 : (x s).1 = 0 :=
      abs_eq_zero.mp (by nlinarith [abs_nonneg (x s).1, sq_nonneg (x s).2])
    have h2_0 : (x s).2 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [abs_nonneg (x s).1, sq_nonneg (x s).2])
    exact Prod.ext h1_0 h2_0

private lemma perturbed_quadrantC_only_zero_stay {γ D : ℝ} (hD : 0 ≤ D)
    (hγ : gammaOldThreshold D < γ) {d : ℝ → ℝ} (hd : IsBoundedMeasurableDisturbance D d)
    {x : ℝ → ℝ × ℝ} (hx : IsModifiedQCSol γ d x) {u s : ℝ} (hu0 : 0 ≤ u) (hus : u ≤ s)
    (hxu0 : x u = 0) (hC : ∀ q ∈ Set.Ioc u s, x q ∈ quadrantC) : x s = 0 := by
  rcases eq_or_lt_of_le hus with rfl | hus_lt
  · exact hxu0
  · have hD_rpow : 0 ≤ D ^ (3 / 2 : ℝ) := Real.rpow_nonneg hD _
    have hγ_D : D < γ := by rw [gammaOldThreshold_def] at hγ; linarith
    have hγ_pos : 0 < γ := hD.trans_lt hγ_D
    let G : ℝ := γ - 1 / 2 - D
    have hG_pos : 0 < G := by rw [gammaOldThreshold_def] at hγ; dsimp only [G]; linarith
    let r₀ : ℝ := (2 / 3 : ℝ) * (D ^ (3 / 2 : ℝ)) / G
    have hr₀_nn : 0 ≤ r₀ := div_nonneg (mul_nonneg (by norm_num) hD_rpow) hG_pos.le
    have hr₀_lt : r₀ < 2 / 3 := by
      dsimp only [r₀]; rw [div_lt_iff₀ hG_pos]; rw [gammaOldThreshold_def] at hγ; dsimp only [G]
      nlinarith
    let ε : ℝ := (r₀ + 2 / 3) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hε_lt_two_thirds : ε < 2 / 3 := by dsimp only [ε]; linarith
    have hε_lt_sqrt : ε < Real.sqrt (2 * γ) := by
      have h1 : (2 / 3 : ℝ) < Real.sqrt (2 * γ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by rw [gammaOldThreshold_def] at hγ; nlinarith)
      linarith
    have hcoeff : 0 ≤ γ - 1 / 2 - D - (2 / (3 * ε)) * (D ^ (3 / 2 : ℝ)) := by
      have hmul : (2 / 3 : ℝ) * (D ^ (3 / 2 : ℝ)) < ε * G :=
        (div_lt_iff₀ hG_pos).mp (show r₀ < ε by dsimp only [ε]; linarith)
      have hdiv : (2 / (3 * ε)) * (D ^ (3 / 2 : ℝ)) < G := by
        rw [show (2 / (3 * ε)) * (D ^ (3 / 2 : ℝ)) = ((2 / 3) * (D ^ (3 / 2 : ℝ))) / ε by
            ring_nf,
          div_lt_iff₀ hε_pos, mul_comm G ε]
        exact hmul
      dsimp only [G] at hdiv; linarith
    have hV_le_w : ∀ w ∈ Set.Ioo u s,
        switchedLyapunovV γ 0 ε (x s) ≤ switchedLyapunovV γ 0 ε (x w) := by
      intro w hw
      have hC_ws : ∀ q ∈ Set.Icc w s, x q ∈ quadrantC := fun q hq ↦
        hC q ⟨hw.1.trans_le hq.1, hq.2⟩
      have hV_ac := isACOn_switchedLyapunovV_on_quadrantC_Icc (γ := γ) (ε := ε)
        hx (hu0.trans hw.1.le) hw.2 hC_ws
      refine ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hw.2.le hV_ac ?_
      have hsub_cc : Set.Icc w s ⊆ Set.Icc 0 s :=
        Set.Icc_subset_Icc_left (hu0.trans hw.1.le)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_cc
          (hx.ae_hasDerivAt_mem (hu0.trans hus_lt.le)),
        ae_restrict_of_ae_restrict_of_subset hsub_cc (hd.ae_abs_le_Icc (T := s)),
        ae_restrict_mem measurableSet_Icc] with t ⟨hdt, hmem⟩ hd_le hm
      have htC := hC_ws t hm
      rw [modifiedQCInclusion_of_fst_ne_zero (γ := γ) (d := d) (t := t)
        (fst_ne_zero_of_mem_quadrantC htC), Set.mem_singleton_iff] at hmem
      have hdt' : HasDerivAt x ((x t).2, controlLaw γ (x t) + d t) t := hmem ▸ hdt
      have hdC := (hasDerivAt_switchedLyapunovV_le_on_C (η := 0) hD le_rfl hε_pos
        htC hd_le hdt').2
      simp only [sub_self, zero_add] at hdC
      have hrad_nn : 0 ≤ Real.sqrt |(x t).1| := Real.sqrt_nonneg _
      have hcub_nn : 0 ≤ |(x t).2| ^ 3 / |(x t).1| := by positivity
      have ht1 : -(γ - 1 / 2 - D - (2 / (3 * ε)) * (D ^ (3 / 2 : ℝ))) * ε *
          Real.sqrt |(x t).1| ≤ 0 := by
        have : 0 ≤ (γ - 1 / 2 - D - (2 / (3 * ε)) * (D ^ (3 / 2 : ℝ))) * ε *
            Real.sqrt |(x t).1| := mul_nonneg (mul_nonneg hcoeff hε_pos.le) hrad_nn
        linarith
      have ht2 : -((2 / 3 - ε) * (|(x t).2| ^ 3 / |(x t).1|)) ≤ 0 := by
        have : 0 ≤ (2 / 3 - ε) * (|(x t).2| ^ 3 / |(x t).1|) := by nlinarith
        linarith
      linarith
    have htend : Tendsto (fun w ↦ switchedLyapunovV γ 0 ε (x w)) (𝓝[>] u) (𝓝 0) := by
      have h0 : switchedLyapunovV γ 0 ε (x u) = 0 := by rw [hxu0, switchedLyapunovV_zero]
      rw [← h0]
      exact (continuous_switchedLyapunovV γ 0 ε).continuousAt.tendsto.comp
        ((hx.continuousOn u (mem_Ici.mpr hu0)).mono
          ((Set.Ioi_subset_Ici_self).trans (Set.Ici_subset_Ici.mpr hu0)))
    have hV_nonpos : switchedLyapunovV γ 0 ε (x s) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hus_lt) fun w hw ↦ hV_le_w w hw)
    obtain ⟨_, _, _, _, _, hpos_V⟩ :=
      switchedLyapunovV_sandwich_bounds (η := 0) hγ_pos hε_pos.le hε_lt_sqrt
    by_contra hxs_ne
    linarith [hpos_V (x s) hxs_ne]

private lemma perturbed_quadrantC_zero_stay {γ D : ℝ} (hD : 0 ≤ D)
    (hγ : gammaOldThreshold D < γ) {d : ℝ → ℝ} (hd : IsBoundedMeasurableDisturbance D d)
    {x : ℝ → ℝ × ℝ} (hx : IsModifiedQCSol γ d x) {u s : ℝ} (hu0 : 0 ≤ u) (hus : u ≤ s)
    (hxu0 : x u = 0) : x s = 0 := by
  have hγ_D : D < γ := by
    rw [gammaOldThreshold_def] at hγ; linarith [Real.rpow_nonneg hD (3 / 2 : ℝ)]
  by_contra hxs_ne
  have hus_lt : u < s := lt_of_le_of_ne hus fun hEq ↦ hxs_ne (hEq ▸ hxu0)
  let Z : Set ℝ := {t ∈ Set.Icc u s | x t = 0}
  have hZ_closed : IsClosed Z :=
    (hx.continuousOn.mono
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hu0))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have huZ : u ∈ Z := ⟨⟨le_rfl, hus_lt.le⟩, hxu0⟩
  have hZ_bdd : BddAbove Z := ⟨s, fun _ ht ↦ ht.1.2⟩
  let tstar : ℝ := sSup Z
  have htstar_Z : tstar ∈ Z := hZ_closed.csSup_mem ⟨u, huZ⟩ hZ_bdd
  have htstar_lt_s : tstar < s :=
    lt_of_le_of_ne htstar_Z.1.2 fun hEq ↦ hxs_ne (by rw [← hEq]; exact htstar_Z.2)
  have hne_after : ∀ r ∈ Set.Ioc tstar s, x r ≠ 0 := by
    intro r hr hr0
    have hrZ : r ∈ Z := ⟨⟨htstar_Z.1.1.trans hr.1.le, hr.2⟩, hr0⟩
    linarith [le_csSup hZ_bdd hrZ, hr.1]
  let U_set : Set ℝ := {t ∈ Set.Icc tstar s | ∀ r ∈ Set.Ioc tstar t, x r ∈ quadrantU}
  have htstar_U : tstar ∈ U_set := ⟨⟨le_rfl, htstar_lt_s.le⟩, fun r hr ↦ by
    exfalso; linarith [hr.1, hr.2]⟩
  have hU_bdd : BddAbove U_set := ⟨s, fun _ ht ↦ ht.1.2⟩
  let ustar : ℝ := sSup U_set
  have h_tstar_le_ustar : tstar ≤ ustar := le_csSup hU_bdd htstar_U
  have h_ustar_le_s : ustar ≤ s := csSup_le ⟨tstar, htstar_U⟩ fun _ ht ↦ ht.1.2
  have hU_all : ∀ r ∈ Set.Ioc tstar ustar, x r ∈ quadrantU := by
    intro r hr
    rcases lt_or_eq_of_le hr.2 with hlt | rfl
    · obtain ⟨t, htU, hrt⟩ := exists_lt_of_lt_csSup ⟨tstar, htstar_U⟩ hlt
      exact htU.2 r ⟨hr.1, hrt.le⟩
    · have hcont : ContinuousWithinAt (fun q ↦ (x q).1 * (x q).2) (Set.Ioo tstar ustar) ustar :=
        ((continuous_fst.mul continuous_snd).continuousAt.comp_continuousWithinAt
          (hx.continuousOn ustar
            (mem_Ici.mpr (hu0.trans (htstar_Z.1.1.trans h_tstar_le_ustar))))).mono
          (fun _ hq ↦ hu0.trans (htstar_Z.1.1.trans hq.1.le))
      have hev : ∀ᶠ q in 𝓝[Set.Ioo tstar ustar] ustar, 0 ≤ (x q).1 * (x q).2 := by
        filter_upwards [self_mem_nhdsWithin] with q hq
        obtain ⟨t, htU, hqt⟩ := exists_lt_of_lt_csSup ⟨tstar, htstar_U⟩ hq.2
        exact mem_quadrantU_iff.mp (htU.2 q ⟨hq.1, hqt.le⟩)
      have hneBot : (𝓝[Set.Ioo tstar ustar] ustar).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioo hr.1.ne]; exact right_mem_Icc.mpr hr.1.le)
      exact mem_quadrantU_iff.mpr (ge_of_tendsto hcont hev)
  have hx_ustar : x ustar = 0 :=
    perturbed_quadrantU_zero_stay hγ_D hd hx (hu0.trans htstar_Z.1.1) h_tstar_le_ustar
      htstar_Z.2 hU_all
  have hustar_eq : ustar = tstar := by
    by_contra hne
    have hgt : tstar < ustar := lt_of_le_of_ne h_tstar_le_ustar (Ne.symm hne)
    exact hne_after ustar ⟨hgt, h_ustar_le_s⟩ hx_ustar
  have hC_after : ∀ r ∈ Set.Ioc tstar s, x r ∈ quadrantC := by
    intro r hr
    have hr_not_U : r ∉ U_set := fun hrU ↦ by
      have : r ≤ ustar := le_csSup hU_bdd hrU
      linarith [hr.1]
    have hex_q : ∃ q ∈ Set.Ioc tstar r, x q ∉ quadrantU := by
      by_contra hall
      push Not at hall
      exact hr_not_U ⟨⟨hr.1.le, hr.2⟩, hall⟩
    obtain ⟨q, hq_mem, hq_not_U⟩ := hex_q
    have hqC : x q ∈ quadrantC :=
      mem_quadrantC_iff.mpr (not_le.mp (fun h ↦ hq_not_U (mem_quadrantU_iff.mpr h)))
    refine perturbed_quadrantC_stay_of_ne_zero hD hγ_D hd hx
      (hu0.trans (htstar_Z.1.1.trans hq_mem.1.le)) hq_mem.2 hqC
      (fun w hw ↦ hne_after w ⟨hq_mem.1.trans_le hw.1, hw.2.trans hr.2⟩)
      r (right_mem_Icc.mpr hq_mem.2)
  exact hxs_ne (perturbed_quadrantC_only_zero_stay hD hγ hd hx
    (hu0.trans htstar_Z.1.1) htstar_lt_s.le htstar_Z.2 hC_after)

private lemma perturbed_quadrantC_forward_invariant {γ D : ℝ} (hD : 0 ≤ D)
    (hγ : gammaOldThreshold D < γ) {d : ℝ → ℝ} (hd : IsBoundedMeasurableDisturbance D d)
    {x : ℝ → ℝ × ℝ} (hx : IsModifiedQCSol γ d x) (hx0 : x 0 ∈ quadrantC ∪ {0}) :
    ∀ t ≥ 0, x t ∈ quadrantC ∪ {0} := by
  have hγ_D : D < γ := by
    rw [gammaOldThreshold_def] at hγ; linarith [Real.rpow_nonneg hD (3 / 2 : ℝ)]
  rcases hx0 with hxC | hx_zero
  · intro T hT
    by_cases hzero : ∃ t₀ ∈ Set.Icc 0 T, x t₀ = 0
    · obtain ⟨t₀, ht₀, hxt₀⟩ := hzero
      exact Or.inr (perturbed_quadrantC_zero_stay hD hγ hd hx ht₀.1 ht₀.2 hxt₀)
    · exact Or.inl (perturbed_quadrantC_stay_of_ne_zero hD hγ_D hd hx le_rfl hT hxC
        (fun w hw hw0 ↦ hzero ⟨w, hw, hw0⟩) T (right_mem_Icc.mpr hT))
  · intro t ht
    exact Or.inr (perturbed_quadrantC_zero_stay hD hγ hd hx le_rfl ht hx_zero)

private lemma isACOn_switchedLyapunovV_of_mem_quadrantC {γ D ε c : ℝ} (hD : 0 ≤ D)
    (hγ : gammaOldThreshold D < γ) (hc_pos : 0 < c) {d : ℝ → ℝ}
    (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ} (hx : IsModifiedQCSol γ d x)
    (hinv : ∀ t ≥ 0, x t ∈ quadrantC ∪ {0})
    (hderiv_V : ∀ T > 0, ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Icc 0 T)),
      deriv (fun s ↦ switchedLyapunovV γ 0 ε (x s)) t ≤
        -c * Real.sqrt (switchedLyapunovV γ 0 ε (x t))) :
    ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun s ↦ switchedLyapunovV γ 0 ε (x s)) 0 T := by
  let V : ℝ × ℝ → ℝ := switchedLyapunovV γ 0 ε
  have hV_formula : ∀ u w : ℝ, 0 ≤ u → u < w → (∀ s ∈ Set.Icc u w, x s ∈ quadrantC) →
      ODE.IsAbsolutelyContinuousOn (fun s ↦ V (x s)) u w := fun u w hu0 huw hC_all ↦
    isACOn_switchedLyapunovV_on_quadrantC_Icc hx hu0 huw hC_all
  intro T hT
  by_cases hx0_zero : x 0 = 0
  · refine ODE.isAbsolutelyContinuousOn_iff.mpr
      ⟨fun _ ↦ 0, intervalIntegrable_const, fun s hs ↦ ?_⟩
    dsimp only [V]
    rw [perturbed_quadrantC_zero_stay hD hγ hd hx le_rfl hs.1 hx0_zero,
      perturbed_quadrantC_zero_stay hD hγ hd hx le_rfl le_rfl hx0_zero, switchedLyapunovV_zero]
    simp
  · by_cases hzero : ∃ t₀ ∈ Set.Icc 0 T, x t₀ = 0
    · obtain ⟨t₀, ht₀, hxt₀⟩ := hzero
      let Z : Set ℝ := {t ∈ Set.Icc 0 T | x t = 0}
      have hZ_closed : IsClosed Z :=
        (hx.continuousOn.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_singleton
      let t₁ : ℝ := sInf Z
      have ht₁Z : t₁ ∈ Z := hZ_closed.csInf_mem ⟨t₀, ht₀, hxt₀⟩ ⟨0, fun _ ht ↦ ht.1.1⟩
      have ht₁_pos : 0 < t₁ := by
        rcases eq_or_lt_of_le ht₁Z.1.1 with h0 | hp
        · exact absurd (by rw [h0]; exact ht₁Z.2) hx0_zero
        · exact hp
      have hC_before : ∀ s ∈ Set.Ico 0 t₁, x s ∈ quadrantC := by
        intro s hs
        rcases hinv s hs.1 with hsC | hs0
        · exact hsC
        · exfalso
          have hsZ : s ∈ Z := ⟨⟨hs.1, hs.2.le.trans ht₁Z.1.2⟩, hs0⟩
          linarith [csInf_le (⟨0, fun _ (ht : _ ∈ Z) ↦ ht.1.1⟩ : BddBelow Z) hsZ, hs.2]
      have hV_sub : ∀ u w : ℝ, 0 ≤ u → u < w → w < t₁ →
          ODE.IsAbsolutelyContinuousOn (fun s ↦ V (x s)) u w := fun u w hu0 huw hwt₁ ↦
        hV_formula u w hu0 huw fun s hs ↦ hC_before s ⟨hu0.trans hs.1, hs.2.trans_lt hwt₁⟩
      have hV_t₁ : ODE.IsAbsolutelyContinuousOn (fun s ↦ V (x s)) 0 t₁ := by
        have hcont_V : ContinuousOn (fun s ↦ V (x s)) (Set.Icc 0 t₁) :=
          ((continuous_switchedLyapunovV γ 0 ε).continuousOn.comp hx.continuousOn
            (Set.mapsTo_univ x (Set.Ici 0))).mono Set.Icc_subset_Ici_self
        have hint_d : IntervalIntegrable (deriv (fun s ↦ V (x s))) volume 0 t₁ := by
          have hae_np : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t₁)),
              deriv (fun r ↦ V (x r)) s ≤ 0 := by
            filter_upwards [ae_restrict_of_ae_restrict_of_subset
              (Set.Icc_subset_Icc_right ht₁Z.1.2) (hderiv_V T hT)] with s hds
            have : 0 ≤ c * Real.sqrt (V (x s)) := mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
            linarith
          have hae_meas : AEStronglyMeasurable (deriv (fun s ↦ V (x s)))
              (volume.restrict (Set.Icc 0 t₁)) :=
            aestronglyMeasurable_deriv _ _
          have hbound : ∫⁻ s in Set.Icc 0 t₁, ‖deriv (fun r ↦ V (x r)) s‖₊ < ⊤ := by
            have hlim : Tendsto (fun w : ℝ ↦ ∫ s in (0 : ℝ)..w, -deriv (fun r ↦ V (x r)) s)
                (𝓝[<] t₁) (𝓝 (V (x 0) - V (x t₁))) := by
              have hcongr :
                  (fun w : ℝ ↦ ∫ s in (0 : ℝ)..w, -deriv (fun r ↦ V (x r)) s) =ᶠ[𝓝[<] t₁]
                  fun w : ℝ ↦ V (x 0) - V (x w) := by
                filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with w hw
                have hac_w := hV_sub 0 w le_rfl hw.1 hw.2
                rw [intervalIntegral.integral_neg, ac_integral_deriv_eq_sub_p hw.1.le hac_w]
                ring
              have htend_w : Tendsto (fun w : ℝ ↦ V (x 0) - V (x w)) (𝓝[<] t₁)
                  (𝓝 (V (x 0) - V (x t₁))) :=
                tendsto_const_nhds.sub
                  ((hcont_V t₁ (right_mem_Icc.mpr ht₁_pos.le)).tendsto.mono_left
                    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁_pos)
                      fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)))
              exact htend_w.congr' hcongr.symm
            have hnorm_eq : ∀ w ∈ Set.Ioo 0 t₁,
                (∫⁻ s in Set.Ioc 0 w, (‖deriv (fun r ↦ V (x r)) s‖₊ : ENNReal)) =
                  ENNReal.ofReal (∫ s in (0 : ℝ)..w, -deriv (fun r ↦ V (x r)) s) := by
              intro w hw
              have hac_w := hV_sub 0 w le_rfl hw.1 hw.2
              have hint_w : IntervalIntegrable (fun s ↦ -deriv (fun r ↦ V (x r)) s)
                  volume 0 w :=
                (ac_intervalIntegrable_deriv_p hw.1.le hac_w).neg
              have hae_w : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 w)),
                  deriv (fun r ↦ V (x r)) s ≤ 0 :=
                ae_restrict_of_ae_restrict_of_subset
                  (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hw.2.le)) hae_np
              rw [intervalIntegral.integral_of_le hw.1.le, integral_eq_lintegral_of_nonneg_ae]
              · rw [ENNReal.ofReal_toReal]
                · refine lintegral_congr_ae ?_
                  filter_upwards [hae_w] with s hds
                  rw [← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs, abs_of_nonpos hds]
                · refine ((lintegral_mono fun s ↦ ?_).trans_lt hint_w.1.2).ne
                  rw [Real.eNorm_eq_ofReal_abs]
                  exact ENNReal.ofReal_le_ofReal (le_abs_self _)
              · exact hae_w.mono fun s hds ↦ neg_nonneg.mpr hds
              · exact hint_w.1.1
            have hsup : (∫⁻ s in Set.Icc 0 t₁, ‖deriv (fun r ↦ V (x r)) s‖₊) ≤
                ENNReal.ofReal (V (x 0) - V (x t₁)) := by
              rw [← setLIntegral_congr Ioc_ae_eq_Icc]
              have hlim_enn : Tendsto
                  (fun w : ℝ ↦ ENNReal.ofReal (∫ s in (0 : ℝ)..w, -deriv (fun r ↦ V (x r)) s))
                  (𝓝[<] t₁) (𝓝 (ENNReal.ofReal (V (x 0) - V (x t₁)))) :=
                (ENNReal.continuous_ofReal.tendsto _).comp hlim
              have hmono_lim : Tendsto
                  (fun w : ℝ ↦ ∫⁻ s in Set.Ioc 0 w, (‖deriv (fun r ↦ V (x r)) s‖₊ : ENNReal))
                  (𝓝[<] t₁)
                  (𝓝 (∫⁻ s in Set.Ioc 0 t₁, (‖deriv (fun r ↦ V (x r)) s‖₊ : ENNReal))) := by
                let wn : ℕ → ℝ := fun n ↦ t₁ - min (t₁ / 2) (1 / (n + 1 : ℝ))
                have hwn_le : ∀ n : ℕ, Set.Ioc 0 (wn n) ⊆ Set.Ioo 0 t₁ := fun n ↦
                  Set.Ioc_subset_Ioo_right (by
                    dsimp only [wn]
                    have hpos_m : 0 < min (t₁ / 2) (1 / (n + 1 : ℝ)) :=
                      lt_min (half_pos ht₁_pos) (by positivity)
                    linarith)
                have h_eq_lim :
                    (⨆ n : ℕ, ∫⁻ s in Set.Ioc 0 (wn n),
                      (‖deriv (fun r ↦ V (x r)) s‖₊ : ENNReal)) =
                    ∫⁻ s in Set.Ioc 0 t₁, (‖deriv (fun r ↦ V (x r)) s‖₊ : ENNReal) := by
                  rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
                  have hrew : ∀ n : ℕ,
                      (∫⁻ s in Set.Ioc 0 (wn n), (‖deriv (fun r ↦ V (x r)) s‖₊ : ENNReal)) =
                      ∫⁻ s in Set.Ioo 0 t₁, (Set.Ioc 0 (wn n)).indicator
                        (fun r ↦ (‖deriv (fun q ↦ V (x q)) r‖₊ : ENNReal)) s := fun n ↦ by
                    rw [← lintegral_indicator measurableSet_Ioc,
                      ← lintegral_indicator measurableSet_Ioo, Set.indicator_indicator,
                      Set.inter_eq_right.mpr (hwn_le n)]
                  simp_rw [hrew]
                  rw [← lintegral_iSup']
                  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
                    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t₁ - s))
                    have hsn : s ∈ Set.Ioc 0 (wn n) := by
                      refine ⟨hs.1, ?_⟩
                      have hpos_ts : 0 < t₁ - s := sub_pos.mpr hs.2
                      have h1n : 1 / (n + 1 : ℝ) < t₁ - s := by
                        rw [div_lt_iff₀ (by positivity)]
                        have h1 : 1 < n * (t₁ - s) := (div_lt_iff₀ hpos_ts).mp hn
                        nlinarith
                      dsimp only [wn]
                      linarith [min_le_right (t₁ / 2) (1 / (n + 1 : ℝ))]
                    have hle1 : (‖deriv (fun r ↦ V (x r)) s‖₊ : ENNReal) ≤
                        ⨆ k : ℕ, (Set.Ioc 0 (wn k)).indicator
                          (fun r ↦ (‖deriv (fun q ↦ V (x q)) r‖₊ : ENNReal)) s :=
                      le_iSup_of_le n (by simp [hsn])
                    have hle2 :
                        (⨆ k : ℕ, (Set.Ioc 0 (wn k)).indicator
                          (fun r ↦ (‖deriv (fun q ↦ V (x q)) r‖₊ : ENNReal)) s) ≤
                        (‖deriv (fun r ↦ V (x r)) s‖₊ : ENNReal) :=
                      iSup_le fun k ↦ by
                        by_cases hk : s ∈ Set.Ioc 0 (wn k) <;> simp [hk]
                    exact le_antisymm hle2 hle1
                  · intro n
                    exact ((aestronglyMeasurable_deriv (fun q ↦ V (x q))
                      (volume.restrict (Set.Ioo 0 t₁))).aemeasurable.eNorm).indicator
                      measurableSet_Ioc
                  · exact ae_of_all _ fun s n m hnm ↦ by
                      by_cases hs : s ∈ Set.Ioc 0 (wn n)
                      · have hmono : wn n ≤ wn m := by
                          have h1 : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) := by gcongr
                          dsimp only [wn]; linarith [min_le_min_left (t₁ / 2) h1]
                        have hs' : s ∈ Set.Ioc 0 (wn m) := ⟨hs.1, hs.2.trans hmono⟩
                        simp [hs, hs']
                      · simp [hs]
                refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
                · rw [← h_eq_lim] at ha
                  obtain ⟨n, hn⟩ := lt_iSup_iff.mp ha
                  have hw₀_lt : wn n < t₁ := by
                    dsimp only [wn]
                    have hpos_m : 0 < min (t₁ / 2) (1 / (n + 1 : ℝ)) :=
                      lt_min (half_pos ht₁_pos) (by positivity)
                    linarith
                  filter_upwards [Ioo_mem_nhdsLT hw₀_lt] with w hw
                  exact hn.trans_le (lintegral_mono_set (Set.Ioc_subset_Ioc_right hw.1.le))
                · filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with w hw
                  exact (lintegral_mono_set (Set.Ioc_subset_Ioc_right hw.2.le)).trans_lt hb
              have heq := tendsto_nhds_unique (hmono_lim.congr'
                (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) fun w hw ↦ hnorm_eq w hw))
                hlim_enn
              exact heq.le
            exact hsup.trans_lt ENNReal.ofReal_lt_top
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_pos.le]
          exact ⟨hae_meas, hbound⟩
        refine ODE.isAbsolutelyContinuousOn_iff.mpr
          ⟨deriv (fun s ↦ V (x s)), hint_d, fun t ht ↦ ?_⟩
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp
        · rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · have hlim : Tendsto (fun w : ℝ ↦ ∫ s in (0 : ℝ)..w, deriv (fun r ↦ V (x r)) s)
                (𝓝[<] t₁) (𝓝 (∫ s in (0 : ℝ)..t₁, deriv (fun r ↦ V (x r)) s)) :=
              ((intervalIntegral.continuousOn_primitive_interval' hint_d
                (left_mem_uIcc)).continuousWithinAt (right_mem_uIcc)).mono_left
                (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁_pos)
                  fun s hs ↦ by rw [uIcc_of_le ht₁_pos.le]; exact ⟨hs.1.le, hs.2.le⟩))
            have hcongr : (fun w : ℝ ↦ ∫ s in (0 : ℝ)..w, deriv (fun r ↦ V (x r)) s) =ᶠ[𝓝[<] t₁]
                fun w : ℝ ↦ V (x w) - V (x 0) := by
              filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with w hw
              exact ac_integral_deriv_eq_sub_p hw.1.le (hV_sub 0 w le_rfl hw.1 hw.2)
            have htend_w : Tendsto (fun w : ℝ ↦ V (x w) - V (x 0)) (𝓝[<] t₁)
                (𝓝 (V (x t₁) - V (x 0))) :=
              ((hcont_V t₁ (right_mem_Icc.mpr ht₁_pos.le)).tendsto.mono_left
                (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁_pos)
                  fun s hs ↦ ⟨hs.1.le, hs.2.le⟩))).sub tendsto_const_nhds
            have heq := tendsto_nhds_unique (hlim.congr' hcongr) htend_w
            linarith
          · have hsub_eq := ac_integral_deriv_eq_sub_p ht.1
              (hV_sub 0 t le_rfl ht_pos hlt)
            linarith
      have hV_after : ODE.IsAbsolutelyContinuousOn (fun s ↦ V (x s)) t₁ T := by
        refine ODE.isAbsolutelyContinuousOn_iff.mpr
          ⟨fun _ ↦ 0, intervalIntegrable_const, fun s hs ↦ ?_⟩
        dsimp only [V]
        rw [perturbed_quadrantC_zero_stay hD hγ hd hx ht₁Z.1.1 hs.1 ht₁Z.2,
          perturbed_quadrantC_zero_stay hD hγ hd hx ht₁Z.1.1 le_rfl ht₁Z.2,
          switchedLyapunovV_zero]
        simp
      exact ac_trans_p ht₁Z.1.1 ht₁Z.1.2 hV_t₁ hV_after
    · exact hV_formula 0 T le_rfl hT fun s hs ↦
        (hinv s hs.1).resolve_right fun hs0 ↦ hzero ⟨s, hs, hs0⟩

/-- **Forward invariance of `quadrantC ∪ {0}` and uniform finite-time convergence on
`quadrantC ∪ {0}`** (`\label{sec:4}`, lines 318–336): under `0 ≤ D` and `gammaOldThreshold D < γ`,
for every `IsBoundedMeasurableDisturbance D d` and `IsModifiedQCSol γ d x` with
`x 0 ∈ quadrantC ∪ {0}`:
1. `x t ∈ quadrantC ∪ {0}` for all `t ≥ 0` (forward invariance of `quadrantC ∪ {0}`).
2. There exist a universal decay constant `c > 0` and class `\mathcal{K}_\infty` upper bound
   `α₂` (depending only on `γ, D`) such that `x t = 0` for all
   `t ≥ 2 * Real.sqrt (α₂ ‖x 0‖) / c`. -/
theorem perturbed_quadrantC_invariant_and_finite_time {γ D : ℝ} (hD : 0 ≤ D)
    (hγ : gammaOldThreshold D < γ) :
    ∃ (c : ℝ) (α₂ : ℝ → ℝ), 0 < c ∧ ODE.IsClassKInf α₂ ∧
      ∀ {d : ℝ → ℝ} (_ : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ},
        IsModifiedQCSol γ d x → x 0 ∈ quadrantC ∪ {0} →
        (∀ t ≥ 0, x t ∈ quadrantC ∪ {0}) ∧
          (∀ t ≥ 2 * Real.sqrt (α₂ ‖x 0‖) / c, x t = 0) := by
  have hD_rpow : 0 ≤ D ^ (3 / 2 : ℝ) := Real.rpow_nonneg hD _
  have hγ_D : D < γ := by rw [gammaOldThreshold_def] at hγ; linarith
  have hγ_pos : 0 < γ := hD.trans_lt hγ_D
  let G : ℝ := γ - 1 / 2 - D
  have hG_pos : 0 < G := by rw [gammaOldThreshold_def] at hγ; dsimp only [G]; linarith
  let r₀ : ℝ := (2 / 3 : ℝ) * (D ^ (3 / 2 : ℝ)) / G
  have hr₀_nn : 0 ≤ r₀ := div_nonneg (mul_nonneg (by norm_num) hD_rpow) hG_pos.le
  have hr₀_lt : r₀ < 2 / 3 := by
    dsimp only [r₀]; rw [div_lt_iff₀ hG_pos]; rw [gammaOldThreshold_def] at hγ; dsimp only [G]
    nlinarith
  let ε : ℝ := (r₀ + 2 / 3) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt_two_thirds : ε < 2 / 3 := by dsimp only [ε]; linarith
  have hε_lt_sqrt : ε < Real.sqrt (2 * γ) := by
    have h1 : (2 / 3 : ℝ) < Real.sqrt (2 * γ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by rw [gammaOldThreshold_def] at hγ; nlinarith)
    linarith
  let c_rad : ℝ := (γ - 1 / 2 - D - (2 / (3 * ε)) * (D ^ (3 / 2 : ℝ))) * ε
  let c_vel : ℝ := 2 / 3 - ε
  have hc_rad_pos : 0 < c_rad := by
    have hcoeff : 0 < γ - 1 / 2 - D - (2 / (3 * ε)) * (D ^ (3 / 2 : ℝ)) := by
      have hmul : (2 / 3 : ℝ) * (D ^ (3 / 2 : ℝ)) < ε * G :=
        (div_lt_iff₀ hG_pos).mp (show r₀ < ε by dsimp only [ε]; linarith)
      have hdiv : (2 / (3 * ε)) * (D ^ (3 / 2 : ℝ)) < G := by
        rw [show (2 / (3 * ε)) * (D ^ (3 / 2 : ℝ)) = ((2 / 3) * (D ^ (3 / 2 : ℝ))) / ε by ring_nf,
          div_lt_iff₀ hε_pos, mul_comm G ε]
        exact hmul
      dsimp only [G] at hdiv; linarith
    exact mul_pos hcoeff hε_pos
  have hc_vel_pos : 0 < c_vel := sub_pos.mpr hε_lt_two_thirds
  obtain ⟨α₁, α₂, hα₁, hα₂, hsand, hpos_V⟩ :=
    switchedLyapunovV_sandwich_bounds (η := 0) hγ_pos hε_pos.le hε_lt_sqrt
  let c_min : ℝ := min c_rad c_vel
  have hc_min_pos : 0 < c_min := lt_min hc_rad_pos hc_vel_pos
  let c_max : ℝ := max γ 1
  have hc_max_pos : 0 < c_max := lt_max_of_lt_left hγ_pos
  let c : ℝ := c_min / (Real.sqrt 2 * Real.sqrt (2 * c_max))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, α₂, hc_pos, hα₂, fun {d} hd {x} hx hx0 ↦ ?_⟩
  have hinv := perturbed_quadrantC_forward_invariant hD hγ hd hx hx0
  refine ⟨hinv, ?_⟩
  let V := switchedLyapunovV γ 0 ε
  have hderiv_V : ∀ T > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      deriv (fun s ↦ V (x s)) t ≤ -c * Real.sqrt (V (x t)) := by
    intro T hT
    have hne0 : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hx.ae_hasDerivAt_mem hT.le, hd.ae_abs_le_Icc (T := T),
      ae_restrict_mem measurableSet_Icc, hne0] with t ⟨hdt, hmem⟩ hd_le htm ht_ne0
    rcases hinv t htm.1 with htC | ht0
    · rw [modifiedQCInclusion_of_fst_ne_zero (γ := γ) (d := d) (t := t)
        (fst_ne_zero_of_mem_quadrantC htC), Set.mem_singleton_iff] at hmem
      have hdt' : HasDerivAt x ((x t).2, controlLaw γ (x t) + d t) t := hmem ▸ hdt
      have hd_est :=
        (hasDerivAt_switchedLyapunovV_le_on_C (η := 0) hD le_rfl hε_pos htC hd_le hdt').2
      simp only [sub_self, zero_add] at hd_est
      have hsq_rad := sqrt_abs_fst_add_cube_div_ge (fst_ne_zero_of_mem_quadrantC htC)
      have hV_ub : V (x t) ≤ 2 * c_max * (|(x t).1| + (x t).2 ^ 2) := by
        have hV_eq := switchedLyapunovV_eq_of_mem_quadrantC γ 0 ε htC
        have hcross : ε * (Real.sqrt |(x t).1| * ODE.scalarSgn (x t).1) * (x t).2 ≤
            |(x t).1| + (x t).2 ^ 2 := by
          have habs_s : |ODE.scalarSgn (x t).1| ≤ 1 := ODE.abs_scalarSgn_le_one _
          have h1 : ε * (Real.sqrt |(x t).1| * ODE.scalarSgn (x t).1) * (x t).2 ≤
              Real.sqrt |(x t).1| * |(x t).2| := by
            calc ε * (Real.sqrt |(x t).1| * ODE.scalarSgn (x t).1) * (x t).2
                ≤ |ε * (Real.sqrt |(x t).1| * ODE.scalarSgn (x t).1) * (x t).2| := le_abs_self _
              _ = |ε| * (|(Real.sqrt |(x t).1|)| * |ODE.scalarSgn (x t).1|) * |(x t).2| := by
                    simp only [abs_mul]
              _ ≤ 1 * (Real.sqrt |(x t).1| * 1) * |(x t).2| := by
                    rw [abs_of_pos hε_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
                    gcongr; linarith
              _ = Real.sqrt |(x t).1| * |(x t).2| := by ring
          have hamgm : 2 * (Real.sqrt |(x t).1| * |(x t).2|) ≤ |(x t).1| + (x t).2 ^ 2 := by
            have := sq_nonneg (Real.sqrt |(x t).1| - |(x t).2|)
            have hs := Real.sq_sqrt (abs_nonneg (x t).1)
            nlinarith [sq_abs (x t).2]
          linarith [mul_nonneg (Real.sqrt_nonneg |(x t).1|) (abs_nonneg (x t).2)]
        have h1_cmax : 1 ≤ c_max := le_max_right γ 1
        have hγ_le : γ * |(x t).1| ≤ c_max * |(x t).1| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        have hhalf_le : (x t).2 ^ 2 / 2 ≤ c_max * (x t).2 ^ 2 := by
          nlinarith [sq_nonneg (x t).2]
        have hsum_le : |(x t).1| + (x t).2 ^ 2 ≤ c_max * (|(x t).1| + (x t).2 ^ 2) := by
          nlinarith [abs_nonneg (x t).1, sq_nonneg (x t).2]
        dsimp only [V]
        rw [hV_eq]
        linarith
      have hsq_V : Real.sqrt (V (x t)) ≤
          Real.sqrt (2 * c_max) * Real.sqrt (|(x t).1| + (x t).2 ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hV_ub
      have hchain : c * Real.sqrt (V (x t)) ≤
          c_rad * Real.sqrt |(x t).1| + c_vel * (|(x t).2| ^ 3 / |(x t).1|) := by
        have h1 : c * Real.sqrt (V (x t)) ≤
            c_min * (Real.sqrt |(x t).1| + |(x t).2| ^ 3 / |(x t).1|) := by
          dsimp only [c]
          calc c_min / (Real.sqrt 2 * Real.sqrt (2 * c_max)) * Real.sqrt (V (x t))
              ≤ c_min / (Real.sqrt 2 * Real.sqrt (2 * c_max)) *
                  (Real.sqrt (2 * c_max) * Real.sqrt (|(x t).1| + (x t).2 ^ 2)) :=
                mul_le_mul_of_nonneg_left hsq_V (by positivity)
            _ ≤ c_min / (Real.sqrt 2 * Real.sqrt (2 * c_max)) *
                  (Real.sqrt (2 * c_max) *
                    (Real.sqrt 2 * (Real.sqrt |(x t).1| + |(x t).2| ^ 3 / |(x t).1|))) := by
                gcongr
            _ = c_min * (Real.sqrt |(x t).1| + |(x t).2| ^ 3 / |(x t).1|) := by
                field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two,
                  Real.sqrt_ne_zero'.mpr (show 0 < 2 * c_max by positivity)]
        have h2 : c_min * (Real.sqrt |(x t).1| + |(x t).2| ^ 3 / |(x t).1|) ≤
            c_rad * Real.sqrt |(x t).1| + c_vel * (|(x t).2| ^ 3 / |(x t).1|) := by
          have := min_le_left c_rad c_vel
          have := min_le_right c_rad c_vel
          nlinarith [Real.sqrt_nonneg |(x t).1|,
            show 0 ≤ |(x t).2| ^ 3 / |(x t).1| by positivity]
        linarith
      dsimp only [V, c_rad, c_vel] at hd_est hchain ⊢
      linarith
    · rw [Set.mem_singleton_iff] at ht0
      have hVt0 : V (x t) = 0 := by dsimp only [V]; rw [ht0, switchedLyapunovV_zero]
      rw [hVt0, Real.sqrt_zero, mul_zero]
      exact deriv_nonneg_fn_at_zero_le_zero
        (fun s _ ↦ (hsand (x s)).1.trans' (hα₁.1.nonneg (norm_nonneg _)))
        (lt_of_le_of_ne htm.1 (Ne.symm ht_ne0)) hVt0
  have hV_ac := isACOn_switchedLyapunovV_of_mem_quadrantC hD hγ hc_pos hd hx hinv hderiv_V
  have hV_zero := (ODE.eq_zero_of_ac_sqrt_dissipation
    ((continuous_switchedLyapunovV γ 0 ε).continuousOn.comp hx.continuousOn
      (Set.mapsTo_univ _ _))
    (fun s _ ↦ (hsand (x s)).1.trans' (hα₁.1.nonneg (norm_nonneg _)))
    hV_ac hc_pos (fun T hT ↦ by
      filter_upwards [hderiv_V T hT] with t hdt _
      exact hdt)).2
  intro t ht
  have hle_t : 0 + 2 * Real.sqrt (V (x 0)) / c ≤ t := by
    have hV0_le : V (x 0) ≤ α₂ ‖x 0‖ := (hsand (x 0)).2
    have hsq_le : Real.sqrt (V (x 0)) ≤ Real.sqrt (α₂ ‖x 0‖) := Real.sqrt_le_sqrt hV0_le
    calc 0 + 2 * Real.sqrt (V (x 0)) / c
        ≤ 0 + 2 * Real.sqrt (α₂ ‖x 0‖) / c := by gcongr
      _ ≤ t := by linarith
  have hVt0 : V (x t) = 0 := hV_zero t hle_t
  by_contra hxt_ne
  have hpos := hpos_V (x t) hxt_ne
  dsimp only [V] at hVt0
  linarith

/-- **Uniform global finite-time attractiveness of the origin on `ℝ × ℝ`** (`\label{sec:4}`,
Section 4.1, lines 368–370): for `0 ≤ D` and `gammaOldThreshold D < γ`, the origin of the
perturbed inclusion family `d ↦ modifiedQCInclusion γ d.1` (indexed by all measurable disturbances
`d` satisfying `‖d‖_∞ ≤ D`) is uniformly globally finite-time attractive from `t₀ = 0`. -/
theorem perturbed_uniform_global_finite_time_attractive {γ D : ℝ} (hD : 0 ≤ D)
    (hγ : gammaOldThreshold D < γ) :
    ODE.IsUniformGlobalFiniteTimeAttractiveFrom
      (fun d : {d : ℝ → ℝ // IsBoundedMeasurableDisturbance D d} ↦
        modifiedQCInclusion γ d.1) 0 := by
  have hγ_D : D < γ := by
    rw [gammaOldThreshold_def] at hγ
    linarith [Real.rpow_nonneg hD (3 / 2 : ℝ)]
  have hγ_pos : 0 < γ := hD.trans_lt hγ_D
  obtain ⟨c, α₂, hc_pos, hα₂, hC_conv⟩ := perturbed_quadrantC_invariant_and_finite_time hD hγ
  intro R hR
  let T₁ : ℝ := R / (γ - D) + 1
  let R' : ℝ := R + (R + (γ + D)) * T₁
  let T₂ : ℝ := 2 * Real.sqrt (α₂ R') / c
  have hT₁_ge_one : 1 ≤ T₁ := by
    dsimp only [T₁]; have : 0 ≤ R / (γ - D) := div_nonneg hR.le (sub_pos.mpr hγ_D).le; linarith
  have hR_le_R' : R ≤ R' := by
    dsimp only [R']; nlinarith [show 0 ≤ (R + (γ + D)) * T₁ by positivity]
  refine ⟨T₁ + T₂, by positivity, fun d x hx hx₀ t ht ↦ ?_⟩
  have hR_le : ‖x 0‖ ≤ R := hx₀
  have ht' : T₁ + T₂ ≤ t := by linarith
  by_cases hC0 : x 0 ∈ quadrantC ∪ {0}
  · have ht2 : 2 * Real.sqrt (α₂ ‖x 0‖) / c ≤ t := by
      have hα_le : α₂ ‖x 0‖ ≤ α₂ R' :=
        hα₂.1.2.2.monotoneOn (norm_nonneg _) (hR.le.trans hR_le_R') (hR_le.trans hR_le_R')
      have : T₂ ≤ t := by linarith
      calc 2 * Real.sqrt (α₂ ‖x 0‖) / c
          ≤ 2 * Real.sqrt (α₂ R') / c := by gcongr
        _ = T₂ := rfl
        _ ≤ t := this
    exact (hC_conv d.2 hx hC0).2 t ht2
  · have hx0_U : x 0 ∈ quadrantU \ {0} := by
      refine ⟨?_, fun h0 ↦ hC0 (Or.inr h0)⟩
      rw [mem_quadrantU_iff]
      by_contra hlt; push Not at hlt
      exact hC0 (Or.inl (mem_quadrantC_iff.mpr hlt))
    obtain ⟨⟨T_U, hTU_nn, _, hTU_le, hTU_U, hTU_snd, hexit_TU⟩, _⟩ :=
      perturbed_exits_quadrantU_finite_time hγ_D d.2 hx hx0_U
    have h02 : |(x 0).2| ≤ R := (norm_snd_le (x 0)).trans hR_le
    have h01 : |(x 0).1| ≤ R := (norm_fst_le (x 0)).trans hR_le
    have hTU_le_R_div : T_U ≤ R / (γ - D) :=
      hTU_le.trans (div_le_div_of_nonneg_right h02 (sub_pos.mpr hγ_D).le)
    rcases hexit_TU with hTU_zero | ⟨δ, hδ, hC_after⟩
    · have ht_shift : 2 * Real.sqrt (α₂ ‖x (0 + T_U)‖) / c ≤ t - T_U := by
        have hxTU_norm : ‖x (0 + T_U)‖ ≤ R' := by
          rw [zero_add, hTU_zero, norm_zero]; exact hR.le.trans hR_le_R'
        have hα_le : α₂ ‖x (0 + T_U)‖ ≤ α₂ R' :=
          hα₂.1.2.2.monotoneOn (norm_nonneg _) (hR.le.trans hR_le_R') hxTU_norm
        have : T₂ ≤ t - T_U := by linarith [show T_U ≤ T₁ by change T_U ≤ R / (γ - D) + 1; linarith]
        calc 2 * Real.sqrt (α₂ ‖x (0 + T_U)‖) / c
            ≤ 2 * Real.sqrt (α₂ R') / c := by gcongr
          _ = T₂ := rfl
          _ ≤ t - T_U := this
      have h0_shift := (hC_conv (d.2.shift hTU_nn) (hx.shift hTU_nn)
        (by rw [zero_add]; exact Or.inr hTU_zero)).2
        (t - T_U) ht_shift
      rw [sub_add_cancel] at h0_shift
      exact h0_shift
    · let T_exit : ℝ := T_U + min (δ / 2) (1 / 2)
      have hTe_gt_TU : T_U < T_exit := by
        dsimp only [T_exit]; linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)]
      have hTe_nn : 0 ≤ T_exit := hTU_nn.trans hTe_gt_TU.le
      have hTe_le_T₁ : T_exit ≤ T₁ := by
        have hm := min_le_right (δ / 2) (1 / 2)
        change T_U + min (δ / 2) (1 / 2) ≤ R / (γ - D) + 1
        linarith
      have hTe_C : x T_exit ∈ quadrantC :=
        hC_after T_exit ⟨hTe_gt_TU, by
          dsimp only [T_exit]; linarith [min_le_left (δ / 2) (1 / 2), half_lt_self hδ]⟩
      have hT_tot : 0 < T_exit + 1 := by linarith
      have hx_ac := ((isModifiedQCSol_iff.mp hx).2 (T_exit + 1) hT_tot).isAbsolutelyContinuousOn
      obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hx_ac
      let p₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
      let p₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
      have hs2_bnd : ∀ s ∈ Set.Icc 0 T_exit, |(x s).2| ≤ R + (γ + D) := by
        intro s hs
        rcases le_or_gt s T_U with hle_TU | hgt_TU
        · have hb := (perturbed_quadrantU_snd_bounds hγ_D d.2 hx hx0_U.2 hTU_nn hTU_U).1 s
            ⟨hs.1, hle_TU⟩
          have : 0 ≤ (γ - D) * s := mul_nonneg (sub_pos.mpr hγ_D).le hs.1
          linarith [show 0 ≤ γ + D by positivity]
        · by_cases hs2_0 : (x s).2 = 0
          · rw [hs2_0, abs_zero]; positivity
          · let δ' : ℝ := min (δ / 2) ((s - T_U) / 2)
            have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hgt_TU))
            have hδ'_lt_δ : δ' < δ :=
              (min_le_left (δ / 2) ((s - T_U) / 2)).trans_lt (half_lt_self hδ)
            have hδ'_lt_sub : δ' < s - T_U :=
              (min_le_right (δ / 2) ((s - T_U) / 2)).trans_lt
                (half_lt_self (sub_pos.mpr hgt_TU))
            have hδ'_C : x (T_U + δ') ∈ quadrantC :=
              hC_after (T_U + δ') ⟨by linarith, by linarith⟩
            have hTUδ'_nn : 0 ≤ T_U + δ' := by linarith
            have hinv_after := (hC_conv (d.2.shift hTUδ'_nn) (hx.shift hTUδ'_nn)
              (by rw [zero_add]; exact Or.inl hδ'_C)).1
            have hr_C : ∀ r ∈ Set.Ioc T_U s, x r ∈ quadrantC := by
              intro r hr
              rcases le_or_gt r (T_U + δ') with hle | hgt
              · exact hC_after r ⟨hr.1, hle.trans_lt (by linarith)⟩
              · have hmem := hinv_after (r - (T_U + δ')) (sub_nonneg.mpr hgt.le)
                rw [sub_add_cancel] at hmem
                rcases hmem with hrC | hr0
                · exact hrC
                · exfalso
                  have h0s := (hC_conv (d.2.shift (hTU_nn.trans hr.1.le))
                    (hx.shift (hTU_nn.trans hr.1.le))
                    (by rw [zero_add]; exact Or.inr hr0)).2 (s - r) (by
                      rw [zero_add, hr0, norm_zero, hα₂.1.2.1,
                        Real.sqrt_zero, mul_zero, zero_div]
                      exact sub_nonneg.mpr hr.2)
                  rw [sub_add_cancel] at h0s
                  exact hs2_0 (by rw [h0s]; simp)
            let sg2 : ℝ := ODE.scalarSgn (x s).2
            have habs_sg2 : |sg2| = 1 := by
              dsimp only [sg2]
              rcases lt_or_gt_of_ne hs2_0 with hn | hp
              · rw [ODE.scalarSgn_of_neg hn, abs_neg, abs_one]
              · rw [ODE.scalarSgn_of_pos hp, abs_one]
            have hsame2 : ∀ r ∈ Set.Ioc T_U s, ODE.scalarSgn (x r).2 = sg2 := by
              intro r hr
              have hr2_ne : (x r).2 ≠ 0 := snd_ne_zero_of_mem_quadrantC (hr_C r hr)
              have hcont2 : ContinuousOn (fun u ↦ (x u).2) (Set.Icc r s) :=
                (continuous_snd.comp_continuousOn hx.1).mono
                  (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (hTU_nn.trans hr.1.le)))
              rcases lt_or_gt_of_ne hs2_0 with hn | hp
              · have hrn : (x r).2 < 0 := by
                  by_contra hge; push Not at hge
                  have hrp : 0 < (x r).2 := lt_of_le_of_ne hge (Ne.symm hr2_ne)
                  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (f := fun u ↦ -(x u).2) hr.2
                    hcont2.fun_neg ⟨neg_nonpos.mpr hrp.le, neg_nonneg.mpr hn.le⟩
                  exact snd_ne_zero_of_mem_quadrantC
                    (hr_C u ⟨hr.1.trans_le hu.1, hu.2⟩) (neg_eq_zero.mp hu0)
                dsimp only [sg2]; rw [ODE.scalarSgn_of_neg hrn, ODE.scalarSgn_of_neg hn]
              · have hrp : 0 < (x r).2 := by
                  by_contra hle; push Not at hle
                  have hrn : (x r).2 < 0 := lt_of_le_of_ne hle hr2_ne
                  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (f := fun u ↦ (x u).2) hr.2
                    hcont2 ⟨hrn.le, hp.le⟩
                  exact snd_ne_zero_of_mem_quadrantC (hr_C u ⟨hr.1.trans_le hu.1, hu.2⟩) hu0
                dsimp only [sg2]; rw [ODE.scalarSgn_of_pos hrp, ODE.scalarSgn_of_pos hp]
            have hsub_u : uIcc T_U s ⊆ uIcc 0 (T_exit + 1) := by
              rw [uIcc_of_le hgt_TU.le, uIcc_of_le hT_tot.le]
              exact Set.Icc_subset_Icc hTU_nn (hs.2.trans (by linarith))
            have hv_TU : IntervalIntegrable v volume 0 T_U := hv.mono_set (by
              rw [uIcc_of_le hTU_nn, uIcc_of_le hT_tot.le]
              exact Set.Icc_subset_Icc_right (by linarith))
            have hv_s : IntervalIntegrable v volume 0 s := hv.mono_set (by
              rw [uIcc_of_le hs.1, uIcc_of_le hT_tot.le]
              exact Set.Icc_subset_Icc_right (hs.2.trans (by linarith)))
            have hc_TU := p₂.intervalIntegral_comp_comm hv_TU
            have hc_s := p₂.intervalIntegral_comp_comm hv_s
            have ha2 := congrArg Prod.snd (hrep T_U ⟨hTU_nn, by linarith⟩)
            have hb2 := congrArg Prod.snd (hrep s ⟨hs.1, hs.2.trans (by linarith)⟩)
            rw [Prod.snd_add] at ha2 hb2
            change (x T_U).2 = (x 0).2 + p₂ (∫ r in (0 : ℝ)..T_U, v r) at ha2
            change (x s).2 = (x 0).2 + p₂ (∫ r in (0 : ℝ)..s, v r) at hb2
            rw [← hc_TU] at ha2; rw [← hc_s] at hb2
            have hv_sub := hv.mono_set hsub_u
            have hadd2 := intervalIntegral.integral_add_adjacent_intervals
              (a := 0) (b := T_U) (c := s)
              (⟨p₂.integrable_comp hv_TU.1, p₂.integrable_comp hv_TU.2⟩ :
                IntervalIntegrable (fun r ↦ p₂ (v r)) volume 0 T_U)
              (⟨p₂.integrable_comp hv_sub.1, p₂.integrable_comp hv_sub.2⟩ :
                IntervalIntegrable (fun r ↦ p₂ (v r)) volume T_U s)
            have h_ii2 : IntervalIntegrable (fun r ↦ sg2 * p₂ (v r)) volume T_U s :=
              ⟨(p₂.integrable_comp hv_sub.1).const_mul sg2,
               (p₂.integrable_comp hv_sub.2).const_mul sg2⟩
            have h_le2 : ∫ r in T_U..s, sg2 * p₂ (v r) ≤ ∫ _ in T_U..s, (γ + D) := by
              refine intervalIntegral.integral_mono_ae_restrict hgt_TU.le h_ii2
                intervalIntegrable_const ?_
              have hne_TU : ∀ᵐ r ∂(volume.restrict (Set.Icc T_U s)), r ≠ T_U := by
                rw [ae_iff]; simp
              filter_upwards [ae_restrict_of_ae_restrict_of_subset
                  (Set.Icc_subset_Icc hTU_nn (hs.2.trans (by linarith)))
                  (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT_tot.le hv hrep),
                ae_restrict_of_ae_restrict_of_subset
                  (Set.Icc_subset_Icc hTU_nn (hs.2.trans (by linarith)))
                  (hx.ae_hasDerivAt_mem hT_tot.le),
                ae_restrict_of_ae_restrict_of_subset
                  (Set.Icc_subset_Icc hTU_nn (hs.2.trans (by linarith)))
                  (d.2.ae_abs_le_Icc (T := T_exit + 1)),
                ae_restrict_mem measurableSet_Icc, hne_TU] with
                r hvs ⟨hds, hmem⟩ hds_le hm hrTU
              have hrC := hr_C r ⟨lt_of_le_of_ne hm.1 (Ne.symm hrTU), hm.2⟩
              rw [modifiedQCInclusion_of_fst_ne_zero (γ := γ) (d := d.1) (t := r)
                (fst_ne_zero_of_mem_quadrantC hrC), Set.mem_singleton_iff] at hmem
              have hv2 : p₂ (v r) = controlLaw γ (x r) + d.1 r :=
                (congrArg Prod.snd (hvs.unique hds)).trans (by rw [hmem])
              rw [hv2, controlLaw_def, dampingTerm_eq_of_mem_quadrantC hrC]
              have hsg_prod : ODE.scalarSgn (x r).1 * sg2 = -1 := by
                rw [← hsame2 r ⟨lt_of_le_of_ne hm.1 (Ne.symm hrTU), hm.2⟩]
                have hmul := mem_quadrantC_iff.mp hrC
                rcases lt_or_gt_of_ne (fst_ne_zero_of_mem_quadrantC hrC) with hn | hp
                · rw [ODE.scalarSgn_of_neg hn,
                    ODE.scalarSgn_of_pos (pos_of_mul_neg_right hmul hn.le)]; ring
                · rw [ODE.scalarSgn_of_pos hp,
                    ODE.scalarSgn_of_neg (neg_of_mul_neg_right hmul hp.le)]; ring
              have hsg2_x2 : sg2 * (x r).2 = |(x r).2| := by
                rw [← hsame2 r ⟨lt_of_le_of_ne hm.1 (Ne.symm hrTU), hm.2⟩]
                rcases lt_or_gt_of_ne (snd_ne_zero_of_mem_quadrantC hrC) with hn | hp
                · rw [ODE.scalarSgn_of_neg hn, abs_of_neg hn]; ring
                · rw [ODE.scalarSgn_of_pos hp, abs_of_pos hp]; ring
              have hd_le : sg2 * d.1 r ≤ D := by
                calc sg2 * d.1 r ≤ |sg2 * d.1 r| := le_abs_self _
                  _ = |sg2| * |d.1 r| := abs_mul _ _
                  _ ≤ 1 * D := mul_le_mul habs_sg2.le hds_le (abs_nonneg _) zero_le_one
                  _ = D := one_mul D
              have h_damp_nn : 0 ≤ |(x r).2| ^ 2 / |(x r).1| := by positivity
              have halg : sg2 * (-γ * ODE.scalarSgn (x r).1 -
                  |(x r).2| * |(x r).1|⁻¹ * (x r).2 + d.1 r) =
                  γ - |(x r).2| ^ 2 / |(x r).1| + sg2 * d.1 r := by
                calc sg2 * (-γ * ODE.scalarSgn (x r).1 -
                      |(x r).2| * |(x r).1|⁻¹ * (x r).2 + d.1 r)
                    = -γ * (ODE.scalarSgn (x r).1 * sg2) -
                        |(x r).2| * (sg2 * (x r).2) * |(x r).1|⁻¹ + sg2 * d.1 r := by ring
                  _ = -γ * (-1) - |(x r).2| * |(x r).2| * |(x r).1|⁻¹ + sg2 * d.1 r := by
                        rw [hsg_prod, hsg2_x2]
                  _ = γ - |(x r).2| ^ 2 / |(x r).1| + sg2 * d.1 r := by
                        rw [div_eq_mul_inv]; ring
              rw [halg]; linarith
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
              smul_eq_mul] at h_le2
            have hs2_abs : |(x s).2| = sg2 * (x s).2 := by
              dsimp only [sg2]
              rcases lt_or_gt_of_ne hs2_0 with hn | hp
              · rw [ODE.scalarSgn_of_neg hn, abs_of_neg hn]; ring
              · rw [ODE.scalarSgn_of_pos hp, abs_of_pos hp]; ring
            rw [hTU_snd] at ha2
            have heq_s : |(x s).2| = sg2 * (∫ r in T_U..s, p₂ (v r)) := by
              rw [hs2_abs]; linear_combination sg2 * hb2 - sg2 * ha2 - sg2 * hadd2
            have hs_sub_le : s - T_U ≤ 1 := by
              have hs_le := hs.2
              have hm := min_le_right (δ / 2) (1 / 2)
              dsimp only [T_exit] at hs_le
              linarith
            nlinarith [show 0 ≤ γ + D by positivity]
      have hxTe_norm : ‖x T_exit‖ ≤ R' := by
        have hsub_u : uIcc 0 T_exit ⊆ uIcc 0 (T_exit + 1) := by
          rw [uIcc_of_le hTe_nn, uIcc_of_le hT_tot.le]; exact Set.Icc_subset_Icc_right (by linarith)
        have hv_sub := hv.mono_set hsub_u
        have hc1 := p₁.intervalIntegral_comp_comm hv_sub
        have ha1 := congrArg Prod.fst (hrep T_exit ⟨hTe_nn, by linarith⟩)
        rw [Prod.fst_add] at ha1
        change (x T_exit).1 = (x 0).1 + p₁ (∫ s in (0 : ℝ)..T_exit, v s) at ha1
        rw [← hc1] at ha1
        have h_ii1 : IntervalIntegrable (fun s ↦ p₁ (v s)) volume 0 T_exit :=
          ⟨p₁.integrable_comp hv_sub.1, p₁.integrable_comp hv_sub.2⟩
        have hlow1 : ∫ _ in 0..T_exit, -(R + (γ + D)) ≤ ∫ s in 0..T_exit, p₁ (v s) := by
          refine intervalIntegral.integral_mono_ae_restrict hTe_nn intervalIntegrable_const h_ii1 ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
              (Set.Icc_subset_Icc_right (by linarith))
              (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT_tot.le hv hrep),
            ae_restrict_of_ae_restrict_of_subset
              (Set.Icc_subset_Icc_right (by linarith))
              (hx.ae_hasDerivAt_mem hT_tot.le),
            ae_restrict_mem measurableSet_Icc] with s hvs ⟨hds, hmem⟩ hm
          obtain ⟨h1, _, _, _⟩ := mem_modifiedQCInclusion_iff.mp hmem
          have hv1 : p₁ (v s) = (x s).2 := (congrArg Prod.fst (hvs.unique hds)).trans h1
          change -(R + (γ + D)) ≤ p₁ (v s)
          rw [hv1]
          linarith [(abs_le.mp (hs2_bnd s hm)).1]
        have hhigh1 : ∫ s in 0..T_exit, p₁ (v s) ≤ ∫ _ in 0..T_exit, (R + (γ + D)) := by
          refine intervalIntegral.integral_mono_ae_restrict hTe_nn h_ii1 intervalIntegrable_const ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
              (Set.Icc_subset_Icc_right (by linarith))
              (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT_tot.le hv hrep),
            ae_restrict_of_ae_restrict_of_subset
              (Set.Icc_subset_Icc_right (by linarith))
              (hx.ae_hasDerivAt_mem hT_tot.le),
            ae_restrict_mem measurableSet_Icc] with s hvs ⟨hds, hmem⟩ hm
          obtain ⟨h1, _, _, _⟩ := mem_modifiedQCInclusion_iff.mp hmem
          have hv1 : p₁ (v s) = (x s).2 := (congrArg Prod.fst (hvs.unique hds)).trans h1
          change p₁ (v s) ≤ R + (γ + D)
          rw [hv1]
          linarith [(abs_le.mp (hs2_bnd s hm)).2]
        rw [intervalIntegral.integral_const, smul_eq_mul] at hlow1 hhigh1
        have h1_abs : |(x T_exit).1| ≤ R' := by
          rw [abs_le]
          have h01_b := abs_le.mp h01
          dsimp only [R']
          constructor <;> nlinarith [show 0 ≤ R + (γ + D) by positivity]
        have h2_abs : |(x T_exit).2| ≤ R' := by
          have := hs2_bnd T_exit (right_mem_Icc.mpr hTe_nn)
          dsimp only [R']
          nlinarith [show 0 ≤ R + (γ + D) by positivity]
        rw [Prod.norm_def]
        exact max_le h1_abs h2_abs
      have ht_shift : 2 * Real.sqrt (α₂ ‖x (0 + T_exit)‖) / c ≤ t - T_exit := by
        have hα_le : α₂ ‖x (0 + T_exit)‖ ≤ α₂ R' := by
          rw [zero_add]
          exact hα₂.1.2.2.monotoneOn (norm_nonneg _) (hR.le.trans hR_le_R') hxTe_norm
        have : T₂ ≤ t - T_exit := by linarith
        calc 2 * Real.sqrt (α₂ ‖x (0 + T_exit)‖) / c
            ≤ 2 * Real.sqrt (α₂ R') / c := by gcongr
          _ = T₂ := rfl
          _ ≤ t - T_exit := this
      have h0_shift := (hC_conv (d.2.shift hTe_nn) (hx.shift hTe_nn)
        (by rw [zero_add]; exact Or.inl hTe_C)).2
        (t - T_exit) ht_shift
      rw [sub_add_cancel] at h0_shift
      exact h0_shift

end PerturbedConvergence

end Papers.arxiv_2512_05727
