module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, Francesca Parise, "Behavioral-feedback SIR epidemic model:
   analysis and control", arXiv:2509.12257 (v1), https://arxiv.org/abs/2509.12257v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12257.FeedbackPolicy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Behavioral-Feedback SIR Optimal Control: Closed-Loop Uniqueness

Formalization of closed-loop trajectory and control uniqueness on the sub-threshold region
`belowThresholdD yBar` for the filling-the-box feedback policy `feedbackMu` from Section 4 of
Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, and Francesca Parise,
*Behavioral-feedback SIR epidemic model: analysis and control* (`arXiv:2509.12257v1`).

## Main declarations

* `controlledSol_eq_bfSirTraj_on_Icc_of_control_eq_zero`: uncontrolled agreement on `[0, T]` when
  `u = 0` on `[0, T)`.
* `controlledSol_antitone_fst`: monotonicity of the susceptible fraction along piecewise-`C¹`
  controlled solutions.
* `eq_feedbackTraj_of_closedLoop`: uniqueness of the closed-loop trajectory under `feedbackMu`.
* `eq_feedbackControl_of_closedLoop`: uniqueness of the closed-loop control under `feedbackMu`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 4 (`sec:opt`, `\eqref{feedback}`–`\eqref{eq:mu}`).
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2509_12257

private lemma exists_partition_index' {τ : ℕ → ℝ} (hτ0 : τ 0 = 0)
    (hτ_tend : Tendsto τ atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    ∃ k : ℕ, τ k ≤ t ∧ t < τ (k + 1) := by
  classical
  have hex : ∃ n : ℕ, t < τ n := by
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hτ_tend) (t + 1)
    exact ⟨N, by linarith [hN N le_rfl]⟩
  let m : ℕ := Nat.find hex
  have hm_spec : t < τ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0; rw [Nat.eq_zero_of_not_pos hm0, hτ0] at hm_spec; linarith
  exact ⟨m - 1, not_lt.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one)),
    Nat.sub_add_cancel hm_pos ▸ hm_spec⟩

/-! ### Closed-Loop Uniqueness -/

section ClosedLoopUniqueness

/-- If a piecewise-`C¹` controlled solution `sol` under `u` satisfies `u t = 0` for all
`t ∈ [0, T)`, then `sol` coincides with the uncontrolled trajectory `bfSirTraj` on `[0, T]`. -/
theorem controlledSol_eq_bfSirTraj_on_Icc_of_control_eq_zero {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) {u : ℝ → ℝ} {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol) {T : ℝ} (hT : 0 ≤ T)
    (hu0 : ∀ t ∈ Ico 0 T, u t = 0) :
    ∀ t ∈ Icc 0 T, sol t = bfSirTraj b a γ p₀ t := by
  classical
  have hp₀ : p₀ ∈ stateSetS := hsol.apply_zero ▸ hsol.mem_domain le_rfl
  rcases hT.eq_or_lt with rfl | hT_pos
  · intro t ht
    rw [le_antisymm ht.2 ht.1, hsol.apply_zero, (bfSirTraj_spec ha hγ hb_cont hp₀).apply_zero]
  · obtain ⟨h0, hcont, hmem, τ, hτ0, _, hτ_tend, hpieces⟩ := hsol
    have htail_spec := bfSirTraj_spec ha hγ hb_cont (hmem T hT)
    let sol' : ℝ → ℝ × ℝ := fun t ↦ if t ≤ T then sol t else bfSirTraj b a γ (sol T) (t - T)
    have hsol'_cont : ContinuousOn sol' (Ici 0) := Icc_union_Ici_eq hT ▸
      ((hcont.mono Icc_subset_Ici_self).congr
        fun t ht ↦ by simp only [sol', ite_eq_left ht.2]).union_of_isClosed
        ((htail_spec.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ sub_nonneg.mpr ht).congr fun t ht ↦ by
            dsimp only [Function.comp_def, Pi.sub_apply, id_eq, sol']
            rcases eq_or_lt_of_le (show T ≤ t from ht) with rfl | hgt
            · simp only [ite_eq_left le_rfl, sub_self, htail_spec.apply_zero]
            · simp only [ite_eq_right (not_le_of_gt hgt)]) isClosed_Icc isClosed_Ici
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hτ_tend) T
    let P : Finset ℝ := ((Finset.range N).image τ).filter (fun x ↦ 0 < x ∧ x < T)
    let τ' := finsetTailSeq P T
    have hτ'_mono := finsetTailSeq_strictMono (P := P) hT_pos
      fun _ hx ↦ (Finset.mem_filter.mp hx).2
    have hτ'_m1 : τ' (P.card + 1) = T := finsetTailSeq_card_add_one P T
    have hsol'_ctrl : IsPiecewiseC1ControlledSol b a γ 0 p₀ sol' := by
      refine isPiecewiseC1ControlledSol_of_hasDerivAt_pieces ha hb_cont
        (by simp only [sol', ite_eq_left hT, h0]) hsol'_cont (fun t ht ↦ by
          dsimp only [sol']; split_ifs with hle
          · exact hmem t ht
          · exact htail_spec.mem_domain (sub_nonneg.mpr (le_of_not_ge hle)))
        τ' (finsetTailSeq_zero P T) hτ'_mono (finsetTailSeq_tendsto P T)
        fun k ↦ ⟨0, continuousOn_const, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
      simp only [Pi.zero_apply, controlledBFSIRField_zero_control]
      rcases le_or_gt (k + 1) (P.card + 1) with hk_le | hk_gt
      · have ht_nn : 0 ≤ t :=
          ((finsetTailSeq_zero P T) ▸ hτ'_mono.monotone (Nat.zero_le k)).trans ht.1.le
        have ht_lt_T : t < T := ht.2.trans_le (hτ'_m1 ▸ hτ'_mono.monotone hk_le)
        obtain ⟨j, hj_le, hj_lt⟩ := exists_partition_index' hτ0 hτ_tend ht_nn
        have hj_gt : τ j < t := lt_of_le_of_ne hj_le fun hj_eq ↦ by
          have hj_pos : 0 < τ j :=
            ((finsetTailSeq_zero P T) ▸ hτ'_mono.monotone (Nat.zero_le k)).trans_lt (hj_eq ▸ ht.1)
          have hjP : τ j ∈ Set.range (P.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr
              (not_le.mp fun hle ↦ (hN j hle).not_gt (hj_eq.symm ▸ ht_lt_T)), rfl⟩,
              hj_pos, hj_eq.symm ▸ ht_lt_T⟩
          obtain ⟨i, hi_eq⟩ := hjP
          have hτ'_eq : τ' (i.1 + 1) = τ j :=
            (finsetTailSeq_succ_of_lt T i.2).trans hi_eq
          rw [← hj_eq, ← hτ'_eq] at ht
          have h1 := hτ'_mono.lt_iff_lt.mp ht.1; have h2 := hτ'_mono.lt_iff_lt.mp ht.2; omega
        have hd_sol := (hpieces j).2 t ⟨hj_gt, hj_lt⟩
        rw [hu0 t ⟨ht_nn, ht_lt_T⟩, controlledBFSIRField_zero_control] at hd_sol
        simpa only [sol', ite_eq_left ht_lt_T.le] using hd_sol.congr_of_eventuallyEq
          (by filter_upwards [Iio_mem_nhds ht_lt_T] with s hs; simp only [ite_eq_left hs.le])
      · have ht_gt_T : T < t :=
          (hτ'_m1.symm.trans_le (hτ'_mono.monotone (by omega : P.card + 1 ≤ k))).trans_lt ht.1
        have hderiv := hasDerivAt_prod_shift (h := fun s ↦ s - T) ((hasDerivAt_id' t).sub_const T)
          (htail_spec.hasDerivAt (sub_pos.mpr ht_gt_T))
        simpa only [sol', ite_eq_right (not_le_of_gt ht_gt_T)] using hderiv.congr_of_eventuallyEq
          (by filter_upwards [Ioi_mem_nhds ht_gt_T] with s hs
              simp only [ite_eq_right (not_le_of_gt hs)])
    have heq_all := eq_controlledBFSIRTraj_of_isPiecewiseC1ControlledSol ha hγ hb_pos hb_mono
      hb_cont isPiecewiseContinuousControl_zero hsol'_ctrl
    have heq_zero := controlledBFSIRTraj_const_zero ha hγ hb_pos hb_mono hb_cont hp₀
    intro t ht
    exact (show sol' t = sol t by simp only [sol', ite_eq_left ht.2]) ▸
      ((heq_all ht.1).trans (heq_zero ht.1))

private lemma le_of_hasDerivAt_nonpos_finite_exceptions {f : ℝ → ℝ} (F : Finset ℝ) :
    ∀ (n : ℕ) (a b : ℝ), a ≤ b → (F.filter (fun z ↦ a < z ∧ z < b)).card = n →
      ContinuousOn f (Icc a b) →
      (∀ t ∈ Ioo a b, t ∉ F → ∃ d ≤ (0 : ℝ), HasDerivAt f d t) → f b ≤ f a := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro a b hab hcard hf_cont hf_deriv
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact le_rfl
  · rcases n with _ | m
    · have hda : ∀ t ∈ interior (Icc a b), ∃ d ≤ (0 : ℝ), HasDerivAt f d t := fun t ht ↦ by
        rw [interior_Icc] at ht
        exact hf_deriv t ht fun htF ↦ Finset.notMem_empty t
          ((Finset.card_eq_zero.mp hcard) ▸ Finset.mem_filter.mpr ⟨htF, ht⟩)
      have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a b) hf_cont
        (fun t ht ↦ (hda t ht).choose_spec.2.differentiableAt.differentiableWithinAt)
        (C := 0) (fun t ht ↦ by obtain ⟨d, _, hd⟩ := hda t ht; rwa [hd.deriv])
        a ⟨le_rfl, hab_lt.le⟩ b ⟨hab_lt.le, le_rfl⟩ hab_lt.le
      linarith
    · let S : Finset ℝ := F.filter (fun z ↦ a < z ∧ z < b)
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by dsimp [S]; rw [hcard]; exact Nat.succ_pos m)
      let c : ℝ := S.min' hS_ne
      have hc_mem : c ∈ S := Finset.min'_mem S hS_ne
      have hc_bds : a < c ∧ c < b := (Finset.mem_filter.mp hc_mem).2
      have hS_ac : (F.filter (fun z ↦ a < z ∧ z < c)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro z hz hzb
        linarith [hzb.2, Finset.min'_le S z
          (Finset.mem_filter.mpr ⟨hz, hzb.1, hzb.2.trans hc_bds.2⟩)]
      have hle_ac := ih 0 (Nat.succ_pos m) a c hc_bds.1.le hS_ac
        (hf_cont.mono (Icc_subset_Icc_right hc_bds.2.le))
        (fun t ht htF ↦ hf_deriv t ⟨ht.1, ht.2.trans hc_bds.2⟩ htF)
      let S' : Finset ℝ := F.filter (fun z ↦ c < z ∧ z < b)
      have hS'_lt : S'.card < m + 1 := by
        have h1 := Finset.card_le_card (s := S') (t := S.erase c) fun z hz ↦ by
          obtain ⟨hzF, hcz, hzb⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_erase.mpr ⟨ne_of_gt hcz,
            Finset.mem_filter.mpr ⟨hzF, hc_bds.1.trans hcz, hzb⟩⟩
        rw [Finset.card_erase_of_mem hc_mem, show S.card = m + 1 from hcard] at h1; omega
      exact (ih S'.card hS'_lt c b hc_bds.2.le rfl (hf_cont.mono (Icc_subset_Icc_left hc_bds.1.le))
        (fun t ht htF ↦ hf_deriv t ⟨hc_bds.1.trans ht.1, ht.2⟩ htF)).trans hle_ac

private lemma antitoneOn_Icc_of_finite_exceptions {a b : ℝ} {f : ℝ → ℝ} (F : Finset ℝ)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, t ∉ F → ∃ d ≤ (0 : ℝ), HasDerivAt f d t) :
    AntitoneOn f (Icc a b) := fun x hx y hy hxy ↦
  le_of_hasDerivAt_nonpos_finite_exceptions F (F.filter (fun z ↦ x < z ∧ z < y)).card x y
    hxy rfl (hf_cont.mono (Icc_subset_Icc hx.1 hy.2)) fun t ht htF ↦
      hf_deriv t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩ htF

private lemma strict_lt_of_hasDerivAt_pos_finite_exceptions {a b : ℝ} {f : ℝ → ℝ} (F : Finset ℝ)
    (hab : a < b) (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, t ∉ F → ∃ d > (0 : ℝ), HasDerivAt f d t) : f a < f b := by
  classical
  let S : Finset ℝ := F.filter (fun z ↦ a < z ∧ z < b)
  let c : ℝ := if h : S.Nonempty then S.min' h else b
  have hc_bds : a < c ∧ c ≤ b := by
    dsimp [c]; split_ifs with hS
    · have hm := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2; exact ⟨hm.1, hm.2.le⟩
    · exact ⟨hab, le_rfl⟩
  have hda : ∀ t ∈ interior (Icc a c), ∃ d > (0 : ℝ), HasDerivAt f d t := fun t ht ↦ by
    have ht' : t ∈ Ioo a c := by rwa [interior_Icc] at ht
    refine hf_deriv t ⟨ht'.1, ht'.2.trans_le hc_bds.2⟩ fun htF ↦ ?_
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨htF, ht'.1, ht'.2.trans_le hc_bds.2⟩
    have hc_eq : c = S.min' ⟨t, htS⟩ := dite_eq_left ⟨t, htS⟩
    linarith [ht'.2, hc_eq ▸ Finset.min'_le S t htS]
  have hac := (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a c)
    (hf_cont.mono (Icc_subset_Icc_right hc_bds.2)) (f' := deriv f)
    (fun t ht ↦ by obtain ⟨_, _, hd⟩ := hda t ht; rw [hd.deriv]; exact hd.hasDerivWithinAt)
    (fun t ht ↦ by obtain ⟨d, _, hd⟩ := hda t ht; rwa [hd.deriv]))
    ⟨le_rfl, hc_bds.1.le⟩ ⟨hc_bds.1.le, le_rfl⟩ hc_bds.1
  have hcb := le_of_hasDerivAt_nonpos_finite_exceptions (f := fun t ↦ -f t) F
    (F.filter (fun z ↦ c < z ∧ z < b)).card c b hc_bds.2 rfl
    (hf_cont.mono (Icc_subset_Icc_left hc_bds.1.le)).neg fun t ht htF ↦ by
      obtain ⟨d, _, hd⟩ := hf_deriv t ⟨hc_bds.1.trans ht.1, ht.2⟩ htF
      exact ⟨-d, by linarith, hd.neg⟩
  linarith

private lemma eq_add_mul_of_hasDerivAt_finite_exceptions {a b c : ℝ} {f : ℝ → ℝ} (F : Finset ℝ)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_deriv : ∀ t ∈ Ioo a b, t ∉ F → HasDerivAt f c t) :
    ∀ t ∈ Icc a b, f t = f a + c * (t - a) := by
  have hc_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ c * s) c t := fun t ↦
    by simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  have hg₁ := antitoneOn_Icc_of_finite_exceptions (f := fun t ↦ f t - c * t) F
    (hf_cont.sub (continuousOn_const.mul continuousOn_id))
    fun t ht htF ↦ ⟨0, le_rfl, ((hf_deriv t ht htF).sub (hc_d t)).congr_deriv (by ring)⟩
  have hg₂ := antitoneOn_Icc_of_finite_exceptions (f := fun t ↦ c * t - f t) F
    ((continuousOn_const.mul continuousOn_id).sub hf_cont)
    fun t ht htF ↦ ⟨0, le_rfl, ((hc_d t).sub (hf_deriv t ht htF)).congr_deriv (by ring)⟩
  exact fun t ht ↦ by
    linarith [hg₁ ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1, hg₂ ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1]

private lemma piecewiseC1_finite_breakpoints {b : ℝ → ℝ} {a γ : ℝ} {u : ℝ → ℝ} {p₀ : ℝ × ℝ}
    {sol : ℝ → ℝ × ℝ} (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol) {T : ℝ} :
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T, t ∉ F →
      HasDerivAt sol (controlledBFSIRField b a γ (u t) (sol t)) t := by
  classical
  obtain ⟨_, _, _, τ, hτ0, _, hτ_tend, hpieces⟩ := hsol
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hτ_tend) T
  refine ⟨(Finset.range N).image τ, fun t ht htF ↦ ?_⟩
  obtain ⟨k, hk_le, hk_lt⟩ := exists_partition_index' hτ0 hτ_tend ht.1.le
  exact (hpieces k).2 t ⟨lt_of_le_of_ne hk_le fun h_eq ↦ htF (Finset.mem_image.mpr
    ⟨k, Finset.mem_range.mpr (not_le.mp fun hle ↦ (hN k hle).not_gt (h_eq ▸ ht.2)), h_eq⟩),
    hk_lt⟩

/-- Along any piecewise-`C¹` controlled solution, the susceptible fraction `t ↦ (sol t).1` is
monotonically non-increasing on `[0, ∞)`. -/
theorem controlledSol_antitone_fst {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) {u : ℝ → ℝ} (hu_mem : ∀ t ∈ Ici (0 : ℝ), u t ∈ Icc 0 1)
    {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ} (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol) :
    AntitoneOn (fun t ↦ (sol t).1) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht_le
  obtain ⟨F, hF⟩ := piecewiseC1_finite_breakpoints hsol (T := t₂)
  refine antitoneOn_Icc_of_finite_exceptions (a := t₁) (b := t₂) (f := fun s ↦ (sol s).1) F
    ((continuous_fst.comp_continuousOn hsol.continuousOn).mono fun _ hw ↦ ht₁.trans hw.1)
    (fun t ht htF ↦ ?_) ⟨le_rfl, ht_le⟩ ⟨ht_le, le_rfl⟩ ht_le
  have ht0 : 0 < t := (show 0 ≤ t₁ from ht₁).trans_lt ht.1
  have hfst : HasDerivAt (fun s ↦ (sol s).1)
      (-(1 - u t) * (b (sol t).1 / (1 + a * (sol t).2)) * (sol t).1 * (sol t).2) t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hF t ⟨ht0, ht.2⟩ htF)).congr_deriv (by dsimp; rw [controlledBFSIRField_def])
  have hm := mem_Icc_of_mem_stateSetS (hsol.mem_domain ht0.le)
  have hden : 0 < 1 + a * (sol t).2 := by linarith [mul_nonneg ha hm.2.1]
  exact ⟨_, by linarith [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hu_mem t ht0.le).2)
    (div_nonneg (hb_pos _ hm.1).le hden.le)) hm.1.1) hm.2.1], hfst⟩

private lemma shift_partition_spec {τ : ℕ → ℝ} (hτ0 : τ 0 = 0) (hτ_mono : StrictMono τ)
    (hτ_tend : Tendsto τ atTop atTop) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (k₀ : ℕ) (τ' : ℕ → ℝ), τ' 0 = 0 ∧ StrictMono τ' ∧ Tendsto τ' atTop atTop ∧
      (∀ k, MapsTo (fun s ↦ T + s)
        (Icc (τ' k) (τ' (k + 1))) (Icc (τ (k₀ + k)) (τ (k₀ + k + 1)))) ∧
      (∀ k, MapsTo (fun s ↦ T + s)
        (Ioo (τ' k) (τ' (k + 1))) (Ioo (τ (k₀ + k)) (τ (k₀ + k + 1)))) := by
  obtain ⟨k₀, hk₀_le, hk₀_lt⟩ := exists_partition_index' hτ0 hτ_tend hT
  let τ' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else τ (k₀ + k) - T
  have hτ'0 : τ' 0 = 0 := ite_eq_left rfl
  have hτ'_mono : StrictMono τ' := strictMono_nat_of_lt_succ fun k ↦ by
    rcases k with _ | j
    · simp only [τ', ↓reduceIte, Nat.add_one_ne_zero]; linarith
    · simp only [τ', Nat.succ_ne_zero, ↓reduceIte]
      linarith [hτ_mono (by omega : k₀ + (j + 1) < k₀ + (j + 1 + 1))]
  have hτ'_tend : Tendsto τ' atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hτ_tend) (B + T)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    simp only [τ', ite_eq_right (show n ≠ 0 by omega)]
    linarith [hN (k₀ + n) ((le_max_left N 1).trans hn |>.trans (Nat.le_add_left n k₀))]
  have hbounds : ∀ k : ℕ, τ (k₀ + k) ≤ T + τ' k ∧ T + τ' (k + 1) = τ (k₀ + k + 1) := fun k ↦ by
    rcases k with _ | j <;> simp [τ', hτ'0, hk₀_le, Nat.add_assoc]
  exact ⟨k₀, τ', hτ'0, hτ'_mono, hτ'_tend,
    fun k _ hs ↦ ⟨(hbounds k).1.trans (by linarith [hs.1]), (hbounds k).2 ▸ by linarith [hs.2]⟩,
    fun k _ hs ↦ ⟨(hbounds k).1.trans_lt (by linarith [hs.1]), (hbounds k).2 ▸ by linarith [hs.2]⟩⟩

private lemma shift_isPiecewiseContinuousControl {u : ℝ → ℝ} (hu : IsPiecewiseContinuousControl u)
    {T : ℝ} (hT : 0 ≤ T) : IsPiecewiseContinuousControl (fun s ↦ u (T + s)) := by
  obtain ⟨hu_mem, τ, hτ0, hτ_mono, hτ_tend, hu_pieces⟩ := hu
  obtain ⟨k₀, τ', hτ'0, hτ'_mono, hτ'_tend, hmaps_icc, hmaps_ioo⟩ :=
    shift_partition_spec hτ0 hτ_mono hτ_tend hT
  refine ⟨fun s hs ↦ hu_mem (T + s) (add_nonneg hT hs), τ', hτ'0, hτ'_mono, hτ'_tend, fun k ↦ ?_⟩
  obtain ⟨u_k, hu_k_cont, hu_k_mem, hu_k_eq⟩ := hu_pieces (k₀ + k)
  exact ⟨fun s ↦ u_k (T + s),
    hu_k_cont.comp (continuous_const.add continuous_id).continuousOn (hmaps_icc k),
    fun s hs ↦ hu_k_mem (T + s) (hmaps_icc k hs), fun s hs ↦ hu_k_eq (hmaps_ioo k hs)⟩

private lemma shift_isPiecewiseC1ControlledSol {b : ℝ → ℝ} {a γ : ℝ} {u : ℝ → ℝ} {p₀ : ℝ × ℝ}
    {sol : ℝ → ℝ × ℝ} (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol) {T : ℝ} (hT : 0 ≤ T) :
    IsPiecewiseC1ControlledSol b a γ (fun s ↦ u (T + s)) (sol T) (fun s ↦ sol (T + s)) := by
  obtain ⟨_, hcont, hmem, τ, hτ0, hτ_mono, hτ_tend, hpieces⟩ := hsol
  obtain ⟨k₀, τ', hτ'0, hτ'_mono, hτ'_tend, _, hmaps_ioo⟩ :=
    shift_partition_spec hτ0 hτ_mono hτ_tend hT
  refine ⟨by simp, hcont.comp (continuous_const.add continuous_id).continuousOn
      fun s hs ↦ add_nonneg hT hs, fun s hs ↦ hmem (T + s) (add_nonneg hT hs),
    τ', hτ'0, hτ'_mono, hτ'_tend, fun k ↦
      ⟨(hpieces (k₀ + k)).1.comp (contDiff_const.add contDiff_id).contDiffOn (hmaps_ioo k),
        fun s hs ↦ hasDerivAt_prod_shift (h := fun r ↦ T + r) ((hasDerivAt_id' s).const_add T)
          ((hpieces (k₀ + k)).2 (T + s) (hmaps_ioo k hs))⟩⟩

private lemma closedLoop_sInf_active_spec {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    {u : ℝ → ℝ} (hu : IsPiecewiseContinuousControl u) {sol : ℝ → ℝ × ℝ}
    (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol)
    (hfb : ∀ t ∈ Ici (0 : ℝ), u t = feedbackMu b a γ yBar (sol t)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ {t ∈ Ici (0 : ℝ) | (sol t).2 = yBar ∧ 1 < reproNum b a γ ((sol t).1, yBar)}) :
    let A := {t ∈ Ici (0 : ℝ) | (sol t).2 = yBar ∧ 1 < reproNum b a γ ((sol t).1, yBar)}
    let tStar := sInf A
    tStar ≤ t₀ ∧ 0 ≤ tStar ∧ (sol tStar).2 = yBar ∧ 1 < reproNum b a γ ((sol tStar).1, yBar) ∧
      sol tStar = bfSirTraj b a γ p₀ tStar := by
  let A : Set ℝ := {t ∈ Ici (0 : ℝ) | (sol t).2 = yBar ∧ 1 < reproNum b a γ ((sol t).1, yBar)}
  have hA_ne : A.Nonempty := ⟨t₀, ht₀⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ ht ↦ ht.1⟩
  let tStar : ℝ := sInf A
  have htStar_le : tStar ≤ t₀ := csInf_le hA_bdd ht₀
  have htStar_nn : 0 ≤ tStar := le_csInf hA_ne fun _ ht ↦ ht.1
  have htStar_y : (sol tStar).2 = yBar :=
    (((continuous_snd.comp_continuousOn hsol.continuousOn).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_singleton).closure_subset_iff.mpr
        (fun _ (ht : _ ∈ A) ↦ ⟨ht.1, ht.2.1⟩) (csInf_mem_closure hA_ne hA_bdd)).2
  have hR_le := (reproNum_strictMonoOn_fst ha hγ hb_pos hb_mono hyBar.1.le).monotoneOn
    (mem_Icc_of_mem_stateSetS (hsol.mem_domain ht₀.1)).1
    (mem_Icc_of_mem_stateSetS (hsol.mem_domain htStar_nn)).1
    (controlledSol_antitone_fst ha hb_pos hu.1 hsol htStar_nn ht₀.1 htStar_le)
  have hu0 : ∀ t ∈ Ico 0 tStar, u t = 0 := fun t ht ↦ by
    rw [hfb t ht.1, feedbackMu_def]
    exact ite_eq_right fun h ↦ (csInf_le hA_bdd ⟨ht.1, h⟩).not_gt ht.2
  exact ⟨htStar_le, htStar_nn, htStar_y, ht₀.2.2.trans_le hR_le,
    controlledSol_eq_bfSirTraj_on_Icc_of_control_eq_zero ha hγ hb_pos hb_mono
      hb_cont hsol htStar_nn hu0 tStar ⟨htStar_nn, le_rfl⟩⟩

private lemma eq_zero_of_closedLoop_mem_regionMinus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionMinus b a γ yBar) {u : ℝ → ℝ} (hu : IsPiecewiseContinuousControl u)
    {sol : ℝ → ℝ × ℝ} (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol)
    (hfb : ∀ t ∈ Ici (0 : ℝ), u t = feedbackMu b a γ yBar (sol t)) :
    ∀ t ∈ Ici (0 : ℝ), u t = 0 := by
  intro t ht; by_contra hne
  have htA : t ∈
      {r ∈ Ici (0 : ℝ) | (sol r).2 = yBar ∧ 1 < reproNum b a γ ((sol r).1, yBar)} := by
    rw [hfb t ht, feedbackMu_def] at hne
    by_contra hnot; exact hne (ite_eq_right fun h ↦ hnot ⟨ht, h⟩)
  obtain ⟨_, htStar_nn, htStar_y, hRStar, heq⟩ := closedLoop_sInf_active_spec ha hγ hb_pos hb_mono
    hb_diff.continuousOn hyBar hu hsol hfb htA
  have hmem_minus := heq ▸ regionMinus_invariant ha hγ hb_pos hb_mono hb_diff hp₀
    (bfSirTraj_spec ha hγ hb_diff.continuousOn hp₀.1.1) _ htStar_nn
  have hmu0 := feedbackMu_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hmem_minus
  rw [feedbackMu_def, ite_eq_left ⟨htStar_y, hRStar⟩] at hmu0
  linarith [(rho_pos_iff (zero_lt_one.trans hRStar)).mpr hRStar]

private lemma closedLoop_phase2_eq {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) {u : ℝ → ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol)
    (hD : ∀ t ∈ Ici (0 : ℝ), sol t ∈ belowThresholdD yBar)
    (hfb : ∀ t ∈ Ici (0 : ℝ), u t = feedbackMu b a γ yBar (sol t))
    (hsol_t1 : sol (firstHitTime b a γ yBar p₀) = (hitSusceptible b a γ yBar p₀, yBar)) :
    ∀ t ∈ Icc (firstHitTime b a γ yBar p₀) (feedbackExitTime b a γ yBar p₀),
      sol t =
        (hitSusceptible b a γ yBar p₀ - γ * yBar * (t - firstHitTime b a γ yBar p₀), yBar) := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp₀
  let t₁ := firstHitTime b a γ yBar p₀; let x₁ := hitSusceptible b a γ yBar p₀
  let t₂ := feedbackExitTime b a γ yBar p₀
  have ht1_nn : 0 ≤ t₁ := (firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp₀).1
  let target : ℝ → ℝ × ℝ := fun t ↦ (x₁ - γ * yBar * (t - t₁), yBar)
  let K : Set ℝ := {t ∈ Icc t₁ t₂ | sol t ≠ target t}
  by_contra hnot; push Not at hnot
  obtain ⟨t_bad, ht_bad_mem, ht_bad_ne⟩ := hnot
  have hK_ne : K.Nonempty := ⟨t_bad, ht_bad_mem, ht_bad_ne⟩
  have hK_bdd : BddBelow K := ⟨t₁, fun _ (ht : _ ∈ K) ↦ ht.1.1⟩
  let t₀ : ℝ := sInf K
  have ht₀_ge : t₁ ≤ t₀ := le_csInf hK_ne fun _ (ht : _ ∈ K) ↦ ht.1.1
  have ht₀_le : t₀ ≤ t₂ := (csInf_le hK_bdd ⟨ht_bad_mem, ht_bad_ne⟩).trans ht_bad_mem.2
  have ht₀_nn : 0 ≤ t₀ := ht1_nn.trans ht₀_ge
  have hsol_t₀ : sol t₀ = target t₀ := by
    rcases ht₀_ge.eq_or_lt with ht₀_eq | ht1_lt₀
    · rw [← ht₀_eq, hsol_t1]; simp [target, x₁]
    · have _ : (𝓝[Ico t₁ t₀] t₀).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht1_lt₀.ne]; exact ⟨ht1_lt₀.le, le_rfl⟩
      have heq_before : sol =ᶠ[𝓝[Ico t₁ t₀] t₀] target := eventually_nhdsWithin_of_forall
        fun t ht ↦ by_contra fun hne ↦
          (csInf_le hK_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_le⟩, hne⟩).not_gt ht.2
      exact tendsto_nhds_unique (((hsol.continuousOn t₀ ht₀_nn).tendsto.mono_left
        (nhdsWithin_mono t₀ fun _ (ht : _ ∈ Ico t₁ t₀) ↦ ht1_nn.trans ht.1)).congr' heq_before)
        (((continuous_const.sub (continuous_const.mul
          (continuous_id.sub continuous_const))).prodMk
            continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have ht₀_lt : t₀ < t₂ := lt_of_le_of_ne ht₀_le fun heq ↦ by
    obtain ⟨tK, htK_mem, htK_ne⟩ := hK_ne
    have htK_eq : tK = t₀ := le_antisymm (heq.symm ▸ htK_mem.2) (csInf_le hK_bdd ⟨htK_mem, htK_ne⟩)
    exact htK_ne (htK_eq.symm ▸ hsol_t₀)
  have hm₀ := feedbackTraj_phase2_mem_Ioc hγ hyBar ⟨ht₀_ge, ht₀_lt⟩
  have hx₀_gt : xBar b a γ yBar < (sol t₀).1 := by rw [hsol_t₀]; exact hm₀.1
  have hy₀_pos : 0 < (sol t₀).2 := by rw [hsol_t₀]; exact hyBar.1
  have hR₀ : 1 < reproNum b a γ (sol t₀) := by
    have hx₀_icc : (sol t₀).1 ∈ Icc (0 : ℝ) 1 := by
      rw [hsol_t₀]
      exact ⟨(hxBar_ioo.1.trans hm₀.1).le, hm₀.2.trans (hioc.2.trans (by linarith [hyBar.1]))⟩
    rw [show sol t₀ = ((sol t₀).1, yBar) from Prod.ext rfl (by rw [hsol_t₀])]
    exact (one_lt_reproNum_iff_xBar_lt ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
      hx₀_icc).mpr hx₀_gt
  have hev_cond : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] t₀,
      xBar b a γ yBar < (sol t).1 ∧ 0 < (sol t).2 ∧ 1 < reproNum b a γ (sol t) :=
    ((continuous_fst.continuousAt.comp_continuousWithinAt (hsol.continuousOn t₀ ht₀_nn)).eventually
      (Ioi_mem_nhds hx₀_gt)).and
      (((continuous_snd.continuousAt.comp_continuousWithinAt
        (hsol.continuousOn t₀ ht₀_nn)).eventually (Ioi_mem_nhds hy₀_pos)).and
        ((((continuousOn_reproNum ha hγ hb_diff.continuousOn).comp hsol.continuousOn
          fun _ ht ↦ hsol.mem_domain ht) t₀ ht₀_nn).eventually (Ioi_mem_nhds hR₀)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_cond
  obtain ⟨ε, hε_pos, hε_ball⟩ := hev_cond
  let δ : ℝ := min (ε / 2) (t₂ - t₀)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (sub_pos.mpr ht₀_lt)
  have hcond_on : ∀ t ∈ Icc t₀ (t₀ + δ),
      xBar b a γ yBar < (sol t).1 ∧ 0 < (sol t).2 ∧ 1 < reproNum b a γ (sol t) := fun t ht ↦
    hε_ball (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (sub_le_iff_le_add'.mpr ht.2).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hε_pos))) (ht₀_nn.trans ht.1)
  have hy_eq_on : ∀ s ∈ Icc t₀ (t₀ + δ), (sol s).2 = yBar := fun s hs ↦ by
    by_contra hne
    have hs_lt : (sol s).2 < yBar := lt_of_le_of_ne (hD s (ht₀_nn.trans hs.1)).2 hne
    have hs_gt : t₀ < s := lt_of_le_of_ne hs.1 fun heq ↦ hne (heq ▸ (by rw [hsol_t₀]))
    let S₀ : Set ℝ := {r ∈ Icc t₀ s | (sol r).2 = yBar}
    have hS₀_closed : IsClosed S₀ := ((continuous_snd.comp_continuousOn hsol.continuousOn).mono
      fun _ (hw : _ ∈ Icc t₀ s) ↦ ht₀_nn.trans hw.1).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    let r₀ : ℝ := sSup S₀
    have hr₀_mem : r₀ ∈ S₀ := hS₀_closed.csSup_mem ⟨t₀, ⟨le_rfl, hs_gt.le⟩, by rw [hsol_t₀]⟩
      ⟨s, fun _ (hr : _ ∈ S₀) ↦ hr.1.2⟩
    have hu0_rs : ∀ r ∈ Ioc r₀ s, u r = 0 := fun r hr ↦ by
      rw [hfb r (ht₀_nn.trans (hr₀_mem.1.1.trans hr.1.le))]
      exact feedbackMu_eq_zero_of_snd_ne fun hyr ↦ (le_csSup
        ⟨s, fun _ (w : _ ∈ S₀) ↦ w.1.2⟩ ⟨⟨hr₀_mem.1.1.trans hr.1.le, hr.2⟩, hyr⟩).not_gt hr.1
    obtain ⟨F, hF⟩ := piecewiseC1_finite_breakpoints hsol (T := s)
    have hlt_y := strict_lt_of_hasDerivAt_pos_finite_exceptions (a := r₀) (b := s)
      (f := fun r ↦ (sol r).2) F (lt_of_le_of_ne hr₀_mem.1.2 fun heq ↦ hne (heq ▸ hr₀_mem.2))
      ((continuous_snd.comp_continuousOn hsol.continuousOn).mono
        fun _ (hw : _ ∈ Icc r₀ s) ↦ (ht₀_nn.trans hr₀_mem.1.1).trans hw.1)
      fun r hr hrF ↦ by
        have hr_pos : 0 < r := (ht₀_nn.trans hr₀_mem.1.1).trans_lt hr.1
        have hcond := hcond_on r ⟨hr₀_mem.1.1.trans hr.1.le, hr.2.le.trans hs.2⟩
        have hy_d :
            HasDerivAt (fun w ↦ (sol w).2) ((reproNum b a γ (sol r) - 1) * γ * (sol r).2) r :=
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
            (hF r ⟨hr_pos, hr.2⟩ hrF)).congr_deriv (by
              dsimp; rw [controlledBFSIRField_def, hu0_rs r ⟨hr.1, hr.2.le⟩, sub_zero]
              simp only [one_mul]; simpa only [bfSirField_def] using
                bfSirField_snd_eq_reproNum (b := b) ha hγ hcond.2.1.le (p := sol r))
        exact ⟨_, mul_pos (mul_pos (sub_pos.mpr hcond.2.2) hγ) hcond.2.1, hy_d⟩
    rw [hr₀_mem.2] at hlt_y; exact absurd hlt_y hs_lt.not_gt
  obtain ⟨F, hF⟩ := piecewiseC1_finite_breakpoints hsol (T := t₀ + δ)
  have hfst_eq_on : ∀ t ∈ Icc t₀ (t₀ + δ), (sol t).1 = (sol t₀).1 + -(γ * yBar) * (t - t₀) := by
    refine eq_add_mul_of_hasDerivAt_finite_exceptions F
      ((continuous_fst.comp_continuousOn hsol.continuousOn).mono fun _ (hw : _ ∈ Icc t₀ (t₀ + δ)) ↦
        ht₀_nn.trans hw.1) fun t ht htF ↦ ?_
    have ht_icc := Ioo_subset_Icc_self ht; have ht_pos : 0 < t := ht₀_nn.trans_lt ht.1
    have hy_t : (sol t).2 = yBar := hy_eq_on t ht_icc
    have heq_mk : ((sol t).1, yBar) = sol t := Prod.ext rfl hy_t.symm
    have hR_t : 1 < reproNum b a γ ((sol t).1, yBar) := heq_mk ▸ (hcond_on t ht_icc).2.2
    have hu_t : u t = rho b a γ ((sol t).1, yBar) := by
      rw [hfb t ht_pos.le, feedbackMu_def, ite_eq_left ⟨hy_t, hR_t⟩]
    have hfield_fst := congrArg Prod.fst (controlledBFSIRField_rho_eq ha hγ hyBar.1.le
      (p := ((sol t).1, yBar)) (zero_lt_one.trans hR_t).ne')
    rw [← hu_t] at hfield_fst
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hF t ⟨ht_pos, ht.2⟩ htF)).congr_deriv
        (by simpa only [Function.comp_def, heq_mk, ContinuousLinearMap.coe_fst'] using hfield_fst)
  obtain ⟨t', ht'K, ht'_lt⟩ := exists_lt_of_csInf_lt hK_ne (lt_add_of_pos_right t₀ hδ_pos)
  refine ht'K.2 (Prod.ext ?_ (hy_eq_on t' ⟨csInf_le hK_bdd ht'K, ht'_lt.le⟩))
  rw [hfst_eq_on t' ⟨csInf_le hK_bdd ht'K, ht'_lt.le⟩, hsol_t₀]; dsimp [target]; ring

/-- Closed-loop uniqueness for the trajectory: any piecewise-`C¹` controlled solution `sol` under
a piecewise continuous control `u` staying in `belowThresholdD yBar` and satisfying the feedback law
`u t = feedbackMu b a γ yBar (sol t)` coincides with `feedbackTraj b a γ yBar p₀` on `[0, ∞)`. -/
theorem eq_feedbackTraj_of_closedLoop {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ belowThresholdD yBar) {u : ℝ → ℝ} (hu : IsPiecewiseContinuousControl u)
    {sol : ℝ → ℝ × ℝ} (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol)
    (hD : ∀ t ∈ Ici (0 : ℝ), sol t ∈ belowThresholdD yBar)
    (hfb : ∀ t ∈ Ici (0 : ℝ), u t = feedbackMu b a γ yBar (sol t)) :
    EqOn sol (feedbackTraj b a γ yBar p₀) (Ici 0) := by
  have hb_cont := hb_diff.continuousOn
  rcases (regionMinus_union_regionPlus b a γ yBar).symm.subset hp₀ with hp₀_minus | hp₀_plus
  · have hu0 := eq_zero_of_closedLoop_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hp₀_minus
      hu hsol hfb
    intro t ht; rw [feedbackTraj_of_not_mem_regionPlus
      (disjoint_left.mp (disjoint_regionMinus_regionPlus b a γ yBar) hp₀_minus)]
    exact controlledSol_eq_bfSirTraj_on_Icc_of_control_eq_zero ha hγ hb_pos hb_mono hb_cont hsol ht
      (fun s hs ↦ hu0 s hs.1) t ⟨ht, le_rfl⟩
  · have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus
    have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
    let t₁ := firstHitTime b a γ yBar p₀; let t₂ := feedbackExitTime b a γ yBar p₀
    have hspec := firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp₀_plus
    have ht1_nn : 0 ≤ t₁ := hspec.1
    have ht12 := firstHitTime_lt_feedbackExitTime ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus
    have hu0_1 : ∀ t ∈ Ico 0 t₁, u t = 0 := fun t ht ↦ by
      by_contra hne
      have htA : t ∈ {r ∈ Ici (0 : ℝ) |
          (sol r).2 = yBar ∧ 1 < reproNum b a γ ((sol r).1, yBar)} := by
        rw [hfb t ht.1, feedbackMu_def] at hne
        by_contra hnot; exact hne (ite_eq_right fun h ↦ hnot ⟨ht.1, h⟩)
      obtain ⟨htStar_le, htStar_nn, htStar_y, _, heq⟩ :=
        closedLoop_sInf_active_spec ha hγ hb_pos hb_mono hb_cont hyBar hu hsol hfb htA
      have hy_lt := hspec.2.2.2.1 _ ⟨htStar_nn, htStar_le.trans_lt ht.2⟩
      rw [← heq, htStar_y] at hy_lt; exact lt_irrefl yBar hy_lt
    have hphase1 := controlledSol_eq_bfSirTraj_on_Icc_of_control_eq_zero ha hγ hb_pos hb_mono
      hb_cont hsol ht1_nn hu0_1
    have hsol_t1 : sol t₁ = (hitSusceptible b a γ yBar p₀, yBar) :=
      (hphase1 t₁ ⟨ht1_nn, le_rfl⟩).trans
        (Prod.ext (hitSusceptible_def b a γ yBar p₀).symm hspec.2.2.1)
    have hphase2 := closedLoop_phase2_eq ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus hsol hD hfb
      hsol_t1
    have hsol_t2 : sol t₂ = (xBar b a γ yBar, yBar) := by
      rw [hphase2 t₂ ⟨ht12.le, le_rfl⟩, hitSusceptible_sub_exit_eq_xBar hγ hyBar p₀]
    have ht2_nn : 0 ≤ t₂ := ht1_nn.trans ht12.le
    let solShift : ℝ → ℝ × ℝ := fun s ↦ sol (t₂ + s)
    have hsolShift : IsPiecewiseC1ControlledSol b a γ (fun s ↦ u (t₂ + s))
        (xBar b a γ yBar, yBar) solShift := by
      simpa only [hsol_t2] using shift_isPiecewiseC1ControlledSol hsol ht2_nn
    have huShift0 := eq_zero_of_closedLoop_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar
      ((mk_yBar_mem_regionMinus_iff ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mpr
        ⟨hxBar_ioo.1.le, le_rfl⟩) (shift_isPiecewiseContinuousControl hu ht2_nn) hsolShift
      fun s hs ↦ hfb (t₂ + s) (add_nonneg ht2_nn hs)
    intro t ht; rw [feedbackTraj_of_mem_regionPlus hp₀_plus]
    split_ifs with h1 h2
    · exact hphase1 t ⟨ht, h1⟩
    · exact hphase2 t ⟨le_of_not_ge h1, h2⟩
    · have hs_nn : 0 ≤ t - t₂ := sub_nonneg.mpr (le_of_not_ge h2)
      simpa only [solShift, add_sub_cancel] using
        controlledSol_eq_bfSirTraj_on_Icc_of_control_eq_zero ha hγ hb_pos hb_mono hb_cont
          hsolShift hs_nn (fun r hr ↦ huShift0 r hr.1) (t - t₂) ⟨hs_nn, le_rfl⟩

/-- Closed-loop uniqueness for the control: any admissible feedback control satisfying
`u t = feedbackMu b a γ yBar (sol t)` on `[0, ∞)` coincides with `feedbackControl b a γ yBar p₀`
on `[0, ∞)`. -/
theorem eq_feedbackControl_of_closedLoop {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ belowThresholdD yBar) {u : ℝ → ℝ} (hu : IsPiecewiseContinuousControl u)
    {sol : ℝ → ℝ × ℝ} (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol)
    (hD : ∀ t ∈ Ici (0 : ℝ), sol t ∈ belowThresholdD yBar)
    (hfb : ∀ t ∈ Ici (0 : ℝ), u t = feedbackMu b a γ yBar (sol t)) :
    EqOn u (feedbackControl b a γ yBar p₀) (Ici 0) := fun t ht ↦ by
  rw [hfb t ht, eq_feedbackTraj_of_closedLoop ha hγ hb_pos hb_mono hb_diff hyBar hp₀ hu hsol hD
    hfb ht, feedbackControl_eq_feedbackMu]

end ClosedLoopUniqueness

end Papers.arxiv_2509_12257

