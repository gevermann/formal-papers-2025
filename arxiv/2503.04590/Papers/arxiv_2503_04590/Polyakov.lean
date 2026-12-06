module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, Le Thi Thanh Hai, "Global
   Finite-time and Global Fixed-time stable Dynamical Systems for solving Inverse Quasi-variational
   inequality problems", arXiv:2503.04590v1, https://arxiv.org/abs/2503.04590.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04590.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Polyakov's Lyapunov Criterion for Fixed-Time Stability (`arXiv:2503.04590`, Section 4.1)

Formalization of Theorem 4.1 (lines 530–550 of `main.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- `polyakov_isFixedTimeStable`: general bi-power Lyapunov dissipation
  `V'(u)(T(u)) ≤ -(s₁ V(u)^{p₁} + s₂ V(u)^{p₂})^{p₃}` (`p₁ p₃ < 1 < p₂ p₃`) yielding global
  fixed-time stability with uniform settling-time bound
  `1 / (s₁^{p₃}(1 - p₁ p₃)) + 1 / (s₂^{p₃}(p₂ p₃ - 1))`.
- `polyakov_isFixedTimeStable_trig`: trigonometric specialization `p₁ = 1 - 1/(2ν)`,
  `p₂ = 1 + 1/(2ν)` (`ν > 1`), `p₃ = 1` yielding settling-time bound `π ν / √(s₁ s₂)`.
-/

public section

open Filter Function Metric Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2503_04590

/-! ### Polyakov's Lyapunov Condition for Fixed-Time Stability (Theorem 4.1) -/

section PolyakovTheorem41

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma antitoneOn_lyapunov_comp {T : H → H} {uStar : H} {V : H → ℝ} {V' : H → H →L[ℝ] ℝ}
    {u₀ : H} {u : ℝ → H}
    (hV_cont : Continuous V) (hV_zero : V uStar = 0) (hV_pos : ∀ z, z ≠ uStar → 0 < V z)
    (hV_deriv : ∀ z, z ≠ uStar → HasFDerivAt V (V' z) z ∧ V' z (T z) ≤ 0)
    (hu : ODE.IsGlobalForwardODESol T Set.univ u₀ u) :
    AntitoneOn (fun t ↦ V (u t)) (Ici 0) := by
  let v : ℝ → ℝ := fun t ↦ V (u t)
  have hv_cont : ContinuousOn v (Ici 0) := hV_cont.comp_continuousOn hu.continuousOn
  have hv_nn : ∀ t ≥ (0 : ℝ), 0 ≤ v t := fun t _ ↦ by
    rcases eq_or_ne (u t) uStar with heq | hne
    · simp [v, heq, hV_zero]
    · exact (hV_pos (u t) hne).le
  refine Real.antitoneOn_of_lowerLeftDini_nonpos_off_countable (convex_Ici 0) hv_cont
    (countable_singleton 0) fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
  rcases eq_or_ne (u t) uStar with heq | hne
  · have hmin : IsLocalMin v t := by
      filter_upwards [Ici_mem_nhds ht_pos] with s hs
      simpa [v, heq, hV_zero] using hv_nn s hs
    exact (Real.lowerLeftDini_le_upperLeftDini v t).trans hmin.upperLeftDini_nonpos
  · obtain ⟨hVf, hle⟩ := hV_deriv (u t) hne
    have hvd : HasDerivAt v (V' (u t) (T (u t))) t :=
      hVf.comp_hasDerivAt t (hu.hasDerivAt ht_pos)
    rw [(Real.hasDerivWithinAt_Iio_iff_dini.mp hvd.hasDerivWithinAt).2]
    exact EReal.coe_le_coe_iff.mpr hle

private lemma isLyapunovStableOn_of_antitone_lyapunov [ProperSpace H] {T : H → H} {uStar : H}
    {V : H → ℝ} (hV_cont : Continuous V) (hV_zero : V uStar = 0)
    (hV_pos : ∀ z, z ≠ uStar → 0 < V z)
    (hV_rad : IsRadiallyUnbounded (fun x ↦ V (uStar + x)))
    (hanti : ∀ u₀ : H, ∀ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u →
      AntitoneOn (fun t ↦ V (u t)) (Ici 0)) :
    ODE.IsLyapunovStableOn T Set.univ uStar := by
  rw [ODE.isLyapunovStableOn_iff]
  intro ε hε
  rcases subsingleton_or_nontrivial H with _ | _
  · exact ⟨1, zero_lt_one, fun _ _ _ u _ t _ ↦ by simpa [Subsingleton.elim (u t) uStar] using hε⟩
  · obtain ⟨e, he⟩ := (NormedSpace.sphere_nonempty (x := (0 : H)) (r := ε)).mpr hε.le
    have he_norm : ‖e‖ = ε := by simpa [mem_sphere_zero_iff_norm] using he
    let zε : H := uStar + e
    have hzε_norm : ‖zε - uStar‖ = ε := by simp [zε, he_norm]
    obtain ⟨r, _, hr⟩ := hV_rad (V zε)
    let K : Set H := closedBall uStar (max ε r) \ ball uStar ε
    have hzε_mem : zε ∈ K := by simp [K, dist_eq_norm, hzε_norm]
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      ((isCompact_closedBall uStar (max ε r)).diff isOpen_ball).exists_isMinOn
        ⟨zε, hzε_mem⟩ hV_cont.continuousOn
    have hm_pos : 0 < V z₀ := hV_pos z₀ fun h0 ↦ by simp [h0, hε] at hz₀_mem
    have hcoercive : ∀ z : H, ε ≤ ‖z - uStar‖ → V z₀ ≤ V z := fun z hz ↦
      (le_or_gt ‖z - uStar‖ (max ε r)).elim
        (fun hle ↦ hz₀_min ⟨by simpa [mem_closedBall, dist_eq_norm] using hle,
          by simpa [mem_ball, dist_eq_norm] using hz⟩)
        fun hgt ↦ (hz₀_min hzε_mem).trans <| by
          have := hr (z - uStar) ((le_max_right ε r).trans hgt.le)
          simpa [add_sub_cancel] using this
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
      (hV_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by rwa [hV_zero])))
    refine ⟨δ, hδ_pos, fun u₀ _ hu₀ u hu t ht ↦ ?_⟩
    have hle_V0 : V (u t) ≤ V u₀ := by
      have h := hanti u₀ u hu (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      simpa only [hu.apply_zero] using h
    have hVt_lt : V (u t) < V z₀ := hle_V0.trans_lt (hball hu₀)
    rw [dist_eq_norm]
    by_contra hnot
    exact not_le_of_gt hVt_lt (hcoercive (u t) (not_lt.mp hnot))

private lemma exists_settlingTime_of_vanish_after {T : H → H} {uStar : H} {V : H → ℝ}
    {u₀ : H} {u : ℝ → H} {Tmax : ℝ}
    (hV_zero : V uStar = 0) (hV_pos : ∀ z, z ≠ uStar → 0 < V z)
    (hanti : AntitoneOn (fun t ↦ V (u t)) (Ici 0))
    (hu : ODE.IsGlobalForwardODESol T Set.univ u₀ u) (hu₀ : u₀ ≠ uStar)
    (hTmax_pos : 0 < Tmax) (hvanish : ∀ t ≥ Tmax, u t = uStar) :
    ∃ τ > (0 : ℝ), (∀ t ∈ Set.Ico 0 τ, u t ≠ uStar) ∧
      Tendsto u (𝓝 τ) (𝓝 uStar) ∧ ∀ t ≥ τ, u t = uStar := by
  let S : Set ℝ := Ici 0 ∩ u ⁻¹' {uStar}
  have hS_closed : IsClosed S :=
    hu.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hS_ne : S.Nonempty := ⟨Tmax, hTmax_pos.le, hvanish Tmax le_rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  let τ : ℝ := sInf S
  have hτ_mem : τ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hτ_ne : τ ≠ 0 := fun h0 ↦ hu₀ (hu.apply_zero.symm.trans (h0 ▸ hτ_mem.2))
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1 (Ne.symm hτ_ne)
  refine ⟨τ, hτ_pos, fun t ht hEq ↦ not_le_of_gt ht.2 (csInf_le hS_bdd ⟨ht.1, hEq⟩), ?_, ?_⟩
  · have hcont_at : ContinuousAt u τ := hu.continuousOn.continuousAt (Ici_mem_nhds hτ_pos)
    simpa only [show u τ = uStar from hτ_mem.2] using hcont_at.tendsto
  · intro t ht
    by_contra hne
    have hV_pos_t : 0 < V (u t) := hV_pos (u t) hne
    have hle : V (u t) ≤ V (u τ) :=
      hanti (mem_Ici.mpr hτ_mem.1) (mem_Ici.mpr (hτ_mem.1.trans ht)) ht
    rw [show u τ = uStar from hτ_mem.2, hV_zero] at hle
    linarith

private lemma scalar_phase1_le_one {c₂ q₂ : ℝ} {v : ℝ → ℝ}
    (hc₂ : 0 < c₂) (hq₂ : 1 < q₂)
    (hv_cont : ContinuousOn v (Ici 0)) (hv_anti : AntitoneOn v (Ici 0))
    (hv_deriv : ∀ t > 0, 0 < v t → ∃ d, HasDerivAt v d t ∧ d ≤ -c₂ * (v t) ^ q₂) :
    v (1 / (c₂ * (q₂ - 1))) ≤ 1 := by
  let T₂ : ℝ := 1 / (c₂ * (q₂ - 1))
  have hq₂_sub : 0 < q₂ - 1 := sub_pos.mpr hq₂
  have hT₂_pos : 0 < T₂ := div_pos zero_lt_one (mul_pos hc₂ hq₂_sub)
  by_contra hgt
  push Not at hgt
  have hvs_gt : ∀ s ∈ Icc 0 T₂, 1 < v s := fun s hs ↦
    hgt.trans_le (hv_anti (mem_Ici.mpr hs.1) (mem_Ici.mpr hT₂_pos.le) hs.2)
  have hvs_pos : ∀ s ∈ Icc 0 T₂, 0 < v s := fun s hs ↦ zero_lt_one.trans (hvs_gt s hs)
  let g : ℝ → ℝ := fun s ↦ s - (1 / (c₂ * (q₂ - 1))) * (v s) ^ (1 - q₂)
  have hg_cont : ContinuousOn g (Icc 0 T₂) :=
    continuousOn_id.sub (continuousOn_const.mul
      ((hv_cont.mono Icc_subset_Ici_self).rpow_const fun s hs ↦ Or.inl (hvs_pos s hs).ne'))
  have hg_anti : AntitoneOn g (Icc 0 T₂) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc 0 T₂) hg_cont
      (countable_singleton 0) fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_le_of_ne hs.1.1 (Ne.symm hs.2)
        have hys : 0 < v s := hvs_pos s hs.1
        obtain ⟨d, hd, hdle⟩ := hv_deriv s hs_pos hys
        have hp_eq : 1 - q₂ - 1 = -q₂ := by ring
        have hpow_d : HasDerivAt (fun y ↦ (v y) ^ (1 - q₂))
            ((1 - q₂) * (v s) ^ (1 - q₂ - 1) * d) s :=
          (hd.rpow_const (p := 1 - q₂) (Or.inl hys.ne')).congr_deriv (by ring)
        have hgd : HasDerivAt g
            (1 - (1 / (c₂ * (q₂ - 1))) * ((1 - q₂) * (v s) ^ (-q₂) * d)) s := by
          rw [← hp_eq]
          exact (hasDerivAt_id s).sub (hpow_d.const_mul (1 / (c₂ * (q₂ - 1))))
        have hpow_pos : 0 < (v s) ^ (1 - q₂ - 1) := Real.rpow_pos_of_pos hys _
        have hp_neg : 1 - q₂ < 0 := by linarith
        have hcoeff_neg : (1 / (c₂ * (q₂ - 1))) * ((1 - q₂) * (v s) ^ (1 - q₂ - 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one (mul_pos hc₂ hq₂_sub).le)
            (mul_nonpos_of_nonpos_of_nonneg hp_neg.le hpow_pos.le)
        have hprod_ge : 1 ≤ (1 / (c₂ * (q₂ - 1))) * ((1 - q₂) * (v s) ^ (-q₂) * d) := by
          have hmul := mul_le_mul_of_nonpos_left hdle hcoeff_neg
          rw [hp_eq] at hmul
          have hrpow1 : (v s) ^ (-q₂) * (v s) ^ q₂ = 1 := by
            rw [← Real.rpow_add hys, neg_add_cancel, Real.rpow_zero]
          have hcancel : (1 / (c₂ * (q₂ - 1))) * ((1 - q₂) * (v s) ^ (-q₂)) * (-c₂ * (v s) ^ q₂) =
              (v s) ^ (-q₂) * (v s) ^ q₂ := by
            field_simp [hc₂.ne', hq₂_sub.ne']; ring
          linarith
        rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hgd.hasDerivWithinAt).2]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hg_le : g T₂ ≤ g 0 := hg_anti ⟨le_rfl, hT₂_pos.le⟩ ⟨hT₂_pos.le, le_rfl⟩ hT₂_pos.le
  have hrpow_lt : (v T₂) ^ (1 - q₂) < 1 := by
    have h1 : (v T₂) ^ (1 - q₂) < (1 : ℝ) ^ (1 - q₂) :=
      Real.rpow_lt_rpow_of_neg zero_lt_one hgt (by linarith)
    simpa [Real.one_rpow] using h1
  have hT₂_lt : 0 < g T₂ := by
    dsimp only [g, T₂]
    have : (1 / (c₂ * (q₂ - 1))) * (v T₂) ^ (1 - q₂) < (1 / (c₂ * (q₂ - 1))) * 1 :=
      mul_lt_mul_of_pos_left hrpow_lt hT₂_pos
    linarith
  have hg0_neg : g 0 < 0 := by
    dsimp only [g, T₂]
    have : 0 < (1 / (c₂ * (q₂ - 1))) * (v 0) ^ (1 - q₂) :=
      mul_pos hT₂_pos (Real.rpow_pos_of_pos (hvs_pos 0 ⟨le_rfl, hT₂_pos.le⟩) _)
    linarith
  linarith

private lemma scalar_phase2_eq_zero {c₁ q₁ T₂ : ℝ} {v : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hq₁ : q₁ < 1) (hT₂ : 0 ≤ T₂) (hv_T₂ : v T₂ ≤ 1)
    (hv_cont : ContinuousOn v (Ici 0)) (hv_nn : ∀ t ≥ 0, 0 ≤ v t) (hv_anti : AntitoneOn v (Ici 0))
    (hv_deriv : ∀ t > 0, 0 < v t → ∃ d, HasDerivAt v d t ∧ d ≤ -c₁ * (v t) ^ q₁) :
    v (T₂ + 1 / (c₁ * (1 - q₁))) = 0 := by
  let T₁ : ℝ := 1 / (c₁ * (1 - q₁))
  have hq₁_sub : 0 < 1 - q₁ := sub_pos.mpr hq₁
  have hT₁_pos : 0 < T₁ := div_pos zero_lt_one (mul_pos hc₁ hq₁_sub)
  by_contra hne
  have hpos_end : 0 < v (T₂ + T₁) :=
    lt_of_le_of_ne (hv_nn (T₂ + T₁) (by linarith)) (Ne.symm hne)
  have hvs_pos : ∀ s ∈ Icc T₂ (T₂ + T₁), 0 < v s := fun s hs ↦
    hpos_end.trans_le (hv_anti (mem_Ici.mpr (hT₂.trans hs.1))
      (mem_Ici.mpr (by linarith)) hs.2)
  let g : ℝ → ℝ := fun s ↦ s + (1 / (c₁ * (1 - q₁))) * (v s) ^ (1 - q₁)
  have hsub_ici : Icc T₂ (T₂ + T₁) ⊆ Ici (0 : ℝ) := fun _ hs ↦ hT₂.trans hs.1
  have hg_cont : ContinuousOn g (Icc T₂ (T₂ + T₁)) :=
    continuousOn_id.add (continuousOn_const.mul
      ((hv_cont.mono hsub_ici).rpow_const fun s hs ↦ Or.inl (hvs_pos s hs).ne'))
  have hg_anti : AntitoneOn g (Icc T₂ (T₂ + T₁)) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc T₂ (T₂ + T₁)) hg_cont
      (countable_singleton T₂) fun s hs ↦ by
        have hs_gt : T₂ < s := lt_of_le_of_ne hs.1.1 (Ne.symm hs.2)
        have hys : 0 < v s := hvs_pos s hs.1
        obtain ⟨d, hd, hdle⟩ := hv_deriv s (hT₂.trans_lt hs_gt) hys
        have hp_eq : 1 - q₁ - 1 = -q₁ := by ring
        have hpow_d : HasDerivAt (fun y ↦ (v y) ^ (1 - q₁))
            ((1 - q₁) * (v s) ^ (1 - q₁ - 1) * d) s :=
          (hd.rpow_const (p := 1 - q₁) (Or.inl hys.ne')).congr_deriv (by ring)
        have hgd : HasDerivAt g
            (1 + (1 / (c₁ * (1 - q₁))) * ((1 - q₁) * (v s) ^ (-q₁) * d)) s := by
          rw [← hp_eq]
          exact (hasDerivAt_id s).add (hpow_d.const_mul (1 / (c₁ * (1 - q₁))))
        have hpow_pos : 0 < (v s) ^ (1 - q₁ - 1) := Real.rpow_pos_of_pos hys _
        have hcoeff_pos : 0 ≤ (1 / (c₁ * (1 - q₁))) * ((1 - q₁) * (v s) ^ (1 - q₁ - 1)) := by
          positivity
        have hprod_le : (1 / (c₁ * (1 - q₁))) * ((1 - q₁) * (v s) ^ (-q₁) * d) ≤ -1 := by
          have hmul := mul_le_mul_of_nonneg_left hdle hcoeff_pos
          rw [hp_eq] at hmul
          have hrpow1 : (v s) ^ (-q₁) * (v s) ^ q₁ = 1 := by
            rw [← Real.rpow_add hys, neg_add_cancel, Real.rpow_zero]
          have hcancel : (1 / (c₁ * (1 - q₁))) * ((1 - q₁) * (v s) ^ (-q₁)) * (-c₁ * (v s) ^ q₁) =
              -((v s) ^ (-q₁) * (v s) ^ q₁) := by
            field_simp [hc₁.ne', hq₁_sub.ne']
          linarith
        rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hgd.hasDerivWithinAt).2]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hg_le : g (T₂ + T₁) ≤ g T₂ :=
    hg_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hrpow_le : (v T₂) ^ (1 - q₁) ≤ 1 := by
    simpa [Real.one_rpow] using Real.rpow_le_rpow (hv_nn T₂ hT₂) hv_T₂ hq₁_sub.le
  have hgT₂_le : g T₂ ≤ T₂ + T₁ := by
    dsimp only [g, T₁]
    have : (1 / (c₁ * (1 - q₁))) * (v T₂) ^ (1 - q₁) ≤ (1 / (c₁ * (1 - q₁))) * 1 :=
      mul_le_mul_of_nonneg_left hrpow_le hT₁_pos.le
    linarith
  have hg_end_gt : T₂ + T₁ < g (T₂ + T₁) := by
    dsimp only [g, T₁]
    have : 0 < (1 / (c₁ * (1 - q₁))) * (v (T₂ + T₁)) ^ (1 - q₁) :=
      mul_pos hT₁_pos (Real.rpow_pos_of_pos hpos_end _)
    linarith
  linarith

/-- **Theorem 4.1** (general exponent form, lines 530–542): Polyakov's Lyapunov sufficient
condition for global fixed-time stability on a proper real normed space, yielding the explicit
two-stage settling-time upper bound `1 / (s₁ ^ p₃ * (1 - p₁ * p₃)) + 1 / (s₂ ^ p₃ * (p₂ * p₃ - 1))`.
-/
theorem polyakov_isFixedTimeStable [ProperSpace H] {T : H → H} {uStar : H}
    {V : H → ℝ} {V' : H → H →L[ℝ] ℝ} {s₁ s₂ p₁ p₂ p₃ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (_ : 0 < p₁) (_ : 0 < p₂) (hp₃ : 0 < p₃)
    (hp₁₃ : p₁ * p₃ < 1) (hp₂₃ : 1 < p₂ * p₃)
    (huStar : IsEquilibrium T uStar)
    (hT_cont : Continuous T)
    (hV_cont : Continuous V) (hV_zero : V uStar = 0) (hV_pos : ∀ u, u ≠ uStar → 0 < V u)
    (hV_rad : IsRadiallyUnbounded (fun x ↦ V (uStar + x)))
    (hV_deriv : ∀ u, u ≠ uStar → HasFDerivAt V (V' u) u ∧
      V' u (T u) ≤ -(s₁ * V u ^ p₁ + s₂ * V u ^ p₂) ^ p₃) :
    IsFixedTimeStable T uStar ∧
      ∀ u₀ : H, ∀ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u →
        ∀ t ≥ 1 / (s₁ ^ p₃ * (1 - p₁ * p₃)) + 1 / (s₂ ^ p₃ * (p₂ * p₃ - 1)), u t = uStar := by
  let c₁ : ℝ := s₁ ^ p₃
  let c₂ : ℝ := s₂ ^ p₃
  let q₁ : ℝ := p₁ * p₃
  let q₂ : ℝ := p₂ * p₃
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos hs₁ p₃
  have hc₂ : 0 < c₂ := Real.rpow_pos_of_pos hs₂ p₃
  have hT₁_pos : 0 < 1 / (c₁ * (1 - q₁)) :=
    div_pos zero_lt_one (mul_pos hc₁ (sub_pos.mpr hp₁₃))
  have hT₂_pos : 0 < 1 / (c₂ * (q₂ - 1)) :=
    div_pos zero_lt_one (mul_pos hc₂ (sub_pos.mpr hp₂₃))
  let Tmax : ℝ := 1 / (c₁ * (1 - q₁)) + 1 / (c₂ * (q₂ - 1))
  have hTmax_pos : 0 < Tmax := add_pos hT₁_pos hT₂_pos
  have hV_nonpos : ∀ u, u ≠ uStar → HasFDerivAt V (V' u) u ∧ V' u (T u) ≤ 0 := fun u hu ↦ by
    obtain ⟨hVf, hle⟩ := hV_deriv u hu
    have hsum_nn : 0 ≤ s₁ * V u ^ p₁ + s₂ * V u ^ p₂ := by
      have := hV_pos u hu; positivity
    exact ⟨hVf, hle.trans (neg_nonpos.mpr (Real.rpow_nonneg hsum_nn p₃))⟩
  have hex : ∀ u₀ : H, ∃ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u :=
    exists_isGlobalForwardODESol_of_continuous_lyapunov hT_cont hV_cont hV_zero hV_pos hV_rad
      hV_nonpos
  have hanti_all : ∀ u₀ : H, ∀ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u →
      AntitoneOn (fun t ↦ V (u t)) (Ici 0) :=
    fun _ u hu ↦ antitoneOn_lyapunov_comp hV_cont hV_zero hV_pos hV_nonpos hu
  have hsettle : ∀ u₀ : H, ∀ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u →
      ∀ t ≥ Tmax, u t = uStar := by
    intro u₀ u hu t ht
    let v : ℝ → ℝ := fun s ↦ V (u s)
    have hv_cont : ContinuousOn v (Ici 0) := hV_cont.comp_continuousOn hu.continuousOn
    have hv_nn : ∀ s ≥ (0 : ℝ), 0 ≤ v s := fun s _ ↦ by
      rcases eq_or_ne (u s) uStar with heq | hne
      · simp [v, heq, hV_zero]
      · exact (hV_pos (u s) hne).le
    have hv_anti : AntitoneOn v (Ici 0) := hanti_all u₀ u hu
    have hv_d1 : ∀ s > 0, 0 < v s → ∃ d, HasDerivAt v d s ∧ d ≤ -c₁ * (v s) ^ q₁ := by
      intro s hs hvs
      have hne : u s ≠ uStar := fun h0 ↦ by simp [v, h0, hV_zero] at hvs
      obtain ⟨hVf, hle⟩ := hV_deriv (u s) hne
      refine ⟨V' (u s) (T (u s)), hVf.comp_hasDerivAt s (hu.hasDerivAt hs), hle.trans ?_⟩
      have hterm1 : c₁ * (v s) ^ q₁ ≤ (s₁ * (v s) ^ p₁ + s₂ * (v s) ^ p₂) ^ p₃ := by
        have hr1 : c₁ * (v s) ^ q₁ = (s₁ * (v s) ^ p₁) ^ p₃ := by
          dsimp only [c₁, q₁, v]
          rw [Real.mul_rpow hs₁.le (Real.rpow_nonneg hvs.le p₁), ← Real.rpow_mul hvs.le]
        rw [hr1]
        exact Real.rpow_le_rpow (by positivity)
          (le_add_of_nonneg_right (by positivity)) hp₃.le
      linarith
    have hv_d2 : ∀ s > 0, 0 < v s → ∃ d, HasDerivAt v d s ∧ d ≤ -c₂ * (v s) ^ q₂ := by
      intro s hs hvs
      have hne : u s ≠ uStar := fun h0 ↦ by simp [v, h0, hV_zero] at hvs
      obtain ⟨hVf, hle⟩ := hV_deriv (u s) hne
      refine ⟨V' (u s) (T (u s)), hVf.comp_hasDerivAt s (hu.hasDerivAt hs), hle.trans ?_⟩
      have hterm2 : c₂ * (v s) ^ q₂ ≤ (s₁ * (v s) ^ p₁ + s₂ * (v s) ^ p₂) ^ p₃ := by
        have hr2 : c₂ * (v s) ^ q₂ = (s₂ * (v s) ^ p₂) ^ p₃ := by
          dsimp only [c₂, q₂, v]
          rw [Real.mul_rpow hs₂.le (Real.rpow_nonneg hvs.le p₂), ← Real.rpow_mul hvs.le]
        rw [hr2]
        exact Real.rpow_le_rpow (by positivity)
          (le_add_of_nonneg_left (by positivity)) hp₃.le
      linarith
    let T₂ : ℝ := 1 / (c₂ * (q₂ - 1))
    let T₁ : ℝ := 1 / (c₁ * (1 - q₁))
    have hv_T₂ : v T₂ ≤ 1 := scalar_phase1_le_one hc₂ hp₂₃ hv_cont hv_anti hv_d2
    have hv_end : v (T₂ + T₁) = 0 :=
      scalar_phase2_eq_zero hc₁ hp₁₃ hT₂_pos.le hv_T₂ hv_cont hv_nn hv_anti hv_d1
    have hTmax_val : v Tmax = 0 := by
      dsimp only [Tmax]
      rw [add_comm]
      exact hv_end
    have hv_t_le : v t ≤ 0 := by
      rw [← hTmax_val]
      exact hv_anti (mem_Ici.mpr hTmax_pos.le) (mem_Ici.mpr (hTmax_pos.le.trans ht)) ht
    have hv_t0 : V (u t) = 0 := le_antisymm hv_t_le (hv_nn t (hTmax_pos.le.trans ht))
    by_contra hne_u
    linarith [hV_pos (u t) hne_u]
  refine ⟨⟨⟨huStar, isLyapunovStableOn_of_antitone_lyapunov hV_cont hV_zero hV_pos hV_rad hanti_all,
      fun u₀ hu₀ ↦ ⟨hex u₀, fun u hu ↦
        exists_settlingTime_of_vanish_after hV_zero hV_pos (hanti_all u₀ u hu) hu hu₀
          hTmax_pos (hsettle u₀ u hu)⟩⟩,
    Tmax, hTmax_pos.le, hsettle⟩, hsettle⟩

private lemma scalar_trig_eq_zero {s₁ s₂ ν : ℝ} {v : ℝ → ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hν : 1 < ν)
    (hv_cont : ContinuousOn v (Ici 0)) (hv_nn : ∀ t ≥ 0, 0 ≤ v t) (hv_anti : AntitoneOn v (Ici 0))
    (hv_deriv : ∀ t > 0, 0 < v t → ∃ d, HasDerivAt v d t ∧
      d ≤ -(s₁ * (v t) ^ (1 - 1 / (2 * ν)) + s₂ * (v t) ^ (1 + 1 / (2 * ν)))) :
    ∀ t ≥ Real.pi * ν / Real.sqrt (s₁ * s₂), v t = 0 := by
  have hν_pos : 0 < ν := zero_lt_one.trans hν
  have hsq_pos : 0 < Real.sqrt (s₁ * s₂) := Real.sqrt_pos.mpr (mul_pos hs₁ hs₂)
  let c : ℝ := Real.sqrt (s₁ / s₂)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hs₁ hs₂)
  let ω : ℝ := Real.sqrt (s₁ * s₂) / (2 * ν)
  have hω_pos : 0 < ω := div_pos hsq_pos (by positivity)
  let Tmax : ℝ := Real.pi * ν / Real.sqrt (s₁ * s₂)
  have hTmax_pos : 0 < Tmax := div_pos (mul_pos Real.pi_pos hν_pos) hsq_pos
  intro t ht
  by_contra hne
  have hvt_pos : 0 < v t := lt_of_le_of_ne (hv_nn t (hTmax_pos.le.trans ht)) (Ne.symm hne)
  have ht_pos : 0 < t := hTmax_pos.trans_le ht
  have hvs_pos : ∀ s ∈ Icc 0 t, 0 < v s := fun s hs ↦
    hvt_pos.trans_le (hv_anti (mem_Ici.mpr hs.1) (mem_Ici.mpr ht_pos.le) hs.2)
  let g : ℝ → ℝ := fun s ↦ Real.arctan (c⁻¹ * (v s) ^ (1 / (2 * ν))) + ω * s
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (Real.continuous_arctan.comp_continuousOn (continuousOn_const.mul
      ((hv_cont.mono Icc_subset_Ici_self).rpow_const fun s hs ↦
        Or.inl (hvs_pos s hs).ne'))).add (continuousOn_const.mul continuousOn_id)
  have hg_anti : AntitoneOn g (Icc 0 t) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc 0 t) hg_cont
      (countable_singleton 0) fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_le_of_ne hs.1.1 (Ne.symm hs.2)
        have hys : 0 < v s := hvs_pos s hs.1
        obtain ⟨d, hd, hdle⟩ := hv_deriv s hs_pos hys
        have h1 : HasDerivAt (fun z ↦ c⁻¹ * (v z) ^ (1 / (2 * ν)))
            (c⁻¹ * ((1 / (2 * ν)) * (v s) ^ (1 / (2 * ν) - 1) * d)) s :=
          ((hd.rpow_const (p := 1 / (2 * ν)) (Or.inl hys.ne')).congr_deriv (by ring)).const_mul c⁻¹
        have h2 : HasDerivAt g
            (1 / (1 + (c⁻¹ * (v s) ^ (1 / (2 * ν))) ^ 2) *
              (c⁻¹ * ((1 / (2 * ν)) * (v s) ^ (1 / (2 * ν) - 1) * d)) + ω) s :=
          ((Real.hasDerivAt_arctan _).comp s h1).add
            (((hasDerivAt_id s).const_mul ω).congr_deriv (by ring))
        have hfac_nn : 0 ≤ 1 / (1 + (c⁻¹ * (v s) ^ (1 / (2 * ν))) ^ 2) *
            (c⁻¹ * ((1 / (2 * ν)) * (v s) ^ (1 / (2 * ν) - 1))) := by positivity
        set x : ℝ := (v s) ^ (1 / (2 * ν))
        have hmul : 1 / (1 + (c⁻¹ * x) ^ 2) *
              (c⁻¹ * ((1 / (2 * ν)) * (v s) ^ (1 / (2 * ν) - 1) * d)) ≤
            (1 / (1 + (c⁻¹ * x) ^ 2) * (c⁻¹ * ((1 / (2 * ν)) * (v s) ^ (1 / (2 * ν) - 1)))) *
              (-(s₁ * (v s) ^ (1 - 1 / (2 * ν)) + s₂ * (v s) ^ (1 + 1 / (2 * ν)))) := by
          have hassoc : 1 / (1 + (c⁻¹ * x) ^ 2) *
                (c⁻¹ * ((1 / (2 * ν)) * (v s) ^ (1 / (2 * ν) - 1) * d)) =
              (1 / (1 + (c⁻¹ * x) ^ 2) * (c⁻¹ * ((1 / (2 * ν)) * (v s) ^ (1 / (2 * ν) - 1)))) *
                d := by ring
          rw [hassoc]
          exact mul_le_mul_of_nonneg_left hdle hfac_nn
        have hrpow_one : (v s) ^ (1 / (2 * ν) - 1) * (v s) ^ (1 - 1 / (2 * ν)) = 1 := by
          rw [← Real.rpow_add hys]
          have : 1 / (2 * ν) - 1 + (1 - 1 / (2 * ν)) = 0 := by ring
          rw [this, Real.rpow_zero]
        have hrpow_sq : (v s) ^ (1 / (2 * ν) - 1) * (v s) ^ (1 + 1 / (2 * ν)) = x ^ 2 := by
          rw [← Real.rpow_add hys]
          have hexp : 1 / (2 * ν) - 1 + (1 + 1 / (2 * ν)) = (1 / (2 * ν)) * 2 := by ring
          rw [hexp, Real.rpow_mul hys.le, Real.rpow_two]
        have hc_sq : c ^ 2 = s₁ / s₂ := Real.sq_sqrt (div_nonneg hs₁.le hs₂.le)
        have hc_prod : c * Real.sqrt (s₁ * s₂) = s₁ := by
          dsimp [c]
          rw [← Real.sqrt_mul (div_nonneg hs₁.le hs₂.le)]
          have hdiv_mul : s₁ / s₂ * (s₁ * s₂) = s₁ ^ 2 := by field_simp [hs₂.ne']
          rw [hdiv_mul, Real.sqrt_sq hs₁.le]
        have hdenom_pos : 0 < 1 + (c⁻¹ * x) ^ 2 := by positivity
        have hnum_eq : (v s) ^ (1 / (2 * ν) - 1) *
            (s₁ * (v s) ^ (1 - 1 / (2 * ν)) + s₂ * (v s) ^ (1 + 1 / (2 * ν))) =
            s₁ * (1 + (c⁻¹ * x) ^ 2) := by
          calc (v s) ^ (1 / (2 * ν) - 1) *
                  (s₁ * (v s) ^ (1 - 1 / (2 * ν)) + s₂ * (v s) ^ (1 + 1 / (2 * ν)))
              = s₁ * ((v s) ^ (1 / (2 * ν) - 1) * (v s) ^ (1 - 1 / (2 * ν))) +
                  s₂ * ((v s) ^ (1 / (2 * ν) - 1) * (v s) ^ (1 + 1 / (2 * ν))) := by ring
            _ = s₁ + s₂ * x ^ 2 := by rw [hrpow_one, hrpow_sq]; ring
            _ = s₁ * (1 + (c⁻¹ * x) ^ 2) := by
                rw [mul_pow, inv_pow, hc_sq]
                field_simp [hs₁.ne', hs₂.ne']
        have hstep1 :
            (1 / (1 + (c⁻¹ * x) ^ 2) * (c⁻¹ * ((1 / (2 * ν)) * (v s) ^ (1 / (2 * ν) - 1)))) *
                (-(s₁ * (v s) ^ (1 - 1 / (2 * ν)) + s₂ * (v s) ^ (1 + 1 / (2 * ν)))) = -ω := by
          calc (1 / (1 + (c⁻¹ * x) ^ 2) * (c⁻¹ * ((1 / (2 * ν)) * (v s) ^ (1 / (2 * ν) - 1)))) *
                  (-(s₁ * (v s) ^ (1 - 1 / (2 * ν)) + s₂ * (v s) ^ (1 + 1 / (2 * ν))))
              = -(1 / (1 + (c⁻¹ * x) ^ 2) * c⁻¹ * (1 / (2 * ν)) *
                  ((v s) ^ (1 / (2 * ν) - 1) *
                    (s₁ * (v s) ^ (1 - 1 / (2 * ν)) + s₂ * (v s) ^ (1 + 1 / (2 * ν))))) := by ring
            _ = -(1 / (1 + (c⁻¹ * x) ^ 2) * c⁻¹ * (1 / (2 * ν)) * (s₁ * (1 + (c⁻¹ * x) ^ 2))) := by
                  rw [hnum_eq]
            _ = -(s₁ / (c * (2 * ν))) := by
                  clear hc_prod
                  field_simp [hdenom_pos.ne', hc_pos.ne', hν_pos.ne']
            _ = -((c * Real.sqrt (s₁ * s₂)) / (c * (2 * ν))) := by rw [hc_prod]
            _ = -ω := by
                  dsimp [ω]
                  clear hc_prod
                  field_simp [hc_pos.ne', hν_pos.ne']
        rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp h2.hasDerivWithinAt).2]
        exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hg_le : g t ≤ g 0 := hg_anti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
  have hg0_lt : g 0 < Real.pi / 2 := by
    dsimp [g]
    rw [mul_zero, add_zero]
    exact Real.arctan_lt_pi_div_two _
  have harctan_t_pos : 0 < Real.arctan (c⁻¹ * (v t) ^ (1 / (2 * ν))) := by
    rw [Real.arctan_pos]
    exact mul_pos (inv_pos.mpr hc_pos) (Real.rpow_pos_of_pos hvt_pos _)
  have hωt_ge : Real.pi / 2 ≤ ω * t := by
    have h1 : Real.pi / 2 = ω * Tmax := by
      dsimp [ω, Tmax]
      field_simp [hsq_pos.ne', hν_pos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left ht hω_pos.le
  have hgt_gt : Real.pi / 2 < g t := by
    dsimp [g]
    linarith
  linarith

/-- **Theorem 4.1** (trigonometric specialization, lines 543–546): for
`p₁ = 1 - 1 / (2 * ν)`, `p₂ = 1 + 1 / (2 * ν)` (`1 < ν`), and `p₃ = 1`, the equilibrium `u*` is
globally fixed-time stable with uniform settling bound `Tmax = Real.pi * ν / Real.sqrt (s₁ * s₂)`.
-/
theorem polyakov_isFixedTimeStable_trig [ProperSpace H] {T : H → H} {uStar : H}
    {V : H → ℝ} {V' : H → H →L[ℝ] ℝ} {s₁ s₂ ν : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hν : 1 < ν)
    (huStar : IsEquilibrium T uStar)
    (hT_cont : Continuous T)
    (hV_cont : Continuous V) (hV_zero : V uStar = 0) (hV_pos : ∀ u, u ≠ uStar → 0 < V u)
    (hV_rad : IsRadiallyUnbounded (fun x ↦ V (uStar + x)))
    (hV_deriv : ∀ u, u ≠ uStar → HasFDerivAt V (V' u) u ∧
      V' u (T u) ≤
        -(s₁ * V u ^ (1 - 1 / (2 * ν)) + s₂ * V u ^ (1 + 1 / (2 * ν))) ^ (1 : ℝ)) :
    IsFixedTimeStable T uStar ∧
      ∀ u₀ : H, ∀ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u →
        ∀ t ≥ Real.pi * ν / Real.sqrt (s₁ * s₂), u t = uStar := by
  have hν_pos : 0 < ν := zero_lt_one.trans hν
  have hsq_pos : 0 < Real.sqrt (s₁ * s₂) := Real.sqrt_pos.mpr (mul_pos hs₁ hs₂)
  let Tmax : ℝ := Real.pi * ν / Real.sqrt (s₁ * s₂)
  have hTmax_pos : 0 < Tmax := div_pos (mul_pos Real.pi_pos hν_pos) hsq_pos
  have hV_nonpos : ∀ u, u ≠ uStar → HasFDerivAt V (V' u) u ∧ V' u (T u) ≤ 0 := fun u hu ↦ by
    obtain ⟨hVf, hle⟩ := hV_deriv u hu
    rw [Real.rpow_one] at hle
    have h1 : 0 ≤ s₁ * V u ^ (1 - 1 / (2 * ν)) := by
      have := hV_pos u hu; positivity
    have h2 : 0 ≤ s₂ * V u ^ (1 + 1 / (2 * ν)) := by
      have := hV_pos u hu; positivity
    exact ⟨hVf, by linarith⟩
  have hex : ∀ u₀ : H, ∃ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u :=
    exists_isGlobalForwardODESol_of_continuous_lyapunov hT_cont hV_cont hV_zero hV_pos hV_rad
      hV_nonpos
  have hanti_all : ∀ u₀ : H, ∀ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u →
      AntitoneOn (fun t ↦ V (u t)) (Ici 0) :=
    fun _ u hu ↦ antitoneOn_lyapunov_comp hV_cont hV_zero hV_pos hV_nonpos hu
  have hsettle : ∀ u₀ : H, ∀ u : ℝ → H, ODE.IsGlobalForwardODESol T Set.univ u₀ u →
      ∀ t ≥ Tmax, u t = uStar := by
    intro u₀ u hu t ht
    let v : ℝ → ℝ := fun s ↦ V (u s)
    have hv_cont : ContinuousOn v (Ici 0) := hV_cont.comp_continuousOn hu.continuousOn
    have hv_nn : ∀ s ≥ (0 : ℝ), 0 ≤ v s := fun s _ ↦ by
      rcases eq_or_ne (u s) uStar with heq | hne
      · simp [v, heq, hV_zero]
      · exact (hV_pos (u s) hne).le
    have hv_deriv : ∀ s > 0, 0 < v s → ∃ d, HasDerivAt v d s ∧
        d ≤ -(s₁ * (v s) ^ (1 - 1 / (2 * ν)) + s₂ * (v s) ^ (1 + 1 / (2 * ν))) := by
      intro s hs hvs
      have hne : u s ≠ uStar := fun h0 ↦ by simp [v, h0, hV_zero] at hvs
      obtain ⟨hVf, hle⟩ := hV_deriv (u s) hne
      rw [Real.rpow_one] at hle
      exact ⟨V' (u s) (T (u s)), hVf.comp_hasDerivAt s (hu.hasDerivAt hs), hle⟩
    have hv_zero : v t = 0 :=
      scalar_trig_eq_zero hs₁ hs₂ hν hv_cont hv_nn (hanti_all u₀ u hu) hv_deriv t ht
    by_contra hne_u
    linarith [hV_pos (u t) hne_u]
  refine ⟨⟨⟨huStar, isLyapunovStableOn_of_antitone_lyapunov hV_cont hV_zero hV_pos hV_rad hanti_all,
      fun u₀ hu₀ ↦ ⟨hex u₀, fun u hu ↦
        exists_settlingTime_of_vanish_after hV_zero hV_pos (hanti_all u₀ u hu) hu hu₀
          hTmax_pos (hsettle u₀ u hu)⟩⟩,
    Tmax, hTmax_pos.le, hsettle⟩, hsettle⟩

end PolyakovTheorem41

end Papers.arxiv_2503_04590
