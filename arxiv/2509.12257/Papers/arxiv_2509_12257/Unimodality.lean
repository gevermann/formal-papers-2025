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

public import Papers.arxiv_2509_12257.WellPosedness

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Behavioral-Feedback SIR Model: Reproduction-Number Dynamics and Infection Unimodality

Trajectory reproduction-number monotonicity and infection-curve unimodality for Section 2.2 of
Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, and Francesca Parise,
*Behavioral-feedback SIR epidemic model: analysis and control* (`arXiv:2509.12257v1`), proved
directly from the BF-SIR differential equations under standard Lean axioms.

## Main declarations

* **Subcritical reproduction-number barrier**: `bfSirSol_reproNum_lt_one_of_pos`, showing that if
  `reproNum b a γ p₀ ≤ 1` and `0 < p₀.2`, then `reproNum b a γ (sol t) < 1` for every `t > 0`.
* **Monotone decay and unimodal peak**: `bfSirSol_strictAntiOn_snd_of_reproNum_le_one`
  (strictly decreasing infected fraction when `reproNum b a γ p₀ ≤ 1`),
  `bfSirSol_exists_peak_of_one_lt_reproNum` (existence of a unique peak time `tHat > 0` with
  `reproNum b a γ (sol tHat) = 1` separating strict growth on `[0, tHat]` from strict decay on
  `[tHat, ∞)` when `1 < reproNum b a γ p₀`), and the unified bundle `bfSirSol_peak_unimodality`
  together with `bfSirSol_peak_time_unique`, `bfSirSol_snd_le_peak`, and
  `bfSirTraj_peak_unimodality`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 2.2, Proposition 1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2509_12257

/-! ### 1. Right-Derivative of the Effective Reproduction Number Along Trajectories -/

private lemma hasDerivWithinAt_reproNum_traj {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ} (hsol : IsBFSIRSol b a γ p₀ sol) :
    ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ reproNum b a γ (sol s))
        (((b (sol t).1 + (sol t).1 * derivWithin b (Icc 0 1) (sol t).1) /
            (γ * (1 + a * (sol t).2))) * (-reproNum b a γ (sol t) * γ * (sol t).2) +
          (-a * (sol t).1 * b (sol t).1 / (γ * (1 + a * (sol t).2) ^ 2)) *
            ((reproNum b a γ (sol t) - 1) * γ * (sol t).2)) (Ici 0) t := by
  intro t ht
  let r : ℝ → ℝ := fun s ↦ reproNum b a γ (sol s)
  have hm := mem_Icc_of_mem_stateSetS (hsol.mem_domain ht)
  have hx : HasDerivWithinAt (fun s ↦ (sol s).1) (-r t * γ * (sol t).2) (Ici 0) t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hsol.hasDerivWithinAt ht)).congr_deriv (by
        simp only [ContinuousLinearMap.coe_fst', r]
        exact bfSirField_fst_eq_reproNum ha hγ hm.2.1)
  have hy : HasDerivWithinAt (fun s ↦ (sol s).2) ((r t - 1) * γ * (sol t).2) (Ici 0) t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hsol.hasDerivWithinAt ht)).congr_deriv (by
        simp only [ContinuousLinearMap.coe_snd', r]
        exact bfSirField_snd_eq_reproNum ha hγ hm.2.1)
  have hb_comp : HasDerivWithinAt (fun s ↦ b (sol s).1)
      (derivWithin b (Icc 0 1) (sol t).1 * (-r t * γ * (sol t).2)) (Ici 0) t :=
    (hb_diff (sol t).1 hm.1).hasDerivWithinAt.comp t hx
      fun s hs ↦ (mem_Icc_of_mem_stateSetS (hsol.mem_domain hs)).1
  have hden : HasDerivWithinAt (fun s ↦ γ * (1 + a * (sol s).2))
      (γ * (0 + a * ((r t - 1) * γ * (sol t).2))) (Ici 0) t :=
    ((hasDerivWithinAt_const t (Ici 0) 1).add (hy.const_mul a)).const_mul γ
  have hden_ne : γ * (1 + a * (sol t).2) ≠ 0 :=
    (mul_pos hγ (by linarith [mul_nonneg ha hm.2.1])).ne'
  refine ((hx.fun_mul hb_comp).fun_div hden hden_ne).congr_deriv ?_
  have h1 : 1 + a * (sol t).2 ≠ 0 := by linarith [mul_nonneg ha hm.2.1]
  dsimp only [r]
  field_simp [hγ.ne', h1]
  ring

private lemma reproNum_traj_deriv_neg_of_one_le {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ} (hsol : IsBFSIRSol b a γ p₀ sol)
    (hp₀_y : 0 < p₀.2) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) (hr : 1 ≤ reproNum b a γ (sol t)) :
    ((b (sol t).1 + (sol t).1 * derivWithin b (Icc 0 1) (sol t).1) /
        (γ * (1 + a * (sol t).2))) * (-reproNum b a γ (sol t) * γ * (sol t).2) +
      (-a * (sol t).1 * b (sol t).1 / (γ * (1 + a * (sol t).2) ^ 2)) *
        ((reproNum b a γ (sol t) - 1) * γ * (sol t).2) < 0 := by
  have hm := mem_Icc_of_mem_stateSetS (hsol.mem_domain ht)
  have hy_pos : 0 < (sol t).2 := (bfSirSol_pos_snd_iff ha hb_pos hsol).mpr hp₀_y t ht
  have hx_pos : 0 < (sol t).1 := by
    by_contra hle
    have hx0 : (sol t).1 = 0 := le_antisymm (not_lt.mp hle) hm.1.1
    have hr0 : reproNum b a γ (sol t) = 0 := by simp only [reproNum_def, hx0, zero_mul, zero_div]
    linarith
  have hden_pos : 0 < γ * (1 + a * (sol t).2) := mul_pos hγ (by linarith [mul_nonneg ha hm.2.1])
  have hb'_nn : 0 ≤ derivWithin b (Icc 0 1) (sol t).1 := hb_mono.derivWithin_nonneg
  have hRx_pos : 0 < (b (sol t).1 + (sol t).1 * derivWithin b (Icc 0 1) (sol t).1) /
      (γ * (1 + a * (sol t).2)) :=
    div_pos (by linarith [hb_pos _ hm.1, mul_nonneg hx_pos.le hb'_nn]) hden_pos
  have hxdot_neg : -reproNum b a γ (sol t) * γ * (sol t).2 < 0 := by
    have hpos : 0 < reproNum b a γ (sol t) * γ * (sol t).2 :=
      mul_pos (mul_pos (by linarith) hγ) hy_pos
    linarith
  have ht1_neg : ((b (sol t).1 + (sol t).1 * derivWithin b (Icc 0 1) (sol t).1) /
      (γ * (1 + a * (sol t).2))) * (-reproNum b a γ (sol t) * γ * (sol t).2) < 0 :=
    mul_neg_of_pos_of_neg hRx_pos hxdot_neg
  have hRy_nonpos : -a * (sol t).1 * b (sol t).1 / (γ * (1 + a * (sol t).2) ^ 2) ≤ 0 := by
    rw [neg_mul, neg_mul, neg_div, neg_nonpos]
    exact div_nonneg (mul_nonneg (mul_nonneg ha hx_pos.le) (hb_pos _ hm.1).le)
      (mul_nonneg hγ.le (sq_nonneg _))
  have ht2_nonpos : (-a * (sol t).1 * b (sol t).1 / (γ * (1 + a * (sol t).2) ^ 2)) *
      ((reproNum b a γ (sol t) - 1) * γ * (sol t).2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hRy_nonpos
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) hγ.le) hy_pos.le)
  linarith

private lemma reproNum_traj_lt_one_of_le_one {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) (hp₀_y : 0 < p₀.2)
    (hR0 : reproNum b a γ p₀ ≤ 1) :
    ∀ t ∈ Ioi (0 : ℝ), reproNum b a γ (sol t) < 1 := by
  let r : ℝ → ℝ := fun s ↦ reproNum b a γ (sol s)
  rcases hR0.lt_or_eq with hlt | heq
  · have hlt_all : ∀ t ∈ Ici (0 : ℝ), r t < 1 :=
      ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici
        (hasDerivWithinAt_reproNum_traj ha hγ hb_diff hsol)
        (by simpa only [r, hsol.apply_zero] using hlt) fun s hs hrs ↦
          reproNum_traj_deriv_neg_of_one_le ha hγ hb_pos hb_mono hsol hp₀_y hs hrs
    exact fun t ht ↦ hlt_all t ht.le
  · have hr0 : r 0 = 1 := by simpa only [r, hsol.apply_zero] using heq
    have hd0 := hasDerivWithinAt_reproNum_traj ha hγ hb_diff hsol 0 le_rfl
    have hr'0 := reproNum_traj_deriv_neg_of_one_le ha hγ hb_pos hb_mono hsol hp₀_y le_rfl hr0.ge
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd0
    rw [show Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) by ext u; simp [lt_iff_le_and_ne, ne_comm]] at hslope
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope r 0 s < 0 := hslope (Iio_mem_nhds hr'0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    intro t (ht : 0 < t)
    let t₀ : ℝ := min (t / 2) (δ / 2)
    have ht₀_pos : 0 < t₀ := lt_min (half_pos ht) (half_pos hδ)
    have ht₀_lt_δ : t₀ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    have ht₀_lt_t : t₀ < t := (min_le_left _ _).trans_lt (half_lt_self ht)
    have hslope_t₀ : slope r 0 t₀ < 0 := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; exact ht₀_lt_δ) ht₀_pos
    have hrt₀ : r t₀ < 1 := by
      rw [slope_def_field, sub_zero] at hslope_t₀
      linarith [(div_lt_iff₀ ht₀_pos).mp hslope_t₀]
    have hsol_shift := hsol.shift ht₀_pos.le
    have hy_t₀ : 0 < (sol t₀).2 := (bfSirSol_pos_snd_iff ha hb_pos hsol).mpr hp₀_y t₀ ht₀_pos.le
    have hlt_shift : ∀ s ∈ Ici (0 : ℝ), reproNum b a γ (sol (s + t₀)) < 1 :=
      ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici
        (hasDerivWithinAt_reproNum_traj ha hγ hb_diff hsol_shift)
        (by simpa only [r, zero_add] using hrt₀) fun s hs hrs ↦
          reproNum_traj_deriv_neg_of_one_le ha hγ hb_pos hb_mono hsol_shift hy_t₀ hs hrs
    simpa only [sub_add_cancel] using hlt_shift (t - t₀) (sub_nonneg.mpr ht₀_lt_t.le)

/-! ### 2. Subcritical Reproduction-Number Barrier and Unimodality of `y(t)` -/

/-- When `reproNum b a γ p₀ ≤ 1` and `p₀.2 > 0`, `reproNum b a γ (sol t) < 1` for all `t > 0`. -/
theorem bfSirSol_reproNum_lt_one_of_pos {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) (hp₀_y : 0 < p₀.2) (hR0 : reproNum b a γ p₀ ≤ 1) :
    ∀ t ∈ Ioi (0 : ℝ), reproNum b a γ (sol t) < 1 :=
  reproNum_traj_lt_one_of_le_one ha hγ hb_pos hb_mono hb_diff hsol hp₀_y hR0

/-- Subcritical case: if `reproNum b a γ p₀ ≤ 1` and `p₀.2 > 0`, the infected fraction
`t ↦ (sol t).2` is strictly decreasing on `[0, ∞)`. -/
theorem bfSirSol_strictAntiOn_snd_of_reproNum_le_one {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) (hp₀_y : 0 < p₀.2) (hR0 : reproNum b a γ p₀ ≤ 1) :
    StrictAntiOn (fun t ↦ (sol t).2) (Ici 0) := by
  have hR_lt := reproNum_traj_lt_one_of_le_one ha hγ hb_pos hb_mono hb_diff hsol hp₀_y hR0
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (continuous_snd.comp_continuousOn hsol.continuousOn)
    (f' := fun t ↦ (reproNum b a γ (sol t) - 1) * γ * (sol t).2) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hsol.hasDerivAt ht)).congr_deriv ?_).hasDerivWithinAt
    simp only [ContinuousLinearMap.coe_snd']
    exact bfSirField_snd_eq_reproNum ha hγ (hsol.mem_domain ht.le).2.1
  · intro t ht
    rw [interior_Ici] at ht
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (hR_lt t ht)) hγ)
      ((bfSirSol_pos_snd_iff ha hb_pos hsol).mpr hp₀_y t ht.le)

/-- Supercritical case: if `reproNum b a γ p₀ > 1` and `p₀.2 > 0`, there is a unique peak time
`tHat > 0` where `reproNum b a γ (sol tHat) = 1`; `y(t)` strictly increases on `[0, tHat]` with
`reproNum > 1` on `[0, tHat)`, and strictly decreases on `[tHat, ∞)` with `reproNum < 1` on
`(tHat, ∞)`. -/
theorem bfSirSol_exists_peak_of_one_lt_reproNum {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) (hp₀_y : 0 < p₀.2) (hR0 : 1 < reproNum b a γ p₀) :
    ∃ tHat > (0 : ℝ),
      reproNum b a γ (sol tHat) = 1 ∧
      StrictMonoOn (fun t ↦ (sol t).2) (Icc 0 tHat) ∧
      StrictAntiOn (fun t ↦ (sol t).2) (Ici tHat) ∧
      (∀ t ∈ Ico 0 tHat, 1 < reproNum b a γ (sol t)) ∧
      (∀ t ∈ Ioi tHat, reproNum b a γ (sol t) < 1) := by
  let r : ℝ → ℝ := fun t ↦ reproNum b a γ (sol t)
  have hr_cont : ContinuousOn r (Ici 0) := fun t ht ↦
    (hasDerivWithinAt_reproNum_traj ha hγ hb_diff hsol t ht).continuousWithinAt
  have hex_lt : ∃ T > (0 : ℝ), r T < 1 := by
    by_contra hnot
    push Not at hnot
    have hge1 : ∀ t ∈ Ici (0 : ℝ), 1 ≤ r t := fun t ht ↦
      (eq_or_lt_of_le (show 0 ≤ t from ht)).elim
        (fun h0 ↦ by simpa only [r, ← h0, hsol.apply_zero] using hR0.le) (hnot t)
    have hy_mono : MonotoneOn (fun t ↦ (sol t).2) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (continuous_snd.comp_continuousOn hsol.continuousOn)
        (f' := fun t ↦ (r t - 1) * γ * (sol t).2) ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht
        refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          (hsol.hasDerivAt ht)).congr_deriv ?_).hasDerivWithinAt
        simp only [ContinuousLinearMap.coe_snd', r]
        exact bfSirField_snd_eq_reproNum ha hγ (hsol.mem_domain ht.le).2.1
      · intro t ht
        rw [interior_Ici] at ht
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hge1 t ht.le)) hγ.le)
          (hsol.mem_domain ht.le).2.1
    obtain ⟨_, _, hlim⟩ := bfSirSol_tendsto_limit ha hγ hb_pos hsol
    have hy_lim : Tendsto (fun t ↦ (sol t).2) atTop (𝓝 0) :=
      (continuous_snd.tendsto _).comp hlim
    have hy_ge : ∀ᶠ t in atTop, p₀.2 ≤ (sol t).2 :=
      eventually_atTop.mpr ⟨0, fun t ht ↦ by
        simpa only [hsol.apply_zero] using hy_mono le_rfl ht ht⟩
    have hp₀_le : p₀.2 ≤ 0 := ge_of_tendsto hy_lim hy_ge
    linarith
  obtain ⟨T, hT_pos, hRT⟩ := hex_lt
  obtain ⟨tHat, htHat_mem, htHat_eq⟩ := isPreconnected_Icc.intermediate_value₂
    ⟨hT_pos.le, le_rfl⟩ ⟨le_rfl, hT_pos.le⟩
    (hr_cont.mono (fun t ht ↦ ht.1)) continuousOn_const hRT.le
    (by simpa only [r, hsol.apply_zero] using hR0.le)
  have htHat_pos : 0 < tHat := lt_of_le_of_ne htHat_mem.1 fun h0 ↦ by
    have h1 : r 0 = 1 := h0 ▸ htHat_eq
    simp only [r, hsol.apply_zero] at h1
    linarith
  have hy_tHat : 0 < (sol tHat).2 :=
    (bfSirSol_pos_snd_iff ha hb_pos hsol).mpr hp₀_y tHat htHat_pos.le
  have hsol_shift := hsol.shift htHat_pos.le
  have hlt_after : ∀ t ∈ Ioi tHat, r t < 1 := fun t ht ↦ by
    simpa only [r, sub_add_cancel] using reproNum_traj_lt_one_of_le_one ha hγ hb_pos hb_mono
      hb_diff hsol_shift hy_tHat htHat_eq.le (t - tHat) (sub_pos.mpr ht)
  have hanti_after : StrictAntiOn (fun t ↦ (sol t).2) (Ici tHat) := by
    have hanti_shift := bfSirSol_strictAntiOn_snd_of_reproNum_le_one ha hγ hb_pos hb_mono
      hb_diff hsol_shift hy_tHat htHat_eq.le
    intro t₁ ht₁ t₂ ht₂ hlt
    simpa only [sub_add_cancel] using
      hanti_shift (sub_nonneg.mpr ht₁) (sub_nonneg.mpr ht₂) (sub_lt_sub_right hlt tHat)
  have hgt_before : ∀ t ∈ Ico 0 tHat, 1 < r t := fun t ht ↦ by
    by_contra hle
    have hy_t : 0 < (sol t).2 := (bfSirSol_pos_snd_iff ha hb_pos hsol).mpr hp₀_y t ht.1
    have hs := reproNum_traj_lt_one_of_le_one ha hγ hb_pos hb_mono hb_diff (hsol.shift ht.1)
      hy_t (not_lt.mp hle) (tHat - t) (sub_pos.mpr ht.2)
    have htHat_lt : r tHat < 1 := by simpa only [r, sub_add_cancel] using hs
    linarith [htHat_eq]
  have hmono_before : StrictMonoOn (fun t ↦ (sol t).2) (Icc 0 tHat) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 tHat)
      ((continuous_snd.comp_continuousOn hsol.continuousOn).mono Icc_subset_Ici_self)
      (f' := fun t ↦ (r t - 1) * γ * (sol t).2) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hsol.hasDerivAt ht.1)).congr_deriv ?_).hasDerivWithinAt
      simp only [ContinuousLinearMap.coe_snd', r]
      exact bfSirField_snd_eq_reproNum ha hγ (hsol.mem_domain ht.1.le).2.1
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_pos (mul_pos (sub_pos.mpr (hgt_before t ⟨ht.1.le, ht.2⟩)) hγ)
        ((bfSirSol_pos_snd_iff ha hb_pos hsol).mpr hp₀_y t ht.1.le)
  exact ⟨tHat, htHat_pos, htHat_eq, hmono_before, hanti_after, hgt_before, hlt_after⟩

/-- Unified unimodality dichotomy for the infected curve `t ↦ (sol t).2` when `p₀.2 > 0`:
if `reproNum b a γ p₀ ≤ 1`, then `(sol t).2` strictly decreases on `[0, ∞)`; if
`reproNum b a γ p₀ > 1`, there exists `tHat > 0` with `reproNum b a γ (sol tHat) = 1` such that
`(sol t).2` strictly increases on `[0, tHat]` and strictly decreases on `[tHat, ∞)`. -/
theorem bfSirSol_peak_unimodality {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) (hp₀_y : 0 < p₀.2) :
    (reproNum b a γ p₀ ≤ 1 → StrictAntiOn (fun t ↦ (sol t).2) (Ici 0)) ∧
      (1 < reproNum b a γ p₀ →
        ∃ tHat > (0 : ℝ),
          reproNum b a γ (sol tHat) = 1 ∧
          StrictMonoOn (fun t ↦ (sol t).2) (Icc 0 tHat) ∧
          StrictAntiOn (fun t ↦ (sol t).2) (Ici tHat) ∧
          (∀ t ∈ Ico 0 tHat, 1 < reproNum b a γ (sol t)) ∧
          (∀ t ∈ Ioi tHat, reproNum b a γ (sol t) < 1)) :=
  ⟨bfSirSol_strictAntiOn_snd_of_reproNum_le_one ha hγ hb_pos hb_mono hb_diff hsol hp₀_y,
    bfSirSol_exists_peak_of_one_lt_reproNum ha hγ hb_pos hb_mono hb_diff hsol hp₀_y⟩

/-- Uniqueness of the supercritical peak time: if `1 < reproNum b a γ p₀` and `p₀.2 > 0`, any
two times `t₁, t₂ ≥ 0` at which `reproNum b a γ (sol tᵢ) = 1` coincide. -/
theorem bfSirSol_peak_time_unique {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) (hp₀_y : 0 < p₀.2) (hR0 : 1 < reproNum b a γ p₀)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hR₁ : reproNum b a γ (sol t₁) = 1) (hR₂ : reproNum b a γ (sol t₂) = 1) :
    t₁ = t₂ := by
  obtain ⟨tHat, _, _, _, _, hgt, hlt⟩ :=
    bfSirSol_exists_peak_of_one_lt_reproNum ha hγ hb_pos hb_mono hb_diff hsol hp₀_y hR0
  have heq : ∀ t : ℝ, 0 ≤ t → reproNum b a γ (sol t) = 1 → t = tHat := by
    intro t ht hR
    rcases lt_trichotomy t tHat with h1 | rfl | h2
    · linarith [hgt t ⟨ht, h1⟩]
    · rfl
    · linarith [hlt t h2]
  exact (heq t₁ ht₁ hR₁).trans (heq t₂ ht₂ hR₂).symm

/-- Global peak maximality: at a supercritical peak time `tHat > 0` where
`reproNum b a γ (sol tHat) = 1`, `(sol t).2 ≤ (sol tHat).2` for every `t ≥ 0`. -/
theorem bfSirSol_snd_le_peak {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) (hp₀_y : 0 < p₀.2) (hR0 : 1 < reproNum b a γ p₀)
    {tHat : ℝ} (htHat : 0 ≤ tHat) (hR_hat : reproNum b a γ (sol tHat) = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (sol t).2 ≤ (sol tHat).2 := by
  obtain ⟨tStar, htStar_pos, hR_star, hmono, hanti, _, _⟩ :=
    bfSirSol_exists_peak_of_one_lt_reproNum ha hγ hb_pos hb_mono hb_diff hsol hp₀_y hR0
  have h_eq : tHat = tStar :=
    bfSirSol_peak_time_unique ha hγ hb_pos hb_mono hb_diff hsol hp₀_y hR0
      htHat htStar_pos.le hR_hat hR_star
  subst h_eq
  rcases le_total t tHat with hle | hge
  · exact hmono.monotoneOn ⟨ht, hle⟩ ⟨htHat, le_rfl⟩ hle
  · exact hanti.antitoneOn le_rfl hge hge

/-- Specialization of `bfSirSol_peak_unimodality` to the canonical trajectory `bfSirTraj`. -/
theorem bfSirTraj_peak_unimodality {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetS)
    (hp₀_y : 0 < p₀.2) :
    (reproNum b a γ p₀ ≤ 1 → StrictAntiOn (fun t ↦ (bfSirTraj b a γ p₀ t).2) (Ici 0)) ∧
      (1 < reproNum b a γ p₀ →
        ∃ tHat > (0 : ℝ),
          reproNum b a γ (bfSirTraj b a γ p₀ tHat) = 1 ∧
          StrictMonoOn (fun t ↦ (bfSirTraj b a γ p₀ t).2) (Icc 0 tHat) ∧
          StrictAntiOn (fun t ↦ (bfSirTraj b a γ p₀ t).2) (Ici tHat) ∧
          (∀ t ∈ Ico 0 tHat, 1 < reproNum b a γ (bfSirTraj b a γ p₀ t)) ∧
          (∀ t ∈ Ioi tHat, reproNum b a γ (bfSirTraj b a γ p₀ t) < 1)) :=
  bfSirSol_peak_unimodality ha hγ hb_pos hb_mono hb_diff
    (bfSirTraj_spec ha hγ hb_diff.continuousOn hp₀) hp₀_y

end Papers.arxiv_2509_12257
