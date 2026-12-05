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

public import Papers.arxiv_2509_12257.FeedbackUniqueness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Behavioral-Feedback SIR Optimal Control: Feedback Cost Characterization

Formalization of the explicit feedback control cost characterization (Proposition 4,
`\eqref{Ju*}`) from Section 4 (`sec:opt`) of `CDC_bfSIR_revision.tex` by
Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, and Francesca Parise,
*Behavioral-feedback SIR epidemic model: analysis and control* (`arXiv:2509.12257v1`), re-exporting
`FeedbackUniqueness` and `FeedbackPolicy`.

## Main declarations

* `jStar` (`jStar_def`): real-valued feedback control cost `J(u* | p₀)`.
* `controlCost_feedbackControl_lt_top`, `optimalValue_lt_top`: finiteness of the feedback cost and
  optimal value on `belowThresholdD yBar`.
* `controlCost_feedbackControl_eq_zero_of_mem_regionMinus`, `jStar_eq_zero_of_mem_regionMinus`:
  vanishing of the feedback cost on `regionMinus b a γ yBar`.
* `controlCost_feedbackControl_eq_integral_of_mem_regionPlus`,
  `jStar_eq_integral_of_mem_regionPlus`, `jStar_pos_of_mem_regionPlus`, `jStar_eq_piecewise`:
  integral representation, positivity on `regionPlus b a γ yBar`, and piecewise
  characterization (`\label{prop:Ju*}`, `\eqref{Ju*}`).

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 4 (`sec:opt`), Proposition 4 (`\label{prop:Ju*}`, `\eqref{Ju*}`).
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval

namespace Papers.arxiv_2509_12257

/-! ### Feedback Cost Characterization -/

section FeedbackCost

/-- Real-valued cost `J(u* | p₀)` of the closed-loop feedback policy starting from `p₀`. -/
def jStar (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) : ℝ :=
  (controlCost (feedbackControl b a γ yBar p₀)).toReal

/-- Defining equality for `jStar`. -/
theorem jStar_def (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) :
    jStar b a γ yBar p₀ = (controlCost (feedbackControl b a γ yBar p₀)).toReal :=
  rfl

/-- For every `p₀ ∈ belowThresholdD yBar`, the feedback control has finite cost. -/
theorem controlCost_feedbackControl_lt_top {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ belowThresholdD yBar) :
    controlCost (feedbackControl b a γ yBar p₀) < ⊤ := by
  have hu := isPiecewiseContinuousControl_feedbackControl ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  rcases (regionMinus_union_regionPlus b a γ yBar).symm.subset hp₀ with hp₀_minus | hp₀_plus
  · exact controlCost_lt_top_of_eq_zero_Ioi hu le_rfl fun t ht ↦
      feedbackControl_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hp₀_minus ht.le
  · exact controlCost_lt_top_of_eq_zero_Ioi hu
      ((firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp₀_plus).1.trans
        (firstHitTime_lt_feedbackExitTime ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus).le)
      fun t ht ↦ feedbackControl_eq_zero_phase3 ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus ht.le

/-- For every `p₀ ∈ belowThresholdD yBar`, the optimal value is finite. -/
theorem optimalValue_lt_top {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ belowThresholdD yBar) :
    optimalValue b a γ yBar p₀ < ⊤ :=
  (optimalValue_le_controlCost_feedbackControl ha hγ hb_pos hb_mono hb_diff hyBar hp₀).trans_lt
    (controlCost_feedbackControl_lt_top ha hγ hb_pos hb_mono hb_diff hyBar hp₀)

/-- On `regionMinus b a γ yBar`, the feedback control incurs zero cost (`ℝ≥0∞`). -/
theorem controlCost_feedbackControl_eq_zero_of_mem_regionMinus {b : ℝ → ℝ} {a γ yBar : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ regionMinus b a γ yBar) :
    controlCost (feedbackControl b a γ yBar p₀) = 0 :=
  (controlCost_congr (v := (0 : ℝ → ℝ)) fun _ ht ↦
    feedbackControl_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hp₀ ht).trans
    controlCost_zero

/-- On `regionMinus b a γ yBar`, `jStar b a γ yBar p₀ = 0`. -/
theorem jStar_eq_zero_of_mem_regionMinus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionMinus b a γ yBar) : jStar b a γ yBar p₀ = 0 := by
  simp [jStar_def,
    controlCost_feedbackControl_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hp₀]

private lemma rho_nonneg_on_Icc_xBar_hitSusceptible {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) :
    ∀ x ∈ Icc (xBar b a γ yBar) (hitSusceptible b a γ yBar p₀), 0 ≤ rho b a γ (x, yBar) := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp₀
  intro x hx
  have hR1 : 1 ≤ reproNum b a γ (x, yBar) := by
    rw [← reproNum_xBar_eq_one ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt]
    exact (reproNum_strictMonoOn_fst ha hγ hb_pos hb_mono hyBar.1.le).monotoneOn
      ⟨hxBar_ioo.1.le, hxBar_ioo.2.le.trans (by linarith [hyBar.1])⟩
      ⟨(hxBar_ioo.1.trans_le hx.1).le, hx.2.trans (hioc.2.trans (by linarith [hyBar.1]))⟩ hx.1
  exact (rho_nonneg_iff (zero_lt_one.trans_le hR1)).mpr hR1

/-- On `regionPlus b a γ yBar`, the `ℝ≥0∞`-valued feedback control cost equals
`ENNReal.ofReal ((1 / (γ * yBar)) * ∫ x in xBar..h(p₀), ρ(x, yBar))`. -/
theorem controlCost_feedbackControl_eq_integral_of_mem_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ regionPlus b a γ yBar) :
    controlCost (feedbackControl b a γ yBar p₀) =
      ENNReal.ofReal ((1 / (γ * yBar)) *
        ∫ x in (xBar b a γ yBar)..(hitSusceptible b a γ yBar p₀), rho b a γ (x, yBar)) := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp₀
  let t₁ := firstHitTime b a γ yBar p₀; let x₁ := hitSusceptible b a γ yBar p₀
  let t₂ := feedbackExitTime b a γ yBar p₀
  have ht1_nn : 0 ≤ t₁ := (firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp₀).1
  have ht12 := firstHitTime_lt_feedbackExitTime ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  have hu := isPiecewiseContinuousControl_feedbackControl ha hγ hb_pos hb_mono hb_diff hyBar hp₀.1
  rw [controlCost_eq_of_eq_on_Icc hu (ht1_nn.trans ht12.le) fun t ht ↦
    feedbackControl_eq_zero_phase3 ha hγ hb_pos hb_mono hb_diff hyBar hp₀ ht.le]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hu.intervalIntegrable le_rfl ht1_nn)
    (hu.intervalIntegrable ht1_nn (ht1_nn.trans ht12.le))).symm
  have hfirst : ∫ t in (0 : ℝ)..t₁, feedbackControl b a γ yBar p₀ t = 0 := by
    have hcongr : ∫ t in (0 : ℝ)..t₁, feedbackControl b a γ yBar p₀ t =
        ∫ _ in (0 : ℝ)..t₁, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(Set.countable_singleton t₁).ae_notMem volume] with t ht_ne ht_mem
      rw [uIoc_of_le ht1_nn] at ht_mem
      exact feedbackControl_eq_zero_phase1 ha hγ hb_pos hb_mono hb_diff hp₀
        ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 ht_ne⟩
    rw [hcongr, intervalIntegral.integral_zero]
  let g : ℝ → ℝ := fun t ↦ x₁ - γ * yBar * (t - t₁)
  have hsecond : ∫ t in t₁..t₂, feedbackControl b a γ yBar p₀ t =
      ∫ t in t₁..t₂, rho b a γ (g t, yBar) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton t₂).ae_notMem volume] with t ht_ne ht_mem
    rw [uIoc_of_le ht12.le] at ht_mem
    exact feedbackControl_eq_rho_phase2 ha hγ hb_pos hb_mono hb_diff hyBar hp₀
      ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 ht_ne⟩
  have hrho_cont := continuousOn_rho_line (a := a) (γ := γ) (yBar := yBar)
    hb_pos hb_diff.continuousOn
  let H : ℝ → ℝ := fun u ↦ ∫ x in (xBar b a γ yBar)..u, rho b a γ (x, yBar)
  have hH_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt H (rho b a γ (u, yBar)) u := fun u hu_ioo ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hrho_cont.mono (ordConnected_Ioo.uIcc_subset
        ⟨hxBar_ioo.1, hxBar_ioo.2.trans (by linarith [hyBar.1])⟩ hu_ioo)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hrho_cont u hu_ioo)
      (hrho_cont.continuousAt (isOpen_Ioo.mem_nhds hu_ioo))
  let F : ℝ → ℝ := fun t ↦ -(1 / (γ * yBar)) * H (g t)
  have hF_deriv : ∀ t ∈ [[t₁, t₂]], HasDerivAt F (rho b a γ (g t, yBar)) t := fun t ht ↦ by
    rw [uIcc_of_le ht12.le] at ht
    have hm := feedbackTraj_phase2_mem_Icc hγ hyBar ht
    have hg_d : HasDerivAt g (-(γ * yBar)) t :=
      ((hasDerivAt_const t x₁).sub
        (((hasDerivAt_id' t).sub_const t₁).const_mul (γ * yBar))).congr_deriv (by ring)
    refine (((hH_deriv (g t) ⟨hxBar_ioo.1.trans_le hm.1,
      hm.2.trans_lt (hioc.2.trans_lt (by linarith [hyBar.1]))⟩).comp t
      hg_d).const_mul (-(1 / (γ * yBar)))).congr_deriv ?_
    field_simp [hγ.ne', hyBar.1.ne']
  have hFt₂ : F t₂ = 0 := by
    dsimp [F, g, t₂, x₁, t₁]; rw [hitSusceptible_sub_exit_eq_xBar hγ hyBar p₀]; simp [H]
  have hFt₁ : F t₁ = -(1 / (γ * yBar)) * H x₁ := by dsimp [F, g]; ring_nf
  rw [hsplit, hfirst, zero_add, hsecond, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    ((continuousOn_rho_phase2 ha hγ hb_pos hb_mono hb_diff hyBar hp₀).intervalIntegrable_of_Icc
      ht12.le), hFt₂, hFt₁]
  congr 1; dsimp [H]; ring

/-- On `regionPlus b a γ yBar`, `jStar b a γ yBar p₀` equals
`(1 / (γ * yBar)) * ∫ x in xBar..h(p₀), ρ(x, yBar)`. -/
theorem jStar_eq_integral_of_mem_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) :
    jStar b a γ yBar p₀ = (1 / (γ * yBar)) *
      ∫ x in (xBar b a γ yBar)..(hitSusceptible b a γ yBar p₀), rho b a γ (x, yBar) := by
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar
    (one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀) hp₀
  have hnn : 0 ≤ (1 / (γ * yBar)) *
      ∫ x in (xBar b a γ yBar)..(hitSusceptible b a γ yBar p₀), rho b a γ (x, yBar) :=
    mul_nonneg (one_div_nonneg.mpr (mul_pos hγ hyBar.1).le) (intervalIntegral.integral_nonneg
      hioc.1.le (rho_nonneg_on_Icc_xBar_hitSusceptible ha hγ hb_pos hb_mono hb_diff hyBar hp₀))
  rw [jStar_def, controlCost_feedbackControl_eq_integral_of_mem_regionPlus ha hγ hb_pos hb_mono
    hb_diff hyBar hp₀, ENNReal.toReal_ofReal hnn]

/-- On `regionPlus b a γ yBar`, the feedback cost `jStar b a γ yBar p₀` is strictly positive. -/
theorem jStar_pos_of_mem_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) :
    0 < jStar b a γ yBar p₀ := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp₀
  rw [jStar_eq_integral_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀]
  refine mul_pos (one_div_pos.mpr (mul_pos hγ hyBar.1)) (intervalIntegral.integral_pos hioc.1
    ((continuousOn_rho_line (a := a) (γ := γ) (yBar := yBar) hb_pos
      hb_diff.continuousOn).mono fun x hx ↦
        ⟨hxBar_ioo.1.trans_le hx.1, hx.2.trans_lt (hioc.2.trans_lt (by linarith [hyBar.1]))⟩)
    (fun x hx ↦ rho_nonneg_on_Icc_xBar_hitSusceptible ha hγ hb_pos hb_mono hb_diff hyBar hp₀ x
      (Ioc_subset_Icc_self hx))
    ⟨hitSusceptible b a γ yBar p₀, right_mem_Icc.mpr hioc.1.le,
      rho_hitSusceptible_pos ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp₀⟩)

/-- Piecewise characterization of `jStar` over the entire sub-threshold region
`belowThresholdD yBar` (`\label{prop:Ju*}`, `\eqref{Ju*}`). -/
theorem jStar_eq_piecewise {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ belowThresholdD yBar) :
    jStar b a γ yBar p₀ =
      let _ := Classical.propDecidable
      if p₀ ∈ regionMinus b a γ yBar then 0
      else (1 / (γ * yBar)) *
        ∫ x in (xBar b a γ yBar)..(hitSusceptible b a γ yBar p₀), rho b a γ (x, yBar) := by
  classical
  by_cases hminus : p₀ ∈ regionMinus b a γ yBar
  · rw [ite_eq_left hminus]
    exact jStar_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hminus
  · rw [ite_eq_right hminus, jStar_eq_integral_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar
      (((regionMinus_union_regionPlus b a γ yBar).symm.subset hp₀).resolve_left hminus)]

end FeedbackCost

end Papers.arxiv_2509_12257
