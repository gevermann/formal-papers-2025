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

public import Papers.arxiv_2509_12257.HJBEquation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Behavioral-Feedback SIR Optimal Control: Singularity on `Γ` and Domain Witness

Formalization of the non-differentiability of the feedback cost `jStar` along the critical
curve `Γ` and the non-degenerate intended-domain parameter witness from Section 4 of Martina Alutto,
Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, and Francesca Parise, *Behavioral-feedback SIR
epidemic model: analysis and control* (`arXiv:2509.12257v1`).

## Main declarations

* **Non-differentiability on `Γ`**: `jStar_ge_linear_psiFn_sub`,
  `not_differentiableWithinAt_jStar_of_mem_gammaCurve`.
* **Non-degenerate intended-domain witness**: `witnessB` (`witnessB_def`),
  `intended_domain_witness`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 4 (`sec:opt`), non-differentiability of `jStar` along `Γ` and non-degenerate parameter
  witness, verified under standard Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Interval

namespace Papers.arxiv_2509_12257

/-! ### 1. Non-Differentiability on `Γ` -/

section NonDifferentiability

/-- Explicit linear lower bound for `jStar` on `regionPlus` in terms of `ψ(q) - φ(yBar)`. -/
theorem jStar_ge_linear_psiFn_sub {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) {q : ℝ × ℝ}
    (hq : q ∈ regionPlus b a γ yBar) :
    (Real.exp (gFn b a γ (xBar b a γ yBar)) / (γ * yBar)) *
        (psiFn b a γ q - peakPhi b a γ yBar) ≤
      jStar b a γ yBar q := by
  have hb_cont := hb_diff.continuousOn
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hq
  let xB : ℝ := xBar b a γ yBar
  let hq_x : ℝ := hitSusceptible b a γ yBar q
  have hsub_ioo : Icc xB hq_x ⊆ Ioo 0 1 := fun x hx ↦
    ⟨hxBar_ioo.1.trans_le hx.1, hx.2.trans_lt (hioc.2.trans_lt (by linarith [hyBar.1]))⟩
  have hderiv : ∀ x ∈ [[xB, hq_x]],
      HasDerivAt (thetaFn b a γ yBar) (Real.exp (-gFn b a γ x) * rho b a γ (x, yBar)) x := by
    intro x hx
    rw [uIcc_of_le hioc.1.le] at hx
    exact hasDerivAt_thetaFn hb_pos hb_cont (hsub_ioo hx)
  have hint_cont : ContinuousOn (fun x ↦ Real.exp (-gFn b a γ x) * rho b a γ (x, yBar))
      (Icc xB hq_x) := by
    have hg_cont : ContinuousOn (fun x ↦ Real.exp (-gFn b a γ x)) (Icc xB hq_x) :=
      Real.continuous_exp.comp_continuousOn
        ((continuousOn_gFn hb_pos hb_cont).neg.mono fun _ hx ↦ Ioo_subset_Ioc_self (hsub_ioo hx))
    have hrho_cont : ContinuousOn (fun x ↦ rho b a γ (x, yBar)) (Icc xB hq_x) :=
      (continuousOn_rho_line hb_pos hb_cont).mono hsub_ioo
    exact hg_cont.mul hrho_cont
  have hdiff_eq : psiFn b a γ q - peakPhi b a γ yBar =
      ∫ x in xB..hq_x, Real.exp (-gFn b a γ x) * rho b a γ (x, yBar) := by
    rw [← thetaFn_hitSusceptible_eq_psiFn ha hγ hb_pos hb_mono hb_diff hq,
      peakPhi_yBar_eq_psiFn_xBar, ← thetaFn_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hint_cont.intervalIntegrable_of_Icc hioc.1.le)]
  have hrho_cont_line : ContinuousOn (fun x ↦ rho b a γ (x, yBar)) (Icc xB hq_x) :=
    (continuousOn_rho_line hb_pos hb_cont).mono hsub_ioo
  have hle_pt : ∀ x ∈ Icc xB hq_x,
      Real.exp (-gFn b a γ x) * rho b a γ (x, yBar) ≤
        Real.exp (-gFn b a γ xB) * rho b a γ (x, yBar) := by
    intro x hx
    have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hsub_ioo hx)
    have hR1 : 1 ≤ reproNum b a γ (x, yBar) := by
      rw [← reproNum_xBar_eq_one ha hγ hb_pos hb_mono hb_cont hyBar hR_gt]
      exact (reproNum_strictMonoOn_fst ha hγ hb_pos hb_mono hyBar.1.le).monotoneOn
        ⟨hxBar_ioo.1.le, hxBar_ioo.2.le.trans (by linarith [hyBar.1])⟩ hx_icc hx.1
    have hrho_nn : 0 ≤ rho b a γ (x, yBar) :=
      (rho_nonneg_iff (zero_lt_one.trans_le hR1)).mpr hR1
    have hg_le : gFn b a γ xB ≤ gFn b a γ x :=
      monotoneOn_gFn ha hγ hb_pos hb_cont (Ioo_subset_Ioc_self ⟨hxBar_ioo.1,
        by linarith [hxBar_ioo.2, hyBar.1]⟩) (Ioo_subset_Ioc_self (hsub_ioo hx)) hx.1
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hg_le)) hrho_nn
  have hint_le : psiFn b a γ q - peakPhi b a γ yBar ≤
      Real.exp (-gFn b a γ xB) * ∫ x in xB..hq_x, rho b a γ (x, yBar) := by
    rw [hdiff_eq, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hioc.1.le
      (hint_cont.intervalIntegrable_of_Icc hioc.1.le)
      ((continuousOn_const.mul hrho_cont_line).intervalIntegrable_of_Icc hioc.1.le) hle_pt
  have hfac_pos : 0 < Real.exp (gFn b a γ xB) / (γ * yBar) :=
    div_pos (Real.exp_pos _) (mul_pos hγ hyBar.1)
  have hmul := mul_le_mul_of_nonneg_left hint_le hfac_pos.le
  rw [jStar_eq_integral_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hq]
  refine hmul.trans_eq ?_
  dsimp only [xB, hq_x]
  rw [Real.exp_neg]
  field_simp [(Real.exp_pos (gFn b a γ (xBar b a γ yBar))).ne']

private lemma mem_belowThresholdD_dir {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ gammaCurve b a γ yBar) {v : ℝ × ℝ} (hv1 : v.1 < 0) (hv2 : 0 ≤ v.2)
    (hv_sum : v.1 + v.2 ≤ 0) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) δ,
      p + t • v ∈ belowThresholdD yBar ∧ p + t • v ∈ Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp.1.1.1 fun h0 ↦ by
    have hr0 : reproNum b a γ p = 0 := by simp [reproNum_def, ← h0]
    linarith [hp.2.1]
  have hp2_lt : p.2 < yBar := snd_lt_yBar_of_mem_gammaCurve ha hγ hb_pos hb_mono hb_diff hyBar hp
  let δ : ℝ := min (p.1 / (2 * (-v.1))) ((yBar - p.2) / (v.2 + 1))
  have hδ_pos : 0 < δ := lt_min (div_pos hp1_pos (mul_pos zero_lt_two (neg_pos.mpr hv1)))
    (div_pos (sub_pos.mpr hp2_lt) (by linarith))
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have htc : t * (-v.1) ≤ p.1 / 2 := by
    have ht1 : t ≤ p.1 / (2 * (-v.1)) := ht.2.trans (min_le_left _ _)
    calc t * (-v.1) ≤ (p.1 / (2 * (-v.1))) * (-v.1) :=
          mul_le_mul_of_nonneg_right ht1 (neg_pos.mpr hv1).le
      _ = p.1 / 2 := by field_simp [hv1.ne]
  have hq1_pos : 0 < (p + t • v).1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linarith
  have hq1_le : (p + t • v).1 ≤ 1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have htv1 : t * v.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hv1.le
    linarith [hp.1.1.1, hp.1.1.2.1, hp.1.1.2.2]
  have hq2_nn : 0 ≤ (p + t • v).2 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linarith [hp.1.1.2.1, mul_nonneg ht.1 hv2]
  have hq2_le : (p + t • v).2 ≤ yBar := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have ht2 : t ≤ (yBar - p.2) / (v.2 + 1) := ht.2.trans (min_le_right _ _)
    have htv2 : t * v.2 ≤ ((yBar - p.2) / (v.2 + 1)) * (v.2 + 1) :=
      (mul_le_mul_of_nonneg_right ht2 hv2).trans
        (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_nonneg.mpr hp2_lt.le)
          (by linarith)))
    have hcancel : ((yBar - p.2) / (v.2 + 1)) * (v.2 + 1) = yBar - p.2 := by
      field_simp [(by linarith : v.2 + 1 ≠ 0)]
    linarith
  have hq_sum : (p + t • v).1 + (p + t • v).2 ≤ 1 := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc p.1 + t * v.1 + (p.2 + t * v.2) = (p.1 + p.2) + t * (v.1 + v.2) := by ring
      _ ≤ 1 + 0 := add_le_add hp.1.1.2.2 (mul_nonpos_of_nonneg_of_nonpos ht.1 hv_sum)
      _ = 1 := add_zero 1
  exact ⟨⟨⟨hq1_pos.le, hq2_nn, hq_sum⟩, hq2_le⟩, ⟨⟨hq1_pos, hq1_le⟩, mem_univ _⟩⟩

private lemma hasDerivWithinAt_ray {p v : ℝ × ℝ} {δ : ℝ} :
    HasDerivWithinAt (fun t : ℝ ↦ p + t • v) v (Icc 0 δ) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  rw [one_smul] at h
  exact h.hasDerivWithinAt

private lemma fderiv_comp_ray_eq_zero {b : ℝ → ℝ} {a γ yBar : ℝ} {p v : ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt (jStar b a γ yBar) L (belowThresholdD yBar) p)
    {δ : ℝ} (hδ : 0 < δ) (hmem : ∀ t ∈ Icc (0 : ℝ) δ, p + t • v ∈ belowThresholdD yBar)
    (hj0 : ∀ t ∈ Ioo (0 : ℝ) δ, jStar b a γ yBar (p + t • v) = 0)
    (hjp : jStar b a γ yBar p = 0) :
    L v = 0 := by
  have hL' : HasFDerivWithinAt (jStar b a γ yBar) L (belowThresholdD yBar) (p + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hL
  have hcomp :=
    hL'.comp_hasDerivWithinAt (0 : ℝ) (hasDerivWithinAt_ray (p := p) (v := v) (δ := δ)) hmem
  change HasDerivWithinAt (fun t : ℝ ↦ jStar b a γ yBar (p + t • v)) (L v) (Icc 0 δ) 0 at hcomp
  have hev : (fun t : ℝ ↦ jStar b a γ yBar (p + t • v)) =ᶠ[𝓝[Icc (0 : ℝ) δ] 0] 0 := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hδ] with t ht_lt ht_icc
    rcases ht_icc.1.eq_or_lt with rfl | ht_pos
    · simpa using hjp
    · exact hj0 t ⟨ht_pos, ht_lt⟩
  have h0 : HasDerivWithinAt (fun t : ℝ ↦ jStar b a γ yBar (p + t • v)) 0 (Icc 0 δ) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) δ) (0 : ℝ)).congr_of_eventuallyEq hev
      (by simpa using hjp)
  exact ((uniqueDiffOn_Icc hδ) 0 ⟨le_rfl, hδ.le⟩).eq_deriv _ hcomp h0

private lemma fderiv_ray_eq_zero_of_psi_deriv_neg {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) {p v : ℝ × ℝ}
    (hp : p ∈ gammaCurve b a γ yBar) {L : ℝ × ℝ →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt (jStar b a γ yBar) L (belowThresholdD yBar) p)
    (hv1 : v.1 < 0) (hv2 : 0 ≤ v.2) (hv_sum : v.1 + v.2 ≤ 0)
    (hneg : ((Real.exp (-gFn b a γ p.1) * rho b a γ p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Real.exp (-gFn b a γ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) v < 0) :
    L v = 0 := by
  have hb_cont := hb_diff.continuousOn
  have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp.1.1.1 fun h0 ↦ by
    have hr0 : reproNum b a γ p = 0 := by simp [reproNum_def, ← h0]
    linarith [hp.2.1]
  have hp_ioc : p ∈ Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨⟨hp1_pos, (mem_Icc_of_mem_stateSetS hp.1.1).1.2⟩, mem_univ _⟩
  have hpsi_p : psiFn b a γ p = peakPhi b a γ yBar :=
    gammaCurve_mem_psiFn_eq ha hγ hb_pos hb_mono hb_diff hp
  have hjp : jStar b a γ yBar p = 0 := jStar_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono
    hb_diff hyBar (gammaCurve_subset_regionMinus b a γ yBar hp)
  obtain ⟨δ₀, hδ₀, hmem₀⟩ := mem_belowThresholdD_dir ha hγ hb_pos hb_mono hb_diff hyBar hp
    hv1 hv2 hv_sum
  have hpsi_fderiv' : HasFDerivWithinAt (psiFn b a γ)
      ((Real.exp (-gFn b a γ p.1) * rho b a γ p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.exp (-gFn b a γ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (p + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hasFDerivWithinAt_psiFn (a := a) (γ := γ)
      hb_pos hb_cont hp_ioc
  have hpsi_d := hpsi_fderiv'.comp_hasDerivWithinAt (0 : ℝ) hasDerivWithinAt_ray
    (fun t ht ↦ (hmem₀ t ht).2)
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
    (hpsi_d.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hδ₀ : Icc (0 : ℝ) δ₀ ∈ 𝓝[≥] (0 : ℝ)))
  have hIci_sdiff : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
    ext u; simp [lt_iff_le_and_ne, ne_comm]
  rw [hIci_sdiff] at hslope
  change Tendsto (slope (fun s ↦ psiFn b a γ (p + s • v)) 0) (𝓝[>] (0 : ℝ)) (𝓝 _) at hslope
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun s ↦ psiFn b a γ (p + s • v)) 0 t < 0 :=
    hslope (Iio_mem_nhds hneg)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.inter_mem hev (Ioo_mem_nhdsGT hδ₀))
  let δ' : ℝ := min δ δ₀
  have hδ'_pos : 0 < δ' := lt_min hδ hδ₀
  refine fderiv_comp_ray_eq_zero hL hδ'_pos
    (fun t ht ↦ (hmem₀ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).1) (fun t ht ↦ ?_) hjp
  have ht_in : t ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 :=
    ⟨by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2.trans_le (min_le_left _ _), ht.1⟩
  have hlt0 : slope (fun s ↦ psiFn b a γ (p + s • v)) 0 t < 0 := (hδ_ball ht_in).1
  rw [slope_def_field, sub_zero, zero_smul, add_zero, hpsi_p] at hlt0
  have hpsi_lt : psiFn b a γ (p + t • v) < peakPhi b a γ yBar := by
    have hnum := (div_lt_iff₀ ht.1).mp hlt0
    linarith
  have hq_minus : p + t • v ∈ regionMinus b a γ yBar := by
    refine ((regionMinus_union_regionPlus b a γ yBar).symm.subset
      (hmem₀ t ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩).1).resolve_right
      fun hq_plus ↦ ?_
    have hq_gt :=
      (mem_regionPlus_iff_psiFn_gt ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mp hq_plus
    linarith
  exact jStar_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hq_minus

/-- For every `p ∈ gammaCurve b a γ yBar` (including `p.2 = 0`, `p.1 + p.2 = 1`, and `(1, 0)`),
`jStar b a γ yBar` is not differentiable within `belowThresholdD yBar` at `p`. -/
theorem not_differentiableWithinAt_jStar_of_mem_gammaCurve {b : ℝ → ℝ} {a γ yBar : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) {p : ℝ × ℝ}
    (hp : p ∈ gammaCurve b a γ yBar) :
    ¬ DifferentiableWithinAt ℝ (jStar b a γ yBar) (belowThresholdD yBar) p := by
  intro hdiff
  let L := fderivWithin ℝ (jStar b a γ yBar) (belowThresholdD yBar) p
  have hL : HasFDerivWithinAt (jStar b a γ yBar) L (belowThresholdD yBar) p :=
    hdiff.hasFDerivWithinAt
  have hb_cont := hb_diff.continuousOn
  have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp.1.1.1 fun h0 ↦ by
    have hr0 : reproNum b a γ p = 0 := by simp [reproNum_def, ← h0]
    linarith [hp.2.1]
  have hp_ioc : p ∈ Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨⟨hp1_pos, (mem_Icc_of_mem_stateSetS hp.1.1).1.2⟩, mem_univ _⟩
  have hpsi_fderiv := hasFDerivWithinAt_psiFn (a := a) (γ := γ) hb_pos hb_cont hp_ioc
  have hpsi_p : psiFn b a γ p = peakPhi b a γ yBar :=
    gammaCurve_mem_psiFn_eq ha hγ hb_pos hb_mono hb_diff hp
  have hjp : jStar b a γ yBar p = 0 := jStar_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono
    hb_diff hyBar (gammaCurve_subset_regionMinus b a γ yBar hp)
  have hrho_pos : 0 < rho b a γ p := (rho_pos_iff (zero_lt_one.trans hp.2.1)).mpr hp.2.1
  have hrho_lt : rho b a γ p < 1 := rho_lt_one (zero_lt_one.trans hp.2.1)
  have hL_fst : L (1, 0) = 0 := by
    have hneg : ((Real.exp (-gFn b a γ p.1) * rho b a γ p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.exp (-gFn b a γ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (-1, 0) < 0 := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, add_zero]
      nlinarith [Real.exp_pos (-gFn b a γ p.1), hrho_pos]
    have hL_neg : L (-1, 0) = 0 := fderiv_ray_eq_zero_of_psi_deriv_neg ha hγ hb_pos hb_mono
      hb_diff hyBar hR_gt hp hL (v := (-1, 0)) (by norm_num) le_rfl (by norm_num) hneg
    have h1 : L ((1 : ℝ), (0 : ℝ)) = -L ((-1 : ℝ), (0 : ℝ)) := by
      rw [← map_neg]; congr 1; ext <;> simp
    rw [h1, hL_neg, neg_zero]
  have hL_snd : L (0, 1) = 0 := by
    let c : ℝ := max 1 (2 / rho b a γ p)
    have hc_ge1 : 1 ≤ c := le_max_left _ _
    have hc_ge2 : 2 / rho b a γ p ≤ c := le_max_right _ _
    let v₂ : ℝ × ℝ := (-c, 1)
    have hneg : ((Real.exp (-gFn b a γ p.1) * rho b a γ p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.exp (-gFn b a γ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) v₂ < 0 := by
      simp only [v₂, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
      have h2_le : 2 ≤ c * rho b a γ p := (div_le_iff₀ hrho_pos).mp hc_ge2
      have hfac_neg : rho b a γ p * (-c) + 1 < 0 := by linarith
      have hexp_pos : 0 < Real.exp (-gFn b a γ p.1) := Real.exp_pos _
      nlinarith
    have hLv₂ : L v₂ = 0 := fderiv_ray_eq_zero_of_psi_deriv_neg ha hγ hb_pos hb_mono hb_diff hyBar
      hR_gt hp hL (v := v₂) (by dsimp [v₂]; linarith) zero_le_one (by dsimp [v₂]; linarith) hneg
    have hv₂_eq : v₂ = (-c) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [v₂]
    rw [hv₂_eq, map_add, map_smul, hL_fst, smul_zero, zero_add] at hLv₂
    exact hLv₂
  have hL_zero : L = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul, hL_fst, hL_snd, smul_zero, smul_zero, add_zero, zero_apply]
  rw [hL_zero] at hL
  let v₃ : ℝ × ℝ := (-1, 1)
  have hp2_lt : p.2 < yBar := snd_lt_yBar_of_mem_gammaCurve ha hγ hb_pos hb_mono hb_diff hyBar hp
  let δ₃ : ℝ := min (p.1 / 2) (yBar - p.2)
  have hδ₃_pos : 0 < δ₃ := lt_min (half_pos hp1_pos) (sub_pos.mpr hp2_lt)
  have hmem₃ : ∀ t ∈ Icc (0 : ℝ) δ₃,
      p + t • v₃ ∈ belowThresholdD yBar ∧ p + t • v₃ ∈ Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    intro t ht
    have ht1 : t ≤ p.1 / 2 := ht.2.trans (min_le_left _ _)
    have ht2 : t ≤ yBar - p.2 := ht.2.trans (min_le_right _ _)
    have hq1_pos : 0 < (p + t • v₃).1 := by
      simp only [v₃, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith
    have hq1_le : (p + t • v₃).1 ≤ 1 := by
      simp only [v₃, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith [hp.1.1.2.1, hp.1.1.2.2, ht.1]
    have hq2_nn : 0 ≤ (p + t • v₃).2 := by
      simp only [v₃, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith [hp.1.1.2.1, ht.1]
    have hq2_le : (p + t • v₃).2 ≤ yBar := by
      simp only [v₃, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith
    have hq_sum : (p + t • v₃).1 + (p + t • v₃).2 ≤ 1 := by
      simp only [v₃, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linarith [hp.1.1.2.2]
    exact ⟨⟨⟨hq1_pos.le, hq2_nn, hq_sum⟩, hq2_le⟩, ⟨⟨hq1_pos, hq1_le⟩, mem_univ _⟩⟩
  have hL' : HasFDerivWithinAt (jStar b a γ yBar) (0 : ℝ × ℝ →L[ℝ] ℝ)
      (belowThresholdD yBar) (p + (0 : ℝ) • v₃) := by
    simpa only [zero_smul, add_zero] using hL
  have hj_d := hL'.comp_hasDerivWithinAt (0 : ℝ) hasDerivWithinAt_ray (fun t ht ↦ (hmem₃ t ht).1)
  have hIci_sdiff : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
    ext u; simp [lt_iff_le_and_ne, ne_comm]
  have hj_slope : Tendsto (slope (fun t ↦ jStar b a γ yBar (p + t • v₃)) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp
      (hj_d.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hδ₃_pos : Icc (0 : ℝ) δ₃ ∈ 𝓝[≥] (0 : ℝ)))
    rw [hIci_sdiff, zero_apply] at h
    exact h
  have hpsi_fderiv' : HasFDerivWithinAt (psiFn b a γ)
      ((Real.exp (-gFn b a γ p.1) * rho b a γ p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.exp (-gFn b a γ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (p + (0 : ℝ) • v₃) := by
    simpa only [zero_smul, add_zero] using hpsi_fderiv
  have hpsi_d := hpsi_fderiv'.comp_hasDerivWithinAt (0 : ℝ) hasDerivWithinAt_ray
    (fun t ht ↦ (hmem₃ t ht).2)
  let m : ℝ := Real.exp (-gFn b a γ p.1) * (1 - rho b a γ p)
  have hm_pos : 0 < m := mul_pos (Real.exp_pos _) (sub_pos.mpr hrho_lt)
  have hpsi_deriv_eq : ((Real.exp (-gFn b a γ p.1) * rho b a γ p) •
      ContinuousLinearMap.fst ℝ ℝ ℝ + Real.exp (-gFn b a γ p.1) •
      ContinuousLinearMap.snd ℝ ℝ ℝ) v₃ = m := by
    simp only [v₃, m, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  rw [hpsi_deriv_eq] at hpsi_d
  have hpsi_slope :
      Tendsto (slope (fun t ↦ psiFn b a γ (p + t • v₃)) 0) (𝓝[>] (0 : ℝ)) (𝓝 m) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp
      (hpsi_d.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hδ₃_pos : Icc (0 : ℝ) δ₃ ∈ 𝓝[≥] (0 : ℝ)))
    rw [hIci_sdiff] at h
    exact h
  let K : ℝ := Real.exp (gFn b a γ (xBar b a γ yBar)) / (γ * yBar)
  have hK_pos : 0 < K := div_pos (Real.exp_pos _) (mul_pos hγ hyBar.1)
  have hev_Ioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 δ₃ := Ioo_mem_nhdsGT hδ₃_pos
  have hev_R : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < reproNum b a γ (p + t • v₃) := by
    have hseg_cont : ContinuousOn (fun t : ℝ ↦ p + t • v₃) (Icc 0 δ₃) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hR_cont : ContinuousWithinAt (fun t : ℝ ↦ reproNum b a γ (p + t • v₃)) (Icc 0 δ₃) 0 :=
      ((continuousOn_reproNum ha hγ hb_cont).comp hseg_cont
        fun t ht ↦ (hmem₃ t ht).1.1) 0 ⟨le_rfl, hδ₃_pos.le⟩
    have hle_fil : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) δ₃] 0 :=
      nhdsWithin_le_of_mem (mem_of_superset hev_Ioo Ioo_subset_Icc_self)
    have hp0 : 1 < reproNum b a γ (p + (0 : ℝ) • v₃) := by
      simpa only [zero_smul, add_zero] using hp.2.1
    exact (hR_cont.eventually (Ioi_mem_nhds hp0)).filter_mono hle_fil
  have hev_psi : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      m / 2 < slope (fun s ↦ psiFn b a γ (p + s • v₃)) 0 t :=
    hpsi_slope (Ioi_mem_nhds (half_lt_self hm_pos))
  have hev_j : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slope (fun s ↦ jStar b a γ yBar (p + s • v₃)) 0 t < K * (m / 2) :=
    hj_slope (Iio_mem_nhds (mul_pos hK_pos (half_pos hm_pos)))
  obtain ⟨t, ht_ioo, htR, htpsi, htj⟩ :=
    (hev_Ioo.and (hev_R.and (hev_psi.and hev_j))).exists
  have ht_icc : t ∈ Icc (0 : ℝ) δ₃ := Ioo_subset_Icc_self ht_ioo
  have hqt_D : p + t • v₃ ∈ belowThresholdD yBar := (hmem₃ t ht_icc).1
  have hqt_y : 0 < (p + t • v₃).2 := by
    simp only [v₃, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    linarith [hp.1.1.2.1, ht_ioo.1]
  rw [slope_def_field, sub_zero, zero_smul, add_zero, hpsi_p] at htpsi
  rw [slope_def_field, sub_zero, zero_smul, add_zero, hjp, sub_zero] at htj
  have hpsi_gt : peakPhi b a γ yBar < psiFn b a γ (p + t • v₃) := by
    have h1 := (lt_div_iff₀ ht_ioo.1).mp htpsi
    linarith [mul_pos (half_pos hm_pos) ht_ioo.1]
  have hqt_plus : p + t • v₃ ∈ regionPlus b a γ yBar :=
    (mem_regionPlus_iff_psiFn_gt ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mpr
      ⟨hqt_D, htR, hqt_y, hpsi_gt⟩
  have hge := jStar_ge_linear_psiFn_sub ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hqt_plus
  change K * (psiFn b a γ (p + t • v₃) - peakPhi b a γ yBar) ≤
    jStar b a γ yBar (p + t • v₃) at hge
  have hge_slope :
      K * ((psiFn b a γ (p + t • v₃) - peakPhi b a γ yBar) / t) ≤
        jStar b a γ yBar (p + t • v₃) / t := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hge ht_ioo.1.le
  have hlow : K * (m / 2) < K * ((psiFn b a γ (p + t • v₃) - peakPhi b a γ yBar) / t) :=
    mul_lt_mul_of_pos_left htpsi hK_pos
  linarith

end NonDifferentiability

/-! ### 2. Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Concrete non-decreasing transmission-rate function `b(x) = 1 + x` for the intended-domain
witness. -/
def witnessB (x : ℝ) : ℝ := 1 + x

/-- Defining equality for `witnessB`. -/
theorem witnessB_def (x : ℝ) : witnessB x = 1 + x := by rfl

/-- Non-degenerate intended-domain witness: `(witnessB, 3 / 2, 1 / 20, 1 / 4)` satisfies all
standing model and threshold assumptions and makes `regionMinus`, `regionPlus` (with strictly
positive `jStar`), and `gammaCurve` simultaneously nonempty. -/
theorem intended_domain_witness :
    (0 : ℝ) ≤ 3 / 2 ∧
      (0 : ℝ) < 1 / 20 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < witnessB x) ∧
      MonotoneOn witnessB (Icc 0 1) ∧
      DifferentiableOn ℝ witnessB (Icc 0 1) ∧
      (1 / 4 : ℝ) ∈ Ioo 0 1 ∧
      1 < reproNum witnessB (3 / 2) (1 / 20) (1 - 1 / 4, 1 / 4) ∧
      (regionMinus witnessB (3 / 2) (1 / 20) (1 / 4)).Nonempty ∧
      (∃ p ∈ regionPlus witnessB (3 / 2) (1 / 20) (1 / 4),
        0 < jStar witnessB (3 / 2) (1 / 20) (1 / 4) p) ∧
      (gammaCurve witnessB (3 / 2) (1 / 20) (1 / 4)).Nonempty := by
  have ha : (0 : ℝ) ≤ 3 / 2 := by norm_num
  have hγ : (0 : ℝ) < 1 / 20 := by norm_num
  have hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < witnessB x := fun x hx ↦ by
    rw [witnessB_def]; linarith [hx.1]
  have hb_mono : MonotoneOn witnessB (Icc 0 1) := fun _ _ _ _ hxy ↦ by
    simpa [witnessB_def] using add_le_add_left hxy 1
  have hb_diff : DifferentiableOn ℝ witnessB (Icc 0 1) :=
    ((differentiable_const (1 : ℝ)).add differentiable_id).differentiableOn
  have hyBar : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hR_gt : 1 < reproNum witnessB (3 / 2) (1 / 20) (1 - 1 / 4, 1 / 4) := by
    rw [reproNum_apply, witnessB_def]; norm_num
  have hminus_ne : (regionMinus witnessB (3 / 2) (1 / 20) (1 / 4)).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, le_rfl, by norm_num⟩, by norm_num⟩, Or.inr (Or.inr rfl)⟩
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have htop_plus : (1 - 1 / 4, 1 / 4) ∈ regionPlus witnessB (3 / 2) (1 / 20) (1 / 4) :=
    (mk_yBar_mem_regionPlus_iff ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mpr
      ⟨hxBar_ioo.2, le_rfl⟩
  have hplus_pos : ∃ p ∈ regionPlus witnessB (3 / 2) (1 / 20) (1 / 4),
      0 < jStar witnessB (3 / 2) (1 / 20) (1 / 4) p :=
    ⟨(1 - 1 / 4, 1 / 4), htop_plus,
      jStar_pos_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar htop_plus⟩
  let x₀ : ℝ := xBar witnessB (3 / 2) (1 / 20) (1 / 4)
  let seg : ℝ → ℝ × ℝ := fun t ↦
    ((1 - t) * x₀ + t * (1 - 1 / 4), (1 - t) * (1 / 8) + t * (1 / 4))
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ belowThresholdD (1 / 4) := by
    intro t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hfst_nn : 0 ≤ (seg t).1 :=
      add_nonneg (mul_nonneg h1t hxBar_ioo.1.le) (mul_nonneg ht.1 (by norm_num))
    have hsnd_nn : 0 ≤ (seg t).2 :=
      add_nonneg (mul_nonneg h1t (by norm_num)) (mul_nonneg ht.1 (by norm_num))
    have hsum_le : (seg t).1 + (seg t).2 ≤ 1 := by
      calc (1 - t) * x₀ + t * (1 - 1 / 4) + ((1 - t) * (1 / 8) + t * (1 / 4))
          = (1 - t) * (x₀ + 1 / 8) + t * 1 := by ring
        _ ≤ (1 - t) * 1 + t * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (by linarith [hxBar_ioo.2]) h1t) le_rfl
        _ = 1 := by ring
    have hsnd_le : (seg t).2 ≤ 1 / 4 := by
      calc (1 - t) * (1 / 8) + t * (1 / 4) ≤ (1 - t) * (1 / 4) + t * (1 / 4) :=
            add_le_add (mul_le_mul_of_nonneg_left (by norm_num) h1t) le_rfl
        _ = 1 / 4 := by ring
    exact ⟨⟨hfst_nn, hsnd_nn, hsum_le⟩, hsnd_le⟩
  have hseg_ioc : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    intro t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hfst_pos : 0 < (seg t).1 := by
      have h1 : x₀ ≤ (seg t).1 := by
        calc x₀ = (1 - t) * x₀ + t * x₀ := by ring
          _ ≤ (1 - t) * x₀ + t * (1 - 1 / 4) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hxBar_ioo.2.le ht.1)
      exact hxBar_ioo.1.trans_le h1
    exact ⟨⟨hfst_pos, (mem_Icc_of_mem_stateSetS (hseg_mem t ht).1).1.2⟩, mem_univ _⟩
  have hseg_R : ∀ t ∈ Icc (0 : ℝ) 1, 1 < reproNum witnessB (3 / 2) (1 / 20) (seg t) := by
    intro t ht
    have hx₀_icc : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hxBar_ioo.1.le, by linarith [hxBar_ioo.2]⟩
    have hR_x₀ := reproNum_xBar_eq_one ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · have hseg0 : seg 0 = (x₀, 1 / 8) := by simp [seg]
      have h1_lt := reproNum_strictAntiOn_snd (b := witnessB) (a := 3 / 2) (γ := 1 / 20)
        (by norm_num : (0 : ℝ) < 3 / 2) hγ hb_pos hxBar_ioo.1 (by linarith [hxBar_ioo.2])
        (by norm_num : (1 / 8 : ℝ) ∈ Ici 0) (by norm_num : (1 / 4 : ℝ) ∈ Ici 0)
        (by norm_num : (1 / 8 : ℝ) < 1 / 4)
      dsimp only at h1_lt
      rw [hseg0]
      linarith
    · have hfst_gt : x₀ < (seg t).1 := by
        dsimp only [seg]
        nlinarith [ht_pos, hxBar_ioo.2]
      have hfst_icc := (mem_Icc_of_mem_stateSetS (hseg_mem t ht).1).1
      have hsnd_nn := (hseg_mem t ht).1.2.1
      have hsnd_le := (hseg_mem t ht).2
      have h1 := reproNum_strictMonoOn_fst (b := witnessB) (a := 3 / 2) (γ := 1 / 20) ha hγ
        hb_pos hb_mono hyBar.1.le hx₀_icc hfst_icc hfst_gt
      have h2 := reproNum_antitoneOn_snd (b := witnessB) (a := 3 / 2) (γ := 1 / 20) ha hγ
        hb_pos hfst_icc hsnd_nn hyBar.1.le hsnd_le
      dsimp only at h1 h2
      rw [hR_x₀] at h1
      exact h1.trans_le (by simpa using h2)
  have hseg_cont : Continuous seg :=
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).prodMk
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))
  have hpsi_cont : ContinuousOn (fun t ↦ psiFn witnessB (3 / 2) (1 / 20) (seg t)) (Icc 0 1) :=
    (continuousOn_psiFn hb_pos hb_diff.continuousOn).comp hseg_cont.continuousOn hseg_ioc
  have hlow :
      psiFn witnessB (3 / 2) (1 / 20) (seg 0) ≤ peakPhi witnessB (3 / 2) (1 / 20) (1 / 4) := by
    have hseg0 : seg 0 = (x₀, 1 / 8) := by simp [seg]
    rw [hseg0, peakPhi_yBar_eq_psiFn_xBar, psiFn_apply, psiFn_apply]
    linarith [Real.exp_pos (-gFn witnessB (3 / 2) (1 / 20) x₀)]
  have hhigh :
      peakPhi witnessB (3 / 2) (1 / 20) (1 / 4) ≤ psiFn witnessB (3 / 2) (1 / 20) (seg 1) := by
    have hseg1 : seg 1 = (1 - 1 / 4, 1 / 4) := by simp [seg]
    rw [hseg1]
    exact ((mem_regionPlus_iff_psiFn_gt ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mp
      htop_plus).2.2.2.le
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := isPreconnected_Icc.intermediate_value₂
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hpsi_cont continuousOn_const hlow hhigh
  have hγb := lt_b_one_of_one_lt_reproNum_yBar ha hγ hb_pos hb_mono hyBar hR_gt
  have hy_ioc : (1 / 4 : ℝ) ∈ Ioc 0 (peakUpperY witnessB (3 / 2) (1 / 20)) :=
    Ioo_subset_Ioc_self (yBar_mem_Ioo_peakUpperY ha hγ hb_pos hb_mono hyBar hR_gt)
  have hgamma_ne : (gammaCurve witnessB (3 / 2) (1 / 20) (1 / 4)).Nonempty := by
    refine ⟨seg t₀, hseg_mem t₀ ht₀_mem, hseg_R t₀ ht₀_mem, ?_⟩
    rw [ht₀_eq, peakPhiInv_peakPhi ha hγ hb_pos hb_mono hb_diff hγb hy_ioc]
  exact ⟨ha, hγ, hb_pos, hb_mono, hb_diff, hyBar, hR_gt, hminus_ne, hplus_pos, hgamma_ne⟩

end Witness

end Papers.arxiv_2509_12257
