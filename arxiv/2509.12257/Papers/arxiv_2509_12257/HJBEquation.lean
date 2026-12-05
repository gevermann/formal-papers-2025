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

public import Papers.arxiv_2509_12257.Sensitivity

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Behavioral-Feedback SIR Optimal Control: Differentiability and HJB Equation

Formalization of the differentiability of the feedback cost `jStar` and the
Hamilton–Jacobi–Bellman (HJB) optimality equation on `D_{yBar} \ (Γ ∪ {y = 0})` from Section 4 of
Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, and Francesca Parise,
*Behavioral-feedback SIR epidemic model: analysis and control* (`arXiv:2509.12257v1`).

## Main declarations

* **Differentiability on `D_{yBar} \ (Γ ∪ {y = 0})`**: `uniqueDiffOn_belowThresholdD`,
  `hasFDerivWithinAt_jStar_belowThresholdD_of_mem_regionPlus`,
  `hasFDerivWithinAt_jStar_belowThresholdD_of_mem_regionMinus`,
  `hasFDerivWithinAt_jStar_belowThresholdD`, `differentiableWithinAt_jStar_belowThresholdD`.
* **Hamilton–Jacobi–Bellman equation**: `hjb_identity_belowThresholdD`,
  `hjb_equation_belowThresholdD`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 4 (`sec:opt`), differentiability and Hamilton–Jacobi–Bellman equation on
  `D_{yBar} \ (Γ ∪ {y = 0})`, verified under standard Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_2509_12257

/-! ### 1. Differentiability and Hamilton–Jacobi–Bellman Equation -/

section HJBEquation

/-- For any `yBar > 0`, `belowThresholdD yBar` is a set of unique differentiability in `ℝ × ℝ`. -/
theorem uniqueDiffOn_belowThresholdD {yBar : ℝ} (hyBar : 0 < yBar) :
    UniqueDiffOn ℝ (belowThresholdD yBar) := by
  have hconv : Convex ℝ (belowThresholdD yBar) := by
    rintro p hp q hq u v hu hv huv
    simp only [mem_belowThresholdD_iff, mem_stateSetS_iff] at hp hq ⊢
    refine ⟨⟨add_nonneg (mul_nonneg hu hp.1.1) (mul_nonneg hv hq.1.1),
      add_nonneg (mul_nonneg hu hp.1.2.1) (mul_nonneg hv hq.1.2.1), ?_⟩, ?_⟩
    · calc (u * p.1 + v * q.1) + (u * p.2 + v * q.2)
          = u * (p.1 + p.2) + v * (q.1 + q.2) := by ring
        _ ≤ u * 1 + v * 1 := add_le_add
            (mul_le_mul_of_nonneg_left hp.1.2.2 hu) (mul_le_mul_of_nonneg_left hq.1.2.2 hv)
        _ = 1 := by linarith
    · calc u * p.2 + v * q.2 ≤ u * yBar + v * yBar :=
            add_le_add (mul_le_mul_of_nonneg_left hp.2 hu) (mul_le_mul_of_nonneg_left hq.2 hv)
        _ = yBar := by nlinarith
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 ∧ p.2 < yBar}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt (continuous_fst.add continuous_snd) continuous_const).inter
          (isOpen_lt continuous_snd continuous_const)))
  have hU_sub : U ⊆ belowThresholdD yBar := fun _ hp ↦
    ⟨⟨hp.1.le, hp.2.1.le, hp.2.2.1.le⟩, hp.2.2.2.le⟩
  let r : ℝ := min (1 / 4) (yBar / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hyBar)
  have hr_mem : (r, r) ∈ U := ⟨hr_pos, hr_pos,
    by linarith [min_le_left (1 / 4 : ℝ) (yBar / 2)],
    (min_le_right _ _).trans_lt (half_lt_self hyBar)⟩
  exact uniqueDiffOn_convex hconv ⟨(r, r), interior_mono hU_sub (hU_open.interior_eq.symm ▸ hr_mem)⟩

private lemma regionPlus_mem_nhdsWithin_belowThresholdD {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    regionPlus b a γ yBar ∈ 𝓝[belowThresholdD yBar] p := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp
  have hp_pos := regionPlus_subset_stateSetSPos b a γ yBar hp
  have hp_lt := fst_lt_one_of_mem_stateSetSPos hp_pos
  have hopen_mem : Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) ∈ 𝓝 p :=
    (isOpen_Ioo.prod isOpen_Ioi).mem_nhds ⟨⟨hp_pos.1, hp_lt.1⟩, hp_pos.2.1⟩
  have hR_ev : ∀ᶠ q in 𝓝[belowThresholdD yBar] p, 1 < reproNum b a γ q :=
    (((continuousOn_reproNum ha hγ hb_diff.continuousOn).mono
      (belowThresholdD_subset_stateSetS yBar)) p hp.1).eventually (Ioi_mem_nhds hp.2.1)
  have hpsi_cont : ContinuousAt (psiFn b a γ) p :=
    (continuousOn_psiFn hb_pos hb_diff.continuousOn).continuousAt
      (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hp_pos.1, hp_lt.1⟩, mem_univ _⟩)
        (prod_mono Ioo_subset_Ioc_self Subset.rfl))
  have hpsi_gt := (mem_regionPlus_iff_psiFn_gt ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mp hp
  have hpsi_ev : ∀ᶠ q in 𝓝[belowThresholdD yBar] p, peakPhi b a γ yBar < psiFn b a γ q :=
    nhdsWithin_le_nhds (hpsi_cont.eventually (Ioi_mem_nhds hpsi_gt.2.2.2))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen_mem, hR_ev, hpsi_ev] with
    q hqD hq_open hqR hqpsi
  exact (mem_regionPlus_iff_psiFn_gt ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mpr
    ⟨hqD, hqR, hq_open.2, hqpsi⟩

/-- On `regionPlus b a γ yBar`, `jStar b a γ yBar` is differentiable within the full
sub-threshold domain `belowThresholdD yBar` with the same sensitivity derivative. -/
theorem hasFDerivWithinAt_jStar_belowThresholdD_of_mem_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    HasFDerivWithinAt (jStar b a γ yBar)
      ((rho b a γ p * ((1 / (γ * yBar)) *
          Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s)))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 / (γ * yBar)) *
          Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (belowThresholdD yBar) p := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp
  have heq := eqOn_jStar_jExt_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt
  have hhit := hitSusceptible_eq_hitExt_on_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp
  have hd := (hasFDerivAt_jExt ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
    (regionPlus_subset_omegaPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt
      hp)).hasFDerivWithinAt (s := belowThresholdD yBar)
  rw [← hhit] at hd
  have hev : jStar b a γ yBar =ᶠ[𝓝[belowThresholdD yBar] p] jExt b a γ yBar :=
    mem_of_superset
      (regionPlus_mem_nhdsWithin_belowThresholdD ha hγ hb_pos hb_mono hb_diff hyBar hp)
      fun _ hq ↦ heq hq
  exact hd.congr_of_eventuallyEq hev (heq hp)

private lemma regionMinus_mem_nhdsWithin_of_ne_xBar {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionMinus b a γ yBar) (hp_gamma : p ∉ gammaCurve b a γ yBar)
    (hp_y0 : p.2 ≠ 0) (hp_ne : p ≠ (xBar b a γ yBar, yBar)) :
    regionMinus b a γ yBar ∈ 𝓝[belowThresholdD yBar] p := by
  by_cases hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)
  · rcases lt_or_ge (reproNum b a γ p) 1 with hR_lt | hR_ge
    · have hR_ev : ∀ᶠ q in 𝓝[belowThresholdD yBar] p, reproNum b a γ q < 1 :=
        (((continuousOn_reproNum ha hγ hb_diff.continuousOn).mono
          (belowThresholdD_subset_stateSetS yBar)) p hp.1).eventually (Iio_mem_nhds hR_lt)
      filter_upwards [self_mem_nhdsWithin, hR_ev] with q hqD hqR
      exact ⟨hqD, Or.inr (Or.inl hqR.le)⟩
    · have hp2_pos : 0 < p.2 := lt_of_le_of_ne hp.1.1.2.1 (Ne.symm hp_y0)
      have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp.1.1.1 fun h0 ↦ by
        have hr0 : reproNum b a γ p = 0 := by simp [reproNum_def, ← h0]
        linarith
      have hp1_lt : p.1 < 1 := by linarith [hp.1.1.2.2]
      have hpsi_lt : psiFn b a γ p < peakPhi b a γ yBar := by
        rcases hR_ge.lt_or_eq with hR_one_lt | hR_eq
        · have hphi_le : peakPhiInv b a γ (psiFn b a γ p) ≤ yBar := by
            rcases hp.2 with ⟨_, hle⟩ | hle | hy0
            · exact hle
            · linarith
            · exact absurd hy0 hp_y0
          have hphi_lt : peakPhiInv b a γ (psiFn b a γ p) < yBar :=
            lt_of_le_of_ne hphi_le fun heq ↦ hp_gamma ⟨hp.1, hR_one_lt, heq⟩
          have hγb := lt_b_one_of_one_lt_reproNum_yBar ha hγ hb_pos hb_mono hyBar hR_gt
          have hmem1 := Ioo_subset_Ioc_self
            (peakPhiInv_psiFn_mem_Ioo ha hγ hb_pos hb_mono hb_diff hp.1.1 hR_one_lt)
          have hmem2 := Ioo_subset_Ioc_self
            (yBar_mem_Ioo_peakUpperY ha hγ hb_pos hb_mono hyBar hR_gt)
          have hlt := strictMonoOn_peakPhi ha hγ hb_pos hb_mono hb_diff hγb hmem1 hmem2 hphi_lt
          rwa [peakPhi_peakPhiInv_psiFn ha hγ hb_pos hb_mono hb_diff hp.1.1 hR_one_lt] at hlt
        · have hp2_lt : p.2 < yBar := lt_of_le_of_ne hp.1.2 fun hy_eq ↦ by
            have hp_eq : p = (p.1, yBar) := Prod.ext rfl hy_eq
            have hR1 : reproNum b a γ (p.1, yBar) = 1 := hp_eq ▸ hR_eq.symm
            have hx_eq := (reproNum_eq_one_iff_eq_xBar ha hγ hb_pos hb_mono hb_diff.continuousOn
              hyBar hR_gt (mem_Icc_of_mem_stateSetS hp.1.1).1).mp hR1
            exact hp_ne (Prod.ext hx_eq hy_eq)
          have hγb := lt_b_one_of_one_lt_reproNum_yBar ha hγ hb_pos hb_mono hyBar hR_gt
          have hya := yBar_lt_peakUpperY ha hγ hb_pos hb_mono hyBar hR_gt
          have hden : 0 < γ * (1 + a * p.2) := mul_pos hγ (by linarith [mul_nonneg ha hp2_pos.le])
          have hforce : forceRate b p.1 = γ * (1 + a * p.2) := by
            have h1 := hR_eq.symm
            rw [reproNum_def, ← forceRate_def, div_eq_one_iff_eq hden.ne'] at h1
            exact h1
          have hx_eq : p.1 = xTilde b a γ p.2 := by
            rw [xTilde_def, ← hforce]
            exact (forceInv_forceRate hb_pos hb_mono (mem_Icc_of_mem_stateSetS hp.1.1).1).symm
          have hpsi_eq : psiFn b a γ p = peakPhi b a γ p.2 := by
            rw [peakPhi_def, ← hx_eq]
          rw [hpsi_eq]
          exact strictMonoOn_peakPhi ha hγ hb_pos hb_mono hb_diff hγb
            ⟨hp2_pos, hp2_lt.le.trans hya.le⟩ ⟨hyBar.1, hya.le⟩ hp2_lt
      have hpsi_cont : ContinuousAt (psiFn b a γ) p :=
        (continuousOn_psiFn hb_pos hb_diff.continuousOn).continuousAt
          (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hp1_pos, hp1_lt⟩, mem_univ _⟩)
            (prod_mono Ioo_subset_Ioc_self Subset.rfl))
      have hpsi_ev : ∀ᶠ q in 𝓝[belowThresholdD yBar] p, psiFn b a γ q < peakPhi b a γ yBar :=
        nhdsWithin_le_nhds (hpsi_cont.eventually (Iio_mem_nhds hpsi_lt))
      filter_upwards [self_mem_nhdsWithin, hpsi_ev] with q hqD hqpsi
      refine ((regionMinus_union_regionPlus b a γ yBar).symm.subset hqD).resolve_right fun hq_plus ↦
        ?_
      have hq_gt :=
        (mem_regionPlus_iff_psiFn_gt ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mp hq_plus
      exact hqpsi.not_gt hq_gt.2.2.2
  · filter_upwards [self_mem_nhdsWithin] with q hqD
    refine ((regionMinus_union_regionPlus b a γ yBar).symm.subset hqD).resolve_right fun hq_plus ↦
      ?_
    exact hR_gt (one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hq_plus)

private lemma hasFDerivWithinAt_jStar_at_xBar {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    HasFDerivWithinAt (jStar b a γ yBar) (0 : ℝ × ℝ →L[ℝ] ℝ)
      (belowThresholdD yBar) (xBar b a γ yBar, yBar) := by
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have hxBar_in : xBar b a γ yBar ∈ Ioo (0 : ℝ) 1 :=
    ⟨hxBar_ioo.1, by linarith [hxBar_ioo.2, hyBar.1]⟩
  have hxBar_minus := (mk_yBar_mem_regionMinus_iff ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mpr
    ⟨hxBar_ioo.1.le, le_rfl⟩
  have hj0 : jStar b a γ yBar (xBar b a γ yBar, yBar) = 0 :=
    jStar_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hxBar_minus
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hrho_cont : ContinuousAt (fun x ↦ rho b a γ (x, yBar)) (xBar b a γ yBar) :=
    (continuousOn_rho_line hb_pos hb_diff.continuousOn).continuousAt (isOpen_Ioo.mem_nhds hxBar_in)
  have hrho_zero : rho b a γ (xBar b a γ yBar, yBar) = 0 := by
    rw [rho_def, reproNum_xBar_eq_one ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt]
    norm_num
  have hc_pos : 0 < ε * (γ * yBar) := mul_pos hε (mul_pos hγ hyBar.1)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hrho_cont (ε * (γ * yBar)) hc_pos
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (xBar b a γ yBar, yBar) hδ_pos] with q hq_ball hqD
  simp only [hj0, sub_zero, zero_apply]
  have hnorm_fst : |q.1 - xBar b a γ yBar| ≤ ‖q - (xBar b a γ yBar, yBar)‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (q - (xBar b a γ yBar, yBar))
  have hdist_q : ‖q - (xBar b a γ yBar, yBar)‖ < δ := by simpa [dist_eq_norm] using hq_ball
  rcases (regionMinus_union_regionPlus b a γ yBar).symm.subset hqD with hq_minus | hq_plus
  · rw [jStar_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hq_minus, norm_zero]
    exact mul_nonneg hε.le (norm_nonneg _)
  · have hq_pos := jStar_pos_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hq_plus
    have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hq_plus
    have hle_fst := hitSusceptible_le_fst ha hγ hb_pos hb_mono hb_diff hq_plus
    have hrho_int : IntervalIntegrable (fun x ↦ rho b a γ (x, yBar)) volume
        (xBar b a γ yBar) (hitSusceptible b a γ yBar q) := by
      refine ((continuousOn_rho_line (a := a) (γ := γ) (yBar := yBar) hb_pos
        hb_diff.continuousOn).mono fun x hx ↦ ?_).intervalIntegrable
      rw [uIcc_of_le hioc.1.le] at hx
      exact ⟨hxBar_ioo.1.trans_le hx.1, hx.2.trans_lt (hioc.2.trans_lt (by linarith [hyBar.1]))⟩
    have hbd : ∀ x ∈ Icc (xBar b a γ yBar) (hitSusceptible b a γ yBar q),
        rho b a γ (x, yBar) ≤ ε * (γ * yBar) := fun x hx ↦ by
      have hdist_x : dist x (xBar b a γ yBar) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        have h1 : x - xBar b a γ yBar ≤ q.1 - xBar b a γ yBar := by linarith [hx.2, hle_fst]
        exact h1.trans_lt ((le_abs_self _).trans_lt (hnorm_fst.trans_lt hdist_q))
      have hdist_rho := hδ_ball hdist_x
      rw [hrho_zero, Real.dist_eq, sub_zero] at hdist_rho
      exact (le_abs_self _).trans hdist_rho.le
    have hint_le : ∫ x in (xBar b a γ yBar)..(hitSusceptible b a γ yBar q), rho b a γ (x, yBar) ≤
        (hitSusceptible b a γ yBar q - xBar b a γ yBar) * (ε * (γ * yBar)) := by
      calc ∫ x in (xBar b a γ yBar)..(hitSusceptible b a γ yBar q), rho b a γ (x, yBar)
          ≤ ∫ _ in (xBar b a γ yBar)..(hitSusceptible b a γ yBar q), ε * (γ * yBar) :=
            intervalIntegral.integral_mono_on hioc.1.le hrho_int intervalIntegrable_const hbd
        _ = (hitSusceptible b a γ yBar q - xBar b a γ yBar) * (ε * (γ * yBar)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
    have hj_le : jStar b a γ yBar q ≤ (1 / (γ * yBar)) *
        ((hitSusceptible b a γ yBar q - xBar b a γ yBar) * (ε * (γ * yBar))) := by
      rw [jStar_eq_integral_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hq_plus]
      exact mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr (mul_pos hγ hyBar.1).le)
    have hcancel :
        (1 / (γ * yBar)) * ((hitSusceptible b a γ yBar q - xBar b a γ yBar) * (ε * (γ * yBar))) =
          ε * (hitSusceptible b a γ yBar q - xBar b a γ yBar) := by
      field_simp [hγ.ne', hyBar.1.ne']
    have hdiff_le : hitSusceptible b a γ yBar q - xBar b a γ yBar ≤
        ‖q - (xBar b a γ yBar, yBar)‖ :=
      (sub_le_sub_right hle_fst _).trans ((le_abs_self _).trans hnorm_fst)
    rw [Real.norm_eq_abs, abs_of_pos hq_pos]
    exact hj_le.trans (hcancel ▸ mul_le_mul_of_nonneg_left hdiff_le hε.le)

/-- On `regionMinus b a γ yBar \ (gammaCurve b a γ yBar ∪ {q | q.2 = 0})`, `jStar b a γ yBar` has
zero Fréchet derivative within `belowThresholdD yBar`. -/
theorem hasFDerivWithinAt_jStar_belowThresholdD_of_mem_regionMinus {b : ℝ → ℝ} {a γ yBar : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionMinus b a γ yBar) (hp_gamma : p ∉ gammaCurve b a γ yBar)
    (hp_y0 : p.2 ≠ 0) :
    HasFDerivWithinAt (jStar b a γ yBar) (0 : ℝ × ℝ →L[ℝ] ℝ) (belowThresholdD yBar) p := by
  by_cases hp_eq : p = (xBar b a γ yBar, yBar)
  · subst hp_eq
    by_cases hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)
    · exact hasFDerivWithinAt_jStar_at_xBar ha hγ hb_pos hb_mono hb_diff hyBar hR_gt
    · have hev : jStar b a γ yBar =ᶠ[𝓝[belowThresholdD yBar] (xBar b a γ yBar, yBar)] 0 := by
        filter_upwards [self_mem_nhdsWithin] with q hqD
        have hq_minus : q ∈ regionMinus b a γ yBar :=
          ((regionMinus_union_regionPlus b a γ yBar).symm.subset hqD).resolve_right
            fun hq_plus ↦
              hR_gt (one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar
                hq_plus)
        exact jStar_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hq_minus
      exact (hasFDerivWithinAt_const (0 : ℝ) (xBar b a γ yBar, yBar)
        (belowThresholdD yBar)).congr_of_eventuallyEq hev
        (jStar_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hp)
  · have hev : jStar b a γ yBar =ᶠ[𝓝[belowThresholdD yBar] p] 0 :=
      mem_of_superset (regionMinus_mem_nhdsWithin_of_ne_xBar ha hγ hb_pos hb_mono hb_diff hyBar hp
        hp_gamma hp_y0 hp_eq)
        fun _ hq ↦ jStar_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hq
    exact (hasFDerivWithinAt_const (0 : ℝ) p (belowThresholdD yBar)).congr_of_eventuallyEq hev
      (jStar_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hp)

/-- Unified Fréchet derivative of `jStar b a γ yBar` within `belowThresholdD yBar` at every point
`p ∈ belowThresholdD yBar \ (gammaCurve b a γ yBar ∪ {q | q.2 = 0})`. -/
theorem hasFDerivWithinAt_jStar_belowThresholdD {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ belowThresholdD yBar \ (gammaCurve b a γ yBar ∪ {q | q.2 = 0})) :
    let _ := Classical.propDecidable
    HasFDerivWithinAt (jStar b a γ yBar)
      (if p ∈ regionPlus b a γ yBar then
        (rho b a γ p * ((1 / (γ * yBar)) *
            Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s)))) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 / (γ * yBar)) *
            Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s))) •
            ContinuousLinearMap.snd ℝ ℝ ℝ
      else (0 : ℝ × ℝ →L[ℝ] ℝ))
      (belowThresholdD yBar) p := by
  classical
  dsimp only
  rcases (regionMinus_union_regionPlus b a γ yBar).symm.subset hp.1 with hp_minus | hp_plus
  · have hnot : p ∉ regionPlus b a γ yBar :=
      disjoint_left.mp (disjoint_regionMinus_regionPlus b a γ yBar) hp_minus
    rw [ite_eq_right hnot]
    exact hasFDerivWithinAt_jStar_belowThresholdD_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff
      hyBar hp_minus (fun h ↦ hp.2 (Or.inl h)) (fun h ↦ hp.2 (Or.inr h))
  · rw [ite_eq_left hp_plus]
    exact hasFDerivWithinAt_jStar_belowThresholdD_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff
      hyBar hp_plus

/-- `jStar b a γ yBar` is differentiable within `belowThresholdD yBar` at every point
`p ∈ belowThresholdD yBar \ (gammaCurve b a γ yBar ∪ {q | q.2 = 0})`. -/
theorem differentiableWithinAt_jStar_belowThresholdD {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ belowThresholdD yBar \ (gammaCurve b a γ yBar ∪ {q | q.2 = 0})) :
    DifferentiableWithinAt ℝ (jStar b a γ yBar) (belowThresholdD yBar) p :=
  (hasFDerivWithinAt_jStar_belowThresholdD ha hγ hb_pos hb_mono hb_diff hyBar
    hp).differentiableWithinAt

/-- Hamilton–Jacobi–Bellman Hamiltonian identity and positivity of the switching coefficient
`1 - γ * p.2 * L (0, 1)` on `belowThresholdD yBar \ (gammaCurve b a γ yBar ∪ {q | q.2 = 0})`. -/
theorem hjb_identity_belowThresholdD {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ belowThresholdD yBar \ (gammaCurve b a γ yBar ∪ {q | q.2 = 0})) (uVal : ℝ) :
    let L := fderivWithin ℝ (jStar b a γ yBar) (belowThresholdD yBar) p
    L (controlledBFSIRField b a γ uVal p) + uVal = (1 - γ * p.2 * L (0, 1)) * uVal ∧
      0 ≤ 1 - γ * p.2 * L (0, 1) ∧
      (p.2 < yBar → 0 < 1 - γ * p.2 * L (0, 1)) := by
  intro L
  have hu := uniqueDiffOn_belowThresholdD hyBar.1 p hp.1
  rcases (regionMinus_union_regionPlus b a γ yBar).symm.subset hp.1 with hp_minus | hp_plus
  · have hd := hasFDerivWithinAt_jStar_belowThresholdD_of_mem_regionMinus ha hγ hb_pos hb_mono
      hb_diff hyBar hp_minus (fun h ↦ hp.2 (Or.inl h)) (fun h ↦ hp.2 (Or.inr h))
    have hL0 : L = 0 := hd.fderivWithin hu
    refine ⟨?_, ?_, fun _ ↦ ?_⟩ <;> simp [hL0]
  · have hd := hasFDerivWithinAt_jStar_belowThresholdD_of_mem_regionPlus ha hγ hb_pos hb_mono
      hb_diff hyBar hp_plus
    have hL : L = (rho b a γ p * ((1 / (γ * yBar)) *
        Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s)))) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((1 / (γ * yBar)) *
        Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s))) •
        ContinuousLinearMap.snd ℝ ℝ ℝ :=
      hd.fderivWithin hu
    set E : ℝ := (1 / (γ * yBar)) *
      Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s))
    have hL01 : L (0, 1) = E := by rw [hL]; simp
    have hE_pos : 0 < E := sensitivity_factor_pos hγ hyBar p
    have hE_le : E ≤ 1 / (γ * yBar) :=
      sensitivity_factor_le ha hγ hb_pos hb_mono hb_diff hyBar hp_plus
    have hR_ne : reproNum b a γ p ≠ 0 := (zero_lt_one.trans hp_plus.2.1).ne'
    have hrho_mul : rho b a γ p * reproNum b a γ p = reproNum b a γ p - 1 := by
      rw [rho_def]; field_simp [hR_ne]
    have hid : L (controlledBFSIRField b a γ uVal p) + uVal = (1 - γ * p.2 * L (0, 1)) * uVal := by
      rw [hL01, hL, controlledBFSIRField_eq_reproNum ha hγ hp.1.1.2.1]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      calc rho b a γ p * E * (-(1 - uVal) * reproNum b a γ p * γ * p.2) +
              E * (((1 - uVal) * reproNum b a γ p - 1) * γ * p.2) + uVal
          = E * (-(1 - uVal) * (rho b a γ p * reproNum b a γ p) * γ * p.2 +
              ((1 - uVal) * reproNum b a γ p - 1) * γ * p.2) + uVal := by ring
        _ = E * (-(1 - uVal) * (reproNum b a γ p - 1) * γ * p.2 +
              ((1 - uVal) * reproNum b a γ p - 1) * γ * p.2) + uVal := by rw [hrho_mul]
        _ = (1 - γ * p.2 * E) * uVal := by ring
    have hprod_le : γ * p.2 * L (0, 1) ≤ 1 := by
      rw [hL01]
      calc γ * p.2 * E ≤ γ * yBar * E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.1.2 hγ.le) hE_pos.le
        _ ≤ γ * yBar * (1 / (γ * yBar)) :=
            mul_le_mul_of_nonneg_left hE_le (mul_pos hγ hyBar.1).le
        _ = 1 := mul_one_div_cancel (mul_pos hγ hyBar.1).ne'
    refine ⟨hid, sub_nonneg.mpr hprod_le, fun hlt ↦ sub_pos.mpr ?_⟩
    rw [hL01]
    calc γ * p.2 * E < γ * yBar * E :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hγ) hE_pos
      _ ≤ γ * yBar * (1 / (γ * yBar)) :=
          mul_le_mul_of_nonneg_left hE_le (mul_pos hγ hyBar.1).le
      _ = 1 := mul_one_div_cancel (mul_pos hγ hyBar.1).ne'

/-- Hamilton–Jacobi–Bellman optimality equation for `jStar` and `feedbackMu` on
`belowThresholdD yBar \ (gammaCurve b a γ yBar ∪ {q | q.2 = 0})`. -/
theorem hjb_equation_belowThresholdD {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ belowThresholdD yBar \ (gammaCurve b a γ yBar ∪ {q | q.2 = 0})) :
    let L := fderivWithin ℝ (jStar b a γ yBar) (belowThresholdD yBar) p
    let H : ℝ → ℝ := fun uVal ↦ L (controlledBFSIRField b a γ uVal p) + uVal
    feedbackMu b a γ yBar p ∈ Icc 0 1 ∧
      H (feedbackMu b a γ yBar p) = 0 ∧
      (∀ uVal ∈ Icc 0 1, 0 ≤ H uVal) ∧
      IsLeast (H '' Icc 0 1) 0 ∧
      IsLeast (H '' Icc (feedbackMu b a γ yBar p) 1) 0 := by
  intro L H
  have hmu_mem : feedbackMu b a γ yBar p ∈ Icc 0 1 := feedbackMu_mem_Icc b a γ yBar p
  have hid : ∀ uVal : ℝ, H uVal = (1 - γ * p.2 * L (0, 1)) * uVal := fun uVal ↦
    (hjb_identity_belowThresholdD ha hγ hb_pos hb_mono hb_diff hyBar hp uVal).1
  have hcoef_nn : 0 ≤ 1 - γ * p.2 * L (0, 1) :=
    (hjb_identity_belowThresholdD ha hγ hb_pos hb_mono hb_diff hyBar hp 0).2.1
  have hH_mu : H (feedbackMu b a γ yBar p) = 0 := by
    rw [hid]
    rcases (regionMinus_union_regionPlus b a γ yBar).symm.subset hp.1 with hp_minus | hp_plus
    · rw [feedbackMu_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hp_minus,
        mul_zero]
    · rcases hp.1.2.lt_or_eq with hy_lt | hy_eq
      · rw [feedbackMu_eq_zero_of_snd_ne hy_lt.ne, mul_zero]
      · have hd := hasFDerivWithinAt_jStar_belowThresholdD_of_mem_regionPlus ha hγ hb_pos hb_mono
          hb_diff hyBar hp_plus
        have hL : L = (rho b a γ p * ((1 / (γ * yBar)) *
            Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s)))) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 / (γ * yBar)) *
            Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s))) •
            ContinuousLinearMap.snd ℝ ℝ ℝ :=
          hd.fderivWithin (uniqueDiffOn_belowThresholdD hyBar.1 p hp.1)
        have hL01 : L (0, 1) = 1 / (γ * yBar) := by
          rw [hL]
          simp [hitSusceptible_at_yBar ha hγ hb_diff.continuousOn hp.1.1 hy_eq]
        rw [hL01, hy_eq, mul_one_div_cancel (mul_pos hγ hyBar.1).ne', sub_self, zero_mul]
  have hH_nn : ∀ uVal ∈ Icc (0 : ℝ) 1, 0 ≤ H uVal := fun uVal hu ↦ by
    rw [hid]
    exact mul_nonneg hcoef_nn hu.1
  refine ⟨hmu_mem, hH_mu, hH_nn, ⟨⟨feedbackMu b a γ yBar p, hmu_mem, hH_mu⟩, ?_⟩,
    ⟨⟨feedbackMu b a γ yBar p, ⟨le_rfl, hmu_mem.2⟩, hH_mu⟩, ?_⟩⟩
  · rintro _ ⟨uVal, hu, rfl⟩
    exact hH_nn uVal hu
  · rintro _ ⟨uVal, hu, rfl⟩
    exact hH_nn uVal ⟨hmu_mem.1.trans hu.1, hu.2⟩

end HJBEquation

end Papers.arxiv_2509_12257
