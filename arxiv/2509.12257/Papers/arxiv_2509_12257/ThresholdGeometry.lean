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

public import Papers.arxiv_2509_12257.PeakInfection

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Behavioral-Feedback SIR Model: Threshold Regions, Partition Geometry, and Invariance

Formalization of the sub-threshold region `D_{yBar}` (`\eqref{D}`), the unlabelled subcritical
invariance lemma, the threshold susceptible point `xBar`, the critical trajectory `Γ`, the
partition `D_{yBar} = D_{yBar}^- ∪ D_{yBar}^+`, Lemma 4, and Lemma 5 from Section 3 of Martina
Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio
Fagnani, and Francesca Parise, *Behavioral-feedback SIR epidemic model: analysis and control*
(`arXiv:2509.12257v1`), proved directly under standard Lean axioms.

## Main declarations

* **Sub-threshold region & subcritical invariance (`\eqref{D}`, unlabelled lemma)**:
  `belowThresholdD` (`belowThresholdD_def`, `mem_belowThresholdD_iff`,
  `belowThresholdD_subset_stateSetS`), `reproNum_lt_one_of_yBar_lt`,
  `belowThresholdD_invariant_of_reproNum_le_one`.
* **Threshold geometry (`1 < reproNum (1 - yBar, yBar)`)**: `lt_b_one_of_one_lt_reproNum_yBar`,
  `yBar_lt_peakUpperY`, `yBar_mem_Ioo_peakUpperY`, `xBar` (`xBar_def`, `xBar_mem_Ioo`,
  `reproNum_xBar_eq_one`, `reproNum_eq_one_iff_eq_xBar`, `one_lt_reproNum_iff_xBar_lt`,
  `peakPhi_yBar_eq_psiFn_xBar`), `gammaCurve` (`gammaCurve_def`, `mem_gammaCurve_iff`,
  `gammaCurve_mem_psiFn_eq`, `mem_gammaCurve_iff_psiFn_eq`, `snd_lt_yBar_of_mem_gammaCurve`),
  `regionMinus` (`regionMinus_def`, `mem_regionMinus_iff`), `regionPlus` (`regionPlus_def`,
  `mem_regionPlus_iff`, `mem_regionPlus_iff_psiFn_gt`), `regionMinus_union_regionPlus`,
  `disjoint_regionMinus_regionPlus`, `gammaCurve_subset_regionMinus`,
  `regionPlus_subset_stateSetSPos`, `regionPlus_subset_belowThresholdD`,
  `snd_lt_peakPhiInv_psiFn`, `bfSirSol_strictAntiOn_fst_of_pos`, `xBar_lt_of_mem_regionPlus`,
  `mk_yBar_mem_regionPlus_iff`, `mk_yBar_mem_regionMinus_iff`.
* **Dynamical partition properties**:
  `regionMinus_invariant`, `exists_gt_yBar_of_mem_regionPlus`,
  `one_lt_reproNum_yBar_of_mem_regionPlus`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 3 (`\label{sec:threshold}`, `\eqref{D}`), unlabelled subcritical invariance lemma,
  Lemma 4, and Lemma 5.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2509_12257

/-! ### 1. Threshold Region and Subcritical Invariance -/

section ThresholdRegion

/-- Sub-threshold state region `D_{yBar} = {(x, y) ∈ S | y ≤ yBar}`. -/
def belowThresholdD (yBar : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ stateSetS | p.2 ≤ yBar}

/-- Defining equality for `belowThresholdD`. -/
theorem belowThresholdD_def (yBar : ℝ) :
    belowThresholdD yBar = {p : ℝ × ℝ | p ∈ stateSetS ∧ p.2 ≤ yBar} := rfl

/-- Membership characterization for `belowThresholdD`. -/
@[simp, grind =]
theorem mem_belowThresholdD_iff {yBar : ℝ} {p : ℝ × ℝ} :
    p ∈ belowThresholdD yBar ↔ p ∈ stateSetS ∧ p.2 ≤ yBar := Iff.rfl

/-- Every point of `belowThresholdD yBar` belongs to `stateSetS`. -/
theorem belowThresholdD_subset_stateSetS (yBar : ℝ) :
    belowThresholdD yBar ⊆ stateSetS :=
  fun _ hp ↦ hp.1

/-- If `yBar ∈ [0, 1]` and `R(1 - yBar, yBar) ≤ 1`, then `R(p) < 1` for every `p ∈ S` with
`yBar < p.2`. -/
theorem reproNum_lt_one_of_yBar_lt {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hyBar : yBar ∈ Icc 0 1) (hR : reproNum b a γ (1 - yBar, yBar) ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ stateSetS) (hgt : yBar < p.2) :
    reproNum b a γ p < 1 := by
  have hm := mem_Icc_of_mem_stateSetS hp
  have hx_lt : p.1 < 1 - yBar := by linarith [hp.2.2]
  have h1y_mem : 1 - yBar ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hyBar.2], by linarith [hyBar.1]⟩
  have h1 : reproNum b a γ p < reproNum b a γ (1 - yBar, p.2) :=
    reproNum_strictMonoOn_fst ha hγ hb_pos hb_mono hm.2.1 hm.1 h1y_mem hx_lt
  have h2 : reproNum b a γ (1 - yBar, p.2) ≤ reproNum b a γ (1 - yBar, yBar) :=
    reproNum_antitoneOn_snd ha hγ hb_pos h1y_mem hyBar.1 hm.2.1 hgt.le
  exact h1.trans_le (h2.trans hR)

/-- Unlabelled invariance lemma: if `yBar ∈ (0, 1)` and `R(1 - yBar, yBar) ≤ 1`, then
`belowThresholdD yBar` is positively invariant under the BF-SIR ODE. -/
theorem belowThresholdD_invariant_of_reproNum_le_one {b : ℝ → ℝ} {a γ yBar : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x)
    (hb_mono : MonotoneOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR : reproNum b a γ (1 - yBar, yBar) ≤ 1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ belowThresholdD yBar) {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) :
    ∀ t ∈ Ici 0, sol t ∈ belowThresholdD yBar := by
  intro t ht
  refine ⟨hsol.mem_domain ht, ?_⟩
  by_contra hlt
  push Not at hlt
  let A : Set ℝ := {s ∈ Icc 0 t | (sol s).2 ≤ yBar}
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, ht⟩, by simpa only [hsol.apply_zero] using hp₀.2⟩
  have hA_ne : A.Nonempty := ⟨0, hA0⟩
  have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hA_closed : IsClosed A := by
    have hcont : ContinuousOn (fun s ↦ (sol s).2) (Icc 0 t) :=
      (continuous_snd.comp_continuousOn hsol.continuousOn).mono Icc_subset_Ici_self
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set s₀ : ℝ := sSup A
  have hs₀_mem : s₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
    have hle : (sol t).2 ≤ yBar := heq ▸ hs₀_mem.2
    linarith
  have h_gt_on : ∀ s ∈ Ioo s₀ t, yBar < (sol s).2 := by
    intro s hs
    by_contra hle
    have hs_mem : s ∈ A := ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩, not_lt.mp hle⟩
    exact (le_csSup hA_bdd hs_mem).not_gt hs.1
  have hmvt := exists_hasDerivAt_eq_slope (fun s ↦ (sol s).2)
    (fun s ↦ (reproNum b a γ (sol s) - 1) * γ * (sol s).2) hs₀_lt
    ((continuous_snd.comp_continuousOn hsol.continuousOn).mono
      fun s hs ↦ hs₀_mem.1.1.trans hs.1)
    (fun s hs ↦ by
      have hs_pos : 0 < s := hs₀_mem.1.1.trans_lt hs.1
      refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        (hsol.hasDerivAt hs_pos)).congr_deriv ?_)
      simp only [ContinuousLinearMap.coe_snd']
      exact bfSirField_snd_eq_reproNum ha hγ (hsol.mem_domain hs_pos.le).2.1)
  obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
  have hc_pos : 0 < c := hs₀_mem.1.1.trans_lt hc_mem.1
  have hc_ygt : yBar < (sol c).2 := h_gt_on c hc_mem
  have hc_R : reproNum b a γ (sol c) < 1 :=
    reproNum_lt_one_of_yBar_lt ha hγ hb_pos hb_mono (Ioo_subset_Icc_self hyBar) hR
      (hsol.mem_domain hc_pos.le) hc_ygt
  have hc_y_pos : 0 < (sol c).2 := hyBar.1.trans hc_ygt
  have hderiv_neg : (reproNum b a γ (sol c) - 1) * γ * (sol c).2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hc_R) hγ) hc_y_pos
  have hslope_pos : 0 < ((sol t).2 - (sol s₀).2) / (t - s₀) :=
    div_pos (by linarith [hs₀_mem.2]) (sub_pos.mpr hs₀_lt)
  linarith

end ThresholdRegion

/-! ### 2. Threshold Geometry under `1 < R(1 - yBar, yBar)` -/

section ThresholdGeometry

/-- Under `yBar ∈ (0, 1)` and `1 < R(1 - yBar, yBar)`, we have `γ < b 1`. -/
theorem lt_b_one_of_one_lt_reproNum_yBar {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hyBar : yBar ∈ Ioo 0 1) (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    γ < b 1 :=
  lt_b_one_of_one_lt_reproNum ha hγ hb_pos hb_mono
    ⟨by linarith [hyBar.2], hyBar.1.le, by linarith⟩ hR_gt

/-- Under `yBar ∈ (0, 1)` and `1 < R(1 - yBar, yBar)`, `yBar < peakUpperY b a γ`. -/
theorem yBar_lt_peakUpperY {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hyBar : yBar ∈ Ioo 0 1) (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    yBar < peakUpperY b a γ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simpa only [peakUpperY_zero] using hyBar.2
  · rw [peakUpperY_of_ne_zero b γ ha_pos.ne']
    refine lt_min hyBar.2 ?_
    have hden : 0 < γ * (1 + a * yBar) := mul_pos hγ (by linarith [mul_pos ha_pos hyBar.1])
    have h1y_mem : 1 - yBar ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hyBar.2], by linarith [hyBar.1]⟩
    have hforce_lt : forceRate b (1 - yBar) < forceRate b 1 :=
      strictMonoOn_forceRate hb_pos hb_mono h1y_mem ⟨zero_le_one, le_rfl⟩ (by linarith [hyBar.1])
    rw [reproNum_apply, ← forceRate_def, one_lt_div hden] at hR_gt
    rw [forceRate_one] at hforce_lt
    have hmul : γ * (1 + a * yBar) < b 1 := hR_gt.trans hforce_lt
    exact (lt_div_iff₀ (mul_pos ha_pos hγ)).mpr (by linarith)

/-- Under `yBar ∈ (0, 1)` and `1 < R(1 - yBar, yBar)`, `yBar ∈ (0, peakUpperY b a γ)`. -/
theorem yBar_mem_Ioo_peakUpperY {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hyBar : yBar ∈ Ioo 0 1) (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    yBar ∈ Ioo 0 (peakUpperY b a γ) :=
  ⟨hyBar.1, yBar_lt_peakUpperY ha hγ hb_pos hb_mono hyBar hR_gt⟩

/-- Threshold susceptible level `xBar` solving `R(xBar, yBar) = 1`, equal to `xTilde b a γ yBar`.
-/
def xBar (b : ℝ → ℝ) (a γ yBar : ℝ) : ℝ :=
  xTilde b a γ yBar

/-- Defining equality for `xBar`. -/
theorem xBar_def (b : ℝ → ℝ) (a γ yBar : ℝ) :
    xBar b a γ yBar = xTilde b a γ yBar := rfl

/-- Under `yBar ∈ (0, 1)` and `1 < R(1 - yBar, yBar)`, `xBar b a γ yBar ∈ (0, 1 - yBar)`. -/
theorem xBar_mem_Ioo {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    xBar b a γ yBar ∈ Ioo 0 (1 - yBar) := by
  have hγb := lt_b_one_of_one_lt_reproNum_yBar ha hγ hb_pos hb_mono hyBar hR_gt
  have hy_icc : yBar ∈ Icc 0 (peakUpperY b a γ) :=
    Ioo_subset_Icc_self (yBar_mem_Ioo_peakUpperY ha hγ hb_pos hb_mono hyBar hR_gt)
  have hx_ioc : xBar b a γ yBar ∈ Ioc 0 1 :=
    xTilde_mem_Ioc_of_mem_Icc ha hγ hb_pos hb_mono hb_cont hγb hy_icc
  have hRx : reproNum b a γ (xBar b a γ yBar, yBar) = 1 :=
    reproNum_xTilde_eq_one ha hγ hb_pos hb_mono hb_cont hγb hy_icc
  refine ⟨hx_ioc.1, ?_⟩
  by_contra hle
  have h1y_mem : 1 - yBar ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hyBar.2], by linarith [hyBar.1]⟩
  have hmono := (reproNum_strictMonoOn_fst ha hγ hb_pos hb_mono hyBar.1.le).monotoneOn
    h1y_mem (Ioc_subset_Icc_self hx_ioc) (not_lt.mp hle)
  linarith

/-- On the threshold level `yBar`, `reproNum b a γ (xBar b a γ yBar, yBar) = 1`. -/
theorem reproNum_xBar_eq_one {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    reproNum b a γ (xBar b a γ yBar, yBar) = 1 :=
  reproNum_xTilde_eq_one ha hγ hb_pos hb_mono hb_cont
    (lt_b_one_of_one_lt_reproNum_yBar ha hγ hb_pos hb_mono hyBar hR_gt)
    (Ioo_subset_Icc_self (yBar_mem_Ioo_peakUpperY ha hγ hb_pos hb_mono hyBar hR_gt))

/-- For `x ∈ [0, 1]`, `reproNum b a γ (x, yBar) = 1 ↔ x = xBar b a γ yBar`. -/
theorem reproNum_eq_one_iff_eq_xBar {b : ℝ → ℝ} {a γ yBar x : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ z ∈ Icc 0 1, 0 < b z) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) (hx : x ∈ Icc 0 1) :
    reproNum b a γ (x, yBar) = 1 ↔ x = xBar b a γ yBar := by
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hxBar_icc : xBar b a γ yBar ∈ Icc (0 : ℝ) 1 :=
    ⟨hxBar_ioo.1.le, hxBar_ioo.2.le.trans (by linarith [hyBar.1])⟩
  have h1 := reproNum_xBar_eq_one ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  refine ⟨fun h ↦ (reproNum_strictMonoOn_fst ha hγ hb_pos hb_mono hyBar.1.le).injOn
    hx hxBar_icc (h.trans h1.symm), fun h ↦ h ▸ h1⟩

/-- For `x ∈ [0, 1]`, `1 < reproNum b a γ (x, yBar) ↔ xBar b a γ yBar < x`. -/
theorem one_lt_reproNum_iff_xBar_lt {b : ℝ → ℝ} {a γ yBar x : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ z ∈ Icc 0 1, 0 < b z) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) (hx : x ∈ Icc 0 1) :
    1 < reproNum b a γ (x, yBar) ↔ xBar b a γ yBar < x := by
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hxBar_icc : xBar b a γ yBar ∈ Icc (0 : ℝ) 1 :=
    ⟨hxBar_ioo.1.le, hxBar_ioo.2.le.trans (by linarith [hyBar.1])⟩
  have h1 := reproNum_xBar_eq_one ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hmono := reproNum_strictMonoOn_fst (b := b) (a := a) (γ := γ) ha hγ hb_pos hb_mono
    hyBar.1.le
  rw [← h1]
  exact hmono.lt_iff_lt hxBar_icc hx

/-- Identity `φ(yBar) = ψ(xBar, yBar)`. -/
theorem peakPhi_yBar_eq_psiFn_xBar (b : ℝ → ℝ) (a γ yBar : ℝ) :
    peakPhi b a γ yBar = psiFn b a γ (xBar b a γ yBar, yBar) := by
  rw [peakPhi_def, xBar_def]

/-- Critical curve `Γ = {(x, y) ∈ D_{yBar} | 1 < R(x, y) ∧ φ⁻¹(ψ(x, y)) = yBar}`. -/
def gammaCurve (b : ℝ → ℝ) (a γ yBar : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ belowThresholdD yBar | 1 < reproNum b a γ p ∧ peakPhiInv b a γ (psiFn b a γ p) = yBar}

/-- Defining equality for `gammaCurve`. -/
theorem gammaCurve_def (b : ℝ → ℝ) (a γ yBar : ℝ) :
    gammaCurve b a γ yBar =
      {p ∈ belowThresholdD yBar | 1 < reproNum b a γ p ∧ peakPhiInv b a γ (psiFn b a γ p) = yBar} :=
  rfl

/-- Membership characterization for `gammaCurve`. -/
@[simp, grind =]
theorem mem_gammaCurve_iff {b : ℝ → ℝ} {a γ yBar : ℝ} {p : ℝ × ℝ} :
    p ∈ gammaCurve b a γ yBar ↔
      p ∈ belowThresholdD yBar ∧ 1 < reproNum b a γ p ∧
        peakPhiInv b a γ (psiFn b a γ p) = yBar :=
  Iff.rfl

/-- Sub-threshold safe region `D_{yBar}^-`. -/
def regionMinus (b : ℝ → ℝ) (a γ yBar : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ belowThresholdD yBar |
    (1 < reproNum b a γ p ∧ peakPhiInv b a γ (psiFn b a γ p) ≤ yBar) ∨
      reproNum b a γ p ≤ 1 ∨ p.2 = 0}

/-- Defining equality for `regionMinus`. -/
theorem regionMinus_def (b : ℝ → ℝ) (a γ yBar : ℝ) :
    regionMinus b a γ yBar =
      {p ∈ belowThresholdD yBar |
        (1 < reproNum b a γ p ∧ peakPhiInv b a γ (psiFn b a γ p) ≤ yBar) ∨
          reproNum b a γ p ≤ 1 ∨ p.2 = 0} := rfl

/-- Membership characterization for `regionMinus`. -/
@[simp, grind =]
theorem mem_regionMinus_iff {b : ℝ → ℝ} {a γ yBar : ℝ} {p : ℝ × ℝ} :
    p ∈ regionMinus b a γ yBar ↔
      p ∈ belowThresholdD yBar ∧
        ((1 < reproNum b a γ p ∧ peakPhiInv b a γ (psiFn b a γ p) ≤ yBar) ∨
          reproNum b a γ p ≤ 1 ∨ p.2 = 0) :=
  Iff.rfl

/-- Super-threshold intervention region `D_{yBar}^+`. -/
def regionPlus (b : ℝ → ℝ) (a γ yBar : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ belowThresholdD yBar |
    1 < reproNum b a γ p ∧ yBar < peakPhiInv b a γ (psiFn b a γ p) ∧ 0 < p.2}

/-- Defining equality for `regionPlus`. -/
theorem regionPlus_def (b : ℝ → ℝ) (a γ yBar : ℝ) :
    regionPlus b a γ yBar =
      {p ∈ belowThresholdD yBar |
        1 < reproNum b a γ p ∧ yBar < peakPhiInv b a γ (psiFn b a γ p) ∧ 0 < p.2} := rfl

/-- Membership characterization for `regionPlus`. -/
@[simp, grind =]
theorem mem_regionPlus_iff {b : ℝ → ℝ} {a γ yBar : ℝ} {p : ℝ × ℝ} :
    p ∈ regionPlus b a γ yBar ↔
      p ∈ belowThresholdD yBar ∧
        1 < reproNum b a γ p ∧ yBar < peakPhiInv b a γ (psiFn b a γ p) ∧ 0 < p.2 :=
  Iff.rfl

/-- `regionMinus` and `regionPlus` cover `belowThresholdD yBar`. -/
theorem regionMinus_union_regionPlus (b : ℝ → ℝ) (a γ yBar : ℝ) :
    regionMinus b a γ yBar ∪ regionPlus b a γ yBar = belowThresholdD yBar := by
  ext p
  simp only [mem_union, mem_regionMinus_iff, mem_regionPlus_iff]
  constructor
  · rintro (hp | hp) <;> exact hp.1
  · intro hp
    rcases hp.1.2.1.eq_or_lt with hy0 | hy_pos
    · exact Or.inl ⟨hp, Or.inr (Or.inr hy0.symm)⟩
    · rcases le_or_gt (reproNum b a γ p) 1 with hR | hR
      · exact Or.inl ⟨hp, Or.inr (Or.inl hR)⟩
      · rcases le_or_gt (peakPhiInv b a γ (psiFn b a γ p)) yBar with hphi | hphi
        · exact Or.inl ⟨hp, Or.inl ⟨hR, hphi⟩⟩
        · exact Or.inr ⟨hp, hR, hphi, hy_pos⟩

/-- `regionMinus` and `regionPlus` are disjoint. -/
theorem disjoint_regionMinus_regionPlus (b : ℝ → ℝ) (a γ yBar : ℝ) :
    Disjoint (regionMinus b a γ yBar) (regionPlus b a γ yBar) := by
  rw [disjoint_left]
  rintro p ⟨_, hminus⟩ ⟨_, hR, hphi, hy_pos⟩
  rcases hminus with ⟨_, hle⟩ | hR_le | hy0
  · exact hle.not_gt hphi
  · exact hR_le.not_gt hR
  · exact hy_pos.ne' hy0

/-- The critical curve `gammaCurve` is contained in `regionMinus`. -/
theorem gammaCurve_subset_regionMinus (b : ℝ → ℝ) (a γ yBar : ℝ) :
    gammaCurve b a γ yBar ⊆ regionMinus b a γ yBar :=
  fun _ ⟨hp, hR, heq⟩ ↦ ⟨hp, Or.inl ⟨hR, heq.le⟩⟩

/-- Every point of `regionPlus` belongs to `stateSetSPos`. -/
theorem regionPlus_subset_stateSetSPos (b : ℝ → ℝ) (a γ yBar : ℝ) :
    regionPlus b a γ yBar ⊆ stateSetSPos := by
  rintro p ⟨⟨hpS, _⟩, hR, _, hy_pos⟩
  refine ⟨lt_of_le_of_ne hpS.1 fun h0 ↦ ?_, hy_pos, hpS.2.2⟩
  have hr0 : reproNum b a γ p = 0 := by simp [reproNum_def, ← h0]
  linarith

/-- Every point of `regionPlus` belongs to `belowThresholdD yBar`. -/
theorem regionPlus_subset_belowThresholdD (b : ℝ → ℝ) (a γ yBar : ℝ) :
    regionPlus b a γ yBar ⊆ belowThresholdD yBar :=
  fun _ hp ↦ hp.1

/-- Equivalence on `regionPlus` in terms of `peakPhi b a γ yBar < psiFn b a γ p`. -/
theorem mem_regionPlus_iff_psiFn_gt {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) {p : ℝ × ℝ} :
    p ∈ regionPlus b a γ yBar ↔
      p ∈ belowThresholdD yBar ∧ 1 < reproNum b a γ p ∧ 0 < p.2 ∧
        peakPhi b a γ yBar < psiFn b a γ p := by
  have hγb := lt_b_one_of_one_lt_reproNum_yBar ha hγ hb_pos hb_mono hyBar hR_gt
  have hy_ioc : yBar ∈ Ioc 0 (peakUpperY b a γ) :=
    Ioo_subset_Ioc_self (yBar_mem_Ioo_peakUpperY ha hγ hb_pos hb_mono hyBar hR_gt)
  have hmono := strictMonoOn_peakPhi ha hγ hb_pos hb_mono hb_diff hγb
  constructor
  · rintro ⟨hp, hR, hphi, hy_pos⟩
    have hmem_ioc : peakPhiInv b a γ (psiFn b a γ p) ∈ Ioc 0 (peakUpperY b a γ) :=
      Ioo_subset_Ioc_self (peakPhiInv_psiFn_mem_Ioo ha hγ hb_pos hb_mono hb_diff hp.1 hR)
    have hlt := hmono hy_ioc hmem_ioc hphi
    rw [peakPhi_peakPhiInv_psiFn ha hγ hb_pos hb_mono hb_diff hp.1 hR] at hlt
    exact ⟨hp, hR, hy_pos, hlt⟩
  · rintro ⟨hp, hR, hy_pos, hpsi⟩
    have hmem_ioc : peakPhiInv b a γ (psiFn b a γ p) ∈ Ioc 0 (peakUpperY b a γ) :=
      Ioo_subset_Ioc_self (peakPhiInv_psiFn_mem_Ioo ha hγ hb_pos hb_mono hb_diff hp.1 hR)
    have hlt : peakPhi b a γ yBar < peakPhi b a γ (peakPhiInv b a γ (psiFn b a γ p)) := by
      rwa [peakPhi_peakPhiInv_psiFn ha hγ hb_pos hb_mono hb_diff hp.1 hR]
    exact ⟨hp, hR, (hmono.lt_iff_lt hy_ioc hmem_ioc).mp hlt, hy_pos⟩

/-- Every point `p ∈ gammaCurve` satisfies `psiFn b a γ p = peakPhi b a γ yBar`. -/
theorem gammaCurve_mem_psiFn_eq {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p : ℝ × ℝ}
    (hp : p ∈ gammaCurve b a γ yBar) :
    psiFn b a γ p = peakPhi b a γ yBar := by
  rw [← hp.2.2]
  exact (peakPhi_peakPhiInv_psiFn ha hγ hb_pos hb_mono hb_diff hp.1.1 hp.2.1).symm

/-- Membership equivalence on `gammaCurve` in terms of `psiFn b a γ p = peakPhi b a γ yBar`. -/
theorem mem_gammaCurve_iff_psiFn_eq {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) {p : ℝ × ℝ} :
    p ∈ gammaCurve b a γ yBar ↔
      p ∈ belowThresholdD yBar ∧ 1 < reproNum b a γ p ∧ psiFn b a γ p = peakPhi b a γ yBar := by
  have hγb := lt_b_one_of_one_lt_reproNum_yBar ha hγ hb_pos hb_mono hyBar hR_gt
  have hy_ioc : yBar ∈ Ioc 0 (peakUpperY b a γ) :=
    Ioo_subset_Ioc_self (yBar_mem_Ioo_peakUpperY ha hγ hb_pos hb_mono hyBar hR_gt)
  refine ⟨fun hp ↦ ⟨hp.1, hp.2.1, gammaCurve_mem_psiFn_eq ha hγ hb_pos hb_mono hb_diff hp⟩, ?_⟩
  rintro ⟨hp, hR, hpsi⟩
  refine ⟨hp, hR, ?_⟩
  rw [hpsi]
  exact peakPhiInv_peakPhi ha hγ hb_pos hb_mono hb_diff hγb hy_ioc

/-- For every `p ∈ stateSetS` with `0 < p.2` and `1 < reproNum b a γ p`,
`p.2 < peakPhiInv b a γ (psiFn b a γ p)`. -/
theorem snd_lt_peakPhiInv_psiFn {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p : ℝ × ℝ} (hp : p ∈ stateSetS)
    (hp_y : 0 < p.2) (hR : 1 < reproNum b a γ p) :
    p.2 < peakPhiInv b a γ (psiFn b a γ p) := by
  obtain ⟨sol, hsol⟩ := exists_bfSirSol ha hγ hb_diff.continuousOn hp
  obtain ⟨t₁, ht₁_pos, _, hmono, _, _, _⟩ :=
    bfSirSol_exists_peak_of_one_lt_reproNum ha hγ hb_pos hb_mono hb_diff hsol hp_y hR
  obtain ⟨_, _, _, hle_all, _⟩ :=
    bfSirSol_exists_peak_eq_peakPhiInv ha hγ hb_pos hb_mono hb_diff hsol hp_y hR
  have hlt := hmono ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos
  change (sol 0).2 < (sol t₁).2 at hlt
  rw [hsol.apply_zero] at hlt
  exact hlt.trans_le (hle_all t₁ ht₁_pos.le)

/-- Every point `p ∈ gammaCurve` lies strictly below the threshold line (`p.2 < yBar`). -/
theorem snd_lt_yBar_of_mem_gammaCurve {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ gammaCurve b a γ yBar) :
    p.2 < yBar := by
  rcases hp.1.1.2.1.eq_or_lt with hy0 | hy_pos
  · linarith [hyBar.1]
  · calc p.2 < peakPhiInv b a γ (psiFn b a γ p) :=
          snd_lt_peakPhiInv_psiFn ha hγ hb_pos hb_mono hb_diff hp.1.1 hy_pos hp.2.1
      _ = yBar := hp.2.2

/-- Along any trajectory starting in `stateSetSPos`, `t ↦ (sol t).1` is strictly decreasing on
`[0, ∞)`. -/
theorem bfSirSol_strictAntiOn_fst_of_pos {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_cont : ContinuousOn b (Icc 0 1))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ stateSetSPos) {sol : ℝ → ℝ × ℝ}
    (hsol : IsBFSIRSol b a γ p₀ sol) :
    StrictAntiOn (fun t ↦ (sol t).1) (Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (continuous_fst.comp_continuousOn hsol.continuousOn)
    (f' := fun t ↦ -b (sol t).1 / (1 + a * (sol t).2) * (sol t).1 * (sol t).2) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    refine (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hsol.hasDerivAt ht)).congr_deriv ?_).hasDerivWithinAt
    simp [bfSirField_def]
  · intro t ht
    rw [interior_Ici] at ht
    have hpos := bfSirSol_mem_stateSetSPos ha hb_pos hb_cont hp₀ hsol t ht.le
    have hm := mem_Icc_of_mem_stateSetS (stateSetSPos_subset_stateSetS hpos)
    have hden : 0 < 1 + a * (sol t).2 := by linarith [mul_nonneg ha hm.2.1]
    have hpos_prod : 0 < b (sol t).1 / (1 + a * (sol t).2) * (sol t).1 * (sol t).2 :=
      mul_pos (mul_pos (div_pos (hb_pos _ hm.1) hden) hpos.1) hpos.2.1
    rw [neg_div, neg_mul, neg_mul, neg_lt_zero]
    exact hpos_prod

/-- Every point `p ∈ regionPlus` satisfies `xBar b a γ yBar < p.1`. -/
theorem xBar_lt_of_mem_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    xBar b a γ yBar < p.1 := by
  have hp_pos := regionPlus_subset_stateSetSPos b a γ yBar hp
  obtain ⟨sol, hsol⟩ := exists_bfSirSol ha hγ hb_diff.continuousOn hp.1.1
  obtain ⟨tHat, htHat_pos, hR_tHat, hmono, hanti, _, _⟩ :=
    bfSirSol_exists_peak_of_one_lt_reproNum ha hγ hb_pos hb_mono hb_diff hsol hp.2.2.2 hp.2.1
  obtain ⟨tPeak, htPeak_pos, hpeak_eq, _, _⟩ :=
    bfSirSol_exists_peak_eq_peakPhiInv ha hγ hb_pos hb_mono hb_diff hsol hp.2.2.2 hp.2.1
  have hy_le : (sol tPeak).2 ≤ (sol tHat).2 := by
    rcases le_or_gt tPeak tHat with hle | hlt
    · exact hmono.monotoneOn ⟨htPeak_pos.le, hle⟩ ⟨htHat_pos.le, le_rfl⟩ hle
    · exact hanti.antitoneOn le_rfl hlt.le hlt.le
  have hy_gt : yBar < (sol tHat).2 := hp.2.2.1.trans_le (hpeak_eq ▸ hy_le)
  have hx_lt : (sol tHat).1 < p.1 := by
    have hanti_fst := bfSirSol_strictAntiOn_fst_of_pos ha hb_pos hb_diff.continuousOn hp_pos hsol
    simpa only [hsol.apply_zero] using hanti_fst le_rfl htHat_pos.le htHat_pos
  have hx_icc := (mem_Icc_of_mem_stateSetS (hsol.mem_domain htHat_pos.le)).1
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have hxBar_icc : xBar b a γ yBar ∈ Icc (0 : ℝ) 1 :=
    ⟨hxBar_ioo.1.le, hxBar_ioo.2.le.trans (by linarith [hyBar.1])⟩
  have hR_one := reproNum_xBar_eq_one ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have hR_le : reproNum b a γ (xBar b a γ yBar, yBar) ≤ reproNum b a γ ((sol tHat).1, yBar) := by
    rw [hR_one, ← hR_tHat]
    exact reproNum_antitoneOn_snd ha hγ hb_pos hx_icc hyBar.1.le
      (hsol.mem_domain htHat_pos.le).2.1 hy_gt.le
  have hxBar_le : xBar b a γ yBar ≤ (sol tHat).1 := by
    by_contra hlt
    have hR_lt := reproNum_strictMonoOn_fst ha hγ hb_pos hb_mono hyBar.1.le
      hx_icc hxBar_icc (not_le.mp hlt)
    linarith
  exact hxBar_le.trans_lt hx_lt

/-- On the threshold segment `y = yBar`, `(x, yBar) ∈ regionPlus ↔ x ∈ Ioc xBar (1 - yBar)`. -/
theorem mk_yBar_mem_regionPlus_iff {b : ℝ → ℝ} {a γ yBar x : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ z ∈ Icc 0 1, 0 < b z) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    (x, yBar) ∈ regionPlus b a γ yBar ↔ x ∈ Ioc (xBar b a γ yBar) (1 - yBar) := by
  constructor
  · intro hp
    exact ⟨xBar_lt_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp,
      by linarith [hp.1.1.2.2]⟩
  · intro hx
    have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
    have hx_icc : x ∈ Icc (0 : ℝ) 1 :=
      ⟨(hxBar_ioo.1.trans hx.1).le, hx.2.trans (by linarith [hyBar.1])⟩
    have hpS : (x, yBar) ∈ stateSetS :=
      ⟨hx_icc.1, hyBar.1.le, by linarith [hx.2]⟩
    have hR1 : 1 < reproNum b a γ (x, yBar) :=
      (one_lt_reproNum_iff_xBar_lt ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
        hx_icc).mpr hx.1
    exact ⟨⟨hpS, le_rfl⟩, hR1,
      snd_lt_peakPhiInv_psiFn ha hγ hb_pos hb_mono hb_diff hpS hyBar.1 hR1, hyBar.1⟩

/-- On the threshold segment `y = yBar`, `(x, yBar) ∈ regionMinus ↔ x ∈ Icc 0 xBar`. -/
theorem mk_yBar_mem_regionMinus_iff {b : ℝ → ℝ} {a γ yBar x : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ z ∈ Icc 0 1, 0 < b z) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    (x, yBar) ∈ regionMinus b a γ yBar ↔ x ∈ Icc 0 (xBar b a γ yBar) := by
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  constructor
  · intro hp
    refine ⟨hp.1.1.1, ?_⟩
    by_contra hlt
    have hgt : xBar b a γ yBar < x := not_le.mp hlt
    have hle : x ≤ 1 - yBar := by linarith [hp.1.1.2.2]
    have hp_plus :=
      (mk_yBar_mem_regionPlus_iff ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mpr ⟨hgt, hle⟩
    exact (disjoint_left.mp (disjoint_regionMinus_regionPlus b a γ yBar)) hp hp_plus
  · intro hx
    have hx_icc : x ∈ Icc (0 : ℝ) 1 :=
      ⟨hx.1, hx.2.trans (hxBar_ioo.2.le.trans (by linarith [hyBar.1]))⟩
    have hpS : (x, yBar) ∈ stateSetS :=
      ⟨hx.1, hyBar.1.le, by linarith [hx.2, hxBar_ioo.2]⟩
    have hR_le : reproNum b a γ (x, yBar) ≤ 1 := by
      by_contra hlt
      have hx_gt := (one_lt_reproNum_iff_xBar_lt ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar
        hR_gt hx_icc).mp (not_le.mp hlt)
      linarith [hx.2]
    exact ⟨⟨hpS, le_rfl⟩, Or.inr (Or.inl hR_le)⟩

end ThresholdGeometry

/-! ### 3. Invariance of `D_{yBar}^-` and Threshold Crossing on `D_{yBar}^+` -/

section RegionDynamics

/-- Positive invariance of `regionMinus b a γ yBar` under the BF-SIR ODE. -/
theorem regionMinus_invariant {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ regionMinus b a γ yBar)
    {sol : ℝ → ℝ × ℝ} (hsol : IsBFSIRSol b a γ p₀ sol) :
    ∀ t ∈ Ici 0, sol t ∈ regionMinus b a γ yBar := by
  intro t ht
  have htS : sol t ∈ stateSetS := hsol.mem_domain ht
  rcases hp₀.1.1.2.1.eq_or_lt with hy0 | hy_pos
  · have hyt : (sol t).2 = 0 :=
      bfSirSol_snd_eq_zero_of_zero ha hγ hb_pos hb_mono hsol hy0.symm ht
    have hle_yBar : (sol t).2 ≤ yBar := by linarith [hp₀.1.1.2.1, hp₀.1.2]
    exact ⟨⟨htS, hle_yBar⟩, Or.inr (Or.inr hyt)⟩
  · rcases hp₀.2 with ⟨hR0, hphi0⟩ | hR0 | hy0
    · have hp₀_pos : p₀ ∈ stateSetSPos := by
        refine ⟨lt_of_le_of_ne hp₀.1.1.1 fun h0 ↦ ?_, hy_pos, hp₀.1.1.2.2⟩
        have hr0 : reproNum b a γ p₀ = 0 := by simp [reproNum_def, ← h0]
        linarith
      have hpsi_eq : psiFn b a γ (sol t) = psiFn b a γ p₀ :=
        psiFn_invariant ha hγ hb_pos hb_diff.continuousOn hp₀_pos hsol t ht
      obtain ⟨_, _, _, hle_all, _⟩ :=
        bfSirSol_exists_peak_eq_peakPhiInv ha hγ hb_pos hb_mono hb_diff hsol hy_pos hR0
      have hyt_le : (sol t).2 ≤ yBar := (hle_all t ht).trans hphi0
      refine ⟨⟨htS, hyt_le⟩, ?_⟩
      rcases le_or_gt (reproNum b a γ (sol t)) 1 with hR_le | hR_gt
      · exact Or.inr (Or.inl hR_le)
      · exact Or.inl ⟨hR_gt, hpsi_eq ▸ hphi0⟩
    · have hyt_le : (sol t).2 ≤ yBar :=
        (bfSirSol_snd_le_initial_of_reproNum_le_one ha hγ hb_pos hb_mono hb_diff hsol hy_pos hR0 t
          ht).trans hp₀.1.2
      refine ⟨⟨htS, hyt_le⟩, Or.inr (Or.inl ?_)⟩
      rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | ht_pos
      · simpa only [hsol.apply_zero] using hR0
      · exact (bfSirSol_reproNum_lt_one_of_pos ha hγ hb_pos hb_mono hb_diff hsol hy_pos hR0 t
          ht_pos).le
    · exact absurd hy0 hy_pos.ne'

/-- Every trajectory starting in `regionPlus b a γ yBar` strictly exceeds `yBar` at some finite
time `tHat > 0`. -/
theorem exists_gt_yBar_of_mem_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ regionPlus b a γ yBar)
    {sol : ℝ → ℝ × ℝ} (hsol : IsBFSIRSol b a γ p₀ sol) :
    ∃ tHat > (0 : ℝ), yBar < (sol tHat).2 := by
  obtain ⟨tHat, htHat_pos, hpeak_eq, _, _⟩ :=
    bfSirSol_exists_peak_eq_peakPhiInv ha hγ hb_pos hb_mono hb_diff hsol hp₀.2.2.2 hp₀.2.1
  exact ⟨tHat, htHat_pos, hpeak_eq ▸ hp₀.2.2.1⟩

/-- If `regionPlus b a γ yBar` is nonempty, then necessarily `1 < reproNum b a γ (1 - yBar, yBar)`.
-/
theorem one_lt_reproNum_yBar_of_mem_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) :
    1 < reproNum b a γ (1 - yBar, yBar) := by
  by_contra hle
  obtain ⟨sol, hsol⟩ := exists_bfSirSol ha hγ hb_diff.continuousOn hp₀.1.1
  have hinv := belowThresholdD_invariant_of_reproNum_le_one ha hγ hb_pos hb_mono hyBar
    (not_lt.mp hle) hp₀.1 hsol
  obtain ⟨tHat, htHat_pos, _⟩ :=
    exists_gt_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hp₀ hsol
  linarith [(hinv tHat htHat_pos.le).2]

end RegionDynamics

end Papers.arxiv_2509_12257
