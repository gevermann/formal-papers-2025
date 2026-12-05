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

public import Papers.arxiv_2509_12257.ThresholdSlice

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Behavioral-Feedback SIR Model: First Hitting Time and Hitting Susceptible Map

Formalization of the first hitting time `firstHitTime` and the hitting susceptible map
`h(x, y)` (`hitSusceptible`), including Lemma 6 (`\label{lemma:h}`,
`\eqref{hyp-h-1}`–`\eqref{eq:hy}`), from Section 3 of Martina Alutto, Leonardo Cianfanelli,
Giacomo Como, Fabio Fagnani, and Francesca Parise, *Behavioral-feedback SIR epidemic model:
analysis and control* (`arXiv:2509.12257v1`), proved directly under standard Lean axioms.

## Main declarations

* **First hitting time and hitting susceptible map**: `firstHitTime` (`firstHitTime_def`,
  `firstHitTime_spec`), `hitSusceptible` (`hitSusceptible_def`).
* **Range, monotonicity, boundary values, and orbit inversion
  (`\eqref{hyp-h-1}`–`\eqref{hyp-h-3}`)**: `hitSusceptible_mem_Ioc`, `rho_hitSusceptible_pos`,
  `hitSusceptible_le_fst`, `hitSusceptible_lt_fst_of_snd_lt`, `hitSusceptible_at_yBar`,
  `hitSusceptible_mk_yBar`, `thetaFn_hitSusceptible_eq_psiFn`, `hitSusceptible_eq_thetaInv_psiFn`,
  `hitSusceptible_eq_hitExt_on_regionPlus`, `regionPlus_subset_omegaPlus`.
* **Unique differentiability, `C¹` regularity, and sensitivity formulas
  (`\eqref{eq:hx}`–`\eqref{eq:hy}`)**: `uniqueDiffOn_regionPlus`, `contDiffOn_hitSusceptible`,
  `hasFDerivWithinAt_hitSusceptible`, `fderivWithin_hitSusceptible_fst`,
  `fderivWithin_hitSusceptible_snd`, `partialFst_hitSusceptible_interior`,
  `partialSnd_hitSusceptible_interior`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 3 (`sec:threshold`), Lemma 6 (`\label{lemma:h}`, `\eqref{hyp-h-1}`–`\eqref{eq:hy}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2509_12257

/-! ### First Hitting Time and Hitting Susceptible Map `h` -/

section HittingMap

/-- First time `t ≥ 0` at which the canonical BF-SIR trajectory starting from `p₀` reaches the
infection threshold `yBar`. -/
def firstHitTime (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) : ℝ :=
  sInf {t ∈ Ici (0 : ℝ) | (bfSirTraj b a γ p₀ t).2 = yBar}

/-- Defining equality for `firstHitTime`. -/
theorem firstHitTime_def (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) :
    firstHitTime b a γ yBar p₀ = sInf {t ∈ Ici (0 : ℝ) | (bfSirTraj b a γ p₀ t).2 = yBar} := rfl

/-- Susceptible fraction `h(p₀)` when the trajectory starting from `p₀` first reaches `yBar`. -/
def hitSusceptible (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) : ℝ :=
  (bfSirTraj b a γ p₀ (firstHitTime b a γ yBar p₀)).1

/-- Defining equality for `hitSusceptible`. -/
theorem hitSusceptible_def (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) :
    hitSusceptible b a γ yBar p₀ =
      (bfSirTraj b a γ p₀ (firstHitTime b a γ yBar p₀)).1 := rfl

/-- Characterization of `firstHitTime` for every `p₀ ∈ regionPlus b a γ yBar`. -/
theorem firstHitTime_spec {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) :
    let tStar := firstHitTime b a γ yBar p₀
    let sol := bfSirTraj b a γ p₀
    0 ≤ tStar ∧
      (tStar = 0 ↔ p₀.2 = yBar) ∧
      (sol tStar).2 = yBar ∧
      (∀ t ∈ Ico 0 tStar, (sol t).2 < yBar) ∧
      1 < reproNum b a γ (sol tStar) ∧
      (∀ t ∈ Icc 0 tStar, sol t ∈ belowThresholdD yBar) ∧
      (∀ t ∈ Icc 0 tStar, sol t ∈ regionPlus b a γ yBar) := by
  intro tStar sol
  have hp₀_pos := regionPlus_subset_stateSetSPos b a γ yBar hp₀
  have hsol : IsBFSIRSol b a γ p₀ sol :=
    bfSirTraj_spec ha hγ hb_diff.continuousOn hp₀.1.1
  obtain ⟨tHat, htHat_pos, _, hmono, hanti, hgt_before, _⟩ :=
    bfSirSol_exists_peak_of_one_lt_reproNum ha hγ hb_pos hb_mono hb_diff hsol hp₀.2.2.2 hp₀.2.1
  obtain ⟨tPeak, htPeak_pos, hpeak_eq, _, _⟩ :=
    bfSirSol_exists_peak_eq_peakPhiInv ha hγ hb_pos hb_mono hb_diff hsol hp₀.2.2.2 hp₀.2.1
  have hy_le : (sol tPeak).2 ≤ (sol tHat).2 := by
    rcases le_or_gt tPeak tHat with hle | hlt
    · exact hmono.monotoneOn ⟨htPeak_pos.le, hle⟩ ⟨htHat_pos.le, le_rfl⟩ hle
    · exact hanti.antitoneOn le_rfl hlt.le hlt.le
  have hy_gt_tHat : yBar < (sol tHat).2 := hp₀.2.2.1.trans_le (hpeak_eq ▸ hy_le)
  have hp₀_y_le : (sol 0).2 ≤ yBar := by simpa only [hsol.apply_zero] using hp₀.1.2
  have hcont_y : ContinuousOn (fun t ↦ (sol t).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hsol.continuousOn
  obtain ⟨t', ht'_mem, ht'_eq⟩ := isPreconnected_Icc.intermediate_value₂
    ⟨le_rfl, htHat_pos.le⟩ ⟨htHat_pos.le, le_rfl⟩
    (hcont_y.mono Icc_subset_Ici_self) continuousOn_const hp₀_y_le hy_gt_tHat.le
  have ht'_lt : t' < tHat := lt_of_le_of_ne ht'_mem.2 fun heq ↦ by
    have h1 : (sol tHat).2 = yBar := heq ▸ ht'_eq
    linarith
  let S : Set ℝ := {t ∈ Ici (0 : ℝ) | (sol t).2 = yBar}
  have hS_ne : S.Nonempty := ⟨t', ht'_mem.1, ht'_eq⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  have hS_closed : IsClosed S :=
    hcont_y.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htStar_lt : tStar < tHat := (csInf_le hS_bdd ⟨ht'_mem.1, ht'_eq⟩).trans_lt ht'_lt
  have hzero_iff : tStar = 0 ↔ p₀.2 = yBar := by
    refine ⟨fun h0 ↦ ?_, fun hy ↦ le_antisymm ?_ htStar_mem.1⟩
    · have h1 := htStar_mem.2
      rw [h0, hsol.apply_zero] at h1
      exact h1
    · refine csInf_le hS_bdd ⟨le_rfl, ?_⟩
      change (sol 0).2 = yBar
      rw [hsol.apply_zero]
      exact hy
  have hlt_before : ∀ t ∈ Ico 0 tStar, (sol t).2 < yBar := by
    intro t ht
    have hy_lt := hmono ⟨ht.1, ht.2.le.trans htStar_lt.le⟩ ⟨htStar_mem.1, htStar_lt.le⟩ ht.2
    change (sol t).2 < (sol tStar).2 at hy_lt
    rwa [htStar_mem.2] at hy_lt
  have hR_tStar : 1 < reproNum b a γ (sol tStar) := hgt_before tStar ⟨htStar_mem.1, htStar_lt⟩
  have hreg_Icc : ∀ t ∈ Icc 0 tStar, sol t ∈ regionPlus b a γ yBar := by
    intro t ht
    have ht_lt_tHat : t < tHat := ht.2.trans_lt htStar_lt
    have hy_le_yBar : (sol t).2 ≤ yBar := by
      rw [← htStar_mem.2]
      exact hmono.monotoneOn ⟨ht.1, ht_lt_tHat.le⟩ ⟨htStar_mem.1, htStar_lt.le⟩ ht.2
    have hD : sol t ∈ belowThresholdD yBar := ⟨hsol.mem_domain ht.1, hy_le_yBar⟩
    have hR_t : 1 < reproNum b a γ (sol t) := hgt_before t ⟨ht.1, ht_lt_tHat⟩
    have hy_pos : 0 < (sol t).2 := (bfSirSol_pos_snd_iff ha hb_pos hsol).mpr hp₀.2.2.2 t ht.1
    have hpsi_eq : psiFn b a γ (sol t) = psiFn b a γ p₀ :=
      psiFn_invariant ha hγ hb_pos hb_diff.continuousOn hp₀_pos hsol t ht.1
    exact ⟨hD, hR_t, hpsi_eq ▸ hp₀.2.2.1, hy_pos⟩
  exact ⟨htStar_mem.1, hzero_iff, htStar_mem.2, hlt_before, hR_tStar,
    fun t ht ↦ (hreg_Icc t ht).1, hreg_Icc⟩

/-- For every `p ∈ regionPlus`, `hitSusceptible b a γ yBar p ∈ (xBar b a γ yBar, 1 - yBar]`
(`\eqref{hyp-h-1}`). -/
theorem hitSusceptible_mem_Ioc {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    {p : ℝ × ℝ} (hp : p ∈ regionPlus b a γ yBar) :
    hitSusceptible b a γ yBar p ∈ Ioc (xBar b a γ yBar) (1 - yBar) := by
  obtain ⟨htStar_nn, _, hy_eq, _, hR_tStar, hD_icc, _⟩ :=
    firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp
  have hp_star := (hD_icc (firstHitTime b a γ yBar p) ⟨htStar_nn, le_rfl⟩).1
  have hle : hitSusceptible b a γ yBar p ≤ 1 - yBar := by
    rw [hitSusceptible_def]; linarith [hp_star.2.2, hy_eq]
  have hp_star_eq : bfSirTraj b a γ p (firstHitTime b a γ yBar p) =
      (hitSusceptible b a γ yBar p, yBar) :=
    Prod.ext rfl hy_eq
  have hx_icc : hitSusceptible b a γ yBar p ∈ Icc (0 : ℝ) 1 := by
    simpa only [hitSusceptible_def] using (mem_Icc_of_mem_stateSetS hp_star).1
  rw [hp_star_eq] at hR_tStar
  have hx_gt := (one_lt_reproNum_iff_xBar_lt ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar
    hR_gt hx_icc).mp hR_tStar
  exact ⟨hx_gt, hle⟩

/-- Along the threshold hit, `0 < rho b a γ (hitSusceptible b a γ yBar p, yBar)` for every
`p ∈ regionPlus`. -/
theorem rho_hitSusceptible_pos {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    {p : ℝ × ℝ} (hp : p ∈ regionPlus b a γ yBar) :
    0 < rho b a γ (hitSusceptible b a γ yBar p, yBar) := by
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have hx_icc : hitSusceptible b a γ yBar p ∈ Icc (0 : ℝ) 1 :=
    ⟨(hxBar_ioo.1.trans hioc.1).le, hioc.2.trans (by linarith [hyBar.1])⟩
  have hR1 : 1 < reproNum b a γ (hitSusceptible b a γ yBar p, yBar) :=
    (one_lt_reproNum_iff_xBar_lt ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
      hx_icc).mpr hioc.1
  exact (rho_pos_iff (zero_lt_one.trans hR1)).mpr hR1

/-- For every `p ∈ regionPlus`, `hitSusceptible b a γ yBar p ≤ p.1` (`\eqref{hyp-h-2}`). -/
theorem hitSusceptible_le_fst {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    hitSusceptible b a γ yBar p ≤ p.1 := by
  have hsol := bfSirTraj_spec ha hγ hb_diff.continuousOn hp.1.1
  have hanti := bfSirSol_antitone_fst ha hb_pos hsol
  obtain ⟨htStar_nn, _, _, _, _, _, _⟩ := firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp
  simpa only [hitSusceptible_def, hsol.apply_zero] using hanti le_rfl htStar_nn htStar_nn

/-- If `p ∈ regionPlus` and `p.2 < yBar`, then `hitSusceptible b a γ yBar p < p.1`. -/
theorem hitSusceptible_lt_fst_of_snd_lt {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) (hy_lt : p.2 < yBar) :
    hitSusceptible b a γ yBar p < p.1 := by
  have hsol := bfSirTraj_spec ha hγ hb_diff.continuousOn hp.1.1
  have hanti := bfSirSol_strictAntiOn_fst_of_pos ha hb_pos hb_diff.continuousOn
    (regionPlus_subset_stateSetSPos b a γ yBar hp) hsol
  obtain ⟨htStar_nn, hzero_iff, _, _, _, _, _⟩ := firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp
  have htStar_pos : 0 < firstHitTime b a γ yBar p :=
    lt_of_le_of_ne htStar_nn (fun h0 ↦ hy_lt.ne (hzero_iff.mp h0.symm))
  simpa only [hitSusceptible_def, hsol.apply_zero] using hanti le_rfl htStar_nn htStar_pos

/-- At any `p ∈ stateSetS` with `p.2 = yBar`, `hitSusceptible b a γ yBar p = p.1`
(`\eqref{hyp-h-3}`). -/
theorem hitSusceptible_at_yBar {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_cont : ContinuousOn b (Icc 0 1)) {p : ℝ × ℝ} (hp : p ∈ stateSetS) (hy : p.2 = yBar) :
    hitSusceptible b a γ yBar p = p.1 := by
  have hsol := bfSirTraj_spec ha hγ hb_cont hp
  let S : Set ℝ := {t ∈ Ici (0 : ℝ) | (bfSirTraj b a γ p t).2 = yBar}
  have h0_mem : (0 : ℝ) ∈ S := ⟨le_rfl, by simpa only [hsol.apply_zero] using hy⟩
  have htStar_le : firstHitTime b a γ yBar p ≤ 0 := csInf_le ⟨0, fun _ ht ↦ ht.1⟩ h0_mem
  have htStar_nn : 0 ≤ firstHitTime b a γ yBar p := le_csInf ⟨0, h0_mem⟩ fun _ ht ↦ ht.1
  have htStar_eq : firstHitTime b a γ yBar p = 0 := le_antisymm htStar_le htStar_nn
  simp only [hitSusceptible_def, htStar_eq, hsol.apply_zero]

/-- On the threshold segment `y = yBar`, `hitSusceptible b a γ yBar (x, yBar) = x` for every
`x ∈ (xBar, 1 - yBar]` (`\eqref{hyp-h-3}`). -/
theorem hitSusceptible_mk_yBar {b : ℝ → ℝ} {a γ yBar x : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) (hx : x ∈ Ioc (xBar b a γ yBar) (1 - yBar)) :
    hitSusceptible b a γ yBar (x, yBar) = x :=
  hitSusceptible_at_yBar ha hγ hb_diff.continuousOn
    ((mk_yBar_mem_regionPlus_iff ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mpr hx).1.1 rfl

/-- Orbit invariance along the hitting point: `θ(h(p)) = ψ(p)` for every `p ∈ regionPlus`. -/
theorem thetaFn_hitSusceptible_eq_psiFn {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    thetaFn b a γ yBar (hitSusceptible b a γ yBar p) = psiFn b a γ p := by
  have hsol := bfSirTraj_spec ha hγ hb_diff.continuousOn hp.1.1
  obtain ⟨htStar_nn, _, hy_eq, _, _, _, _⟩ := firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp
  have hinv := psiFn_invariant ha hγ hb_pos hb_diff.continuousOn
    (regionPlus_subset_stateSetSPos b a γ yBar hp) hsol (firstHitTime b a γ yBar p) htStar_nn
  have hp_eq : bfSirTraj b a γ p (firstHitTime b a γ yBar p) =
      (hitSusceptible b a γ yBar p, yBar) :=
    Prod.ext rfl hy_eq
  simpa only [hp_eq, thetaFn_def] using hinv

/-- Closed-form inversion formula `h(p) = θ⁻¹(ψ(p))` for every `p ∈ regionPlus`. -/
theorem hitSusceptible_eq_thetaInv_psiFn {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    hitSusceptible b a γ yBar p = thetaInv b a γ yBar (psiFn b a γ p) := by
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp
  have hioo : hitSusceptible b a γ yBar p ∈ Ioo (xBar b a γ yBar) 1 :=
    ⟨hioc.1, hioc.2.trans_lt (by linarith [hyBar.1])⟩
  rw [← thetaFn_hitSusceptible_eq_psiFn ha hγ hb_pos hb_mono hb_diff hp]
  exact (thetaInv_thetaFn ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt hioo).symm

/-- `hitSusceptible` agrees with `hitExt` on `regionPlus b a γ yBar`. -/
theorem hitSusceptible_eq_hitExt_on_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    EqOn (hitSusceptible b a γ yBar) (hitExt b a γ yBar) (regionPlus b a γ yBar) :=
  fun _ hp ↦ by
    rw [hitExt_def]
    exact hitSusceptible_eq_thetaInv_psiFn ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp

/-- `regionPlus b a γ yBar` is contained in the open set `omegaPlus b a γ yBar`. -/
theorem regionPlus_subset_omegaPlus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    regionPlus b a γ yBar ⊆ omegaPlus b a γ yBar := by
  intro p hp
  have hp_pos := regionPlus_subset_stateSetSPos b a γ yBar hp
  have hx_lt := (fst_lt_one_of_mem_stateSetSPos hp_pos).1
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp
  have hioo : hitSusceptible b a γ yBar p ∈ Ioo (xBar b a γ yBar) 1 :=
    ⟨hioc.1, hioc.2.trans_lt (by linarith [hyBar.1])⟩
  have himg : psiFn b a γ p ∈
      thetaFn b a γ yBar '' Ioo (xBar b a γ yBar) 1 :=
    ⟨hitSusceptible b a γ yBar p, hioo,
      thetaFn_hitSusceptible_eq_psiFn ha hγ hb_pos hb_mono hb_diff hp⟩
  rw [image_thetaFn_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt] at himg
  exact mem_omegaPlus_iff.mpr ⟨⟨⟨hp_pos.1, hx_lt⟩, mem_univ _⟩, himg.1, himg.2⟩

private lemma continuousOn_reproNum_Ioo_prod_Ici {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (reproNum b a γ) (Ioo (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := by
  have heq : EqOn (reproNum b a γ) (fun p : ℝ × ℝ ↦ p.1 * b p.1 / (γ * (1 + a * p.2)))
      (Ioo (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) := fun p _ ↦ reproNum_def b a γ p
  refine ContinuousOn.congr ?_ heq
  have hb1 : ContinuousOn (fun p : ℝ × ℝ ↦ b p.1) (Ioo (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    hb_cont.comp continuousOn_fst fun _ hp ↦ Ioo_subset_Icc_self hp.1
  have hden : ContinuousOn (fun p : ℝ × ℝ ↦ γ * (1 + a * p.2)) (Ioo (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.mul continuousOn_snd))
  exact (continuousOn_fst.mul hb1).div hden
    fun _ hp ↦ (mul_pos hγ (by linarith [mul_nonneg ha hp.2])).ne'

/-- `regionPlus b a γ yBar` is a set of unique differentiability in `ℝ × ℝ` (including along both
boundary components `y = yBar` and `x + y = 1`). -/
theorem uniqueDiffOn_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    UniqueDiffOn ℝ (regionPlus b a γ yBar) := by
  let H : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ≤ 1 ∧ p.2 ≤ yBar}
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) ∧
    1 < reproNum b a γ p ∧ peakPhi b a γ yBar < psiFn b a γ p}
  have hH_conv : Convex ℝ H := by
    rintro p hp q hq u v hu hv huv
    dsimp [H] at hp hq ⊢
    refine ⟨?_, ?_⟩
    · calc (u * p.1 + v * q.1) + (u * p.2 + v * q.2)
          = u * (p.1 + p.2) + v * (q.1 + q.2) := by ring
        _ ≤ u * 1 + v * 1 := add_le_add (mul_le_mul_of_nonneg_left hp.1 hu)
            (mul_le_mul_of_nonneg_left hq.1 hv)
        _ = 1 := by linarith
    · calc u * p.2 + v * q.2
          ≤ u * yBar + v * yBar := add_le_add (mul_le_mul_of_nonneg_left hp.2 hu)
            (mul_le_mul_of_nonneg_left hq.2 hv)
        _ = (u + v) * yBar := by ring
        _ = yBar := by rw [huv, one_mul]
  have hH_int : (interior H).Nonempty := by
    let H₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 < 1 ∧ p.2 < yBar}
    have hH₀_open : IsOpen H₀ :=
      (isOpen_Iio.preimage (continuous_fst.add continuous_snd)).inter
        (isOpen_Iio.preimage continuous_snd)
    have hH₀_sub : H₀ ⊆ H := fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ H₀ := ⟨by norm_num, hyBar.1⟩
    exact ⟨(0, 0), interior_mono hH₀_sub (hH₀_open.interior_eq.symm ▸ h0_mem)⟩
  have hH_udiff : UniqueDiffOn ℝ H := uniqueDiffOn_convex hH_conv hH_int
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hR₀_open : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := isOpen_Ioo.prod isOpen_Ioi
    have hnhds1 : Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) ∈ 𝓝 p := hR₀_open.mem_nhds hp.1
    have hnhds_ici : Ioo (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) ∈ 𝓝 p :=
      mem_of_superset hnhds1 (prod_mono Subset.rfl Ioi_subset_Ici_self)
    have hnhds_ioc : Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
      mem_of_superset hnhds1 (prod_mono Ioo_subset_Ioc_self (subset_univ _))
    have hR_cont : ContinuousAt (reproNum b a γ) p :=
      (continuousOn_reproNum_Ioo_prod_Ici ha hγ hb_diff.continuousOn).continuousAt hnhds_ici
    have hpsi_cont : ContinuousAt (psiFn b a γ) p :=
      (continuousOn_psiFn hb_pos hb_diff.continuousOn).continuousAt hnhds_ioc
    have hnhds2 : reproNum b a γ ⁻¹' Ioi 1 ∈ 𝓝 p :=
      hR_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hp.2.1)
    have hnhds3 : psiFn b a γ ⁻¹' Ioi (peakPhi b a γ yBar) ∈ 𝓝 p :=
      hpsi_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hp.2.2)
    exact Filter.inter_mem hnhds1 (Filter.inter_mem hnhds2 hnhds3)
  have heq : regionPlus b a γ yBar = H ∩ U := by
    ext p
    rw [mem_inter_iff, mem_regionPlus_iff_psiFn_gt ha hγ hb_pos hb_mono hb_diff hyBar hR_gt]
    constructor
    · intro hp
      have hp_pos := regionPlus_subset_stateSetSPos b a γ yBar
        ((mem_regionPlus_iff_psiFn_gt ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mpr hp)
      have hx_lt := (fst_lt_one_of_mem_stateSetSPos hp_pos).1
      exact ⟨⟨hp.1.1.2.2, hp.1.2⟩, ⟨⟨hp_pos.1, hx_lt⟩, hp.2.2.1⟩, hp.2.1, hp.2.2.2⟩
    · rintro ⟨⟨hxy, hy_le⟩, ⟨⟨hx_pos, _⟩, hy_pos⟩, hR1, hpsi⟩
      exact ⟨⟨⟨hx_pos.le, hy_pos.le, hxy⟩, hy_le⟩, hR1, hy_pos, hpsi⟩
  rw [heq]
  exact hH_udiff.inter hU_open

/-- Lemma 6: `hitSusceptible b a γ yBar` is `C¹` on
`regionPlus b a γ yBar`. -/
theorem contDiffOn_hitSusceptible {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    ContDiffOn ℝ 1 (hitSusceptible b a γ yBar) (regionPlus b a γ yBar) :=
  ((contDiffOn_hitExt ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt).mono
    (regionPlus_subset_omegaPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt)).congr
    (hitSusceptible_eq_hitExt_on_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt)

/-- Fréchet derivative within `regionPlus b a γ yBar` of `hitSusceptible b a γ yBar` at every
`p ∈ regionPlus b a γ yBar` (including `p.2 = yBar` and `p.1 + p.2 = 1`). -/
theorem hasFDerivWithinAt_hitSusceptible {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    {p : ℝ × ℝ} (hp : p ∈ regionPlus b a γ yBar) :
    HasFDerivWithinAt (hitSusceptible b a γ yBar)
      ((rho b a γ p * Real.exp (gFn b a γ (hitSusceptible b a γ yBar p)) /
          (rho b a γ (hitSusceptible b a γ yBar p, yBar) * Real.exp (gFn b a γ p.1))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.exp (gFn b a γ (hitSusceptible b a γ yBar p)) /
          (rho b a γ (hitSusceptible b a γ yBar p, yBar) * Real.exp (gFn b a γ p.1))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (regionPlus b a γ yBar) p := by
  have heq := hitSusceptible_eq_hitExt_on_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt
  have hd := (hasFDerivAt_hitExt ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
    (regionPlus_subset_omegaPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt
      hp)).hasFDerivWithinAt (s := regionPlus b a γ yBar)
  rw [← heq hp] at hd
  exact hd.congr heq (heq hp)

/-- Directional derivative of `hitSusceptible` along `(1, 0)` within `regionPlus` at every
`p ∈ regionPlus` (`\eqref{eq:hx}`). -/
theorem fderivWithin_hitSusceptible_fst {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    {p : ℝ × ℝ} (hp : p ∈ regionPlus b a γ yBar) :
    fderivWithin ℝ (hitSusceptible b a γ yBar) (regionPlus b a γ yBar) p (1, 0) =
      rho b a γ p * Real.exp (gFn b a γ (hitSusceptible b a γ yBar p)) /
        (rho b a γ (hitSusceptible b a γ yBar p, yBar) * Real.exp (gFn b a γ p.1)) := by
  have hd := hasFDerivWithinAt_hitSusceptible ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp
  have hu := uniqueDiffOn_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt p hp
  rw [hd.fderivWithin hu]
  simp

/-- Directional derivative of `hitSusceptible` along `(0, 1)` within `regionPlus` at every
`p ∈ regionPlus` (`\eqref{eq:hy}`). -/
theorem fderivWithin_hitSusceptible_snd {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    {p : ℝ × ℝ} (hp : p ∈ regionPlus b a γ yBar) :
    fderivWithin ℝ (hitSusceptible b a γ yBar) (regionPlus b a γ yBar) p (0, 1) =
      Real.exp (gFn b a γ (hitSusceptible b a γ yBar p)) /
        (rho b a γ (hitSusceptible b a γ yBar p, yBar) * Real.exp (gFn b a γ p.1)) := by
  have hd := hasFDerivWithinAt_hitSusceptible ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp
  have hu := uniqueDiffOn_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt p hp
  rw [hd.fderivWithin hu]
  simp

/-- First partial derivative `h_x` on `interior (regionPlus b a γ yBar)` (`\eqref{eq:hx}`). -/
theorem partialFst_hitSusceptible_interior {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    {p : ℝ × ℝ} (hp : p ∈ interior (regionPlus b a γ yBar)) :
    partialFst (hitSusceptible b a γ yBar) p =
      rho b a γ p * Real.exp (gFn b a γ (hitSusceptible b a γ yBar p)) /
        (rho b a γ (hitSusceptible b a γ yBar p, yBar) * Real.exp (gFn b a γ p.1)) := by
  have hd := (hasFDerivWithinAt_hitSusceptible ha hγ hb_pos hb_mono hb_diff hyBar hR_gt
    (interior_subset hp)).hasFDerivAt (mem_interior_iff_mem_nhds.mp hp)
  rw [hd.partialFst_eq]
  simp

/-- Second partial derivative `h_y` on `interior (regionPlus b a γ yBar)` (`\eqref{eq:hy}`). -/
theorem partialSnd_hitSusceptible_interior {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ s ∈ Icc 0 1, 0 < b s) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar))
    {p : ℝ × ℝ} (hp : p ∈ interior (regionPlus b a γ yBar)) :
    partialSnd (hitSusceptible b a γ yBar) p =
      Real.exp (gFn b a γ (hitSusceptible b a γ yBar p)) /
        (rho b a γ (hitSusceptible b a γ yBar p, yBar) * Real.exp (gFn b a γ p.1)) := by
  have hd := (hasFDerivWithinAt_hitSusceptible ha hγ hb_pos hb_mono hb_diff hyBar hR_gt
    (interior_subset hp)).hasFDerivAt (mem_interior_iff_mem_nhds.mp hp)
  rw [hd.partialSnd_eq]
  simp

end HittingMap

end Papers.arxiv_2509_12257
