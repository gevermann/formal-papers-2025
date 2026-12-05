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

public import Papers.arxiv_2509_12257.FeedbackCost

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Behavioral-Feedback SIR Optimal Control: Cost Sensitivity and Bounds

Formalization of the smooth extension `jExt` of the feedback cost `jStar`, the cost sensitivity
formulas (`\eqref{eq:partial-jy}`, `\eqref{eq:partial-jx}`), and the sensitivity bounds
(`\eqref{eq:jy-1}`, `\eqref{eq:jy-2}`) from Section 4, Proposition 5
of Martina Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, and Francesca Parise,
*Behavioral-feedback SIR epidemic model: analysis and control* (`arXiv:2509.12257v1`).

## Main declarations

* **Smooth extension and sensitivity on `D_{yBar}^+`**:
  * `jExt` (`jExt_def`), `contDiffOn_jExt`, `hasFDerivAt_jExt`, `eqOn_jStar_jExt_regionPlus`.
  * `contDiffOn_jStar_regionPlus`, `hasFDerivWithinAt_jStar_regionPlus`, `fderivWithin_jStar_snd`,
    `fderivWithin_jStar_fst`, `fderivWithin_jStar_fst_eq_rho_mul_snd`,
    `partialSnd_jStar_interior`, `partialFst_jStar_interior`,
    `partialFst_jStar_interior_eq_rho_mul_snd`.
* **Sensitivity bounds (`\eqref{eq:jy-1}`, `\eqref{eq:jy-2}`)**: `sensitivity_factor_pos`,
  `sensitivity_factor_le`, `fderivWithin_jStar_snd_pos`, `fderivWithin_jStar_snd_le`,
  `fderivWithin_jStar_snd_at_yBar`, `partialSnd_jStar_interior_pos`,
  `partialSnd_jStar_interior_le`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 4 (`sec:opt`), Proposition 5 (`\label{prop:sensitivity}`, `\eqref{eq:partial-jy}`,
  `\eqref{eq:partial-jx}`, `\eqref{eq:jy-1}`, `\eqref{eq:jy-2}`), verified under standard Lean
  axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2509_12257

private lemma hasDerivAt_costIntegral {b : ℝ → ℝ} {a γ yBar u : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) (hu : u ∈ Ioo 0 1) :
    HasDerivAt
      (fun w ↦ (1 / (γ * yBar)) * ∫ x in (xBar b a γ yBar)..w, rho b a γ (x, yBar))
      ((1 / (γ * yBar)) * rho b a γ (u, yBar)) u := by
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hxBar_in : xBar b a γ yBar ∈ Ioo 0 1 := ⟨hxBar_ioo.1, by linarith [hxBar_ioo.2, hyBar.1]⟩
  have hcont := continuousOn_rho_line (a := a) (γ := γ) (yBar := yBar) hb_pos hb_cont
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono (ordConnected_Ioo.uIcc_subset hxBar_in hu)).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont u hu)
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hu))
  exact hd.const_mul (1 / (γ * yBar))

private lemma contDiffOn_costIntegral {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    ContDiffOn ℝ 1
      (fun w ↦ (1 / (γ * yBar)) * ∫ x in (xBar b a γ yBar)..w, rho b a γ (x, yBar))
      (Ioo 0 1) := by
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun u hu ↦ (hasDerivAt_costIntegral ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
    hu).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  refine ((continuousOn_rho_line (a := a) (γ := γ) (yBar := yBar) hb_pos hb_cont).const_mul
    (1 / (γ * yBar))).congr fun u hu ↦ ?_
  exact (hasDerivAt_costIntegral ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hu).deriv

private lemma hitExt_mem_Ioo_xBar {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) {p : ℝ × ℝ}
    (hp : p ∈ omegaPlus b a γ yBar) :
    hitExt b a γ yBar p ∈ Ioo (xBar b a γ yBar) 1 :=
  thetaInv_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hp.2

private lemma hitExt_mem_Ioo {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) {p : ℝ × ℝ}
    (hp : p ∈ omegaPlus b a γ yBar) :
    hitExt b a γ yBar p ∈ Ioo 0 1 := by
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hu := hitExt_mem_Ioo_xBar ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hp
  exact ⟨hxBar_ioo.1.trans hu.1, hu.2⟩

/-! ### 1. Smooth Extension and Sensitivity Formulas -/

section Sensitivity

/-- Smooth extension `J_ext(x, y) = (1 / (γ * yBar)) * ∫ x' in xBar..hitExt(x, y), ρ(x', yBar)`
of the feedback cost `jStar` to the open domain `omegaPlus b a γ yBar`. -/
def jExt (b : ℝ → ℝ) (a γ yBar : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / (γ * yBar)) * ∫ x in (xBar b a γ yBar)..(hitExt b a γ yBar p), rho b a γ (x, yBar)

/-- Defining equality for `jExt`. -/
theorem jExt_def (b : ℝ → ℝ) (a γ yBar : ℝ) (p : ℝ × ℝ) :
    jExt b a γ yBar p =
      (1 / (γ * yBar)) *
        ∫ x in (xBar b a γ yBar)..(hitExt b a γ yBar p), rho b a γ (x, yBar) := by
  rfl

/-- `jExt b a γ yBar` is `C¹` on `omegaPlus b a γ yBar`. -/
theorem contDiffOn_jExt {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    ContDiffOn ℝ 1 (jExt b a γ yBar) (omegaPlus b a γ yBar) :=
  (contDiffOn_costIntegral ha hγ hb_pos hb_mono hb_cont hyBar hR_gt).comp
    (contDiffOn_hitExt ha hγ hb_pos hb_mono hb_cont hyBar hR_gt)
    fun _ hp ↦ hitExt_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hp

/-- Exact Fréchet derivative of `jExt b a γ yBar` at every `p ∈ omegaPlus b a γ yBar`. -/
theorem hasFDerivAt_jExt {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) {p : ℝ × ℝ}
    (hp : p ∈ omegaPlus b a γ yBar) :
    HasFDerivAt (jExt b a γ yBar)
      ((rho b a γ p * ((1 / (γ * yBar)) *
          Real.exp (∫ s in p.1..(hitExt b a γ yBar p), γ * a / (s * b s)))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 / (γ * yBar)) *
          Real.exp (∫ s in p.1..(hitExt b a γ yBar p), γ * a / (s * b s))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt
  have hu_xBar := hitExt_mem_Ioo_xBar ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hp
  have hu := hitExt_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hp
  have hF := hasDerivAt_costIntegral ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hu
  have hh := hasFDerivAt_hitExt ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hp
  refine (hF.comp_hasFDerivAt p hh).congr_fderiv ?_
  have hu_icc : hitExt b a γ yBar p ∈ Icc (0 : ℝ) 1 :=
    ⟨(hxBar_ioo.1.trans hu_xBar.1).le, hu_xBar.2.le⟩
  have hR_u : 1 < reproNum b a γ (hitExt b a γ yBar p, yBar) :=
    (one_lt_reproNum_iff_xBar_lt ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hu_icc).mpr hu_xBar.1
  have hrho_u : rho b a γ (hitExt b a γ yBar p, yBar) ≠ 0 :=
    ((rho_pos_iff (zero_lt_one.trans hR_u)).mpr hR_u).ne'
  have hexp_p : Real.exp (gFn b a γ p.1) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_diff :
      Real.exp (gFn b a γ (hitExt b a γ yBar p)) / Real.exp (gFn b a γ p.1) =
        Real.exp (∫ s in p.1..(hitExt b a γ yBar p), γ * a / (s * b s)) := by
    rw [← Real.exp_sub, gFn_sub_gFn hb_pos hb_cont (Ioo_subset_Ioc_self hp.1.1)
      (Ioo_subset_Ioc_self hu)]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  rw [← hexp_diff]
  field_simp [hrho_u, hexp_p]

/-- On `regionPlus b a γ yBar`, `jStar b a γ yBar` coincides with `jExt b a γ yBar`. -/
theorem eqOn_jStar_jExt_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) :
    EqOn (jStar b a γ yBar) (jExt b a γ yBar) (regionPlus b a γ yBar) := by
  intro p hp
  rw [jStar_eq_integral_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp, jExt_def,
    hitSusceptible_eq_hitExt_on_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp]

/-- `jStar b a γ yBar` is `C¹` on `regionPlus b a γ yBar`. -/
theorem contDiffOn_jStar_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) :
    ContDiffOn ℝ 1 (jStar b a γ yBar) (regionPlus b a γ yBar) := by
  by_cases hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)
  · exact ((contDiffOn_jExt ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt).mono
      (regionPlus_subset_omegaPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt)).congr
      (eqOn_jStar_jExt_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt)
  · have hempty : regionPlus b a γ yBar = ∅ := eq_empty_of_forall_notMem fun p hp ↦
      hR_gt (one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp)
    rw [hempty]
    exact contDiffOn_empty

/-- Fréchet derivative within `regionPlus b a γ yBar` of `jStar b a γ yBar` at every
`p ∈ regionPlus b a γ yBar` (`\eqref{eq:partial-jy}`, `\eqref{eq:partial-jx}`). -/
theorem hasFDerivWithinAt_jStar_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    HasFDerivWithinAt (jStar b a γ yBar)
      ((rho b a γ p * ((1 / (γ * yBar)) *
          Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s)))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 / (γ * yBar)) *
          Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (regionPlus b a γ yBar) p := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp
  have heq := eqOn_jStar_jExt_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt
  have hhit := hitSusceptible_eq_hitExt_on_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp
  have hd := (hasFDerivAt_jExt ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
    (regionPlus_subset_omegaPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt
      hp)).hasFDerivWithinAt (s := regionPlus b a γ yBar)
  rw [← hhit] at hd
  exact hd.congr heq (heq hp)

/-- Directional derivative of `jStar` along `(0, 1)` within `regionPlus` at every
`p ∈ regionPlus` (`\eqref{eq:partial-jy}`). -/
theorem fderivWithin_jStar_snd {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    fderivWithin ℝ (jStar b a γ yBar) (regionPlus b a γ yBar) p (0, 1) =
      (1 / (γ * yBar)) *
        Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s)) := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp
  have hd := hasFDerivWithinAt_jStar_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp
  have hu := uniqueDiffOn_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt p hp
  rw [hd.fderivWithin hu]
  simp

/-- Directional derivative of `jStar` along `(1, 0)` within `regionPlus` at every
`p ∈ regionPlus` (`\eqref{eq:partial-jx}`). -/
theorem fderivWithin_jStar_fst {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    fderivWithin ℝ (jStar b a γ yBar) (regionPlus b a γ yBar) p (1, 0) =
      rho b a γ p * ((1 / (γ * yBar)) *
        Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s))) := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp
  have hd := hasFDerivWithinAt_jStar_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp
  have hu := uniqueDiffOn_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hR_gt p hp
  rw [hd.fderivWithin hu]
  simp

/-- Relation `D_{regionPlus} jStar(p)(1, 0) = ρ(p) * D_{regionPlus} jStar(p)(0, 1)` on
`regionPlus` (`\eqref{eq:partial-jx}`). -/
theorem fderivWithin_jStar_fst_eq_rho_mul_snd {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    fderivWithin ℝ (jStar b a γ yBar) (regionPlus b a γ yBar) p (1, 0) =
      rho b a γ p * fderivWithin ℝ (jStar b a γ yBar) (regionPlus b a γ yBar) p (0, 1) := by
  rw [fderivWithin_jStar_fst ha hγ hb_pos hb_mono hb_diff hyBar hp,
    fderivWithin_jStar_snd ha hγ hb_pos hb_mono hb_diff hyBar hp]

/-- Second partial derivative `J_y` on `interior (regionPlus b a γ yBar)`
(`\eqref{eq:partial-jy}`). -/
theorem partialSnd_jStar_interior {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ interior (regionPlus b a γ yBar)) :
    partialSnd (jStar b a γ yBar) p =
      (1 / (γ * yBar)) *
        Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s)) := by
  have hd := (hasFDerivWithinAt_jStar_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar
    (interior_subset hp)).hasFDerivAt (mem_interior_iff_mem_nhds.mp hp)
  rw [hd.partialSnd_eq]
  simp

/-- First partial derivative `J_x` on `interior (regionPlus b a γ yBar)`
(`\eqref{eq:partial-jx}`). -/
theorem partialFst_jStar_interior {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ interior (regionPlus b a γ yBar)) :
    partialFst (jStar b a γ yBar) p =
      rho b a γ p * ((1 / (γ * yBar)) *
        Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s))) := by
  have hd := (hasFDerivWithinAt_jStar_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar
    (interior_subset hp)).hasFDerivAt (mem_interior_iff_mem_nhds.mp hp)
  rw [hd.partialFst_eq]
  simp

/-- Relation `∂_x jStar = ρ * ∂_y jStar` on `interior (regionPlus b a γ yBar)`
(`\eqref{eq:partial-jx}`). -/
theorem partialFst_jStar_interior_eq_rho_mul_snd {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ interior (regionPlus b a γ yBar)) :
    partialFst (jStar b a γ yBar) p = rho b a γ p * partialSnd (jStar b a γ yBar) p := by
  rw [partialFst_jStar_interior ha hγ hb_pos hb_mono hb_diff hyBar hp,
    partialSnd_jStar_interior ha hγ hb_pos hb_mono hb_diff hyBar hp]

end Sensitivity

/-! ### 2. Sensitivity Bounds -/

section SensitivityBounds

/-- Positivity of the exponential sensitivity factor `(1 / (γ * yBar)) * exp (...)`. -/
theorem sensitivity_factor_pos {b : ℝ → ℝ} {a γ yBar : ℝ} (hγ : 0 < γ)
    (hyBar : yBar ∈ Ioo 0 1) (p : ℝ × ℝ) :
    0 < (1 / (γ * yBar)) *
      Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s)) :=
  mul_pos (one_div_pos.mpr (mul_pos hγ hyBar.1)) (Real.exp_pos _)

/-- Upper bound `(1 / (γ * yBar)) * exp (...) ≤ 1 / (γ * yBar)` on `regionPlus b a γ yBar`. -/
theorem sensitivity_factor_le {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    (1 / (γ * yBar)) *
        Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s)) ≤
      1 / (γ * yBar) := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp
  have hp_pos := regionPlus_subset_stateSetSPos b a γ yBar hp
  have hh_ioc : hitSusceptible b a γ yBar p ∈ Ioc (0 : ℝ) 1 :=
    ⟨hxBar_ioo.1.trans hioc.1, hioc.2.trans (by linarith [hyBar.1])⟩
  have hp1_ioc : p.1 ∈ Ioc (0 : ℝ) 1 := ⟨hp_pos.1, (fst_lt_one_of_mem_stateSetSPos hp_pos).1.le⟩
  have hle := hitSusceptible_le_fst ha hγ hb_pos hb_mono hb_diff hp
  have hg_le : gFn b a γ (hitSusceptible b a γ yBar p) ≤ gFn b a γ p.1 :=
    monotoneOn_gFn ha hγ hb_pos hb_diff.continuousOn hh_ioc hp1_ioc hle
  have hint_le : ∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s) ≤ 0 := by
    rw [← gFn_sub_gFn hb_pos hb_diff.continuousOn hp1_ioc hh_ioc]
    exact sub_nonpos.mpr hg_le
  have hexp_le : Real.exp (∫ s in p.1..(hitSusceptible b a γ yBar p), γ * a / (s * b s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr hint_le
  exact mul_le_of_le_one_right (one_div_nonneg.mpr (mul_pos hγ hyBar.1).le) hexp_le

/-- On `regionPlus b a γ yBar`, the vertical sensitivity `J_y` is strictly positive. -/
theorem fderivWithin_jStar_snd_pos {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    0 < fderivWithin ℝ (jStar b a γ yBar) (regionPlus b a γ yBar) p (0, 1) := by
  rw [fderivWithin_jStar_snd ha hγ hb_pos hb_mono hb_diff hyBar hp]
  exact sensitivity_factor_pos hγ hyBar p

/-- On `regionPlus b a γ yBar`, the vertical sensitivity satisfies `J_y ≤ 1 / (γ * yBar)`
(`\eqref{eq:jy-1}`). -/
theorem fderivWithin_jStar_snd_le {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) :
    fderivWithin ℝ (jStar b a γ yBar) (regionPlus b a γ yBar) p (0, 1) ≤ 1 / (γ * yBar) := by
  rw [fderivWithin_jStar_snd ha hγ hb_pos hb_mono hb_diff hyBar hp]
  exact sensitivity_factor_le ha hγ hb_pos hb_mono hb_diff hyBar hp

/-- Along the threshold segment `y = yBar` in `regionPlus`, `J_y(x, yBar) = 1 / (γ * yBar)`
(`\eqref{eq:jy-2}`). -/
theorem fderivWithin_jStar_snd_at_yBar {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionPlus b a γ yBar) (hy : p.2 = yBar) :
    fderivWithin ℝ (jStar b a γ yBar) (regionPlus b a γ yBar) p (0, 1) = 1 / (γ * yBar) := by
  rw [fderivWithin_jStar_snd ha hγ hb_pos hb_mono hb_diff hyBar hp,
    hitSusceptible_at_yBar ha hγ hb_diff.continuousOn hp.1.1 hy, intervalIntegral.integral_same,
    Real.exp_zero, mul_one]

/-- On `interior (regionPlus b a γ yBar)`, `partialSnd (jStar b a γ yBar) p > 0`. -/
theorem partialSnd_jStar_interior_pos {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ interior (regionPlus b a γ yBar)) :
    0 < partialSnd (jStar b a γ yBar) p := by
  rw [partialSnd_jStar_interior ha hγ hb_pos hb_mono hb_diff hyBar hp]
  exact sensitivity_factor_pos hγ hyBar p

/-- On `interior (regionPlus b a γ yBar)`, `partialSnd (jStar b a γ yBar) p ≤ 1 / (γ * yBar)`
(`\eqref{eq:jy-1}`). -/
theorem partialSnd_jStar_interior_le {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ interior (regionPlus b a γ yBar)) :
    partialSnd (jStar b a γ yBar) p ≤ 1 / (γ * yBar) := by
  rw [partialSnd_jStar_interior ha hγ hb_pos hb_mono hb_diff hyBar hp]
  exact sensitivity_factor_le ha hγ hb_pos hb_mono hb_diff hyBar (interior_subset hp)

end SensitivityBounds

end Papers.arxiv_2509_12257
