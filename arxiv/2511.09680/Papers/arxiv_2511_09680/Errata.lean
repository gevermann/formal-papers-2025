module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunyuan Shang, Ziyuan Shi, Mohamed-Slim
   Alouini, "SLIPT for Underwater IoT: System Modeling and Performance Analysis",
   arXiv:2511.09680, https://arxiv.org/abs/2511.09680. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH
public import Mathlib.Probability.CDF
public import Papers.arxiv_2511_09680.CompositeChannel
public import Papers.arxiv_2511_09680.FoxHBridge
public import Papers.arxiv_2511_09680.HarvestedPower
public import Papers.arxiv_2511_09680.MellinDensityBridge
public import Papers.arxiv_2511_09680.SingleLinkChannel
public import Papers.arxiv_2511_09680.SystemModel

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Formalization Notes: Statement Discrepancies and Standing-Hypothesis Non-Vacuity

Formalizes Case-1 counterexamples, normalization/moment/asymptotic disproofs, index-order
validity failures, and the standing-hypothesis non-vacuity witness for
*SLIPT for Underwater IoT: System Modeling and Performance Analysis* (`arXiv:2511.09680`),
using standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2511.09680».standingHypotheses_nonvacuity`: explicit instantiation of all
  standing positivity, mixture-simplex, and probability-measure hypotheses on the Table I / II /
  IV clear-ocean baseline parameters.
* `Papers.«arxiv-2511.09680».literalCompositeGainPDFReal`,
  `Papers.«arxiv-2511.09680».integral_Ioi_literalCompositeGainPDFReal`,
  `Papers.«arxiv-2511.09680».not_forall_integral_literalCompositeGainPDFReal_eq_one`,
  `Papers.«arxiv-2511.09680».not_isProbabilityMeasure_withDensity_literalCompositeGainPDFReal`, and
  `Papers.«arxiv-2511.09680».not_hasPDF_literalCompositeGainPDFReal`: exact Mellin evaluation and
  normalization/PDF refutation of literal Eq. (17) (`\label{PDFh}`), where the third term omits
  the exponent `^c`.
* `Papers.«arxiv-2511.09680».diversityOrder_alpha_zero_eq_two`,
  `Papers.«arxiv-2511.09680».not_forall_diversityOrder_literal_alpha_zero`,
  `Papers.«arxiv-2511.09680».diversityOrder_alpha_one_eq_one`, and
  `Papers.«arxiv-2511.09680».not_forall_diversityOrder_literal_alpha_one`: refutation of literal
  Eq. (20) (`\label{diversity}`) at the mixture boundary points `\alpha = 0` and `\alpha = 1`
  permitted by `\alpha \in [0, 1]` in Eq. (9) (`\label{PDFht}`).
* `Papers.«arxiv-2511.09680».literalReturnSNRMoment` and
  `Papers.«arxiv-2511.09680».not_forall_literalReturnSNRMoment_eq`: refutation of literal Eq. (22)
  (`\label{Momentsgammau}`) against the true SNR moment.
* `Papers.«arxiv-2511.09680».not_valid_order_literal_Igammau_term1`,
  `Papers.«arxiv-2511.09680».not_valid_order_literal_Igammau_term23`, and
  `Papers.«arxiv-2511.09680».not_valid_order_literal_capacitygammau_term3`: refutation of the
  invalid Meijer-$G$ / Fox-$H$ index orders in literal Eq. (27) (`\label{Igammau}`) and Eq. (28)
  (`\label{capacitygammau}`).

## Source correspondence

* `FSO_HAP_IRS.tex`: Eq. (9) (`\label{PDFht}`), Eq. (17) (`\label{PDFh}`), Eq. (20)
  (`\label{diversity}`), Eq. (22) (`\label{Momentsgammau}`), Eq. (27) (`\label{Igammau}`), and
  Eq. (28) (`\label{capacitygammau}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09680

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### 0. Standing-Hypothesis Non-Vacuity Witness -/

section StandingNonVacuity

/-- All standing parameter positivity, mixture-simplex, and probability-measure hypotheses hold
jointly on the concrete Table I / Table II / Table IV clear-ocean parameters. -/
theorem standingHypotheses_nonvacuity :
    ∃ (alpha beta a b c A0 omega_e sigma_s h_a mu_s gammaBar gamma_th : ℝ)
      (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1),
      0 < alpha ∧ alpha < 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ A0 < 1 ∧ 0 < omega_e ∧ 0 < sigma_s ∧ 0 < h_a ∧ h_a ≤ 1 ∧ 0 < mu_s ∧
      mu_s = omega_e / (2 * sigma_s) ∧ 0 < gammaBar ∧ 0 < gamma_th ∧
      (∑ i : Fin 2, ((eggSimplex alpha h0 h1).weights i : ℝ)) = 1 ∧
      IsProbabilityMeasure (eggMeasure alpha beta a b c) ∧
      IsProbabilityMeasure (pointingLossMeasure A0 omega_e sigma_s) ∧
      IsProbabilityMeasure (forwardGainMeasure alpha beta a b c A0 h_a mu_s) ∧
      IsProbabilityMeasure (compositeGainMeasure alpha beta a b c A0 h_a mu_s) ∧
      IsProbabilityMeasure
        ((compositeGainMeasure alpha beta a b c A0 h_a mu_s).map (fun h ↦ gammaBar * h)) := by
  obtain ⟨hha_pos, hha_le, hA_pos, hA_lt, hω_pos, hμ_pos, _, hγ_pos,
      hα_pos, hα_lt, hegg, hpt⟩ := tableIV_clear_ocean_nonvacuity
  have hfg : IsProbabilityMeasure
      (forwardGainMeasure 0.213 0.3291 1.4299 1.1817 17.1984
        (maxCollectedPower 0.05 0.1) (attenuationLoss 0.014 0.003 30)
        (jitterSeverity 0.05 0.1 0.025)) :=
    isProbabilityMeasure_forwardGainMeasure hα_pos.le hα_lt.le (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hA_pos hha_pos hμ_pos
  have hcomp : IsProbabilityMeasure
      (compositeGainMeasure 0.213 0.3291 1.4299 1.1817 17.1984
        (maxCollectedPower 0.05 0.1) (attenuationLoss 0.014 0.003 30)
        (jitterSeverity 0.05 0.1 0.025)) :=
    isProbabilityMeasure_compositeGainMeasure hα_pos.le hα_lt.le (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hA_pos hha_pos hμ_pos
  have hsnr : IsProbabilityMeasure
      ((compositeGainMeasure 0.213 0.3291 1.4299 1.1817 17.1984
        (maxCollectedPower 0.05 0.1) (attenuationLoss 0.014 0.003 30)
        (jitterSeverity 0.05 0.1 0.025)).map
          (fun h ↦ avgReturnSNR 0.8 0.8 0.2 0.9 1 1 * h)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_const_mul (avgReturnSNR 0.8 0.8 0.2 0.9 1 1)).aemeasurable).mpr hcomp
  refine ⟨0.213, 0.3291, 1.4299, 1.1817, 17.1984, maxCollectedPower 0.05 0.1,
    effectiveBeamRadius 0.05 0.1, 0.025, attenuationLoss 0.014 0.003 30,
    jitterSeverity 0.05 0.1 0.025, avgReturnSNR 0.8 0.8 0.2 0.9 1 1, 1,
    hα_pos.le, hα_lt.le, hα_pos, hα_lt, by norm_num, by norm_num, by norm_num, by norm_num,
    hA_pos, hA_lt, hω_pos, by norm_num, hha_pos, hha_le, hμ_pos,
    jitterSeverity_apply _ _ _, hγ_pos, one_pos, ?_, hegg, hpt, hfg, hcomp, hsnr⟩
  rw [Fin.sum_univ_two, eggSimplex_weights_zero, eggSimplex_weights_one]
  ring

end StandingNonVacuity

/-! ### 1. Literal Eq. (17) (`PDFh` Missing `^c` in Term 3) -/

section LiteralEq17

/-- Literal Eq. (17) (`\label{PDFh}`) expression for `f_h(h)`, verbatim with `(h / (A0 * h_a *
b)^2)` in the third term instead of `((h / (A0 * h_a * b)^2) ^ c)`. -/
def literalCompositeGainPDFReal (alpha beta a b c A0 h_a mu_s h : ℝ) : ℝ :=
  if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < h then
    let κ₁ := channelContour a c mu_s
    let κ₂ := channelContour a c mu_s / c
    (alpha * mu_s ^ 2) ^ 2 / h *
      (Complex.meijerG 2 4 4 0
        ![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
        ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)]
        κ₁ ((h / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
    2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2 * h) *
      (Complex.foxH 2 4 4 0
        ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
        κ₁ ((h / ((A0 * h_a) ^ 2 * beta * b) : ℝ) : ℂ)).re +
    ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / (c * h) *
      (Complex.meijerG 2 4 4 0
        ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
        ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
        κ₂ ((h / (A0 * h_a * b) ^ 2 : ℝ) : ℂ)).re
  else 0

theorem literalCompositeGainPDFReal_def (alpha beta a b c A0 h_a mu_s h : ℝ) :
    literalCompositeGainPDFReal alpha beta a b c A0 h_a mu_s h =
      if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
          0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < h then
        let κ₁ := channelContour a c mu_s
        let κ₂ := channelContour a c mu_s / c
        (alpha * mu_s ^ 2) ^ 2 / h *
          (Complex.meijerG 2 4 4 0
            ![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
            ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)]
            κ₁ ((h / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
        2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2 * h) *
          (Complex.foxH 2 4 4 0
            ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
            ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
              (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
            κ₁ ((h / ((A0 * h_a) ^ 2 * beta * b) : ℝ) : ℂ)).re +
        ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / (c * h) *
          (Complex.meijerG 2 4 4 0
            ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
            ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
            κ₂ ((h / (A0 * h_a * b) ^ 2 : ℝ) : ℂ)).re
      else 0 := by rfl

@[simp]
theorem literalCompositeGainPDFReal_of_pos {alpha beta a b c A0 h_a mu_s h : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hh : 0 < h) :
    literalCompositeGainPDFReal alpha beta a b c A0 h_a mu_s h =
      (alpha * mu_s ^ 2) ^ 2 / h *
        (Complex.meijerG 2 4 4 0
          ![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
          ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)]
          (channelContour a c mu_s) ((h / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
      2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2 * h) *
        (Complex.foxH 2 4 4 0
          ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
          ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
            (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
          (channelContour a c mu_s) ((h / ((A0 * h_a) ^ 2 * beta * b) : ℝ) : ℂ)).re +
      ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / (c * h) *
        (Complex.meijerG 2 4 4 0
          ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
          ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
          (channelContour a c mu_s / c) ((h / (A0 * h_a * b) ^ 2 : ℝ) : ℂ)).re := by
  rw [literalCompositeGainPDFReal_def]
  split_ifs with hp
  · rfl
  · exact (hp ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hh⟩).elim

@[simp]
theorem literalCompositeGainPDFReal_of_nonpos {alpha beta a b c A0 h_a mu_s h : ℝ} (hh : h ≤ 0) :
    literalCompositeGainPDFReal alpha beta a b c A0 h_a mu_s h = 0 := by
  rw [literalCompositeGainPDFReal_def]
  split_ifs with hp
  · exact ((not_lt.mpr hh) hp.2.2.2.2.2.2.2.2.2).elim
  · rfl

@[simp]
theorem literalCompositeGainPDFReal_of_not_valid {alpha beta a b c A0 h_a mu_s : ℝ}
    (hinv : ¬ (0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s)) (h : ℝ) :
    literalCompositeGainPDFReal alpha beta a b c A0 h_a mu_s h = 0 := by
  rw [literalCompositeGainPDFReal_def]
  split_ifs with hp
  · exact (hinv ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1⟩).elim
  · rfl

private lemma integral_Ioi_term3_meijerG_helper {a c mu_s scale σ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hμ : 0 < mu_s) (hscale : 0 < scale) (hσ : 0 < σ) :
    let a₃ : Fin 2 → ℂ := ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
    let b₃ : Fin 4 → ℂ :=
      ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
    IntegrableOn (fun h : ℝ ↦
      h⁻¹ * (Complex.meijerG 2 4 4 0 a₃ b₃ (channelContour a c mu_s / c)
        ((scale * h ^ σ : ℝ) : ℂ)).re) (Ioi 0) ∧
    (∫ h in Ioi (0 : ℝ), h⁻¹ * (Complex.meijerG 2 4 4 0 a₃ b₃ (channelContour a c mu_s / c)
        ((scale * h ^ σ : ℝ) : ℂ)).re) =
      σ⁻¹ * (Real.Gamma a * c / mu_s ^ 2) ^ 2 := by
  intro a₃ b₃
  have hs₃ := isComplexFoxHOpenStrip_two_four_four_zero (nu := a) (mu := mu_s ^ 2 / c)
    (c₁ := -1) (by linarith [lt_min ha (div_pos (sq_pos_of_pos hμ) hc)])
  have hκ₂ : channelContour a c mu_s / c ∈ Ioo (-1 : ℝ) (min a (mu_s ^ 2 / c)) :=
    ⟨by linarith [channelContour_div_pos ha hc hμ], channelContour_div_lt_min ha hc hμ⟩
  have ha_im : ∀ i, (a₃ i).im = 0 := fun i ↦ by fin_cases i <;> exact Complex.ofReal_im _
  have hb_im : ∀ j, (b₃ j).im = 0 := fun j ↦ by fin_cases j <;> exact Complex.ofReal_im _
  have hmin_pos : 0 < min a (mu_s ^ 2 / c) := lt_min ha (div_pos (sq_pos_of_pos hμ) hc)
  have hm := hasMellin_ofReal_inv_mul_complexFoxH_rpow_re
    (a := fun i ↦ (a₃ i, 1)) (b := fun j ↦ (b₃ j, 1))
    ha_im hb_im hs₃ hκ₂ hscale hσ (s := 1)
    (by simp) (by simpa using hmin_pos)
  have hint_c : IntegrableOn (fun h : ℝ ↦ ((h⁻¹ * (Complex.meijerG 2 4 4 0 a₃ b₃
      (channelContour a c mu_s / c) ((scale * h ^ σ : ℝ) : ℂ)).re : ℝ) : ℂ)) (Ioi 0) := by
    refine hm.1.congr_fun (fun h (hh : 0 < h) ↦ ?_) measurableSet_Ioi
    simp only [sub_self, Complex.cpow_zero, one_smul, Complex.meijerG_def]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hh hn]
  have hint_r : IntegrableOn (fun h : ℝ ↦ h⁻¹ * (Complex.meijerG 2 4 4 0 a₃ b₃
      (channelContour a c mu_s / c) ((scale * h ^ σ : ℝ) : ℂ)).re) (Ioi 0) := by
    have hre : IntegrableOn (fun h : ℝ ↦ Complex.reCLM ((h⁻¹ * (Complex.meijerG 2 4 4 0 a₃ b₃
        (channelContour a c mu_s / c) ((scale * h ^ σ : ℝ) : ℂ)).re : ℝ) : ℂ)) (Ioi 0) :=
      Complex.reCLM.integrable_comp hint_c
    refine hre.congr_fun (fun h _ ↦ ?_) measurableSet_Ioi
    simp [Complex.reCLM_apply]
  have hM := meijerG_rpow_mellin_integral hs₃ hκ₂ hscale hσ (s := 0)
    (by simp) (by simpa using hmin_pos)
  have hcongr : EqOn
      (fun h : ℝ ↦ (h : ℂ) ^ ((0 : ℂ) - 1) * Complex.meijerG 2 4 4 0 a₃ b₃
        (channelContour a c mu_s / c) ((scale * h ^ σ : ℝ) : ℂ))
      (fun h : ℝ ↦ ((h⁻¹ * (Complex.meijerG 2 4 4 0 a₃ b₃
        (channelContour a c mu_s / c) ((scale * h ^ σ : ℝ) : ℂ)).re : ℝ) : ℂ)) (Ioi 0) := by
    intro h (hh : 0 < h)
    dsimp only
    rw [zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv]
    conv_lhs =>
      rw [← complexMeijerG_re_ofReal ha_im hb_im (channelContour a c mu_s / c)
        (mul_pos hscale (Real.rpow_pos_of_pos hh σ))]
    rw [← Complex.ofReal_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, Complex.integral_ofReal_set] at hM
  have hM_re := congrArg Complex.re hM
  rw [Complex.ofReal_re] at hM_re
  have hker_simp :
      (σ : ℂ)⁻¹ * (scale : ℂ) ^ (-(0 : ℂ) / (σ : ℂ)) *
        (((∏ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 4),
            Complex.Gamma (b₃ j + 0 / (σ : ℂ))) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < 0),
            Complex.Gamma (1 - a₃ i - 0 / (σ : ℂ)))) /
        ((∏ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ 4 ≤ (j : ℕ)),
            Complex.Gamma (1 - b₃ j - 0 / (σ : ℂ))) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 0 ≤ (i : ℕ)),
            Complex.Gamma (a₃ i + 0 / (σ : ℂ))))) =
      ((σ⁻¹ * (Real.Gamma a * c / mu_s ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [show Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 4) = Finset.univ by
        ext j; fin_cases j <;> simp,
      show Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < 0) = ∅ by
        ext i; fin_cases i <;> simp,
      show Finset.univ.filter (fun j : Fin 4 ↦ 4 ≤ (j : ℕ)) = ∅ by
        ext j; fin_cases j <;> simp,
      show Finset.univ.filter (fun i : Fin 2 ↦ 0 ≤ (i : ℕ)) = Finset.univ by
        ext i; fin_cases i <;> simp]
    simp only [Finset.prod_empty, Fin.prod_univ_four, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, neg_zero, zero_div, add_zero, Complex.cpow_zero,
      mul_one, one_mul, a₃, b₃]
    have hμc_pos : 0 < mu_s ^ 2 / c := div_pos (sq_pos_of_pos hμ) hc
    have hμc_ne : ((mu_s ^ 2 / c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμc_pos.ne'
    have hG_rec : Complex.Gamma ((mu_s ^ 2 / c + 1 : ℝ) : ℂ) =
        ((mu_s ^ 2 / c : ℝ) : ℂ) * Complex.Gamma ((mu_s ^ 2 / c : ℝ) : ℂ) := by
      rw [show ((mu_s ^ 2 / c + 1 : ℝ) : ℂ) = ((mu_s ^ 2 / c : ℝ) : ℂ) + 1 by push_cast; rfl]
      exact Complex.Gamma_add_one _ hμc_ne
    have hG_ne : Complex.Gamma ((mu_s ^ 2 / c : ℝ) : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.ofReal_re]; exact hμc_pos)
    have hGa : Complex.Gamma (a : ℂ) = (Real.Gamma a : ℂ) := Complex.Gamma_ofReal a
    rw [hG_rec, hGa]
    simp only [Complex.ofReal_div, Complex.ofReal_pow] at hG_ne ⊢
    push_cast
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have hμC : (mu_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
    have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
    field_simp [hcC, hμC, hσC, hG_ne]
  rw [hker_simp, Complex.ofReal_re] at hM_re
  exact ⟨hint_r, hM_re⟩

/-- Integrability of `literalCompositeGainPDFReal` on `ℝ` for valid positive parameters. -/
theorem integrable_literalCompositeGainPDFReal {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    Integrable (literalCompositeGainPDFReal alpha beta a b c A0 h_a mu_s) volume := by
  have hpos_base : 0 < (A0 * h_a * b) ^ 2 := sq_pos_of_pos (mul_pos (mul_pos hA hha) hb)
  have h3_rep := integral_Ioi_term3_meijerG_helper ha hc hμ
    (Real.rpow_pos_of_pos hpos_base (-c)) hc
  have h3_lit := integral_Ioi_term3_meijerG_helper ha hc hμ (inv_pos.mpr hpos_base) one_pos
  have hcomp_int := (integrable_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ).integrableOn
    (s := Ioi 0)
  let C := ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c
  have hint_Ioi : IntegrableOn (literalCompositeGainPDFReal alpha beta a b c A0 h_a mu_s)
      (Ioi 0) := by
    refine ((hcomp_int.sub (h3_rep.1.const_mul C)).add (h3_lit.1.const_mul C)).congr_fun
      (fun h (hh : 0 < h) ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [literalCompositeGainPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hh,
      compositeGainPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hh]
    have ha_rep : ((A0 * h_a * b) ^ 2) ^ (-c) * h ^ c = (h / (A0 * h_a * b) ^ 2) ^ c := by
      rw [Real.div_rpow hh.le hpos_base.le, Real.rpow_neg hpos_base.le]; ring
    have ha_lit : ((A0 * h_a * b) ^ 2)⁻¹ * h ^ (1 : ℝ) = h / (A0 * h_a * b) ^ 2 := by
      rw [Real.rpow_one]; ring
    rw [ha_rep, ha_lit]
    dsimp only [C]
    ring
  have hint_Iic : IntegrableOn (literalCompositeGainPDFReal alpha beta a b c A0 h_a mu_s)
      (Iic 0) :=
    integrableOn_zero.congr_fun
      (fun h hh ↦ (literalCompositeGainPDFReal_of_nonpos hh).symm) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hint_Iic.union hint_Ioi

/-- Exact half-line integral of literal Eq. (17) (`\label{PDFh}`): missing `^c` in the third
term causes `∫_0^∞ f_h(h) dh` to evaluate to `alpha^2 + 2 * alpha * (1 - alpha) + (1 - alpha)^2
* c` rather than `1`. -/
theorem integral_Ioi_literalCompositeGainPDFReal {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    ∫ h in Ioi (0 : ℝ), literalCompositeGainPDFReal alpha beta a b c A0 h_a mu_s h =
      alpha ^ 2 + 2 * alpha * (1 - alpha) + (1 - alpha) ^ 2 * c := by
  have hpos_base : 0 < (A0 * h_a * b) ^ 2 := sq_pos_of_pos (mul_pos (mul_pos hA hha) hb)
  have h3_rep := integral_Ioi_term3_meijerG_helper ha hc hμ
    (Real.rpow_pos_of_pos hpos_base (-c)) hc
  have h3_lit := integral_Ioi_term3_meijerG_helper ha hc hμ (inv_pos.mpr hpos_base) one_pos
  have hcomp_int := (integrable_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ).integrableOn
    (s := Ioi 0)
  have hcomp_val : ∫ h in Ioi (0 : ℝ), compositeGainPDFReal alpha beta a b c A0 h_a mu_s h = 1 := by
    have htot := integral_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ
    have hIic : ∫ h in Iic (0 : ℝ), compositeGainPDFReal alpha beta a b c A0 h_a mu_s h = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ))
        fun h hh ↦ compositeGainPDFReal_of_nonpos hh, integral_zero]
    rw [← setIntegral_univ, ← Iic_union_Ioi, setIntegral_union (Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi
      (integrableOn_zero.congr_fun (fun h hh ↦ (compositeGainPDFReal_of_nonpos hh).symm)
        measurableSet_Iic)
      hcomp_int, hIic, zero_add] at htot
    exact htot
  let C := ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c
  let f₁ : ℝ → ℝ := compositeGainPDFReal alpha beta a b c A0 h_a mu_s
  let f₂ : ℝ → ℝ := fun h ↦ C * (h⁻¹ * (Complex.meijerG 2 4 4 0
    ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
    ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
    (channelContour a c mu_s / c) ((((A0 * h_a * b) ^ 2) ^ (-c) * h ^ c : ℝ) : ℂ)).re)
  let f₃ : ℝ → ℝ := fun h ↦ C * (h⁻¹ * (Complex.meijerG 2 4 4 0
    ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
    ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
    (channelContour a c mu_s / c) ((((A0 * h_a * b) ^ 2)⁻¹ * h ^ (1 : ℝ) : ℝ) : ℂ)).re)
  have hf₂_int : IntegrableOn f₂ (Ioi 0) := h3_rep.1.const_mul C
  have hf₃_int : IntegrableOn f₃ (Ioi 0) := h3_lit.1.const_mul C
  have hf₁₂_int : IntegrableOn (fun h ↦ f₁ h - f₂ h) (Ioi 0) := hcomp_int.sub hf₂_int
  have hcongr : EqOn (literalCompositeGainPDFReal alpha beta a b c A0 h_a mu_s)
      (fun h : ℝ ↦ (f₁ h - f₂ h) + f₃ h) (Ioi 0) := by
    intro h (hh : 0 < h)
    dsimp only [f₁, f₂, f₃]
    rw [literalCompositeGainPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hh,
      compositeGainPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hh]
    have ha_rep : ((A0 * h_a * b) ^ 2) ^ (-c) * h ^ c = (h / (A0 * h_a * b) ^ 2) ^ c := by
      rw [Real.div_rpow hh.le hpos_base.le, Real.rpow_neg hpos_base.le]; ring
    have ha_lit : ((A0 * h_a * b) ^ 2)⁻¹ * h ^ (1 : ℝ) = h / (A0 * h_a * b) ^ 2 := by
      rw [Real.rpow_one]; ring
    rw [ha_rep, ha_lit]
    dsimp only [C]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add hf₁₂_int hf₃_int, integral_sub hcomp_int hf₂_int]
  dsimp only [f₁, f₂, f₃]
  rw [integral_const_mul, integral_const_mul, hcomp_val, h3_rep.2, h3_lit.2]
  have hc0 : c ≠ 0 := hc.ne'
  have hμ0 : mu_s ≠ 0 := hμ.ne'
  have hga0 : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  dsimp only [C]
  field_simp [hc0, hμ0, hga0]
  ring

/-- Counterexample integral value `5 / 4 ≠ 1` for literal Eq. (17) at
`(alpha, beta, a, b, c, A0, h_a, mu_s) = (1/2, 1, 1, 1, 2, 1/2, 1, 1)`. -/
theorem literalCompositeGainPDFReal_witness_integral :
    ∫ h in Ioi (0 : ℝ), literalCompositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) 1 1 h = 5 / 4 := by
  rw [integral_Ioi_literalCompositeGainPDFReal (by norm_num) (by norm_num) one_pos one_pos one_pos
    two_pos (by norm_num) one_pos one_pos]
  norm_num

/-- Public disproof of literal Eq. (17) (`\label{PDFh}`): the literal density without `^c` in
its third term does not integrate to `1` over `(0, ∞)`. -/
theorem not_forall_integral_literalCompositeGainPDFReal_eq_one :
    ¬ ∀ alpha beta a b c A0 h_a mu_s : ℝ,
      0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s →
      ∫ h in Ioi (0 : ℝ), literalCompositeGainPDFReal alpha beta a b c A0 h_a mu_s h = 1 := by
  intro hfor
  have h1 := hfor (1 / 2) 1 1 1 2 (1 / 2) 1 1
    ⟨by norm_num, by norm_num, one_pos, one_pos, one_pos, two_pos,
      by norm_num, one_pos, one_pos⟩
  rw [literalCompositeGainPDFReal_witness_integral] at h1
  norm_num at h1

/-- Refutation of `withDensity` probability normalization for literal Eq. (17) on the witness
`(1/2, 1, 1, 1, 2, 1/2, 1, 1)`. -/
theorem not_isProbabilityMeasure_withDensity_literalCompositeGainPDFReal :
    ¬ IsProbabilityMeasure
      (volume.withDensity (fun h ↦
        ENNReal.ofReal (literalCompositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) 1 1 h))) := by
  intro hp
  have huniv : ∫⁻ h : ℝ,
      ENNReal.ofReal (literalCompositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) 1 1 h) = 1 := by
    have h := hp.measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  let f : ℝ → ℝ := literalCompositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) 1 1
  have hf_int : Integrable f volume :=
    integrable_literalCompositeGainPDFReal (by norm_num) (by norm_num) one_pos one_pos one_pos
      two_pos (by norm_num) one_pos one_pos
  let g : ℝ → ℝ := fun h ↦ (ENNReal.ofReal (f h)).toReal
  have hg_meas : AEStronglyMeasurable g volume :=
    ((hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).ennreal_toReal).aestronglyMeasurable
  have hg_fin : HasFiniteIntegral g volume := by
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr : (fun h : ℝ ↦ ‖g h‖ₑ) = fun h : ℝ ↦ ENNReal.ofReal (f h) := by
      ext h
      dsimp only [g]
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
    rw [hcongr, huniv]
    exact ENNReal.one_lt_top
  have hg_int : Integrable g volume := ⟨hg_meas, hg_fin⟩
  have hg_eq_one : ∫ h : ℝ, g h = 1 := by
    have hl : ENNReal.ofReal (∫ h : ℝ, g h) =
        ∫⁻ h : ℝ, ENNReal.ofReal (f h) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall fun _ ↦
        ENNReal.toReal_nonneg)]
      refine lintegral_congr fun h ↦ ?_
      dsimp only [g]
      exact ENNReal.ofReal_toReal ENNReal.ofReal_ne_top
    rw [huniv] at hl
    exact ENNReal.ofReal_eq_one.1 hl
  have hf_le_g : ∀ h : ℝ, f h ≤ g h := fun h ↦ by
    dsimp only [g]
    rw [ENNReal.toReal_ofReal']
    exact le_max_left (f h) 0
  have hf_tot : ∫ h : ℝ, f h = 5 / 4 := by
    have hIic : ∫ h in Iic (0 : ℝ), f h = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ))
        fun h hh ↦ literalCompositeGainPDFReal_of_nonpos hh, integral_zero]
    rw [← setIntegral_univ, ← Iic_union_Ioi, setIntegral_union (Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi
      (integrableOn_zero.congr_fun (fun h hh ↦ (literalCompositeGainPDFReal_of_nonpos hh).symm)
        measurableSet_Iic)
      hf_int.integrableOn, hIic, zero_add]
    exact literalCompositeGainPDFReal_witness_integral
  have hle := integral_mono hf_int hg_int hf_le_g
  rw [hf_tot, hg_eq_one] at hle
  norm_num at hle

/-- Refutation of `HasPDF` normalization for literal Eq. (17): no random variable on a
probability space can have `ENNReal.ofReal ∘ literalCompositeGainPDFReal` at the witness as its
Lebesgue PDF. -/
theorem not_hasPDF_literalCompositeGainPDFReal :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ), HasPDF X P volume ∧
        pdf X P volume =ᵐ[volume] fun h ↦
          ENNReal.ofReal (literalCompositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) 1 1 h) := by
  rintro ⟨Ω, mΩ, P, hP, X, hpdf, hae⟩
  have hmap : P.map X = volume.withDensity (pdf X P volume) :=
    map_eq_withDensity_pdf X P volume
  have hp_map : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff (MeasureTheory.hasPDF_iff.1 hpdf).1).mpr hP
  rw [hmap, withDensity_congr_ae hae] at hp_map
  exact not_isProbabilityMeasure_withDensity_literalCompositeGainPDFReal hp_map

/-- Consequently, the true composite channel gain PDF on the witness cannot agree Lebesgue-a.e.
with literal Eq. (17). -/
theorem not_compositeGain_pdf_ae_eq_literal :
    ¬ (compositeGainPDF (1 / 2) 1 1 1 2 (1 / 2) 1 1 =ᵐ[volume] fun h ↦
        ENNReal.ofReal (literalCompositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) 1 1 h)) := by
  intro hae
  let μ₁ := forwardGainMeasure (1 / 2) 1 1 1 2 (1 / 2) 1 1
  have hp₁ : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_forwardGainMeasure (by norm_num) (by norm_num) one_pos one_pos one_pos
      two_pos (by norm_num) one_pos one_pos
  let P : Measure (ℝ × ℝ) := μ₁.prod μ₁
  have hP : IsProbabilityMeasure P := inferInstance
  have hH1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ₁ P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hH2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μ₁ P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hIndep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] Prod.snd :=
    (indepFun_iff_hasLaw_prodMk_prod hH1 hH2).mpr ⟨aemeasurable_id, Measure.map_id⟩
  have hpdf := compositeGain_hasPDF (by norm_num) (by norm_num) one_pos one_pos one_pos
    two_pos (by norm_num) one_pos one_pos hH1 hH2 hIndep
  have hpdf_eq := compositeGain_pdf_ae_eq (by norm_num) (by norm_num) one_pos one_pos one_pos
    two_pos (by norm_num) one_pos one_pos hH1 hH2 hIndep
  exact not_hasPDF_literalCompositeGainPDFReal
    ⟨ℝ × ℝ, inferInstance, P, hP, fun ω ↦ compositeGain ω.1 ω.2, hpdf, hpdf_eq.trans hae⟩

end LiteralEq17

/-! ### 2. Literal Eq. (20) (`diversity` Boundary at `alpha = 0` and `alpha = 1`) -/

section LiteralEq20

private lemma cdf_map_const_mul_eq_cdf_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {gammaBar gamma_th : ℝ} (hγ : 0 < gammaBar) :
    cdf (μ.map (fun h ↦ gammaBar * h)) gamma_th = cdf μ (gamma_th / gammaBar) := by
  have hpm : IsProbabilityMeasure (μ.map (fun h ↦ gammaBar * h)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_const_mul gammaBar).aemeasurable).mpr ‹_›
  rw [@cdf_eq_real _ hpm gamma_th, @cdf_eq_real _ ‹_› (gamma_th / gammaBar),
    Measure.real_def, Measure.real_def,
    Measure.map_apply (measurable_const_mul gammaBar) measurableSet_Iic]
  have hpre : (fun h : ℝ ↦ gammaBar * h) ⁻¹' Iic gamma_th = Iic (gamma_th / gammaBar) := by
    ext h
    simp only [mem_preimage, mem_Iic]
    exact ⟨fun hle ↦ (le_div_iff₀' hγ).2 hle, fun hle ↦ (le_div_iff₀' hγ).1 hle⟩
  rw [hpre]

private lemma forwardGainMeasure_eq_map_egg_pointing
    {alpha beta a b c A0 omega_e sigma_s h_a : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (hha : 0 < h_a) :
    ((eggMeasure alpha beta a b c).prod (pointingLossMeasure A0 omega_e sigma_s)).map
        (fun p : ℝ × ℝ ↦ forwardGain h_a p.1 p.2) =
      forwardGainMeasure alpha beta a b c A0 h_a (omega_e / (2 * sigma_s)) := by
  let μt := eggMeasure alpha beta a b c
  let μp := pointingLossMeasure A0 omega_e sigma_s
  let _ : IsProbabilityMeasure μt := isProbabilityMeasure_eggMeasure h0 h1 hbeta ha hb hc
  let _ : IsProbabilityMeasure μp := isProbabilityMeasure_pointingLossMeasure hσ
  have h1' : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μt (μt.prod μp) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have h2' : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μp (μt.prod μp) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hIndep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[μt.prod μp] Prod.snd :=
    (indepFun_iff_hasLaw_prodMk_prod h1' h2').mpr ⟨aemeasurable_id, Measure.map_id⟩
  exact (forwardGain_hasLaw h0 h1 hbeta ha hb hc hA hω hσ hha h1' h2' hIndep).map_eq

private lemma compositeGainMeasure_eq_map_forward
    {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    ((forwardGainMeasure alpha beta a b c A0 h_a mu_s).prod
        (forwardGainMeasure alpha beta a b c A0 h_a mu_s)).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      compositeGainMeasure alpha beta a b c A0 h_a mu_s := by
  let μ₁ := forwardGainMeasure alpha beta a b c A0 h_a mu_s
  let _ : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_forwardGainMeasure h0 h1 hbeta ha hb hc hA hha hμ
  have h1' : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ₁ (μ₁.prod μ₁) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have h2' : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μ₁ (μ₁.prod μ₁) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hIndep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[μ₁.prod μ₁] Prod.snd :=
    (indepFun_iff_hasLaw_prodMk_prod h1' h2').mpr ⟨aemeasurable_id, Measure.map_id⟩
  simpa only [compositeGain_apply] using
    (compositeGain_hasLaw h0 h1 hbeta ha hb hc hA hha hμ h1' h2' hIndep).map_eq

private lemma forwardGainMeasure_Iic_zero
    (alpha beta a b c A0 h_a mu_s : ℝ) :
    forwardGainMeasure alpha beta a b c A0 h_a mu_s (Iic 0) = 0 := by
  rw [forwardGainMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
  rw [forwardGainPDF_eq_ofReal, forwardGainPDFReal_of_nonpos hx, ENNReal.ofReal_zero]
  rfl

private lemma compositeGainMeasure_Iic_zero
    (alpha beta a b c A0 h_a mu_s : ℝ) :
    compositeGainMeasure alpha beta a b c A0 h_a mu_s (Iic 0) = 0 := by
  rw [compositeGainMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
  rw [compositeGainPDF_eq_ofReal, compositeGainPDFReal_of_nonpos hx, ENNReal.ofReal_zero]
  rfl

private lemma integrable_rpow_compositeGainMeasure
    {alpha beta a b c A0 omega_e sigma_s h_a q : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (hha : 0 < h_a)
    (hq0 : 0 < alpha → -1 < q) (hq1 : alpha < 1 → -(a * c) < q)
    (hqmu : -((omega_e / (2 * sigma_s)) ^ 2) < q) :
    Integrable (fun h : ℝ ↦ h ^ q)
      (compositeGainMeasure alpha beta a b c A0 h_a (omega_e / (2 * sigma_s))) := by
  let μt := eggMeasure alpha beta a b c
  let μp := pointingLossMeasure A0 omega_e sigma_s
  let mu_s := omega_e / (2 * sigma_s)
  have hμ : 0 < mu_s := div_pos hω (mul_pos two_pos hσ)
  let μ₁ := forwardGainMeasure alpha beta a b c A0 h_a mu_s
  let _ : IsProbabilityMeasure μt := isProbabilityMeasure_eggMeasure h0 h1 hbeta ha hb hc
  let _ : IsProbabilityMeasure μp := isProbabilityMeasure_pointingLossMeasure hσ
  let _ : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_forwardGainMeasure h0 h1 hbeta ha hb hc hA hha hμ
  have ht_int : Integrable (fun x : ℝ ↦ x ^ q) μt :=
    (integrable_rpow_eggMeasure_iff h0 h1 hbeta ha hb hc q).2 ⟨hq0, hq1⟩
  have hp_int : Integrable (fun y : ℝ ↦ y ^ q) μp :=
    (integrable_rpow_pointingLossMeasure_iff hA hω hσ q).2 hqmu
  have hprod1 : Integrable (fun p : ℝ × ℝ ↦ h_a ^ q * (p.1 ^ q * p.2 ^ q)) (μt.prod μp) :=
    (ht_int.mul_prod hp_int).const_mul (h_a ^ q)
  have hae_t : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μp), 0 < p.1 := by
    have hmap : (μt.prod μp).map Prod.fst = μt := by simp [Measure.map_fst_prod]
    have hae : ∀ᵐ x ∂μt, 0 < x := ae_pos_eggMeasure _ _ _ _ _
    rw [← hmap] at hae
    exact ae_of_ae_map measurable_fst.aemeasurable hae
  have hae_p : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μp), 0 < p.2 := by
    have hmap : (μt.prod μp).map Prod.snd = μp := by simp [Measure.map_snd_prod]
    have hae : ∀ᵐ y ∂μp, 0 < y := by
      filter_upwards [ae_Ioc_pointingLossMeasure hA hσ] with y hy; exact hy.1
    rw [← hmap] at hae
    exact ae_of_ae_map measurable_snd.aemeasurable hae
  have hprod1_fg : Integrable (fun p : ℝ × ℝ ↦ (forwardGain h_a p.1 p.2) ^ q) (μt.prod μp) := by
    refine hprod1.congr ?_
    filter_upwards [hae_t, hae_p] with p hp1 hp2
    rw [forwardGain_apply, Real.mul_rpow (mul_pos hha hp1).le hp2.le,
      Real.mul_rpow hha.le hp1.le]
    ring
  have hfg_int : Integrable (fun h₁ : ℝ ↦ h₁ ^ q) μ₁ := by
    have hmap := forwardGainMeasure_eq_map_egg_pointing h0 h1 hbeta ha hb hc hA hω hσ hha
    have hmeas : AEStronglyMeasurable (fun h₁ : ℝ ↦ h₁ ^ q) μ₁ :=
      (measurable_id.pow_const q).aemeasurable.aestronglyMeasurable
    dsimp only [μ₁] at hmeas ⊢
    rw [← hmap] at hmeas ⊢
    have hmeas_fg : Measurable (fun p : ℝ × ℝ ↦ forwardGain h_a p.1 p.2) := by
      simp_rw [forwardGain_apply]
      exact (measurable_const.mul measurable_fst).mul measurable_snd
    exact (integrable_map_measure hmeas hmeas_fg.aemeasurable).2 hprod1_fg
  have hprod2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ q * p.2 ^ q) (μ₁.prod μ₁) :=
    hfg_int.mul_prod hfg_int
  have hae_fg : ∀ᵐ h₁ ∂μ₁, 0 < h₁ := by
    rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Iic 0 by ext x; simp]
    exact forwardGainMeasure_Iic_zero _ _ _ _ _ _ _ _
  have hae_fg1 : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₁), 0 < p.1 := by
    have hmap : (μ₁.prod μ₁).map Prod.fst = μ₁ := by simp [Measure.map_fst_prod]
    rw [← hmap] at hae_fg
    exact ae_of_ae_map measurable_fst.aemeasurable hae_fg
  have hae_fg2 : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₁), 0 < p.2 := by
    have hmap : (μ₁.prod μ₁).map Prod.snd = μ₁ := by simp [Measure.map_snd_prod]
    rw [← hmap] at hae_fg
    exact ae_of_ae_map measurable_snd.aemeasurable hae_fg
  have hprod2_mul : Integrable (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ q) (μ₁.prod μ₁) := by
    refine hprod2.congr ?_
    filter_upwards [hae_fg1, hae_fg2] with p hp1 hp2
    exact (Real.mul_rpow hp1.le hp2.le).symm
  have hmap := compositeGainMeasure_eq_map_forward h0 h1 hbeta ha hb hc hA hha hμ
  have hmeas : AEStronglyMeasurable (fun h : ℝ ↦ h ^ q)
      (compositeGainMeasure alpha beta a b c A0 h_a mu_s) :=
    (measurable_id.pow_const q).aemeasurable.aestronglyMeasurable
  rw [← hmap] at hmeas ⊢
  exact (integrable_map_measure hmeas measurable_mul.aemeasurable).2 hprod2_mul

private lemma cdf_compositeGainMeasure_le_mul_rpow
    {alpha beta a b c A0 h_a mu_s q t : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hq : 0 < q) (ht : 0 < t)
    (hint : Integrable (fun h : ℝ ↦ h ^ (-q))
      (compositeGainMeasure alpha beta a b c A0 h_a mu_s)) :
    cdf (compositeGainMeasure alpha beta a b c A0 h_a mu_s) t ≤
      (∫ h : ℝ, h ^ (-q) ∂compositeGainMeasure alpha beta a b c A0 h_a mu_s) * t ^ q := by
  let μ := compositeGainMeasure alpha beta a b c A0 h_a mu_s
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_compositeGainMeasure h0 h1 hbeta ha hb hc hA hha hμ
  have hIic : μ (Iic 0) = 0 := compositeGainMeasure_Iic_zero _ _ _ _ _ _ _ _
  have hae_pos : ∀ᵐ h ∂μ, 0 < h := by
    rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Iic 0 by ext x; simp]
    exact hIic
  have hcdf_eq : cdf μ t = ∫ _ in Ioc 0 t, (1 : ℝ) ∂μ := by
    rw [@cdf_eq_real _ ‹_› t, Measure.real_def]
    have hsplit : Iic t = Iic (0 : ℝ) ∪ Ioc 0 t := (Iic_union_Ioc_eq_Iic ht.le).symm
    rw [hsplit, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, hIic, zero_add,
      ← Measure.real_def, setIntegral_const, smul_eq_mul, mul_one]
  have hmarkov : ∫ _ in Ioc 0 t, (1 : ℝ) ∂μ ≤ ∫ h in Ioc 0 t, t ^ q * h ^ (-q) ∂μ := by
    refine setIntegral_mono_on (integrableOn_const) (hint.const_mul (t ^ q)).integrableOn
      measurableSet_Ioc fun h hh ↦ ?_
    have hh0 : 0 < h := hh.1
    have hht : h ≤ t := hh.2
    have hrpow_le : h ^ q ≤ t ^ q := Real.rpow_le_rpow hh0.le hht hq.le
    have hmul : h ^ q * h ^ (-q) = 1 := by
      rw [← Real.rpow_add hh0, add_neg_cancel, Real.rpow_zero]
    calc (1 : ℝ) = h ^ q * h ^ (-q) := hmul.symm
      _ ≤ t ^ q * h ^ (-q) :=
          mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hh0.le _)
  have hset_le : ∫ h in Ioc 0 t, t ^ q * h ^ (-q) ∂μ ≤
      (∫ h : ℝ, h ^ (-q) ∂μ) * t ^ q := by
    rw [integral_const_mul, mul_comm (t ^ q)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le _)
    refine setIntegral_le_integral hint ?_
    filter_upwards [hae_pos] with h hh
    exact Real.rpow_nonneg hh.le _
  exact hcdf_eq.trans_le (hmarkov.trans hset_le)

private lemma cdf_compositeGainMeasure_ge_sq_egg
    {alpha beta a b c omega_e sigma_s t : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (ht : 0 < t) :
    ((eggMeasure alpha beta a b c).real (Ioc 0 (2 * Real.sqrt t))) ^ 2 ≤
      cdf (compositeGainMeasure alpha beta a b c (1 / 2) 1 (omega_e / (2 * sigma_s))) t := by
  let μt := eggMeasure alpha beta a b c
  let μp := pointingLossMeasure (1 / 2) omega_e sigma_s
  let mu_s := omega_e / (2 * sigma_s)
  have hμ : 0 < mu_s := div_pos hω (mul_pos two_pos hσ)
  let μ₁ := forwardGainMeasure alpha beta a b c (1 / 2) 1 mu_s
  let μ := compositeGainMeasure alpha beta a b c (1 / 2) 1 mu_s
  let _ : IsProbabilityMeasure μt := isProbabilityMeasure_eggMeasure h0 h1 hbeta ha hb hc
  let _ : IsProbabilityMeasure μp := isProbabilityMeasure_pointingLossMeasure hσ
  let _ : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_forwardGainMeasure h0 h1 hbeta ha hb hc (by norm_num) one_pos hμ
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_compositeGainMeasure h0 h1 hbeta ha hb hc (by norm_num) one_pos hμ
  have hp_one : μp.real (Ioc 0 (1 / 2)) = 1 := by
    have hcompl : μp (Ioc 0 (1 / 2))ᶜ = 0 :=
      ae_iff.1 (ae_Ioc_pointingLossMeasure (by norm_num) hσ)
    have hae : μp (Ioc 0 (1 / 2)) = 1 :=
      (prob_compl_eq_zero_iff measurableSet_Ioc).1 hcompl
    rw [Measure.real_def, hae, ENNReal.toReal_one]
  have hsub1 : (Ioc 0 (2 * Real.sqrt t)) ×ˢ (Ioc 0 (1 / 2)) ⊆
      (fun p : ℝ × ℝ ↦ forwardGain 1 p.1 p.2) ⁻¹' Ioc 0 (Real.sqrt t) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy
    rw [mem_preimage, mem_Ioc, forwardGain_apply, one_mul]
    refine ⟨mul_pos hx.1 hy.1, ?_⟩
    calc x * y ≤ (2 * Real.sqrt t) * (1 / 2) :=
        mul_le_mul hx.2 hy.2 hy.1.le (mul_nonneg two_pos.le (Real.sqrt_nonneg t))
      _ = Real.sqrt t := by ring
  have hmeas_fg : Measurable (fun p : ℝ × ℝ ↦ forwardGain 1 p.1 p.2) := by
    simp_rw [forwardGain_apply]
    exact (measurable_const.mul measurable_fst).mul measurable_snd
  have hstep1 : μt.real (Ioc 0 (2 * Real.sqrt t)) ≤ μ₁.real (Ioc 0 (Real.sqrt t)) := by
    have hprod_le : (μt.prod μp).real ((Ioc 0 (2 * Real.sqrt t)) ×ˢ (Ioc 0 (1 / 2))) ≤
        (μt.prod μp).real ((fun p : ℝ × ℝ ↦ forwardGain 1 p.1 p.2) ⁻¹' Ioc 0 (Real.sqrt t)) :=
      measureReal_mono hsub1
    have hprod_eq : (μt.prod μp).real ((Ioc 0 (2 * Real.sqrt t)) ×ˢ (Ioc 0 (1 / 2))) =
        μt.real (Ioc 0 (2 * Real.sqrt t)) * μp.real (Ioc 0 (1 / 2)) := by
      simp only [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
    have hmap1 : ((μt.prod μp).map (fun p : ℝ × ℝ ↦ forwardGain 1 p.1 p.2)).real
        (Ioc 0 (Real.sqrt t)) = μ₁.real (Ioc 0 (Real.sqrt t)) := by
      rw [forwardGainMeasure_eq_map_egg_pointing h0 h1 hbeta ha hb hc (by norm_num) hω hσ one_pos]
    have hmap_pre : ((μt.prod μp).map (fun p : ℝ × ℝ ↦ forwardGain 1 p.1 p.2)).real
        (Ioc 0 (Real.sqrt t)) =
        (μt.prod μp).real ((fun p : ℝ × ℝ ↦ forwardGain 1 p.1 p.2) ⁻¹' Ioc 0 (Real.sqrt t)) := by
      simp only [Measure.real_def, Measure.map_apply hmeas_fg measurableSet_Ioc]
    rw [← hmap1, hmap_pre]
    rwa [hprod_eq, hp_one, mul_one] at hprod_le
  have hsub2 : (Ioc 0 (Real.sqrt t)) ×ˢ (Ioc 0 (Real.sqrt t)) ⊆
      (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Ioc 0 t := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨mul_pos hx.1 hy.1, ?_⟩
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    nlinarith [hx.1, hx.2, hy.1, hy.2, hsq]
  have hstep2 : (μ₁.real (Ioc 0 (Real.sqrt t))) ^ 2 ≤ μ.real (Ioc 0 t) := by
    have hprod_le : (μ₁.prod μ₁).real ((Ioc 0 (Real.sqrt t)) ×ˢ (Ioc 0 (Real.sqrt t))) ≤
        (μ₁.prod μ₁).real ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Ioc 0 t) :=
      measureReal_mono hsub2
    have hprod_eq : (μ₁.prod μ₁).real ((Ioc 0 (Real.sqrt t)) ×ˢ (Ioc 0 (Real.sqrt t))) =
        (μ₁.real (Ioc 0 (Real.sqrt t))) ^ 2 := by
      simp only [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, sq]
    have hmap2 : ((μ₁.prod μ₁).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Ioc 0 t) =
        μ.real (Ioc 0 t) := by
      rw [compositeGainMeasure_eq_map_forward h0 h1 hbeta ha hb hc (by norm_num) one_pos hμ]
    have hmap_pre : ((μ₁.prod μ₁).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Ioc 0 t) =
        (μ₁.prod μ₁).real ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Ioc 0 t) := by
      simp only [Measure.real_def, Measure.map_apply measurable_mul measurableSet_Ioc]
    rw [← hmap2, hmap_pre]
    rwa [hprod_eq] at hprod_le
  have hle_cdf : μ.real (Ioc 0 t) ≤ cdf μ t := by
    rw [@cdf_eq_real _ ‹_› t]
    exact measureReal_mono Ioc_subset_Iic_self
  have hnn : 0 ≤ μt.real (Ioc 0 (2 * Real.sqrt t)) := measureReal_nonneg
  exact (sq_le_sq' (by linarith) hstep1).trans (hstep2.trans hle_cdf)

private lemma tendsto_neg_log_cdf_div_log_of_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {L C_lo t₀ : ℝ} (hL : 0 < L) (hC_lo : 0 < C_lo) (ht₀ : 0 < t₀)
    (h_lo : ∀ t : ℝ, 0 < t → t ≤ t₀ → C_lo * t ^ L ≤ cdf μ t)
    (h_hi : ∀ q : ℝ, 0 < q → q < L → ∃ C_hi : ℝ, ∀ t : ℝ, 0 < t → cdf μ t ≤ C_hi * t ^ q) :
    Tendsto (fun gammaBar : ℝ ↦
      -Real.log (cdf (μ.map (fun h ↦ gammaBar * h)) 1) / Real.log gammaBar)
      atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let q := L - min (ε / 2) (L / 2)
  have hq_pos : 0 < q := by dsimp [q]; linarith [min_le_right (ε / 2) (L / 2)]
  have hq_lt : q < L := by
    have hm : 0 < min (ε / 2) (L / 2) := lt_min (half_pos hε) (half_pos hL)
    dsimp [q]; linarith
  have hq_eps : L - ε < q := by dsimp [q]; linarith [min_le_left (ε / 2) (L / 2)]
  obtain ⟨C_hi, hC_hi⟩ := h_hi q hq_pos hq_lt
  have hC_hi_pos : 0 < C_hi := by
    have h1 := h_lo t₀ ht₀ le_rfl
    have h2 := hC_hi t₀ ht₀
    have hpow : 0 < t₀ ^ q := Real.rpow_pos_of_pos ht₀ q
    have hpowL : 0 < t₀ ^ L := Real.rpow_pos_of_pos ht₀ L
    have h_inv_t₀ : 0 < C_lo * t₀ ^ L := mul_pos hC_lo hpowL
    nlinarith
  have hlim_hi : Tendsto (fun gammaBar : ℝ ↦ Real.log C_hi / Real.log gammaBar) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim_lo : Tendsto (fun gammaBar : ℝ ↦ Real.log C_lo / Real.log gammaBar) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  rw [Metric.tendsto_atTop] at hlim_hi hlim_lo
  obtain ⟨N1, hN1⟩ := hlim_hi (q - (L - ε)) (sub_pos.2 hq_eps)
  obtain ⟨N2, hN2⟩ := hlim_lo ε hε
  refine ⟨max (max 2 t₀⁻¹) (max N1 N2), fun gammaBar hγ ↦ ?_⟩
  have hγ2 : 2 ≤ gammaBar := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hγ
  have hγ_t₀ : t₀⁻¹ ≤ gammaBar := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hγ
  have hγ_N1 : N1 ≤ gammaBar := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hγ
  have hγ_N2 : N2 ≤ gammaBar := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hγ
  have hγ_pos : 0 < gammaBar := by linarith
  have hlog_pos : 0 < Real.log gammaBar := Real.log_pos (by linarith)
  have ht_pos : 0 < 1 / gammaBar := one_div_pos.2 hγ_pos
  have ht_le : 1 / gammaBar ≤ t₀ := by
    rw [one_div, inv_le_comm₀ hγ_pos ht₀]
    exact hγ_t₀
  have hcdf_eq : cdf (μ.map (fun h ↦ gammaBar * h)) 1 = cdf μ (1 / gammaBar) :=
    cdf_map_const_mul_eq_cdf_div hγ_pos
  have hlo := h_lo (1 / gammaBar) ht_pos ht_le
  have hhi := hC_hi (1 / gammaBar) ht_pos
  have hcdf_pos : 0 < cdf μ (1 / gammaBar) :=
    lt_of_lt_of_le (mul_pos hC_lo (Real.rpow_pos_of_pos ht_pos L)) hlo
  have hlog_inv : Real.log (1 / gammaBar) = -Real.log gammaBar := by
    rw [one_div, Real.log_inv]
  have hlog_lo : Real.log C_lo - L * Real.log gammaBar ≤ Real.log (cdf μ (1 / gammaBar)) := by
    have h := Real.log_le_log (mul_pos hC_lo (Real.rpow_pos_of_pos ht_pos L)) hlo
    rw [Real.log_mul hC_lo.ne' (Real.rpow_pos_of_pos ht_pos L).ne', Real.log_rpow ht_pos,
      hlog_inv] at h
    linarith
  have hlog_hi : Real.log (cdf μ (1 / gammaBar)) ≤ Real.log C_hi - q * Real.log gammaBar := by
    have h := Real.log_le_log hcdf_pos hhi
    rw [Real.log_mul hC_hi_pos.ne' (Real.rpow_pos_of_pos ht_pos q).ne', Real.log_rpow ht_pos,
      hlog_inv] at h
    linarith
  have hdiv_lo : q - Real.log C_hi / Real.log gammaBar ≤
      -Real.log (cdf μ (1 / gammaBar)) / Real.log gammaBar := by
    rw [le_div_iff₀ hlog_pos, sub_mul, div_mul_cancel₀ _ hlog_pos.ne']
    linarith
  have hdiv_hi : -Real.log (cdf μ (1 / gammaBar)) / Real.log gammaBar ≤
      L - Real.log C_lo / Real.log gammaBar := by
    rw [div_le_iff₀ hlog_pos, sub_mul, div_mul_cancel₀ _ hlog_pos.ne']
    linarith
  have hN1' := hN1 gammaBar hγ_N1
  have hN2' := hN2 gammaBar hγ_N2
  rw [Real.dist_eq, sub_zero, abs_lt] at hN1' hN2'
  rw [Real.dist_eq, abs_lt, hcdf_eq]
  exact ⟨by linarith, by linarith⟩

/-- Exact diversity order at the `alpha = 0` mixture boundary for
`(alpha, beta, a, b, c, A0, h_a, mu_s, gamma_th) = (0, 1, 2, 1, 1, 1/2, 1, 2, 1)` equals
`min (mu_s^2) (a * c) = min 4 2 = 2`. -/
theorem diversityOrder_alpha_zero_eq_two :
    Tendsto (fun gammaBar : ℝ ↦
      -Real.log (cdf ((compositeGainMeasure 0 1 2 1 1 (1 / 2) 1 2).map
        (fun h ↦ gammaBar * h)) 1) / Real.log gammaBar)
      atTop (nhds 2) := by
  let _ : IsProbabilityMeasure (compositeGainMeasure 0 1 2 1 1 (1 / 2) 1 2) :=
    isProbabilityMeasure_compositeGainMeasure le_rfl zero_le_one one_pos two_pos one_pos
      one_pos (by norm_num) one_pos two_pos
  refine tendsto_neg_log_cdf_div_log_of_bounds (L := 2) (C_lo := 4 * Real.exp (-2))
    (t₀ := 1 / 4) two_pos (mul_pos (by norm_num) (Real.exp_pos _)) (by norm_num) ?_ ?_
  · intro t ht_pos ht_le
    have hsqrt_le : 2 * Real.sqrt t ≤ 1 := by
      have : Real.sqrt t ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by linarith⟩
      linarith
    have hsq := cdf_compositeGainMeasure_ge_sq_egg (alpha := 0) (beta := 1) (a := 2) (b := 1)
      (c := 1) (omega_e := 2) (sigma_s := 1 / 2) le_rfl zero_le_one one_pos two_pos one_pos
      one_pos two_pos (by norm_num) ht_pos
    rw [show (2 : ℝ) / (2 * (1 / 2 : ℝ)) = 2 by norm_num] at hsq
    have hegg_int : Integrable (eggPDFReal 0 1 2 1 1) volume := by
      have : IsFiniteMeasure (eggMeasure 0 1 2 1 1) := inferInstance
      rw [eggMeasure_eq_withDensity,
        show eggPDF 0 1 2 1 1 = fun x ↦ ENNReal.ofReal (eggPDFReal 0 1 2 1 1 x) from
          funext (eggPDF_eq_ofReal 0 1 2 1 1)] at this
      exact TauCeti.Probability.integrable_of_eq_withDensity rfl
        (measurable_eggPDFReal 0 1 2 1 1).aemeasurable
        (ae_of_all _ (eggPDFReal_nonneg 0 1 2 1 1))
    have hegg_real : (eggMeasure 0 1 2 1 1).real (Ioc 0 (2 * Real.sqrt t)) =
        ∫ x in Ioc 0 (2 * Real.sqrt t), eggPDFReal 0 1 2 1 1 x := by
      rw [eggMeasure_eq_withDensity,
        show eggPDF 0 1 2 1 1 = fun x ↦ ENNReal.ofReal (eggPDFReal 0 1 2 1 1 x) from
          funext (eggPDF_eq_ofReal 0 1 2 1 1),
        TauCeti.Probability.measureReal_withDensity_ofReal
          (ae_of_all _ (eggPDFReal_nonneg 0 1 2 1 1)) measurableSet_Ioc
          hegg_int.integrableOn.aemeasurable]
    have hegg_ge : 2 * Real.exp (-1) * t ≤
        (eggMeasure 0 1 2 1 1).real (Ioc 0 (2 * Real.sqrt t)) := by
      rw [hegg_real]
      have hcongr : EqOn (eggPDFReal 0 1 2 1 1) (fun x : ℝ ↦ x * Real.exp (-x))
          (Ioc 0 (2 * Real.sqrt t)) := by
        intro x hx
        rw [eggPDFReal_of_pos le_rfl zero_le_one one_pos two_pos one_pos one_pos hx.1]
        norm_num [Real.Gamma_two]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
      have hlow_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-1) * x)
          (Ioc 0 (2 * Real.sqrt t)) :=
        (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have hhigh_int : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x))
          (Ioc 0 (2 * Real.sqrt t)) :=
        (continuous_id.mul
          (Real.continuous_exp.comp continuous_neg)).continuousOn.integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
      have hle_int : ∫ x in Ioc 0 (2 * Real.sqrt t), Real.exp (-1) * x ≤
          ∫ x in Ioc 0 (2 * Real.sqrt t), x * Real.exp (-x) := by
        refine setIntegral_mono_on hlow_int hhigh_int measurableSet_Ioc fun x hx ↦ ?_
        have hx_le : x ≤ 1 := hx.2.trans hsqrt_le
        have hexp : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
        rw [mul_comm (Real.exp (-1)) x]
        exact mul_le_mul_of_nonneg_left hexp hx.1.le
      have heval : ∫ x in Ioc 0 (2 * Real.sqrt t), Real.exp (-1) * x = 2 * Real.exp (-1) * t := by
        have hpos_s : 0 ≤ 2 * Real.sqrt t := mul_nonneg two_pos.le (Real.sqrt_nonneg t)
        rw [← intervalIntegral.integral_of_le hpos_s, intervalIntegral.integral_const_mul,
          integral_id]
        have hsq2 : (2 * Real.sqrt t) ^ 2 = 4 * t := by
          rw [mul_pow, Real.sq_sqrt ht_pos.le]; norm_num
        rw [hsq2]
        ring
      exact heval.symm.trans_le hle_int
    have hsq_ge : (2 * Real.exp (-1) * t) ^ 2 ≤
        ((eggMeasure 0 1 2 1 1).real (Ioc 0 (2 * Real.sqrt t))) ^ 2 := by
      have hnn : 0 ≤ 2 * Real.exp (-1) * t :=
        mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le) ht_pos.le
      exact sq_le_sq' (by linarith) hegg_ge
    have hexp_sq : (2 * Real.exp (-1) * t) ^ 2 = 4 * Real.exp (-2) * t ^ (2 : ℝ) := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, Real.rpow_two]
      norm_num
    rw [hexp_sq] at hsq_ge
    exact hsq_ge.trans hsq
  · intro q hq_pos hq_lt
    have hint : Integrable (fun h : ℝ ↦ h ^ (-q)) (compositeGainMeasure 0 1 2 1 1 (1 / 2) 1 2) := by
      have h := integrable_rpow_compositeGainMeasure (alpha := 0) (beta := 1) (a := 2) (b := 1)
        (c := 1) (A0 := 1 / 2) (omega_e := 2) (sigma_s := 1 / 2) (h_a := 1) (q := -q)
        le_rfl zero_le_one one_pos two_pos one_pos one_pos (by norm_num) two_pos (by norm_num)
        one_pos (fun hlt ↦ absurd hlt (lt_irrefl 0))
        (fun _ ↦ by linarith) (by norm_num; linarith)
      rwa [show (2 : ℝ) / (2 * (1 / 2 : ℝ)) = 2 by norm_num] at h
    exact ⟨_, fun t ht ↦ cdf_compositeGainMeasure_le_mul_rpow le_rfl zero_le_one one_pos two_pos
      one_pos one_pos (by norm_num) one_pos two_pos hq_pos ht hint⟩

/-- Public disproof of literal Eq. (20) (`\label{diversity}`) at `alpha = 0`: the diversity
order at `(alpha = 0, beta = 1, a = 2, b = 1, c = 1, A0 = 1/2, h_a = 1, mu_s = 2, gamma_th = 1)`
equals `2`, contradicting `min 1 (min (mu_s^2) (a * c)) = 1`. -/
theorem not_forall_diversityOrder_literal_alpha_zero :
    ¬ ∀ alpha beta a b c A0 h_a mu_s gamma_th : ℝ,
      alpha ∈ Icc 0 1 → 0 < beta → 0 < a → 0 < b → 0 < c →
      0 < A0 → 0 < h_a → 0 < mu_s → 0 < gamma_th →
      Tendsto (fun gammaBar : ℝ ↦
        -Real.log (cdf ((compositeGainMeasure alpha beta a b c A0 h_a mu_s).map
          (fun h ↦ gammaBar * h)) gamma_th) / Real.log gammaBar)
        atTop (nhds (min 1 (min (mu_s ^ 2) (a * c)))) := by
  intro hfor
  have h1 := hfor 0 1 2 1 1 (1 / 2) 1 2 1 ⟨le_rfl, zero_le_one⟩ one_pos two_pos one_pos one_pos
    (by norm_num) one_pos two_pos one_pos
  have heq := tendsto_nhds_unique diversityOrder_alpha_zero_eq_two h1
  norm_num at heq

/-- Exact diversity order at the `alpha = 1` mixture boundary for
`(alpha, beta, a, b, c, A0, h_a, mu_s, gamma_th) = (1, 1, 1/2, 1, 1, 1/2, 1, 2, 1)` equals
`min 1 (mu_s^2) = min 1 4 = 1`. -/
theorem diversityOrder_alpha_one_eq_one :
    Tendsto (fun gammaBar : ℝ ↦
      -Real.log (cdf ((compositeGainMeasure 1 1 (1 / 2) 1 1 (1 / 2) 1 2).map
        (fun h ↦ gammaBar * h)) 1) / Real.log gammaBar)
      atTop (nhds 1) := by
  let _ : IsProbabilityMeasure (compositeGainMeasure 1 1 (1 / 2) 1 1 (1 / 2) 1 2) :=
    isProbabilityMeasure_compositeGainMeasure zero_le_one le_rfl one_pos (by norm_num) one_pos
      one_pos (by norm_num) one_pos two_pos
  refine tendsto_neg_log_cdf_div_log_of_bounds (L := 1) (C_lo := 4 * Real.exp (-2))
    (t₀ := 1 / 4) one_pos (mul_pos (by norm_num) (Real.exp_pos _)) (by norm_num) ?_ ?_
  · intro t ht_pos ht_le
    have hsqrt_le : 2 * Real.sqrt t ≤ 1 := by
      have : Real.sqrt t ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by linarith⟩
      linarith
    have hsq := cdf_compositeGainMeasure_ge_sq_egg (alpha := 1) (beta := 1) (a := 1 / 2) (b := 1)
      (c := 1) (omega_e := 2) (sigma_s := 1 / 2) zero_le_one le_rfl one_pos (by norm_num)
      one_pos one_pos two_pos (by norm_num) ht_pos
    rw [show (2 : ℝ) / (2 * (1 / 2 : ℝ)) = 2 by norm_num] at hsq
    have hegg_int : Integrable (eggPDFReal 1 1 (1 / 2) 1 1) volume := by
      have : IsFiniteMeasure (eggMeasure 1 1 (1 / 2) 1 1) := inferInstance
      rw [eggMeasure_eq_withDensity,
        show eggPDF 1 1 (1 / 2) 1 1 = fun x ↦ ENNReal.ofReal (eggPDFReal 1 1 (1 / 2) 1 1 x) from
          funext (eggPDF_eq_ofReal 1 1 (1 / 2) 1 1)] at this
      exact TauCeti.Probability.integrable_of_eq_withDensity rfl
        (measurable_eggPDFReal 1 1 (1 / 2) 1 1).aemeasurable
        (ae_of_all _ (eggPDFReal_nonneg 1 1 (1 / 2) 1 1))
    have hegg_real : (eggMeasure 1 1 (1 / 2) 1 1).real (Ioc 0 (2 * Real.sqrt t)) =
        ∫ x in Ioc 0 (2 * Real.sqrt t), eggPDFReal 1 1 (1 / 2) 1 1 x := by
      rw [eggMeasure_eq_withDensity,
        show eggPDF 1 1 (1 / 2) 1 1 = fun x ↦ ENNReal.ofReal (eggPDFReal 1 1 (1 / 2) 1 1 x) from
          funext (eggPDF_eq_ofReal 1 1 (1 / 2) 1 1),
        TauCeti.Probability.measureReal_withDensity_ofReal
          (ae_of_all _ (eggPDFReal_nonneg 1 1 (1 / 2) 1 1)) measurableSet_Ioc
          hegg_int.integrableOn.aemeasurable]
    have hegg_ge : 2 * Real.exp (-1) * Real.sqrt t ≤
        (eggMeasure 1 1 (1 / 2) 1 1).real (Ioc 0 (2 * Real.sqrt t)) := by
      rw [hegg_real]
      have hcongr : EqOn (eggPDFReal 1 1 (1 / 2) 1 1) (fun x : ℝ ↦ Real.exp (-x))
          (Ioc 0 (2 * Real.sqrt t)) := by
        intro x hx
        rw [eggPDFReal_of_pos zero_le_one le_rfl one_pos (by norm_num) one_pos one_pos hx.1]
        simp
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
      have hlow_int : IntegrableOn (fun _ : ℝ ↦ Real.exp (-1)) (Ioc 0 (2 * Real.sqrt t)) :=
        continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hhigh_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioc 0 (2 * Real.sqrt t)) :=
        (Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have hle_int : ∫ _ in Ioc 0 (2 * Real.sqrt t), Real.exp (-1) ≤
          ∫ x in Ioc 0 (2 * Real.sqrt t), Real.exp (-x) :=
        setIntegral_mono_on hlow_int hhigh_int measurableSet_Ioc fun x hx ↦
          Real.exp_le_exp.2 (by linarith [hx.2, hsqrt_le])
      have heval : ∫ _ in Ioc 0 (2 * Real.sqrt t), Real.exp (-1) =
          2 * Real.exp (-1) * Real.sqrt t := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (mul_nonneg two_pos.le
          (Real.sqrt_nonneg t)), sub_zero, smul_eq_mul]
        ring
      exact heval.symm.trans_le hle_int
    have hsq_ge : (2 * Real.exp (-1) * Real.sqrt t) ^ 2 ≤
        ((eggMeasure 1 1 (1 / 2) 1 1).real (Ioc 0 (2 * Real.sqrt t))) ^ 2 := by
      have hnn : 0 ≤ 2 * Real.exp (-1) * Real.sqrt t :=
        mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le) (Real.sqrt_nonneg t)
      exact sq_le_sq' (by linarith) hegg_ge
    have hexp_sq : (2 * Real.exp (-1) * Real.sqrt t) ^ 2 = 4 * Real.exp (-2) * t ^ (1 : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht_pos.le, Real.rpow_one, ← Real.exp_nat_mul]
      norm_num
    rw [hexp_sq] at hsq_ge
    exact hsq_ge.trans hsq
  · intro q hq_pos hq_lt
    have hint : Integrable (fun h : ℝ ↦ h ^ (-q))
        (compositeGainMeasure 1 1 (1 / 2) 1 1 (1 / 2) 1 2) := by
      have h := integrable_rpow_compositeGainMeasure (alpha := 1) (beta := 1) (a := 1 / 2)
        (b := 1) (c := 1) (A0 := 1 / 2) (omega_e := 2) (sigma_s := 1 / 2) (h_a := 1) (q := -q)
        zero_le_one le_rfl one_pos (by norm_num) one_pos one_pos (by norm_num) two_pos
        (by norm_num) one_pos (fun _ ↦ by linarith) (fun hlt ↦ absurd hlt (lt_irrefl 1))
        (by norm_num; linarith)
      rwa [show (2 : ℝ) / (2 * (1 / 2 : ℝ)) = 2 by norm_num] at h
    exact ⟨_, fun t ht ↦ cdf_compositeGainMeasure_le_mul_rpow zero_le_one le_rfl one_pos
      (by norm_num) one_pos one_pos (by norm_num) one_pos two_pos hq_pos ht hint⟩

/-- Public disproof of literal Eq. (20) (`\label{diversity}`) at `alpha = 1`: the diversity
order at `(alpha = 1, beta = 1, a = 1/2, b = 1, c = 1, A0 = 1/2, h_a = 1, mu_s = 2, gamma_th = 1)`
equals `1`, contradicting `min 1 (min (mu_s^2) (a * c)) = 1 / 2`. -/
theorem not_forall_diversityOrder_literal_alpha_one :
    ¬ ∀ alpha beta a b c A0 h_a mu_s gamma_th : ℝ,
      alpha ∈ Icc 0 1 → 0 < beta → 0 < a → 0 < b → 0 < c →
      0 < A0 → 0 < h_a → 0 < mu_s → 0 < gamma_th →
      Tendsto (fun gammaBar : ℝ ↦
        -Real.log (cdf ((compositeGainMeasure alpha beta a b c A0 h_a mu_s).map
          (fun h ↦ gammaBar * h)) gamma_th) / Real.log gammaBar)
        atTop (nhds (min 1 (min (mu_s ^ 2) (a * c)))) := by
  intro hfor
  have h1 := hfor 1 1 (1 / 2) 1 1 (1 / 2) 1 2 1 ⟨zero_le_one, le_rfl⟩ one_pos (by norm_num)
    one_pos one_pos (by norm_num) one_pos two_pos one_pos
  have heq := tendsto_nhds_unique diversityOrder_alpha_one_eq_one h1
  norm_num at heq

/-- Specialized refutation of literal Eq. (20) (`\label{diversity}`) at `alpha = 1` over all
positive channel parameters. -/
theorem not_forall_diversityOrder_fixed_alpha_one :
    ¬ ∀ beta a b c A0 h_a mu_s gamma_th : ℝ,
      0 < beta → 0 < a → 0 < b → 0 < c →
      0 < A0 → 0 < h_a → 0 < mu_s → 0 < gamma_th →
      Tendsto (fun gammaBar : ℝ ↦
        -Real.log (cdf ((compositeGainMeasure 1 beta a b c A0 h_a mu_s).map
          (fun h ↦ gammaBar * h)) gamma_th) / Real.log gammaBar)
        atTop (nhds (min 1 (min (mu_s ^ 2) (a * c)))) := by
  intro hfor
  have h1 := hfor 1 (1 / 2) 1 1 (1 / 2) 1 2 1 one_pos (by norm_num) one_pos one_pos
    (by norm_num) one_pos two_pos one_pos
  have heq := tendsto_nhds_unique diversityOrder_alpha_one_eq_one h1
  norm_num at heq

end LiteralEq20

/-! ### 3. Literal Eq. (22) (`Momentsgammau`) -/

section LiteralEq22

/-- Literal Eq. (22) (`\label{Momentsgammau}`) expression for `\mathbb{E}[\gamma_u^s]` verbatim
from `FSO_HAP_IRS.tex:678-688`. -/
def literalReturnSNRMoment (alpha beta a b c A0 h_a mu_s gammaBar s : ℝ) : ℝ :=
  (alpha * mu_s ^ 2 * Real.Gamma (1 + s) / (mu_s ^ 2 + s)) ^ 2 *
    (gammaBar⁻¹ / (A0 * h_a * beta) ^ 2) ^ s +
  2 * alpha * (1 - alpha) * mu_s ^ 4 * Real.Gamma (a + s) * Real.Gamma (1 + c * s) /
    ((mu_s ^ 2 + c * s) ^ 2 * Real.Gamma a) *
    ((beta * b * gammaBar)⁻¹ / (A0 * h_a) ^ 2) ^ s +
  c * (Real.Gamma (a + s) * (1 - alpha) * mu_s ^ 2 / (Real.Gamma a * (mu_s ^ 2 + c * s))) ^ 2 *
    (gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ (c * s)

theorem literalReturnSNRMoment_def (alpha beta a b c A0 h_a mu_s gammaBar s : ℝ) :
    literalReturnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s =
      (alpha * mu_s ^ 2 * Real.Gamma (1 + s) / (mu_s ^ 2 + s)) ^ 2 *
        (gammaBar⁻¹ / (A0 * h_a * beta) ^ 2) ^ s +
      2 * alpha * (1 - alpha) * mu_s ^ 4 * Real.Gamma (a + s) * Real.Gamma (1 + c * s) /
        ((mu_s ^ 2 + c * s) ^ 2 * Real.Gamma a) *
        ((beta * b * gammaBar)⁻¹ / (A0 * h_a) ^ 2) ^ s +
      c * (Real.Gamma (a + s) * (1 - alpha) * mu_s ^ 2 /
          (Real.Gamma a * (mu_s ^ 2 + c * s))) ^ 2 *
        (gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ (c * s) := by rfl

@[simp]
theorem literalReturnSNRMoment_apply (alpha beta a b c A0 h_a mu_s gammaBar s : ℝ) :
    literalReturnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s =
      (alpha * mu_s ^ 2 * Real.Gamma (1 + s) / (mu_s ^ 2 + s)) ^ 2 *
        (gammaBar⁻¹ / (A0 * h_a * beta) ^ 2) ^ s +
      2 * alpha * (1 - alpha) * mu_s ^ 4 * Real.Gamma (a + s) * Real.Gamma (1 + c * s) /
        ((mu_s ^ 2 + c * s) ^ 2 * Real.Gamma a) *
        ((beta * b * gammaBar)⁻¹ / (A0 * h_a) ^ 2) ^ s +
      c * (Real.Gamma (a + s) * (1 - alpha) * mu_s ^ 2 /
          (Real.Gamma a * (mu_s ^ 2 + c * s))) ^ 2 *
        (gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ (c * s) := by rfl

/-- Exact evaluation of `literalReturnSNRMoment` at
`(alpha, beta, a, b, c, A0, h_a, mu_s, gammaBar, s) = (1/2, 1, 1, 1, 2, 1/2, 1/2, 1, 32, 1)`
equals `29 / 288`. -/
theorem literalReturnSNRMoment_witness_val :
    literalReturnSNRMoment (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 32 1 = 29 / 288 := by
  rw [literalReturnSNRMoment_apply]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  norm_num [Real.Gamma_one, Real.Gamma_two, hG3]

/-- Exact first moment of the true composite-gain law at the same witness parameters equals
`(1 + Real.Gamma (3 / 2)) ^ 2 / 8 > 1 / 8 > 29 / 288`. -/
theorem compositeGain_first_moment_witness :
    (∫ h in Ioi (0 : ℝ),
      (32 * h) ^ (1 : ℝ) * compositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 h) =
      (1 + Real.Gamma (3 / 2)) ^ 2 / 8 := by
  have hm := hasMellin_compositeGainPDFReal (alpha := 1 / 2) (beta := 1) (a := 1) (b := 1)
    (c := 2) (A0 := 1 / 2) (h_a := 1 / 2) (mu_s := 1)
    (by norm_num) (by norm_num) one_pos one_pos one_pos two_pos (by norm_num) (by norm_num)
    one_pos (s := 2) (by norm_num)
  have hm_val := hm.2
  rw [mellin] at hm_val
  have hcongr_c : EqOn
      (fun h : ℝ ↦ (h : ℂ) ^ ((2 : ℂ) - 1) •
        ((compositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 h : ℝ) : ℂ))
      (fun h : ℝ ↦ ((h * compositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 h : ℝ) : ℂ))
      (Ioi 0) := by
    intro h _
    dsimp only
    rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one, smul_eq_mul, Complex.ofReal_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_c, Complex.integral_ofReal_set] at hm_val
  have hm_re := congrArg Complex.re hm_val
  rw [Complex.ofReal_re] at hm_re
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat] at hm_re
  have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num
  have hG32 : Complex.Gamma ((1 : ℂ) + ((2 : ℂ) - 1) / (2 : ℂ)) = (Real.Gamma (3 / 2) : ℂ) := by
    rw [show (1 : ℂ) + ((2 : ℂ) - 1) / (2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
      Complex.Gamma_ofReal]
  have hrhs : (((1 / 2 : ℝ) : ℂ) ^ ((2 : ℂ) - 1) *
      (((1 / 2 : ℝ) : ℂ) * (1 : ℂ) ^ ((2 : ℂ) - 1) * Complex.Gamma 2 +
        (1 - ((1 / 2 : ℝ) : ℂ)) * (1 : ℂ) ^ ((2 : ℂ) - 1) *
          Complex.Gamma ((1 : ℂ) + ((2 : ℂ) - 1) / (2 : ℂ)) / (Real.Gamma 1 : ℂ)) *
      ((1 : ℂ) ^ 2 / ((1 : ℂ) ^ 2 + 2 - 1) * ((1 / 2 : ℝ) : ℂ) ^ ((2 : ℂ) - 1))) ^ 2 =
      (((1 + Real.Gamma (3 / 2)) ^ 2 / 256 : ℝ) : ℂ) := by
    rw [hG2, hG32, Real.Gamma_one]
    norm_num
    ring
  rw [hrhs, Complex.ofReal_re] at hm_re
  have hcongr_r : EqOn
      (fun h : ℝ ↦ (32 * h) ^ (1 : ℝ) *
        compositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 h)
      (fun h : ℝ ↦ 32 * (h * compositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 h))
      (Ioi 0) := by
    intro h _
    dsimp only
    rw [Real.rpow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_r, integral_const_mul, hm_re]
  ring

/-- Public disproof of literal Eq. (22) (`\label{Momentsgammau}`): fails on
`(alpha, beta, a, b, c, A0, h_a, mu_s, gammaBar, s) = (1/2, 1, 1, 1, 2, 1/2, 1/2, 1, 32, 1)` where
literal Eq. (22) gives `29 / 288` while the true expectation exceeds `1 / 8 = 36 / 288`. -/
theorem not_forall_literalReturnSNRMoment_eq :
    ¬ ∀ alpha beta a b c A0 h_a mu_s gammaBar s : ℝ,
      0 < alpha ∧ alpha < 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar ∧ 0 < s →
      literalReturnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s =
        ∫ h in Ioi (0 : ℝ),
          (gammaBar * h) ^ s * compositeGainPDFReal alpha beta a b c A0 h_a mu_s h := by
  intro hfor
  have h1 := hfor (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 32 1
    ⟨by norm_num, by norm_num, one_pos, one_pos, one_pos, two_pos,
      by norm_num, by norm_num, one_pos, by norm_num, one_pos⟩
  rw [literalReturnSNRMoment_witness_val, compositeGain_first_moment_witness] at h1
  have hG_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  nlinarith

/-- Strengthened physical-range disproof of literal Eq. (22) (`\label{Momentsgammau}`) with
`A0 < 1` and `h_a ≤ 1`. -/
theorem not_forall_literalReturnSNRMoment_eq_physical :
    ¬ ∀ alpha beta a b c A0 h_a mu_s gammaBar s : ℝ,
      0 < alpha ∧ alpha < 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ A0 < 1 ∧ 0 < h_a ∧ h_a ≤ 1 ∧ 0 < mu_s ∧ 0 < gammaBar ∧ 0 < s →
      literalReturnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s =
        ∫ h in Ioi (0 : ℝ),
          (gammaBar * h) ^ s * compositeGainPDFReal alpha beta a b c A0 h_a mu_s h := by
  intro hfor
  have h1 := hfor (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 32 1
    ⟨by norm_num, by norm_num, one_pos, one_pos, one_pos, two_pos,
      by norm_num, by norm_num, by norm_num, by norm_num, one_pos, by norm_num, one_pos⟩
  rw [literalReturnSNRMoment_witness_val, compositeGain_first_moment_witness] at h1
  have hG_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  nlinarith

/-- Measure-expectation form of the literal Eq. (22) refutation against the pushforward SNR
measure `(compositeGainMeasure ...).map (fun h ↦ gammaBar * h)`. -/
theorem not_forall_literalReturnSNRMoment_eq_measure :
    ¬ ∀ alpha beta a b c A0 h_a mu_s gammaBar s : ℝ,
      0 < alpha ∧ alpha < 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ A0 < 1 ∧ 0 < h_a ∧ h_a ≤ 1 ∧ 0 < mu_s ∧ 0 < gammaBar ∧ 0 < s →
      literalReturnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s =
        ∫ γ : ℝ, γ ^ s ∂((compositeGainMeasure alpha beta a b c A0 h_a mu_s).map
          (fun h ↦ gammaBar * h)) := by
  intro hfor
  have h1 := hfor (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 32 1
    ⟨by norm_num, by norm_num, one_pos, one_pos, one_pos, two_pos,
      by norm_num, by norm_num, by norm_num, by norm_num, one_pos, by norm_num, one_pos⟩
  let μ := compositeGainMeasure (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_compositeGainMeasure (by norm_num) (by norm_num) one_pos one_pos one_pos
      two_pos (by norm_num) (by norm_num) one_pos
  have hlaw_id : HasLaw (id : ℝ → ℝ)
      (volume.withDensity fun h ↦
        ENNReal.ofReal (compositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 h)) μ := by
    rw [← show compositeGainPDF (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 = fun h ↦
        ENNReal.ofReal (compositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 h) from
        funext (compositeGainPDF_eq_ofReal _ _ _ _ _ _ _ _),
      ← compositeGainMeasure_def]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hmeas_g : AEStronglyMeasurable (fun γ : ℝ ↦ γ ^ (1 : ℝ)) (μ.map (fun h ↦ 32 * h)) :=
    (measurable_id.pow_const (1 : ℝ)).aemeasurable.aestronglyMeasurable
  have heq_int : ∫ γ : ℝ, γ ^ (1 : ℝ) ∂(μ.map (fun h ↦ 32 * h)) =
      ∫ h in Ioi (0 : ℝ),
        (32 * h) ^ (1 : ℝ) * compositeGainPDFReal (1 / 2) 1 1 1 2 (1 / 2) (1 / 2) 1 h := by
    rw [integral_map (measurable_const_mul 32).aemeasurable hmeas_g]
    exact integral_comp_of_hasLaw_withDensity
      (measurable_compositeGainPDFReal _ _ _ _ _ _ _ _)
      (compositeGainPDFReal_nonneg _ _ _ _ _ _ _ _)
      (fun _ hx ↦ compositeGainPDFReal_of_nonpos hx)
      ((measurable_const_mul 32).pow_const (1 : ℝ)).aestronglyMeasurable hlaw_id
  rw [heq_int, literalReturnSNRMoment_witness_val, compositeGain_first_moment_witness] at h1
  have hG_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  nlinarith

end LiteralEq22

/-! ### 4. Literal Eq. (27) (`Igammau`) and Eq. (28) (`capacitygammau`) Invalid Index Orders -/

section LiteralEq27And28

/-- Literal Eq. (27) (`\label{Igammau}`, `FSO_HAP_IRS.tex:745-747`) prints
`G_{4,2}^{4,5}` with 4 upper and 5 lower parameters: both order constraints `m ≤ q` (`4 ≤ 2`) and
`n ≤ p` (`5 ≤ 4`) fail, no valid Fox-$H$ / Meijer-$G$ contour strip exists, and the lower-parameter
count (`5`) mismatches `q = 2`. -/
theorem not_valid_order_literal_Igammau_term1 :
    ¬ (4 ≤ 2 ∧ 5 ≤ 4) ∧
      (∀ (a : Fin 4 → ℂ × ℝ) (b : Fin 2 → ℂ × ℝ) (c : ℝ), ¬ IsComplexFoxHStrip 4 2 4 5 a b c) ∧
      (∀ (a : Fin 4 → ℂ × ℝ) (b : Fin 2 → ℂ × ℝ) (c₁ c₂ : ℝ),
        ¬ IsComplexFoxHOpenStrip 4 2 4 5 a b c₁ c₂) ∧
      ((4 : ℕ) ≠ 4 ∨ (2 : ℕ) ≠ 5) := by
  refine ⟨by decide, fun a b c h ↦ ?_, fun a b c₁ c₂ h ↦ ?_, by decide⟩
  · rw [isComplexFoxHStrip_iff] at h
    exact (by decide : ¬ (4 ≤ 2 ∧ 5 ≤ 4)) ⟨h.1, h.2.1⟩
  · rw [isComplexFoxHOpenStrip_iff] at h
    exact (by decide : ¬ (4 ≤ 2 ∧ 5 ≤ 4)) ⟨h.2.1, h.2.2.1⟩

/-- Literal Eq. (27) (`\label{Igammau}`, `FSO_HAP_IRS.tex:748,756`) prints `H_{4,1}^{3,5}` in both
the second and third terms with 4 upper and 5 lower parameters: both order constraints `m ≤ q`
(`3 ≤ 1`) and `n ≤ p` (`5 ≤ 4`) fail, no valid Fox-$H$ strip exists, and the lower-parameter count
(`5`) mismatches `q = 1`. -/
theorem not_valid_order_literal_Igammau_term23 :
    ¬ (3 ≤ 1 ∧ 5 ≤ 4) ∧
      (∀ (a : Fin 4 → ℂ × ℝ) (b : Fin 1 → ℂ × ℝ) (c : ℝ), ¬ IsComplexFoxHStrip 4 1 3 5 a b c) ∧
      (∀ (a : Fin 4 → ℂ × ℝ) (b : Fin 1 → ℂ × ℝ) (c₁ c₂ : ℝ),
        ¬ IsComplexFoxHOpenStrip 4 1 3 5 a b c₁ c₂) ∧
      ((4 : ℕ) ≠ 4 ∨ (1 : ℕ) ≠ 5) := by
  refine ⟨by decide, fun a b c h ↦ ?_, fun a b c₁ c₂ h ↦ ?_, by decide⟩
  · rw [isComplexFoxHStrip_iff] at h
    exact (by decide : ¬ (3 ≤ 1 ∧ 5 ≤ 4)) ⟨h.1, h.2.1⟩
  · rw [isComplexFoxHOpenStrip_iff] at h
    exact (by decide : ¬ (3 ≤ 1 ∧ 5 ≤ 4)) ⟨h.2.1, h.2.2.1⟩

/-- Literal Eq. (28) (`\label{capacitygammau}`, `FSO_HAP_IRS.tex:786-791`) prints `H_{6,1}^{4,6}`
in its third term with 4 upper and 6 lower parameters: the order constraint `m ≤ q` (`4 ≤ 1`) fails,
no valid Fox-$H$ strip exists, and the parameter counts `(4, 6)` mismatch `(p, q) = (6, 1)`. -/
theorem not_valid_order_literal_capacitygammau_term3 :
    ¬ (4 ≤ 1 ∧ 6 ≤ 6) ∧
      (∀ (a : Fin 6 → ℂ × ℝ) (b : Fin 1 → ℂ × ℝ) (c : ℝ), ¬ IsComplexFoxHStrip 6 1 4 6 a b c) ∧
      (∀ (a : Fin 6 → ℂ × ℝ) (b : Fin 1 → ℂ × ℝ) (c₁ c₂ : ℝ),
        ¬ IsComplexFoxHOpenStrip 6 1 4 6 a b c₁ c₂) ∧
      ((6 : ℕ) ≠ 4 ∨ (1 : ℕ) ≠ 6) := by
  refine ⟨by decide, fun a b c h ↦ ?_, fun a b c₁ c₂ h ↦ ?_, by decide⟩
  · rw [isComplexFoxHStrip_iff] at h
    exact (by decide : ¬ (4 ≤ 1 ∧ 6 ≤ 6)) ⟨h.1, h.2.1⟩
  · rw [isComplexFoxHOpenStrip_iff] at h
    exact (by decide : ¬ (4 ≤ 1 ∧ 6 ≤ 6)) ⟨h.2.1, h.2.2.1⟩

end LiteralEq27And28

end Papers.arxiv_2511_09680

end
