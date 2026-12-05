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
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2511_09680.CompositeChannel
public import Papers.arxiv_2511_09680.FoxHBridge
public import Papers.arxiv_2511_09680.MellinDensityBridge
public import Papers.arxiv_2511_09680.SingleLinkChannel
public import Papers.arxiv_2511_09680.SystemModel

import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Density

/-!
# Return-Link SNR Distribution and Outage Probability

Formalizes Theorem 3 (Eqs. (18)--(19), `\label{thm:pdf_gamma_u}`, `\label{PDFgammau}`,
`\label{CDFgammau}`) and Section III.D (Outage Probability, Eq. (21)) of
*SLIPT for Underwater IoT: System Modeling and Performance Analysis* (`arXiv:2511.09680`).

## Main declarations

* `Papers.«arxiv-2511.09680».returnSNRPDFReal`, `Papers.«arxiv-2511.09680».returnSNRPDF`, and
  `Papers.«arxiv-2511.09680».returnSNRMeasure`: Meijer-$G$ / Fox-$H$ PDF and probability measure
  of the instantaneous return-link SNR `\gamma_u = \overline{\gamma}_u h` (Eq. (18)), with
  scaling relation `returnSNRPDFReal_eq_inv_mul_compositeGainPDFReal`, Mellin transform
  `hasMellin_returnSNRPDFReal`, normalization, and `HasLaw` / `HasPDF` identifications.
* `Papers.«arxiv-2511.09680».returnSNRCDF`: closed-form CDF `F_{\gamma_u}(\gamma)` (Eq. (19))
  with augmented `(3, 5; 4, 1)` open-strip validity (`isComplexFoxHStrip_cdf_term1`,
  `isComplexFoxHStrip_cdf_term2`, `isComplexFoxHStrip_cdf_term3`), incomplete Mellin integration
  `integral_Ioc_returnSNRPDFReal_eq_returnSNRCDF`, and exact CDF identification
  `cdf_returnSNRMeasure_eq` and `returnSNR_cdf_eq`.
* `Papers.«arxiv-2511.09680».outageProbability` and
  `Papers.«arxiv-2511.09680».outageProbability_eq_measure`: outage probability
  `\mathrm{OP} = F_{\gamma_u}(\gamma_{\mathrm{th}})` (Eq. (21)).

## Source correspondence

* `FSO_HAP_IRS.tex`: Section III.C, Theorem 3 (`\label{thm:pdf_gamma_u}`, Eqs. (20)--(21)
  `\label{PDFgammau}`, `\label{CDFgammau}`), and Section III.D (Eq. (24)).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09680

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Return-Link SNR PDF (`PDFgammau`, Eq. (18)) -/

section ReturnSNRPDF

/-- Real-valued PDF `f_{\gamma_u}(\gamma)` of the instantaneous return-link SNR
`\gamma_u = \overline{\gamma}_u h` (Theorem 3, Eq. (18)), evaluating to `0` on `\gamma ≤ 0` or
invalid parameters. -/
def returnSNRPDFReal (alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ) : ℝ :=
  if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar ∧ 0 < gamma then
    let κ₁ := channelContour a c mu_s
    let κ₂ := channelContour a c mu_s / c
    (alpha * mu_s ^ 2) ^ 2 / gamma *
      (Complex.meijerG 2 4 4 0
        ![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
        ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)]
        κ₁ ((gamma * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
    2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2 * gamma) *
      (Complex.foxH 2 4 4 0
        ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
        κ₁ ((gamma * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re +
    ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / (c * gamma) *
      (Complex.meijerG 2 4 4 0
        ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
        ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
        κ₂ (((gamma * gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re
  else 0

/-- Extended nonnegative return-link SNR density `f_{\gamma_u}`. -/
def returnSNRPDF (alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma)

/-- Return-link SNR probability measure `volume.withDensity (returnSNRPDF ...)`. -/
def returnSNRMeasure (alpha beta a b c A0 h_a mu_s gammaBar : ℝ) : Measure ℝ :=
  volume.withDensity (returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar)

theorem returnSNRPDFReal_def (alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ) :
    returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma =
      if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
          0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar ∧ 0 < gamma then
        let κ₁ := channelContour a c mu_s
        let κ₂ := channelContour a c mu_s / c
        (alpha * mu_s ^ 2) ^ 2 / gamma *
          (Complex.meijerG 2 4 4 0
            ![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
            ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)]
            κ₁ ((gamma * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
        2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2 * gamma) *
          (Complex.foxH 2 4 4 0
            ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
            ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
              (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
            κ₁ ((gamma * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re +
        ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / (c * gamma) *
          (Complex.meijerG 2 4 4 0
            ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
            ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
            κ₂ (((gamma * gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re
      else 0 := by rfl

theorem returnSNRPDF_def (alpha beta a b c A0 h_a mu_s gammaBar : ℝ) :
    returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar = fun gamma ↦
      ENNReal.ofReal (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma) := by rfl

theorem returnSNRPDF_eq_ofReal (alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ) :
    returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar gamma =
      ENNReal.ofReal (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma) := by rfl

theorem returnSNRMeasure_def (alpha beta a b c A0 h_a mu_s gammaBar : ℝ) :
    returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar =
      volume.withDensity (returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar) := by rfl

@[simp]
theorem returnSNRPDFReal_of_pos {alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hγb : 0 < gammaBar) (hγ : 0 < gamma) :
    returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma =
      (alpha * mu_s ^ 2) ^ 2 / gamma *
        (Complex.meijerG 2 4 4 0
          ![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
          ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)]
          (channelContour a c mu_s)
          ((gamma * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
      2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2 * gamma) *
        (Complex.foxH 2 4 4 0
          ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
          ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
            (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
          (channelContour a c mu_s)
          ((gamma * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re +
      ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / (c * gamma) *
        (Complex.meijerG 2 4 4 0
          ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
          ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
          (channelContour a c mu_s / c)
          (((gamma * gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re := by
  rw [returnSNRPDFReal_def]
  split_ifs with hp
  · rfl
  · exact (hp ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hγb, hγ⟩).elim

@[simp]
theorem returnSNRPDFReal_of_nonpos {alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ}
    (hγ : gamma ≤ 0) :
    returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma = 0 := by
  rw [returnSNRPDFReal_def]
  split_ifs with hp
  · exact ((not_lt.mpr hγ) hp.2.2.2.2.2.2.2.2.2.2).elim
  · rfl

@[simp]
theorem returnSNRPDFReal_of_not_valid {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (hinv : ¬ (0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar)) (gamma : ℝ) :
    returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma = 0 := by
  rw [returnSNRPDFReal_def]
  split_ifs with hp
  · exact (hinv ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1⟩).elim
  · rfl

/-- Scaling identity `f_{\gamma_u}(\gamma) = \overline{\gamma}_u^{-1} f_h(\gamma /
\overline{\gamma}_u)` relating Eq. (18) to the composite channel gain PDF (Eq. (17)). -/
theorem returnSNRPDFReal_eq_inv_mul_compositeGainPDFReal
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (gamma : ℝ) :
    returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma =
      gammaBar⁻¹ * compositeGainPDFReal alpha beta a b c A0 h_a mu_s (gamma / gammaBar) := by
  by_cases hγ : 0 < gamma
  · have hdiv : 0 < gamma / gammaBar := div_pos hγ hγb
    rw [returnSNRPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hγb hγ,
      compositeGainPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hdiv]
    have ha1 : gamma / gammaBar / (A0 * h_a * beta) ^ 2 =
        gamma * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 := by
      ring
    have ha2 : gamma / gammaBar / ((A0 * h_a) ^ 2 * beta * b) =
        gamma * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 := by
      field_simp [hγb.ne', hbeta.ne', hb.ne']
    have ha3 : (gamma / gammaBar / (A0 * h_a * b) ^ 2) ^ c =
        (gamma * gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ c := by
      congr 1
    have hc1 : gammaBar⁻¹ * ((alpha * mu_s ^ 2) ^ 2 / (gamma / gammaBar)) =
        (alpha * mu_s ^ 2) ^ 2 / gamma := by
      field_simp [hγb.ne', hγ.ne']
    have hc2 : gammaBar⁻¹ * (2 * alpha * (1 - alpha) * mu_s ^ 4 /
        (Real.Gamma a * c ^ 2 * (gamma / gammaBar))) =
        2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2 * gamma) := by
      field_simp [hγb.ne', hγ.ne', (Real.Gamma_pos_of_pos ha).ne', hc.ne']
    have hc3 : gammaBar⁻¹ * (((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 /
        (c * (gamma / gammaBar))) =
        ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / (c * gamma) := by
      field_simp [hγb.ne', hγ.ne', (Real.Gamma_pos_of_pos ha).ne', hc.ne']
    rw [ha1, ha2, ha3, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hc1, hc2, hc3]
  · have hdiv : gamma / gammaBar ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hγ) hγb.le
    rw [returnSNRPDFReal_of_nonpos (not_lt.1 hγ), compositeGainPDFReal_of_nonpos hdiv, mul_zero]

/-- Everywhere nonnegativity of `returnSNRPDFReal`. -/
theorem returnSNRPDFReal_nonneg (alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ) :
    0 ≤ returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma := by
  by_cases h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar
  · rcases h with ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hγb⟩
    rw [returnSNRPDFReal_eq_inv_mul_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb]
    exact mul_nonneg (inv_nonneg.mpr hγb.le) (compositeGainPDFReal_nonneg _ _ _ _ _ _ _ _ _)
  · rw [returnSNRPDFReal_of_not_valid h]

@[simp]
theorem toReal_returnSNRPDF (alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ) :
    (returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar gamma).toReal =
      returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma :=
  ENNReal.toReal_ofReal (returnSNRPDFReal_nonneg alpha beta a b c A0 h_a mu_s gammaBar gamma)

/-- Measurability of `returnSNRPDFReal`. -/
@[fun_prop]
theorem measurable_returnSNRPDFReal (alpha beta a b c A0 h_a mu_s gammaBar : ℝ) :
    Measurable (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar) := by
  by_cases h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar
  · rcases h with ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hγb⟩
    have heq : returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar = fun gamma : ℝ ↦
        gammaBar⁻¹ * compositeGainPDFReal alpha beta a b c A0 h_a mu_s (gamma / gammaBar) :=
      funext (returnSNRPDFReal_eq_inv_mul_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb)
    rw [heq]
    exact measurable_const.mul ((measurable_compositeGainPDFReal _ _ _ _ _ _ _ _).comp
      (measurable_id.div_const _))
  · rw [show returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar = 0 from
      funext (returnSNRPDFReal_of_not_valid h)]
    exact measurable_const

/-- Measurability of `returnSNRPDF`. -/
@[fun_prop]
theorem measurable_returnSNRPDF (alpha beta a b c A0 h_a mu_s gammaBar : ℝ) :
    Measurable (returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar) :=
  (measurable_returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar).ennreal_ofReal

/-- Lebesgue integrability of `returnSNRPDFReal`. -/
theorem integrable_returnSNRPDFReal {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar) :
    Integrable (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar) volume := by
  have heq : returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar = fun gamma : ℝ ↦
      gammaBar⁻¹ * compositeGainPDFReal alpha beta a b c A0 h_a mu_s (gamma * gammaBar⁻¹) := by
    ext gamma
    rw [returnSNRPDFReal_eq_inv_mul_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb,
      div_eq_mul_inv]
  rw [heq]
  exact ((integrable_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ).comp_mul_right'
    (inv_ne_zero hγb.ne')).const_mul gammaBar⁻¹

private lemma map_compositeGainMeasure_eq_returnSNRMeasure
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar) :
    (compositeGainMeasure alpha beta a b c A0 h_a mu_s).map (fun x ↦ gammaBar * x) =
      returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar := by
  rw [compositeGainMeasure_def,
    show compositeGainPDF alpha beta a b c A0 h_a mu_s =
      fun x ↦ ENNReal.ofReal (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x) from
      funext (compositeGainPDF_eq_ofReal alpha beta a b c A0 h_a mu_s),
    map_const_mul_withDensity_ofReal (measurable_compositeGainPDFReal alpha beta a b c A0 h_a mu_s)
      hγb,
    returnSNRMeasure_def]
  congr 1
  ext gamma
  rw [returnSNRPDF_eq_ofReal,
    returnSNRPDFReal_eq_inv_mul_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb]

/-- For valid positive parameters, `returnSNRMeasure` is a probability measure. -/
theorem isProbabilityMeasure_returnSNRMeasure {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar) :
    IsProbabilityMeasure (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar) := by
  have hp := isProbabilityMeasure_compositeGainMeasure h0 h1 hbeta ha hb hc hA hha hμ
  rw [← map_compositeGainMeasure_eq_returnSNRMeasure h0 h1 hbeta ha hb hc hA hha hμ hγb]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_const_mul gammaBar).aemeasurable).mpr hp

/-- Total integral normalization `∫ γ, returnSNRPDFReal ... γ = 1`. -/
theorem integral_returnSNRPDFReal {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar) :
    ∫ gamma, returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma = 1 := by
  have hp := isProbabilityMeasure_returnSNRMeasure h0 h1 hbeta ha hb hc hA hha hμ hγb
  have huniv := hp.measure_univ
  rw [returnSNRMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  simp_rw [returnSNRPDF_eq_ofReal] at huniv
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_returnSNRPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb)
      (ae_of_all _ (returnSNRPDFReal_nonneg alpha beta a b c A0 h_a mu_s gammaBar))] at huniv
  exact ENNReal.ofReal_eq_one.1 huniv

/-- `returnSNRMeasure` assigns zero mass to `(-∞, 0]`. -/
theorem returnSNRMeasure_Iic_zero (alpha beta a b c A0 h_a mu_s gammaBar : ℝ) :
    returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar (Iic 0) = 0 := by
  rw [returnSNRMeasure_def, withDensity_apply _ measurableSet_Iic]
  exact setLIntegral_eq_zero measurableSet_Iic fun gamma hγ ↦ by
    rw [returnSNRPDF_eq_ofReal, returnSNRPDFReal_of_nonpos hγ, ENNReal.ofReal_zero]; rfl

/-- Return-link SNR law: if `H_1` and `H_2` are i.i.d. with law `forwardGainMeasure`, then
`\gamma_u = \overline{\gamma}_u (H_1 H_2)` has law `returnSNRMeasure`. -/
theorem returnSNR_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    HasLaw (fun ω ↦ gammaBar * compositeGain (H_1 ω) (H_2 ω))
      (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar) P := by
  have hlaw_h := compositeGain_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hH1 hH2 hIndep
  rw [compositeGainMeasure_def,
    show compositeGainPDF alpha beta a b c A0 h_a mu_s =
      fun x ↦ ENNReal.ofReal (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x) from
      funext (compositeGainPDF_eq_ofReal alpha beta a b c A0 h_a mu_s)] at hlaw_h
  have hscaled := hasLaw_const_mul_withDensity
    (measurable_compositeGainPDFReal alpha beta a b c A0 h_a mu_s) hγb hlaw_h
  have heq : (fun gamma : ℝ ↦ ENNReal.ofReal
      (gammaBar⁻¹ * compositeGainPDFReal alpha beta a b c A0 h_a mu_s (gamma / gammaBar))) =
      returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar := by
    ext gamma
    rw [returnSNRPDF_eq_ofReal,
      returnSNRPDFReal_eq_inv_mul_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb]
  rw [heq] at hscaled
  exact hscaled

/-- Return-link SNR `\gamma_u = \overline{\gamma}_u (H_1 H_2)` admits a Lebesgue PDF under `P`.
-/
theorem returnSNR_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    HasPDF (fun ω ↦ gammaBar * compositeGain (H_1 ω) (H_2 ω)) P volume := by
  have hlaw := returnSNR_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hγb hH1 hH2 hIndep
  rw [returnSNRMeasure_def,
    show returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar =
      fun x ↦ ENNReal.ofReal (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar x) from
      funext (returnSNRPDF_eq_ofReal alpha beta a b c A0 h_a mu_s gammaBar)] at hlaw
  exact hasPDF_of_hasLaw_withDensity_ofReal
    (measurable_returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar) hlaw

/-- Lebesgue-a.e. PDF identification for `\gamma_u = \overline{\gamma}_u (H_1 H_2)`. -/
theorem returnSNR_pdf_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    pdf (fun ω ↦ gammaBar * compositeGain (H_1 ω) (H_2 ω)) P volume =ᵐ[volume]
      returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar := by
  have hlaw := returnSNR_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hγb hH1 hH2 hIndep
  rw [returnSNRMeasure_def,
    show returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar =
      fun x ↦ ENNReal.ofReal (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar x) from
      funext (returnSNRPDF_eq_ofReal alpha beta a b c A0 h_a mu_s gammaBar)] at hlaw
  simpa only [← returnSNRPDF_eq_ofReal] using
    pdf_eq_of_hasLaw_withDensity_ofReal
      (measurable_returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar) hlaw

/-- `HasLaw` specialization for `instantaneousSNR` when `\overline{\gamma}_u = avgReturnSNR`. -/
theorem instantaneousSNR_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    HasLaw (fun ω ↦ instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
        (compositeGain (H_1 ω) (H_2 ω)))
      (returnSNRMeasure alpha beta a b c A0 h_a mu_s
        (avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq)) P := by
  simpa only [instantaneousSNR_apply] using
    returnSNR_hasLaw h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hs hP hσ2) hH1 hH2 hIndep

/-- `HasPDF` specialization for `instantaneousSNR` when `\overline{\gamma}_u = avgReturnSNR`. -/
theorem instantaneousSNR_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    HasPDF (fun ω ↦ instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
      (compositeGain (H_1 ω) (H_2 ω))) P volume := by
  simpa only [instantaneousSNR_apply] using
    returnSNR_hasPDF h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hs hP hσ2) hH1 hH2 hIndep

/-- Lebesgue-a.e. PDF specialization for `instantaneousSNR`. -/
theorem instantaneousSNR_pdf_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    pdf (fun ω ↦ instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
        (compositeGain (H_1 ω) (H_2 ω))) P volume =ᵐ[volume]
      returnSNRPDF alpha beta a b c A0 h_a mu_s
        (avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq) := by
  simpa only [instantaneousSNR_apply] using
    returnSNR_pdf_ae_eq h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hs hP hσ2) hH1 hH2 hIndep

/-- Exact complex Mellin transform of `returnSNRPDFReal` on `1 - min 1 (min (mu_s^2) (a * c)) <
s.re`, satisfying `M[f_{\gamma_u}](s) = \overline{\gamma}_u^{s - 1} M[f_h](s)`. -/
theorem hasMellin_returnSNRPDFReal {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    {s : ℂ} (hs : 1 - min 1 (min (mu_s ^ 2) (a * c)) < s.re) :
    HasMellin (fun x : ℝ ↦ (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar x : ℂ)) s
      ((gammaBar : ℂ) ^ (s - 1) *
        mellin (fun x : ℝ ↦ (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ)) s) := by
  let fC : ℝ → ℂ := fun x ↦ (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ)
  have hm := hasMellin_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ hs
  have hconv0 : MellinConvergent (fun x : ℝ ↦ fC (gammaBar⁻¹ * x)) s :=
    (MellinConvergent.comp_mul_left (f := fC) (s := s) (inv_pos.mpr hγb)).mpr hm.1
  have hconv : MellinConvergent
      (fun x : ℝ ↦ (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar x : ℂ)) s := by
    have hsmul := hconv0.smul (gammaBar⁻¹ : ℂ)
    refine IntegrableOn.congr_fun hsmul (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [fC]
    rw [returnSNRPDFReal_eq_inv_mul_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb x,
      div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hm_val : mellin
      (fun x : ℝ ↦ (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar x : ℂ)) s =
      (gammaBar : ℂ) ^ (s - 1) * mellin fC s := by
    have hm_div : mellin
        (fun x : ℝ ↦ (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar x : ℂ)) s =
        (gammaBar⁻¹ : ℂ) * mellin (fun x : ℝ ↦ fC (gammaBar⁻¹ * x)) s := by
      simp only [mellin, fC]
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦
          (gammaBar⁻¹ : ℂ) * ((x : ℂ) ^ (s - 1) • fC (gammaBar⁻¹ * x))) fun x _ ↦ by
        dsimp only [fC]
        rw [returnSNRPDFReal_eq_inv_mul_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb x,
          div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv, smul_eq_mul, smul_eq_mul]
        ring, integral_const_mul]
    have hm_scale := mellin_comp_mul_left fC s (inv_pos.mpr hγb)
    simp only [smul_eq_mul, Complex.ofReal_inv] at hm_scale
    rw [hm_div, hm_scale]
    have hγb0 : (gammaBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγb.ne'
    have harg : (gammaBar : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hγb.le]; exact Real.pi_ne_zero.symm
    have hcp : (gammaBar : ℂ)⁻¹ * (gammaBar : ℂ)⁻¹ ^ (-s) = (gammaBar : ℂ) ^ (s - 1) := by
      rw [Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h harg),
        ← Complex.cpow_neg, neg_neg, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hγb0]
      congr 1; ring
    rw [← mul_assoc, hcp]
  exact ⟨hconv, hm_val⟩

end ReturnSNRPDF

/-! ### 2. Return-Link SNR CDF (`CDFgammau`, Eq. (19)) -/

section ReturnSNRCDF

/-- Closed-form CDF `F_{\gamma_u}(\gamma)` of the instantaneous return-link SNR `\gamma_u`
(Theorem 3, Eq. (19)), evaluating to `0` on `\gamma ≤ 0` or invalid parameters. -/
def returnSNRCDF (alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ) : ℝ :=
  if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar ∧ 0 < gamma then
    let κ₁ := channelContour a c mu_s
    let κ₂ := channelContour a c mu_s / c
    (alpha * mu_s ^ 2) ^ 2 *
      (Complex.meijerG 3 5 4 1
        ![1, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
        ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), 0]
        κ₁ ((gamma * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
    2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2) *
      (Complex.foxH 3 5 4 1
        ![((1 : ℂ), (1 : ℝ)), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((0 : ℂ), (1 : ℝ))]
        κ₁ ((gamma * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re +
    ((1 - alpha) * mu_s ^ 2 / (Real.Gamma a * c)) ^ 2 *
      (Complex.meijerG 3 5 4 1
        ![1, ((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
        ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), 0]
        κ₂ (((gamma * gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re
  else 0

theorem returnSNRCDF_def (alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ) :
    returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma =
      if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
          0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar ∧ 0 < gamma then
        let κ₁ := channelContour a c mu_s
        let κ₂ := channelContour a c mu_s / c
        (alpha * mu_s ^ 2) ^ 2 *
          (Complex.meijerG 3 5 4 1
            ![1, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
            ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), 0]
            κ₁ ((gamma * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
        2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2) *
          (Complex.foxH 3 5 4 1
            ![((1 : ℂ), (1 : ℝ)), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
              (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
            ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
              (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((0 : ℂ), (1 : ℝ))]
            κ₁ ((gamma * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re +
        ((1 - alpha) * mu_s ^ 2 / (Real.Gamma a * c)) ^ 2 *
          (Complex.meijerG 3 5 4 1
            ![1, ((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
            ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ),
              ((mu_s ^ 2 / c : ℝ) : ℂ), 0]
            κ₂ (((gamma * gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re
      else 0 := by rfl

@[simp]
theorem returnSNRCDF_of_pos {alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hγb : 0 < gammaBar) (hγ : 0 < gamma) :
    returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma =
      (alpha * mu_s ^ 2) ^ 2 *
        (Complex.meijerG 3 5 4 1
          ![1, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
          ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), 0]
          (channelContour a c mu_s)
          ((gamma * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
      2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2) *
        (Complex.foxH 3 5 4 1
          ![((1 : ℂ), (1 : ℝ)), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
            (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
          ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
            (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((0 : ℂ), (1 : ℝ))]
          (channelContour a c mu_s)
          ((gamma * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re +
      ((1 - alpha) * mu_s ^ 2 / (Real.Gamma a * c)) ^ 2 *
        (Complex.meijerG 3 5 4 1
          ![1, ((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
          ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), 0]
          (channelContour a c mu_s / c)
          (((gamma * gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re := by
  rw [returnSNRCDF_def]
  split_ifs with hp
  · rfl
  · exact (hp ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hγb, hγ⟩).elim

@[simp]
theorem returnSNRCDF_of_nonpos {alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ}
    (hγ : gamma ≤ 0) :
    returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma = 0 := by
  rw [returnSNRCDF_def]
  split_ifs with hp
  · exact ((not_lt.mpr hγ) hp.2.2.2.2.2.2.2.2.2.2).elim
  · rfl

@[simp]
theorem returnSNRCDF_of_not_valid {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (hinv : ¬ (0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar)) (gamma : ℝ) :
    returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma = 0 := by
  rw [returnSNRCDF_def]
  split_ifs with hp
  · exact (hinv ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1⟩).elim
  · rfl

private lemma cdf_term1_cons_eq (mu_s : ℝ) :
    Fin.cons (1 - (0 : ℂ) / (1 : ℂ), (1 : ℝ))
        (fun i ↦ ((![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i,
          (1 : ℝ))) =
      fun i ↦ ((![1, ((mu_s ^ 2 + 1 : ℝ) : ℂ),
        ((mu_s ^ 2 + 1 : ℝ) : ℂ)] : Fin 3 → ℂ) i, (1 : ℝ)) := by
  ext i
  · induction i using Fin.cases with
    | zero => simp
    | succ i' => fin_cases i' <;> rfl
  · induction i using Fin.cases with
    | zero => simp
    | succ i' => fin_cases i' <;> rfl

private lemma cdf_term1_snoc_eq (mu_s : ℝ) :
    Fin.snoc
        (fun j ↦ ((![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ),
          ((mu_s ^ 2 : ℝ) : ℂ)] : Fin 4 → ℂ) j, (1 : ℝ)))
        (-(0 : ℂ) / (1 : ℂ), (1 : ℝ)) =
      fun j ↦ ((![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ),
        ((mu_s ^ 2 : ℝ) : ℂ), 0] : Fin 5 → ℂ) j, (1 : ℝ)) := by
  ext j
  · induction j using Fin.lastCases with
    | cast j' => fin_cases j' <;> rfl
    | last => rw [Fin.snoc_last]; simp
  · induction j using Fin.lastCases with
    | cast j' => fin_cases j' <;> rfl
    | last => rw [Fin.snoc_last]

private lemma cdf_term2_cons_eq (c mu_s : ℝ) :
    Fin.cons (1 - (0 : ℂ) / (1 : ℂ), (1 : ℝ))
        (![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)] : Fin 2 → ℂ × ℝ) =
      ![((1 : ℂ), (1 : ℝ)), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
        (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)] := by
  ext i
  · induction i using Fin.cases with
    | zero => simp
    | succ i' => fin_cases i' <;> rfl
  · induction i using Fin.cases with
    | zero => simp
    | succ i' => fin_cases i' <;> rfl

private lemma cdf_term2_snoc_eq (a c mu_s : ℝ) :
    Fin.snoc
        (![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
          ((1 : ℂ), (1 : ℝ)), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)] : Fin 4 → ℂ × ℝ)
        (-(0 : ℂ) / (1 : ℂ), (1 : ℝ)) =
      ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
        (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((0 : ℂ), (1 : ℝ))] := by
  ext j
  · induction j using Fin.lastCases with
    | cast j' => fin_cases j' <;> rfl
    | last => simp
  · induction j using Fin.lastCases with
    | cast j' => fin_cases j' <;> rfl
    | last => simp

private lemma cdf_term3_cons_eq (c mu_s : ℝ) :
    Fin.cons (1 - (0 : ℂ) / (c : ℂ), (1 : ℝ))
        (fun i ↦ ((![((mu_s ^ 2 / c + 1 : ℝ) : ℂ),
          ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, (1 : ℝ))) =
      fun i ↦ ((![1, ((mu_s ^ 2 / c + 1 : ℝ) : ℂ),
        ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)] : Fin 3 → ℂ) i, (1 : ℝ)) := by
  ext i
  · induction i using Fin.cases with
    | zero => simp
    | succ i' => fin_cases i' <;> rfl
  · induction i using Fin.cases with
    | zero => simp
    | succ i' => fin_cases i' <;> rfl

private lemma cdf_term3_snoc_eq (a c mu_s : ℝ) :
    Fin.snoc
        (fun j ↦ ((![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ),
          ((mu_s ^ 2 / c : ℝ) : ℂ)] : Fin 4 → ℂ) j, (1 : ℝ)))
        (-(0 : ℂ) / (c : ℂ), (1 : ℝ)) =
      fun j ↦ ((![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ),
        ((mu_s ^ 2 / c : ℝ) : ℂ), 0] : Fin 5 → ℂ) j, (1 : ℝ)) := by
  ext j
  · induction j using Fin.lastCases with
    | cast j' => fin_cases j' <;> rfl
    | last => rw [Fin.snoc_last]; simp
  · induction j using Fin.lastCases with
    | cast j' => fin_cases j' <;> rfl
    | last => rw [Fin.snoc_last]

/-- Vertical-strip validity for the augmented `(3, 5; 4, 1)` Meijer-$G$ kernel in the first term
of `returnSNRCDF`. -/
theorem isComplexFoxHStrip_cdf_term1 {a c mu_s : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hμ : 0 < mu_s) :
    IsComplexFoxHStrip 3 5 4 1
      (fun i ↦ ((![1, ((mu_s ^ 2 + 1 : ℝ) : ℂ),
        ((mu_s ^ 2 + 1 : ℝ) : ℂ)] : Fin 3 → ℂ) i, (1 : ℝ)))
      (fun j ↦ ((![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ),
        ((mu_s ^ 2 : ℝ) : ℂ), 0] : Fin 5 → ℂ) j, (1 : ℝ)))
      (channelContour a c mu_s) := by
  have hopen := isComplexFoxHOpenStrip_two_four_four_zero (nu := 1) (mu := mu_s ^ 2) (c₁ := -1)
    (by linarith [lt_min one_pos (sq_pos_of_pos hμ)])
  have hmem : channelContour a c mu_s ∈ Ioo (-1 : ℝ) (min 1 (mu_s ^ 2)) :=
    ⟨by linarith [channelContour_pos ha hc hμ], channelContour_lt_min_one_sq ha hc hμ⟩
  have hstrip := (hopen.isComplexFoxHStrip hmem).augment_Ioc (σ := 1) (w := 0) one_pos
    (by simpa using channelContour_pos ha hc hμ)
  simpa only [Complex.ofReal_one, cdf_term1_cons_eq, cdf_term1_snoc_eq] using hstrip

/-- Vertical-strip validity for the augmented `(3, 5; 4, 1)` Fox-$H$ kernel in the second term
of `returnSNRCDF`. -/
theorem isComplexFoxHStrip_cdf_term2 {a c mu_s : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hμ : 0 < mu_s) :
    IsComplexFoxHStrip 3 5 4 1
      ![((1 : ℂ), (1 : ℝ)), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
        (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
      ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
        (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((0 : ℂ), (1 : ℝ))]
      (channelContour a c mu_s) := by
  have hopen := isComplexFoxHOpenStrip_foxH_two_four_four_zero (a := a) (mu_s := mu_s) hc (c₁ := -1)
    (by linarith [lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))])
  have hmem : channelContour a c mu_s ∈ Ioo (-1 : ℝ) (min 1 (min (mu_s ^ 2) (a * c))) :=
    ⟨by linarith [channelContour_pos ha hc hμ], channelContour_lt_min_all ha hc hμ⟩
  have hstrip := (hopen.isComplexFoxHStrip hmem).augment_Ioc (σ := 1) (w := 0) one_pos
    (by simpa using channelContour_pos ha hc hμ)
  simpa only [Complex.ofReal_one, cdf_term2_cons_eq, cdf_term2_snoc_eq] using hstrip

/-- Vertical-strip validity for the augmented `(3, 5; 4, 1)` Meijer-$G$ kernel in the third term
of `returnSNRCDF`. -/
theorem isComplexFoxHStrip_cdf_term3 {a c mu_s : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hμ : 0 < mu_s) :
    IsComplexFoxHStrip 3 5 4 1
      (fun i ↦ ((![1, ((mu_s ^ 2 / c + 1 : ℝ) : ℂ),
        ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)] : Fin 3 → ℂ) i, (1 : ℝ)))
      (fun j ↦ ((![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ),
        ((mu_s ^ 2 / c : ℝ) : ℂ), 0] : Fin 5 → ℂ) j, (1 : ℝ)))
      (channelContour a c mu_s / c) := by
  have hopen := isComplexFoxHOpenStrip_two_four_four_zero (nu := a) (mu := mu_s ^ 2 / c) (c₁ := -1)
    (by linarith [lt_min ha (div_pos (sq_pos_of_pos hμ) hc)])
  have hmem : channelContour a c mu_s / c ∈ Ioo (-1 : ℝ) (min a (mu_s ^ 2 / c)) :=
    ⟨by linarith [channelContour_div_pos ha hc hμ], channelContour_div_lt_min ha hc hμ⟩
  have hw : 0 < (0 : ℂ).re + c * (channelContour a c mu_s / c) := by
    rw [Complex.zero_re, zero_add, mul_div_cancel₀ _ hc.ne']
    exact channelContour_pos ha hc hμ
  have hstrip := (hopen.isComplexFoxHStrip hmem).augment_Ioc (σ := c) (w := 0) hc hw
  simpa only [cdf_term3_cons_eq, cdf_term3_snoc_eq] using hstrip

/-- Term-by-term incomplete Mellin integration of `returnSNRPDFReal` over `(0, γ]` yields
`returnSNRCDF` (Eq. (19)) for all `γ > 0`. -/
theorem integral_Ioc_returnSNRPDFReal_eq_returnSNRCDF
    {alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hγb : 0 < gammaBar) (hγ : 0 < gamma) :
    (∫ x in Ioc (0 : ℝ) gamma,
        returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar x) =
      returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma := by
  let κ₁ := channelContour a c mu_s
  let κ₂ := channelContour a c mu_s / c
  let α₁ := gammaBar⁻¹ / (A0 * h_a * beta) ^ 2
  let α₂ := (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2
  let α₃ := (gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ c
  have hα₁ : 0 < α₁ := div_pos (inv_pos.mpr hγb) (sq_pos_of_pos (mul_pos (mul_pos hA hha) hbeta))
  have hα₂ : 0 < α₂ :=
    div_pos (inv_pos.mpr (mul_pos (mul_pos hγb hbeta) hb)) (sq_pos_of_pos (mul_pos hA hha))
  have hα₃ : 0 < α₃ :=
    Real.rpow_pos_of_pos (div_pos (inv_pos.mpr hγb) (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb)))
      c
  let a₁ : Fin 2 → ℂ × ℝ :=
    fun i ↦ ((![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, (1 : ℝ))
  let b₁ : Fin 4 → ℂ × ℝ :=
    fun j ↦ ((![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ),
      ((mu_s ^ 2 : ℝ) : ℂ)] : Fin 4 → ℂ) j, (1 : ℝ))
  let a₂ : Fin 2 → ℂ × ℝ :=
    ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
  let b₂ : Fin 4 → ℂ × ℝ :=
    ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
      (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
  let a₃ : Fin 2 → ℂ × ℝ :=
    fun i ↦ ((![((mu_s ^ 2 / c + 1 : ℝ) : ℂ),
      ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, (1 : ℝ))
  let b₃ : Fin 4 → ℂ × ℝ :=
    fun j ↦ ((![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ),
      ((mu_s ^ 2 / c : ℝ) : ℂ)] : Fin 4 → ℂ) j, (1 : ℝ))
  have hs₁_open := isComplexFoxHOpenStrip_two_four_four_zero (nu := 1) (mu := mu_s ^ 2) (c₁ := -1)
    (by linarith [lt_min one_pos (sq_pos_of_pos hμ)])
  have hs₂_open := isComplexFoxHOpenStrip_foxH_two_four_four_zero (a := a) (mu_s := mu_s) hc
    (c₁ := -1) (by linarith [lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))])
  have hs₃_open := isComplexFoxHOpenStrip_two_four_four_zero (nu := a) (mu := mu_s ^ 2 / c)
    (c₁ := -1) (by linarith [lt_min ha (div_pos (sq_pos_of_pos hμ) hc)])
  have hκ₁_mem : κ₁ ∈ Ioo (-1 : ℝ) (min 1 (mu_s ^ 2)) :=
    ⟨by linarith [channelContour_pos ha hc hμ], channelContour_lt_min_one_sq ha hc hμ⟩
  have hκ₂_mem : κ₁ ∈ Ioo (-1 : ℝ) (min 1 (min (mu_s ^ 2) (a * c))) :=
    ⟨by linarith [channelContour_pos ha hc hμ], channelContour_lt_min_all ha hc hμ⟩
  have hκ₃_mem : κ₂ ∈ Ioo (-1 : ℝ) (min a (mu_s ^ 2 / c)) :=
    ⟨by linarith [channelContour_div_pos ha hc hμ], channelContour_div_lt_min ha hc hμ⟩
  have hm₁ := hasMellin_ofReal_inv_mul_complexFoxH_rpow_re (a := a₁) (b := b₁)
    (fun i ↦ by fin_cases i <;> exact Complex.ofReal_im _)
    (fun j ↦ by fin_cases j <;> simp [-Complex.ofReal_pow, b₁])
    hs₁_open hκ₁_mem hα₁ one_pos (s := 1) (by simp)
    (by simpa using lt_min one_pos (sq_pos_of_pos hμ))
  have hm₂ := hasMellin_ofReal_inv_mul_complexFoxH_rpow_re (a := a₂) (b := b₂)
    (fun i ↦ by fin_cases i <;> simp [-Complex.ofReal_pow, a₂])
    (fun j ↦ by fin_cases j <;> simp [-Complex.ofReal_pow, b₂])
    hs₂_open hκ₂_mem hα₂ one_pos (s := 1) (by simp)
    (by simpa using lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc)))
  have hm₃ := hasMellin_ofReal_inv_mul_complexFoxH_rpow_re (a := a₃) (b := b₃)
    (fun i ↦ by fin_cases i <;> exact Complex.ofReal_im _)
    (fun j ↦ by fin_cases j <;> exact Complex.ofReal_im _)
    hs₃_open hκ₃_mem hα₃ hc (s := 1)
    (by simp) (by simpa using lt_min ha (div_pos (sq_pos_of_pos hμ) hc))
  have hint₁ : IntegrableOn (fun x : ℝ ↦
      x⁻¹ * (Complex.foxH 2 4 4 0 a₁ b₁ κ₁ ((α₁ * x ^ (1 : ℝ) : ℝ) : ℂ)).re)
      (Ioc 0 gamma) := by
    refine IntegrableOn.congr_fun
      (Complex.reCLM.integrable_comp (hm₁.1.mono_set Ioc_subset_Ioi_self))
      (fun x (hx : x ∈ Ioc 0 gamma) ↦ ?_) measurableSet_Ioc
    simp [Complex.reCLM_apply, hx.1]
  have hint₂ : IntegrableOn (fun x : ℝ ↦
      x⁻¹ * (Complex.foxH 2 4 4 0 a₂ b₂ κ₁ ((α₂ * x ^ (1 : ℝ) : ℝ) : ℂ)).re)
      (Ioc 0 gamma) := by
    refine IntegrableOn.congr_fun
      (Complex.reCLM.integrable_comp (hm₂.1.mono_set Ioc_subset_Ioi_self))
      (fun x (hx : x ∈ Ioc 0 gamma) ↦ ?_) measurableSet_Ioc
    simp [Complex.reCLM_apply, hx.1]
  have hint₃ : IntegrableOn (fun x : ℝ ↦
      x⁻¹ * (Complex.foxH 2 4 4 0 a₃ b₃ κ₂ ((α₃ * x ^ c : ℝ) : ℂ)).re) (Ioc 0 gamma) := by
    refine IntegrableOn.congr_fun
      (Complex.reCLM.integrable_comp (hm₃.1.mono_set Ioc_subset_Ioi_self))
      (fun x (hx : x ∈ Ioc 0 gamma) ↦ ?_) measurableSet_Ioc
    simp [Complex.reCLM_apply, hx.1]
  have hioc₁ : (∫ x in Ioc (0 : ℝ) gamma,
      x⁻¹ * (Complex.foxH 2 4 4 0 a₁ b₁ κ₁ ((α₁ * x ^ (1 : ℝ) : ℝ) : ℂ)).re) =
      (Complex.meijerG 3 5 4 1
        ![1, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
        ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), 0]
        κ₁ ((gamma * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re := by
    have hI := integral_Ioc_rpow_mul_complexFoxH (a := a₁) (b := b₁) (w := 0)
      (hs₁_open.isComplexFoxHStrip hκ₁_mem) hγ hα₁ one_pos
      (by simpa using channelContour_pos ha hc hμ)
    have hcongr : EqOn
        (fun x : ℝ ↦ (x : ℂ) ^ ((0 : ℂ) - 1) *
          Complex.foxH 2 4 4 0 a₁ b₁ κ₁ ((α₁ * x ^ (1 : ℝ) : ℝ) : ℂ))
        (fun x : ℝ ↦ ((x⁻¹ *
          (Complex.foxH 2 4 4 0 a₁ b₁ κ₁ ((α₁ * x ^ (1 : ℝ) : ℝ) : ℂ)).re : ℝ) : ℂ))
        (Ioc 0 gamma) := by
      intro x hx
      dsimp only
      have hx_pos : 0 < x := hx.1
      have hre := complexFoxH_re_ofReal (m := 4) (n := 0) (a := a₁) (b := b₁)
        (fun i ↦ by fin_cases i <;> exact Complex.ofReal_im _)
        (fun j ↦ by fin_cases j <;> simp [-Complex.ofReal_pow, b₁]) κ₁
        (mul_pos hα₁ (Real.rpow_pos_of_pos hx_pos 1))
      rw [zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv]
      nth_rw 1 [← hre]
      rw [← Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, Complex.integral_ofReal_set] at hI
    have hIre := congrArg Complex.re hI
    rw [Complex.ofReal_re, Complex.cpow_zero, Complex.ofReal_one, inv_one, one_mul, one_mul,
      Real.rpow_one, show α₁ * gamma = gamma * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 by
        dsimp only [α₁]; ring] at hIre
    dsimp only [a₁, b₁] at hIre
    rw [hIre, Complex.meijerG_def, ← cdf_term1_cons_eq, ← cdf_term1_snoc_eq]
  have hioc₂ : (∫ x in Ioc (0 : ℝ) gamma,
      x⁻¹ * (Complex.foxH 2 4 4 0 a₂ b₂ κ₁ ((α₂ * x ^ (1 : ℝ) : ℝ) : ℂ)).re) =
      (Complex.foxH 3 5 4 1
        ![((1 : ℂ), (1 : ℝ)), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((0 : ℂ), (1 : ℝ))]
        κ₁ ((gamma * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re := by
    have hI := integral_Ioc_rpow_mul_complexFoxH (a := a₂) (b := b₂) (w := 0)
      (hs₂_open.isComplexFoxHStrip hκ₂_mem) hγ hα₂ one_pos
      (by simpa using channelContour_pos ha hc hμ)
    have hcongr : EqOn
        (fun x : ℝ ↦ (x : ℂ) ^ ((0 : ℂ) - 1) *
          Complex.foxH 2 4 4 0 a₂ b₂ κ₁ ((α₂ * x ^ (1 : ℝ) : ℝ) : ℂ))
        (fun x : ℝ ↦ ((x⁻¹ *
          (Complex.foxH 2 4 4 0 a₂ b₂ κ₁ ((α₂ * x ^ (1 : ℝ) : ℝ) : ℂ)).re : ℝ) : ℂ))
        (Ioc 0 gamma) := by
      intro x hx
      dsimp only
      have hx_pos : 0 < x := hx.1
      have hre := complexFoxH_re_ofReal (m := 4) (n := 0) (a := a₂) (b := b₂)
        (fun i ↦ by fin_cases i <;> simp [-Complex.ofReal_pow, a₂])
        (fun j ↦ by fin_cases j <;> simp [-Complex.ofReal_pow, b₂]) κ₁
        (mul_pos hα₂ (Real.rpow_pos_of_pos hx_pos 1))
      rw [zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv]
      nth_rw 1 [← hre]
      rw [← Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, Complex.integral_ofReal_set] at hI
    have hIre := congrArg Complex.re hI
    rw [Complex.ofReal_re, Complex.cpow_zero, Complex.ofReal_one, inv_one, one_mul, one_mul,
      Real.rpow_one, show α₂ * gamma = gamma * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 by
        dsimp only [α₂]; ring] at hIre
    dsimp only [a₂, b₂] at hIre
    rw [hIre, ← cdf_term2_cons_eq, ← cdf_term2_snoc_eq]
  have hioc₃ : (∫ x in Ioc (0 : ℝ) gamma,
      x⁻¹ * (Complex.foxH 2 4 4 0 a₃ b₃ κ₂ ((α₃ * x ^ c : ℝ) : ℂ)).re) =
      c⁻¹ * (Complex.meijerG 3 5 4 1
        ![1, ((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
        ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), 0]
        κ₂ (((gamma * gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re := by
    have hw : 0 < (0 : ℂ).re + c * κ₂ := by
      dsimp only [κ₂]
      rw [Complex.zero_re, zero_add, mul_div_cancel₀ _ hc.ne']
      exact channelContour_pos ha hc hμ
    have hI := integral_Ioc_rpow_mul_complexFoxH (a := a₃) (b := b₃) (w := 0)
      (hs₃_open.isComplexFoxHStrip hκ₃_mem) hγ hα₃ hc hw
    have hcongr : EqOn
        (fun x : ℝ ↦ (x : ℂ) ^ ((0 : ℂ) - 1) *
          Complex.foxH 2 4 4 0 a₃ b₃ κ₂ ((α₃ * x ^ c : ℝ) : ℂ))
        (fun x : ℝ ↦ ((x⁻¹ *
          (Complex.foxH 2 4 4 0 a₃ b₃ κ₂ ((α₃ * x ^ c : ℝ) : ℂ)).re : ℝ) : ℂ))
        (Ioc 0 gamma) := by
      intro x hx
      dsimp only
      have hx_pos : 0 < x := hx.1
      have hre := complexFoxH_re_ofReal (m := 4) (n := 0) (a := a₃) (b := b₃)
        (fun i ↦ by fin_cases i <;> exact Complex.ofReal_im _)
        (fun j ↦ by fin_cases j <;> exact Complex.ofReal_im _) κ₂
        (mul_pos hα₃ (Real.rpow_pos_of_pos hx_pos c))
      rw [zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv]
      nth_rw 1 [← hre]
      rw [← Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, Complex.integral_ofReal_set] at hI
    have hIre := congrArg Complex.re hI
    have harg₃ : α₃ * gamma ^ c = (gamma * gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ c := by
      dsimp only [α₃]
      rw [← Real.mul_rpow
        (div_pos (inv_pos.mpr hγb) (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb))).le hγ.le]
      congr 1; ring
    rw [Complex.ofReal_re, Complex.cpow_zero, one_mul, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, harg₃] at hIre
    dsimp only [a₃, b₃] at hIre
    rw [hIre, Complex.meijerG_def, ← cdf_term3_cons_eq, ← cdf_term3_snoc_eq]
  have hcongr_pdf : EqOn
      (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar)
      (fun x : ℝ ↦
        ((alpha * mu_s ^ 2) ^ 2) *
          (x⁻¹ * (Complex.foxH 2 4 4 0 a₁ b₁ κ₁ ((α₁ * x ^ (1 : ℝ) : ℝ) : ℂ)).re) +
        (2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2)) *
          (x⁻¹ * (Complex.foxH 2 4 4 0 a₂ b₂ κ₁ ((α₂ * x ^ (1 : ℝ) : ℝ) : ℂ)).re) +
        (((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c) *
          (x⁻¹ * (Complex.foxH 2 4 4 0 a₃ b₃ κ₂ ((α₃ * x ^ c : ℝ) : ℂ)).re))
      (Ioc 0 gamma) := by
    intro x hx
    dsimp only
    rw [returnSNRPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hγb hx.1,
      Complex.meijerG_def, Complex.meijerG_def, Real.rpow_one]
    have hx1 : α₁ * x = x * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 := by dsimp only [α₁]; ring
    have hx2 : α₂ * x = x * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 := by
      dsimp only [α₂]; ring
    have hx3 : α₃ * x ^ c = (x * gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ c := by
      dsimp only [α₃]
      rw [← Real.mul_rpow
        (div_pos (inv_pos.mpr hγb) (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb))).le hx.1.le]
      congr 1; ring
    dsimp only [a₁, b₁, a₂, b₂, a₃, b₃, κ₁, κ₂]
    rw [hx1, hx2, hx3]
    ring
  have hint₁₂ : IntegrableOn (fun x : ℝ ↦
      ((alpha * mu_s ^ 2) ^ 2) *
        (x⁻¹ * (Complex.foxH 2 4 4 0 a₁ b₁ κ₁ ((α₁ * x ^ (1 : ℝ) : ℝ) : ℂ)).re) +
      (2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2)) *
        (x⁻¹ * (Complex.foxH 2 4 4 0 a₂ b₂ κ₁ ((α₂ * x ^ (1 : ℝ) : ℝ) : ℂ)).re))
      (Ioc 0 gamma) :=
    (hint₁.const_mul _).add (hint₂.const_mul _)
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr_pdf,
    integral_add hint₁₂ (hint₃.const_mul _),
    integral_add (hint₁.const_mul _) (hint₂.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hioc₁, hioc₂, hioc₃,
    returnSNRCDF_of_pos h0 h1 hbeta ha hb hc hA hha hμ hγb hγ]
  have hc3 : (((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c) * c⁻¹ =
      ((1 - alpha) * mu_s ^ 2 / (Real.Gamma a * c)) ^ 2 := by
    field_simp [(Real.Gamma_pos_of_pos ha).ne', hc.ne']
  rw [← mul_assoc, hc3]

/-- Exact CDF identification `cdf (returnSNRMeasure ...) γ = returnSNRCDF ... γ` for all
`γ : ℝ`. -/
theorem cdf_returnSNRMeasure_eq {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (gamma : ℝ) :
    cdf (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar) gamma =
      returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma := by
  have hp := isProbabilityMeasure_returnSNRMeasure h0 h1 hbeta ha hb hc hA hha hμ hγb
  by_cases hγ : 0 < gamma
  · have hm_eq : returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar x)) :=
      rfl
    have hp' : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal
        (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar x))) := by
      simpa only [← hm_eq] using hp
    rw [hm_eq, cdf_withDensity_ofReal_eq_integral_Ioc
        (returnSNRPDFReal_nonneg alpha beta a b c A0 h_a mu_s gammaBar)
        (fun _ hx ↦ returnSNRPDFReal_of_nonpos hx)
        (integrable_returnSNRPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb) hp' hγ]
    exact integral_Ioc_returnSNRPDFReal_eq_returnSNRCDF
      h0 h1 hbeta ha hb hc hA hha hμ hγb hγ
  · have hle : gamma ≤ 0 := not_lt.1 hγ
    have hnull : returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar (Iic gamma) = 0 :=
      measure_mono_null (Iic_subset_Iic.2 hle)
        (returnSNRMeasure_Iic_zero alpha beta a b c A0 h_a mu_s gammaBar)
    rw [@cdf_eq_real _ hp gamma, Measure.real_def, hnull, ENNReal.toReal_zero,
      returnSNRCDF_of_nonpos hle]

/-- Everywhere nonnegativity of `returnSNRCDF`. -/
theorem returnSNRCDF_nonneg (alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ) :
    0 ≤ returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma := by
  by_cases h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar
  · rcases h with ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hγb⟩
    rw [← cdf_returnSNRMeasure_eq h0 h1 hbeta ha hb hc hA hha hμ hγb gamma]
    exact cdf_nonneg _ _
  · rw [returnSNRCDF_of_not_valid h]

/-- Upper bound `returnSNRCDF ... γ ≤ 1`. -/
theorem returnSNRCDF_le_one (alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ) :
    returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma ≤ 1 := by
  by_cases h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar
  · rcases h with ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hγb⟩
    rw [← cdf_returnSNRMeasure_eq h0 h1 hbeta ha hb hc hA hha hμ hγb gamma]
    exact cdf_le_one _ _
  · rw [returnSNRCDF_of_not_valid h]
    exact zero_le_one

/-- Exact CDF of the pushforward law of `\gamma_u = \overline{\gamma}_u (H_1 H_2)` under `P`. -/
theorem returnSNR_cdf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) (gamma : ℝ) :
    cdf (P.map (fun ω ↦ gammaBar * compositeGain (H_1 ω) (H_2 ω))) gamma =
      returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma := by
  have hlaw := returnSNR_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hγb hH1 hH2 hIndep
  rw [hlaw.map_eq, cdf_returnSNRMeasure_eq h0 h1 hbeta ha hb hc hA hha hμ hγb gamma]

/-- Exact sublevel probability `(P {ω | \overline{\gamma}_u (H_1 ω H_2 ω) ≤ γ}).toReal =
returnSNRCDF ... γ`. -/
theorem returnSNR_prob_le_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) (gamma : ℝ) :
    (P {ω | gammaBar * compositeGain (H_1 ω) (H_2 ω) ≤ gamma}).toReal =
      returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma := by
  have hlaw := returnSNR_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hγb hH1 hH2 hIndep
  have hp := isProbabilityMeasure_returnSNRMeasure h0 h1 hbeta ha hb hc hA hha hμ hγb
  have hset : {ω : Ω | gammaBar * compositeGain (H_1 ω) (H_2 ω) ≤ gamma} =
      (fun ω ↦ gammaBar * compositeGain (H_1 ω) (H_2 ω)) ⁻¹' Iic gamma := rfl
  rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic,
    hlaw.map_eq, ← Measure.real_def, ← @cdf_eq_real _ hp gamma,
    cdf_returnSNRMeasure_eq h0 h1 hbeta ha hb hc hA hha hμ hγb gamma]

/-- CDF specialization for `instantaneousSNR` when `\overline{\gamma}_u = avgReturnSNR`. -/
theorem instantaneousSNR_cdf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) (gamma : ℝ) :
    cdf (P.map (fun ω ↦ instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
        (compositeGain (H_1 ω) (H_2 ω)))) gamma =
      returnSNRCDF alpha beta a b c A0 h_a mu_s
        (avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq) gamma := by
  simpa only [instantaneousSNR_apply] using
    returnSNR_cdf_eq h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hs hP hσ2) hH1 hH2 hIndep gamma

/-- Sublevel probability specialization for `instantaneousSNR`. -/
theorem instantaneousSNR_prob_le_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) (gamma : ℝ) :
    (P {ω | instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
        (compositeGain (H_1 ω) (H_2 ω)) ≤ gamma}).toReal =
      returnSNRCDF alpha beta a b c A0 h_a mu_s
        (avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq) gamma := by
  simpa only [instantaneousSNR_apply] using
    returnSNR_prob_le_eq h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hs hP hσ2) hH1 hH2 hIndep gamma

end ReturnSNRCDF

/-! ### 3. Outage Probability (Section III.D, Eq. (21)) -/

section OutageProbability

/-- Outage probability `\mathrm{OP} = F_{\gamma_u}(\gamma_{\mathrm{th}})` at SNR threshold
`\gamma_{\mathrm{th}}` (Section III.D, Eq. (21)). -/
def outageProbability (alpha beta a b c A0 h_a mu_s gammaBar gamma_th : ℝ) : ℝ :=
  returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma_th

theorem outageProbability_def :
    outageProbability = fun alpha beta a b c A0 h_a mu_s gammaBar gamma_th : ℝ ↦
      returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma_th := by rfl

@[simp]
theorem outageProbability_apply (alpha beta a b c A0 h_a mu_s gammaBar gamma_th : ℝ) :
    outageProbability alpha beta a b c A0 h_a mu_s gammaBar gamma_th =
      returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma_th := by rfl

theorem outageProbability_nonneg (alpha beta a b c A0 h_a mu_s gammaBar gamma_th : ℝ) :
    0 ≤ outageProbability alpha beta a b c A0 h_a mu_s gammaBar gamma_th :=
  returnSNRCDF_nonneg alpha beta a b c A0 h_a mu_s gammaBar gamma_th

theorem outageProbability_le_one (alpha beta a b c A0 h_a mu_s gammaBar gamma_th : ℝ) :
    outageProbability alpha beta a b c A0 h_a mu_s gammaBar gamma_th ≤ 1 :=
  returnSNRCDF_le_one alpha beta a b c A0 h_a mu_s gammaBar gamma_th

/-- Outage probability `\mathbb{P}(\gamma_u \le \gamma_{\mathrm{th}})` equals
`outageProbability` evaluated at `\gamma_{\mathrm{th}}` (Eq. (21)). -/
theorem outageProbability_eq_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s gammaBar gamma_th : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    (P {ω | gammaBar * compositeGain (H_1 ω) (H_2 ω) ≤ gamma_th}).toReal =
      outageProbability alpha beta a b c A0 h_a mu_s gammaBar gamma_th := by
  rw [outageProbability_apply]
  exact returnSNR_prob_le_eq h0 h1 hbeta ha hb hc hA hha hμ hγb hH1 hH2 hIndep gamma_th

/-- Outage probability specialization for `instantaneousSNR`. -/
theorem instantaneousSNR_outageProbability_eq_measure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq gamma_th : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    (P {ω | instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
        (compositeGain (H_1 ω) (H_2 ω)) ≤ gamma_th}).toReal =
      outageProbability alpha beta a b c A0 h_a mu_s
        (avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq) gamma_th := by
  rw [outageProbability_apply]
  exact instantaneousSNR_prob_le_eq h0 h1 hbeta ha hb hc hA hha hμ
    hρ ht hr hs hP hσ2 hH1 hH2 hIndep gamma_th

end OutageProbability

end Papers.arxiv_2511_09680

end
