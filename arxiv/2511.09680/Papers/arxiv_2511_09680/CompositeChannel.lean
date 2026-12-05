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
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2511_09680.FoxHBridge
public import Papers.arxiv_2511_09680.MellinDensityBridge
public import Papers.arxiv_2511_09680.SystemModel
public import Papers.arxiv_2511_09680.SingleLinkChannel

import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Density

/-!
# Composite Two-Hop Channel Gain Distribution

Formalizes the composite two-hop underwater optical channel gain `h = h_1 * h_2` for independent
and identically distributed forward and return links (`Theorem 2`, Eq. (17) `\label{PDFh}`, and
`Appendix B`, `\label{app:proof_pdf_h}`) of *SLIPT for Underwater IoT: System Modeling and
Performance Analysis* (`arXiv:2511.09680`).

## Main declarations

* `Papers.«arxiv-2511.09680».compositeGain`: composite channel gain `h = h_1 * h_2`.
* `Papers.«arxiv-2511.09680».compositeGainPDFReal`,
  `Papers.«arxiv-2511.09680».compositeGainPDF`, and
  `Papers.«arxiv-2511.09680».compositeGainMeasure`: repaired Meijer-$G$ / Fox-$H$ PDF and measure
  of `h = h_1 * h_2`.
* `Papers.«arxiv-2511.09680».isComplexFoxHOpenStrip_two_four_four_zero` and
  `Papers.«arxiv-2511.09680».isComplexFoxHOpenStrip_foxH_two_four_four_zero`: open-strip
  validity lemmas for the `(2, 4; 4, 0)` Meijer-$G$ and Fox-$H$ kernels.
* `Papers.«arxiv-2511.09680».compositeGainPDFReal_eq_at_contour`,
  `Papers.«arxiv-2511.09680».continuousOn_compositeGainPDFReal`,
  `Papers.«arxiv-2511.09680».hasMellin_compositeGainPDFReal`, and
  `Papers.«arxiv-2511.09680».mellin_compositeGainPDFReal_eq_sq`: contour invariance, continuity,
  and exact Mellin-square identification `M[f_h](s) = (M[f_{h_1}](s))^2`.
* `Papers.«arxiv-2511.09680».compositeGain_hasLaw`,
  `Papers.«arxiv-2511.09680».compositeGain_hasPDF`, and
  `Papers.«arxiv-2511.09680».compositeGain_pdf_ae_eq`: probability normalization and exact
  `HasLaw` / `HasPDF` identification for `h = h_1 * h_2`.

## Source correspondence

* `FSO_HAP_IRS.tex`: Section II.B (`h = h_1 h_2`), Theorem 2 (`\label{thm:PDFh}`, Eq. (17)
  `\label{PDFh}`), and Appendix B (`\label{app:proof_pdf_h}`).

## Formalization notes

In Eq. (19) (`FSO_HAP_IRS.tex:526-533`), the third term prints `h / (A_0 h_a b)^2` without the
exponent
`^c`; Appendix B (Eq. (B.4)) and Theorem 3 (Eq. (20)) have the
exponent `^c`, which is restored in `compositeGainPDFReal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09680

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Composite Gain and PDF Definitions (Theorem 2 / Repaired Eq. (17)) -/

section CompositeGainPDF

/-- Composite two-hop underwater optical channel gain `h = h_1 * h_2`. -/
def compositeGain (h1 h2 : ℝ) : ℝ := h1 * h2

theorem compositeGain_def : compositeGain = fun h1 h2 : ℝ ↦ h1 * h2 := by rfl

@[simp]
theorem compositeGain_apply (h1 h2 : ℝ) : compositeGain h1 h2 = h1 * h2 := by rfl

/-- Real-valued PDF `f_h(h)` of the composite two-hop channel gain `h = h_1 h_2` (repaired
Theorem 2 / Eq. (17) with exponent `c` in the third term as in Appendix B and Theorem 3),
evaluating to `0` on `h ≤ 0` or invalid parameters. -/
def compositeGainPDFReal (alpha beta a b c A0 h_a mu_s h : ℝ) : ℝ :=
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
        κ₂ (((h / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re
  else 0

/-- Extended nonnegative composite channel gain density `f_h`. -/
def compositeGainPDF (alpha beta a b c A0 h_a mu_s h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (compositeGainPDFReal alpha beta a b c A0 h_a mu_s h)

/-- Composite channel gain measure `volume.withDensity (compositeGainPDF ...)`. -/
def compositeGainMeasure (alpha beta a b c A0 h_a mu_s : ℝ) : Measure ℝ :=
  volume.withDensity (compositeGainPDF alpha beta a b c A0 h_a mu_s)

theorem compositeGainPDFReal_def (alpha beta a b c A0 h_a mu_s h : ℝ) :
    compositeGainPDFReal alpha beta a b c A0 h_a mu_s h =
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
            κ₂ (((h / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re
      else 0 := by rfl

theorem compositeGainPDF_def (alpha beta a b c A0 h_a mu_s : ℝ) :
    compositeGainPDF alpha beta a b c A0 h_a mu_s = fun h ↦
      ENNReal.ofReal (compositeGainPDFReal alpha beta a b c A0 h_a mu_s h) := by rfl

theorem compositeGainPDF_eq_ofReal (alpha beta a b c A0 h_a mu_s h : ℝ) :
    compositeGainPDF alpha beta a b c A0 h_a mu_s h =
      ENNReal.ofReal (compositeGainPDFReal alpha beta a b c A0 h_a mu_s h) := by rfl

theorem compositeGainMeasure_def (alpha beta a b c A0 h_a mu_s : ℝ) :
    compositeGainMeasure alpha beta a b c A0 h_a mu_s =
      volume.withDensity (compositeGainPDF alpha beta a b c A0 h_a mu_s) := by rfl

@[simp]
theorem compositeGainPDFReal_of_pos {alpha beta a b c A0 h_a mu_s h : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hh : 0 < h) :
    compositeGainPDFReal alpha beta a b c A0 h_a mu_s h =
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
          (channelContour a c mu_s / c) (((h / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re := by
  rw [compositeGainPDFReal_def]
  split_ifs with hp
  · rfl
  · exact (hp ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hh⟩).elim

@[simp]
theorem compositeGainPDFReal_of_nonpos {alpha beta a b c A0 h_a mu_s h : ℝ} (hh : h ≤ 0) :
    compositeGainPDFReal alpha beta a b c A0 h_a mu_s h = 0 := by
  rw [compositeGainPDFReal_def]
  split_ifs with hp
  · exact ((not_lt.mpr hh) hp.2.2.2.2.2.2.2.2.2).elim
  · rfl

@[simp]
theorem compositeGainPDFReal_of_not_valid {alpha beta a b c A0 h_a mu_s : ℝ}
    (hinv : ¬ (0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s)) (h : ℝ) :
    compositeGainPDFReal alpha beta a b c A0 h_a mu_s h = 0 := by
  rw [compositeGainPDFReal_def]
  split_ifs with hp
  · exact (hinv ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1⟩).elim
  · rfl

end CompositeGainPDF

/-! ### 2. Open Strip Validity, Contour Invariance, Continuity, and Measurability -/

section ContourContinuity

/-- Open-strip validity for the composite Meijer-$G$ kernel
`G_{2,4}^{4,0}[z | mu + 1, mu + 1 ; nu, mu, nu, mu]` on `Ioo c₁ (min nu mu)` for any
`c₁ < min nu mu`. -/
theorem isComplexFoxHOpenStrip_two_four_four_zero
    {nu mu c₁ : ℝ} (hc₁ : c₁ < min nu mu) :
    IsComplexFoxHOpenStrip 2 4 4 0
      (fun i ↦ ((![(((mu + 1 : ℝ) : ℂ)), (((mu + 1 : ℝ) : ℂ))] : Fin 2 → ℂ) i, (1 : ℝ)))
      (fun j ↦ ((![((nu : ℂ)), ((mu : ℂ)), ((nu : ℂ)), ((mu : ℂ))] : Fin 4 → ℂ) j, (1 : ℝ)))
      c₁ (min nu mu) := by
  rw [isComplexFoxHOpenStrip_iff]
  refine ⟨hc₁, by decide, by decide, fun i ↦ by fin_cases i <;> exact zero_lt_one,
    fun j ↦ by fin_cases j <;> exact zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Hypergeometric.foxHConvergenceCoeff_def, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  · intro j _
    fin_cases j <;> simp
  · intro i hi
    fin_cases i <;> simp at hi
  · intro j hj
    fin_cases j <;> simp at hj
  · intro i _
    fin_cases i <;> simp

/-- Open-strip validity for the cross-term Fox-$H$ kernel `H_{2,4}^{4,0}` on
`Ioo c₁ (min 1 (min (mu_s ^ 2) (a * c)))` for any `c₁ < min 1 (min (mu_s ^ 2) (a * c))`. -/
theorem isComplexFoxHOpenStrip_foxH_two_four_four_zero
    {a c mu_s c₁ : ℝ} (hc : 0 < c) (hc₁ : c₁ < min 1 (min (mu_s ^ 2) (a * c))) :
    IsComplexFoxHOpenStrip 2 4 4 0
      ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
      ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
        (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
      c₁ (min 1 (min (mu_s ^ 2) (a * c))) := by
  rw [isComplexFoxHOpenStrip_iff]
  refine ⟨hc₁, by decide, by decide,
    fun i ↦ by fin_cases i <;> exact one_div_pos.mpr hc,
    fun j ↦ by
      fin_cases j
      · exact one_div_pos.mpr hc
      · exact one_div_pos.mpr hc
      · exact zero_lt_one
      · exact one_div_pos.mpr hc,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [Hypergeometric.foxHConvergenceCoeff_def, Finset.sum_filter,
      Fin.sum_univ_two, Fin.sum_univ_four]
    have hpos : 0 < 1 + c⁻¹ := by positivity
    linarith
  · intro j _
    have hMμ : min 1 (min (mu_s ^ 2) (a * c)) ≤ mu_s ^ 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hMac : min 1 (min (mu_s ^ 2) (a * c)) ≤ a * c :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hle_a : c⁻¹ * min 1 (min (mu_s ^ 2) (a * c)) ≤ a := by
      have hle := mul_le_mul_of_nonneg_left hMac (inv_nonneg.mpr hc.le)
      have heq : c⁻¹ * (a * c) = a := by field_simp [hc.ne']
      linarith
    have hle_μ : c⁻¹ * min 1 (min (mu_s ^ 2) (a * c)) ≤ mu_s ^ 2 / c := by
      have hle := mul_le_mul_of_nonneg_left hMμ (inv_nonneg.mpr hc.le)
      have heq : c⁻¹ * mu_s ^ 2 = mu_s ^ 2 / c := by rw [div_eq_inv_mul]
      linarith
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Complex.ofReal_re, one_div,
        sub_nonneg]
      exact hle_a
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Complex.ofReal_re, one_div, sub_nonneg]
      exact hle_μ
    · simp only [Fin.reduceFinMk, Matrix.cons_val, Complex.one_re, one_mul, sub_nonneg,
        min_le_left]
    · simp only [Fin.reduceFinMk, Matrix.cons_val, Complex.ofReal_re, one_div, sub_nonneg]
      exact hle_μ
  · intro i hi
    fin_cases i <;> simp at hi
  · intro j hj
    fin_cases j <;> simp at hj
  · intro i _
    have hMμ : min 1 (min (mu_s ^ 2) (a * c)) ≤ mu_s ^ 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hle : c⁻¹ * min 1 (min (mu_s ^ 2) (a * c)) ≤ c⁻¹ * mu_s ^ 2 :=
      mul_le_mul_of_nonneg_left hMμ (inv_nonneg.mpr hc.le)
    have heq : c⁻¹ * mu_s ^ 2 = mu_s ^ 2 / c := by rw [div_eq_inv_mul]
    fin_cases i <;> simp [-Complex.ofReal_pow] <;> linarith

/-- Contour-independence of `compositeGainPDFReal`: for any `κ₁ < min 1 (min (mu_s ^ 2) (a * c))`
and `κ₂ < min a (mu_s ^ 2 / c)`, `compositeGainPDFReal` equals the Meijer-$G$ / Fox-$H$
combination evaluated along `(κ₁, κ₂)`. -/
theorem compositeGainPDFReal_eq_at_contour {alpha beta a b c A0 h_a mu_s h κ₁ κ₂ : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hh : 0 < h)
    (hκ₁ : κ₁ < min 1 (min (mu_s ^ 2) (a * c))) (hκ₂ : κ₂ < min a (mu_s ^ 2 / c)) :
    compositeGainPDFReal alpha beta a b c A0 h_a mu_s h =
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
          κ₂ (((h / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re := by
  let L₁ : ℝ := min κ₁ (channelContour a c mu_s) - 1
  let L₂ : ℝ := min κ₂ (channelContour a c mu_s / c) - 1
  have hκ₁_sq : κ₁ < min 1 (mu_s ^ 2) :=
    lt_of_lt_of_le hκ₁ (min_le_min le_rfl (min_le_left _ _))
  have hL₁_all : L₁ < min 1 (min (mu_s ^ 2) (a * c)) := by
    have := channelContour_lt_min_all ha hc hμ
    linarith [min_le_right κ₁ (channelContour a c mu_s)]
  have hL₁_sq : L₁ < min 1 (mu_s ^ 2) :=
    lt_of_lt_of_le hL₁_all (min_le_min le_rfl (min_le_left _ _))
  have hL₂ : L₂ < min a (mu_s ^ 2 / c) := by
    have := channelContour_div_lt_min ha hc hμ
    linarith [min_le_right κ₂ (channelContour a c mu_s / c)]
  have hs₁ := isComplexFoxHOpenStrip_two_four_four_zero (nu := 1) (mu := mu_s ^ 2) hL₁_sq
  have hs₂ := isComplexFoxHOpenStrip_foxH_two_four_four_zero hc hL₁_all
  have hs₃ := isComplexFoxHOpenStrip_two_four_four_zero (nu := a) (mu := mu_s ^ 2 / c) hL₂
  have hκ₁_sq_mem : κ₁ ∈ Ioo L₁ (min 1 (mu_s ^ 2)) :=
    ⟨by linarith [min_le_left κ₁ (channelContour a c mu_s)], hκ₁_sq⟩
  have hκ₀_sq_mem : channelContour a c mu_s ∈ Ioo L₁ (min 1 (mu_s ^ 2)) :=
    ⟨by linarith [min_le_right κ₁ (channelContour a c mu_s)],
      channelContour_lt_min_one_sq ha hc hμ⟩
  have hκ₁_all_mem : κ₁ ∈ Ioo L₁ (min 1 (min (mu_s ^ 2) (a * c))) :=
    ⟨by linarith [min_le_left κ₁ (channelContour a c mu_s)], hκ₁⟩
  have hκ₀_all_mem : channelContour a c mu_s ∈ Ioo L₁ (min 1 (min (mu_s ^ 2) (a * c))) :=
    ⟨by linarith [min_le_right κ₁ (channelContour a c mu_s)],
      channelContour_lt_min_all ha hc hμ⟩
  have hκ₂_mem : κ₂ ∈ Ioo L₂ (min a (mu_s ^ 2 / c)) :=
    ⟨by linarith [min_le_left κ₂ (channelContour a c mu_s / c)], hκ₂⟩
  have hκ₀₂_mem : channelContour a c mu_s / c ∈ Ioo L₂ (min a (mu_s ^ 2 / c)) :=
    ⟨by linarith [min_le_right κ₂ (channelContour a c mu_s / c)],
      channelContour_div_lt_min ha hc hμ⟩
  have hz₁ : 0 < h / (A0 * h_a * beta) ^ 2 :=
    div_pos hh (sq_pos_of_pos (mul_pos (mul_pos hA hha) hbeta))
  have hz₂ : 0 < h / ((A0 * h_a) ^ 2 * beta * b) :=
    div_pos hh (mul_pos (mul_pos (sq_pos_of_pos (mul_pos hA hha)) hbeta) hb)
  have hz₃ : 0 < (h / (A0 * h_a * b) ^ 2) ^ c :=
    Real.rpow_pos_of_pos (div_pos hh (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb))) c
  have heq₁ := complexMeijerG_contour_eq hs₁ hκ₀_sq_mem hκ₁_sq_mem hz₁
  have heq₂ := complexFoxH_contour_eq hs₂ hκ₀_all_mem hκ₁_all_mem hz₂
  have heq₃ := complexMeijerG_contour_eq hs₃ hκ₀₂_mem hκ₂_mem hz₃
  rw [compositeGainPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hh]
  simp only [Complex.ofReal_one] at heq₁
  rw [heq₁, heq₂, heq₃]

private theorem continuousOn_inv_mul_complexFoxH_rpow_re {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {c₁ c₂ κ α σ : ℝ}
    (hstrip : IsComplexFoxHOpenStrip p q m n a b c₁ c₂)
    (hκ : κ ∈ Ioo c₁ c₂) (hα : 0 < α) :
    ContinuousOn (fun x : ℝ ↦
      x⁻¹ * (Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)).re) (Ioi 0) := by
  have hcont_g : ContinuousOn (fun y : ℝ ↦
      Complex.foxH p q m n a b κ (y : ℂ)) (Ioi 0) :=
    continuousOn_complexFoxH (hstrip.isComplexFoxHStrip hκ)
  have harg : ContinuousOn (fun x : ℝ ↦ α * x ^ σ) (Ioi 0) := by
    intro x (hx : 0 < x)
    exact (continuousAt_const.mul (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl hx.ne'))).continuousWithinAt
  have hmaps : MapsTo (fun x : ℝ ↦ α * x ^ σ) (Ioi 0) (Ioi 0) :=
    fun _ hx ↦ mul_pos hα (Real.rpow_pos_of_pos hx σ)
  have hcomp : ContinuousOn
      (fun x : ℝ ↦ (Complex.foxH p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn (hcont_g.comp harg hmaps)
  have hinv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Ioi 0) :=
    continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx
  exact hinv.mul hcomp

/-- Continuity of `compositeGainPDFReal` on `(0, ∞)`. -/
theorem continuousOn_compositeGainPDFReal {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    ContinuousOn (compositeGainPDFReal alpha beta a b c A0 h_a mu_s) (Ioi 0) := by
  have hs₁ := isComplexFoxHOpenStrip_two_four_four_zero (nu := 1) (mu := mu_s ^ 2)
    (by linarith [channelContour_pos ha hc hμ, channelContour_lt_min_one_sq ha hc hμ] :
      (-1 : ℝ) < min 1 (mu_s ^ 2))
  have hs₂ := isComplexFoxHOpenStrip_foxH_two_four_four_zero hc
    (by linarith [channelContour_pos ha hc hμ, channelContour_lt_min_all ha hc hμ] :
      (-1 : ℝ) < min 1 (min (mu_s ^ 2) (a * c)))
  have hs₃ := isComplexFoxHOpenStrip_two_four_four_zero (nu := a) (mu := mu_s ^ 2 / c)
    (by linarith [channelContour_div_pos ha hc hμ, channelContour_div_lt_min ha hc hμ] :
      (-1 : ℝ) < min a (mu_s ^ 2 / c))
  have hc₁ : ContinuousOn (fun h : ℝ ↦
      h⁻¹ * (Complex.meijerG 2 4 4 0
        ![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
        ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)]
        (channelContour a c mu_s) ((((A0 * h_a * beta) ^ 2)⁻¹ * h ^ (1 : ℝ) : ℝ) : ℂ)).re)
      (Ioi 0) := by
    simp_rw [Complex.meijerG_def]
    simpa only [Complex.ofReal_one] using
      continuousOn_inv_mul_complexFoxH_rpow_re hs₁
        ⟨by linarith [channelContour_pos ha hc hμ], channelContour_lt_min_one_sq ha hc hμ⟩
        (inv_pos.mpr (sq_pos_of_pos (mul_pos (mul_pos hA hha) hbeta)))
  have hc₂ : ContinuousOn (fun h : ℝ ↦
      h⁻¹ * (Complex.foxH 2 4 4 0
        ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
        (channelContour a c mu_s)
        ((((A0 * h_a) ^ 2 * beta * b)⁻¹ * h ^ (1 : ℝ) : ℝ) : ℂ)).re) (Ioi 0) :=
    continuousOn_inv_mul_complexFoxH_rpow_re hs₂
      ⟨by linarith [channelContour_pos ha hc hμ], channelContour_lt_min_all ha hc hμ⟩
      (inv_pos.mpr (mul_pos (mul_pos (sq_pos_of_pos (mul_pos hA hha)) hbeta) hb))
  have hc₃ : ContinuousOn (fun h : ℝ ↦
      h⁻¹ * (Complex.meijerG 2 4 4 0
        ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
        ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
        (channelContour a c mu_s / c)
        (((((A0 * h_a * b) ^ 2) ^ (-c) * h ^ c : ℝ) : ℂ))).re) (Ioi 0) := by
    simp_rw [Complex.meijerG_def]
    exact continuousOn_inv_mul_complexFoxH_rpow_re hs₃
      ⟨by linarith [channelContour_div_pos ha hc hμ], channelContour_div_lt_min ha hc hμ⟩
      (Real.rpow_pos_of_pos (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb)) (-c))
  have hsum : ContinuousOn (fun h : ℝ ↦
      ((alpha * mu_s ^ 2) ^ 2) * (h⁻¹ * (Complex.meijerG 2 4 4 0
        ![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
        ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)]
        (channelContour a c mu_s)
        ((((A0 * h_a * beta) ^ 2)⁻¹ * h ^ (1 : ℝ) : ℝ) : ℂ)).re) +
      (2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2)) *
        (h⁻¹ * (Complex.foxH 2 4 4 0
          ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
          ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
            (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
          (channelContour a c mu_s)
          ((((A0 * h_a) ^ 2 * beta * b)⁻¹ * h ^ (1 : ℝ) : ℝ) : ℂ)).re) +
      (((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c) *
        (h⁻¹ * (Complex.meijerG 2 4 4 0
          ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
          ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
          (channelContour a c mu_s / c)
          (((((A0 * h_a * b) ^ 2) ^ (-c) * h ^ c : ℝ) : ℂ))).re)) (Ioi 0) :=
    ((continuousOn_const.mul hc₁).add (continuousOn_const.mul hc₂)).add
      (continuousOn_const.mul hc₃)
  refine hsum.congr fun h (hh : 0 < h) ↦ ?_
  rw [compositeGainPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hh]
  have ha1 : ((A0 * h_a * beta) ^ 2)⁻¹ * h ^ (1 : ℝ) = h / (A0 * h_a * beta) ^ 2 := by
    rw [Real.rpow_one]; ring
  have ha2 : ((A0 * h_a) ^ 2 * beta * b)⁻¹ * h ^ (1 : ℝ) = h / ((A0 * h_a) ^ 2 * beta * b) := by
    rw [Real.rpow_one]; ring
  have ha3 : ((A0 * h_a * b) ^ 2) ^ (-c) * h ^ c = (h / (A0 * h_a * b) ^ 2) ^ c := by
    rw [Real.div_rpow hh.le (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb)).le,
      Real.rpow_neg (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb)).le]
    ring
  dsimp only
  rw [ha1, ha2, ha3]
  ring

/-- Measurability of `compositeGainPDFReal`. -/
@[fun_prop]
theorem measurable_compositeGainPDFReal (alpha beta a b c A0 h_a mu_s : ℝ) :
    Measurable (compositeGainPDFReal alpha beta a b c A0 h_a mu_s) := by
  by_cases hvalid : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s
  · rcases hvalid with ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ⟩
    have hind : compositeGainPDFReal alpha beta a b c A0 h_a mu_s =
        (Ioi (0 : ℝ)).piecewise (compositeGainPDFReal alpha beta a b c A0 h_a mu_s) 0 := by
      ext h
      by_cases hh : 0 < h
      · simp [Set.piecewise_eq_of_mem, mem_Ioi.2 hh]
      · simp [Set.piecewise_eq_of_notMem, mem_Ioi, hh,
          compositeGainPDFReal_of_nonpos (not_lt.1 hh)]
    rw [hind]
    exact ContinuousOn.measurable_piecewise
      (continuousOn_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
      continuousOn_const measurableSet_Ioi
  · have hz : compositeGainPDFReal alpha beta a b c A0 h_a mu_s = 0 :=
      funext (compositeGainPDFReal_of_not_valid hvalid)
    rw [hz]
    exact measurable_const

/-- Measurability of `compositeGainPDF`. -/
@[fun_prop]
theorem measurable_compositeGainPDF (alpha beta a b c A0 h_a mu_s : ℝ) :
    Measurable (compositeGainPDF alpha beta a b c A0 h_a mu_s) :=
  (measurable_compositeGainPDFReal alpha beta a b c A0 h_a mu_s).ennreal_ofReal

end ContourContinuity

/-! ### 3. Mellin Transform of `compositeGainPDFReal` -/

section CompositeMellin

private lemma kernel_two_four_four_zero_eval {nu mu : ℝ} {w : ℂ}
    (hμw : 0 < mu + w.re) :
    Complex.mellinBarnesKernel 2 4 4 0
        (fun i ↦ ((![((mu + 1 : ℝ) : ℂ), ((mu + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, 1))
        (fun j ↦ ((![((nu : ℝ) : ℂ), ((mu : ℝ) : ℂ), ((nu : ℝ) : ℂ),
          ((mu : ℝ) : ℂ)] : Fin 4 → ℂ) j, 1)) (-w) =
      (Complex.Gamma ((nu : ℂ) + w) * ((mu : ℂ) + w)⁻¹) ^ 2 := by
  rw [Complex.mellinBarnesKernel_def,
    show Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 4) = Finset.univ by
      ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < 0) = ∅ by
      ext i; fin_cases i <;> simp,
    show Finset.univ.filter (fun j : Fin 4 ↦ 4 ≤ (j : ℕ)) = ∅ by
      ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 2 ↦ 0 ≤ (i : ℕ)) = Finset.univ by
      ext i; fin_cases i <;> simp]
  simp only [Finset.prod_empty, Fin.prod_univ_four, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons,
    Complex.ofReal_one, one_mul, mul_one, mul_neg, sub_neg_eq_add, Complex.ofReal_add]
  have hre : 0 < ((mu : ℂ) + w).re := by simpa using hμw
  have hne : (mu : ℂ) + w ≠ 0 := Complex.ne_zero_of_re_pos hre
  have hG_ne : Complex.Gamma ((mu : ℂ) + w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
  have hrec : Complex.Gamma ((mu : ℂ) + 1 + w) = ((mu : ℂ) + w) * Complex.Gamma ((mu : ℂ) + w) := by
    rw [show (mu : ℂ) + 1 + w = ((mu : ℂ) + w) + 1 by ring]
    exact Complex.Gamma_add_one _ hne
  rw [hrec]
  field_simp [hne, hG_ne]

private lemma kernel_foxH_two_four_four_zero_eval {a c mu_s : ℝ} (hc : 0 < c) {w : ℂ}
    (hμw : 0 < mu_s ^ 2 + w.re) :
    Complex.mellinBarnesKernel 2 4 4 0
        ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)] (-w) =
      Complex.Gamma (1 + w) * Complex.Gamma ((a : ℂ) + w / (c : ℂ)) *
        ((c : ℂ) / ((mu_s ^ 2 : ℂ) + w)) ^ 2 := by
  rw [Complex.mellinBarnesKernel_def,
    show Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 4) = Finset.univ by
      ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < 0) = ∅ by
      ext i; fin_cases i <;> simp,
    show Finset.univ.filter (fun j : Fin 4 ↦ 4 ≤ (j : ℕ)) = ∅ by
      ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 2 ↦ 0 ≤ (i : ℕ)) = Finset.univ by
      ext i; fin_cases i <;> simp]
  simp only [Finset.prod_empty, Fin.prod_univ_four, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons,
    Complex.ofReal_one, one_mul, mul_one, mul_neg, sub_neg_eq_add]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  let z : ℂ := ((mu_s ^ 2 / c : ℝ) : ℂ) + ((1 / c : ℝ) : ℂ) * w
  have hz_eq : z = ((mu_s ^ 2 : ℂ) + w) / (c : ℂ) := by
    simp only [z]; push_cast; field_simp [hcC]
  have hz_re : 0 < z.re := by
    have : z.re = (mu_s ^ 2 + w.re) / c := by
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      field_simp [hc.ne']
    rw [this]
    exact div_pos hμw hc
  have hz_ne : z ≠ 0 := Complex.ne_zero_of_re_pos hz_re
  have hG_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz_re
  have hshift : ((mu_s ^ 2 / c + 1 : ℝ) : ℂ) + ((1 / c : ℝ) : ℂ) * w = z + 1 := by
    simp only [z]; push_cast; ring
  rw [hshift, Complex.Gamma_add_one z hz_ne]
  have ha_eq : (a : ℂ) + ((1 / c : ℝ) : ℂ) * w = (a : ℂ) + w / (c : ℂ) := by
    push_cast; ring
  have hden_ne : (mu_s : ℂ) ^ 2 + w ≠ 0 :=
    Complex.ne_zero_of_re_pos (by
      have heq : ((mu_s : ℂ) ^ 2 + w).re = mu_s ^ 2 + w.re := by
        rw [← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re]
      linarith)
  rw [ha_eq, show ((mu_s ^ 2 / c : ℝ) : ℂ) + ((1 / c : ℝ) : ℂ) * w = z from rfl, hz_eq]
  rw [hz_eq] at hG_ne
  field_simp [hcC, hG_ne, hden_ne]

private lemma hasMellin_const_mul {f : ℝ → ℂ} {s val : ℂ} (c : ℂ)
    (hf : HasMellin f s val) :
    HasMellin (fun x : ℝ ↦ c * f x) s (c * val) := by
  refine ⟨IntegrableOn.congr_fun (hf.1.const_mul c)
      (fun x _ ↦ by dsimp only; rw [smul_eq_mul, smul_eq_mul]; ring) measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ ↦ c * ((x : ℂ) ^ (s - 1) • f x))
      (fun x _ ↦ by simp only [smul_eq_mul]; ring),
    integral_const_mul, ← mellin, hf.2]

private lemma hasMellin_add {f g : ℝ → ℂ} {s v₁ v₂ : ℂ}
    (hf : HasMellin f s v₁) (hg : HasMellin g s v₂) :
    HasMellin (fun x : ℝ ↦ f x + g x) s (v₁ + v₂) := by
  refine ⟨IntegrableOn.congr_fun (hf.1.add hg.1)
      (fun x _ ↦ by simp only [Pi.add_apply, smul_add]) measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • f x + (x : ℂ) ^ (s - 1) • g x)
      (fun x _ ↦ smul_add _ _ _),
    integral_add hf.1 hg.1, ← mellin, ← mellin, hf.2, hg.2]

/-- Exact complex Mellin transform of `compositeGainPDFReal` on the strip
`1 - min 1 (min (mu_s ^ 2) (a * c)) < s.re`, proving exact agreement with
`(mellin forwardGainPDFReal s) ^ 2`. -/
theorem hasMellin_compositeGainPDFReal {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    {s : ℂ} (hs : 1 - min 1 (min (mu_s ^ 2) (a * c)) < s.re) :
    HasMellin (fun x : ℝ ↦ (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ)) s
      (((h_a : ℂ) ^ (s - 1) *
        ((alpha : ℂ) * (beta : ℂ) ^ (s - 1) * Complex.Gamma s +
          (1 - (alpha : ℂ)) * (b : ℂ) ^ (s - 1) *
            Complex.Gamma ((a : ℂ) + (s - 1) / (c : ℂ)) / (Real.Gamma a : ℂ)) *
        ((mu_s ^ 2 : ℂ) / ((mu_s ^ 2 : ℂ) + s - 1) * (A0 : ℂ) ^ (s - 1))) ^ 2) := by
  have hmin1 : 1 - s.re < 1 := by linarith [min_le_left (1 : ℝ) (min (mu_s ^ 2) (a * c))]
  have hmin_mu : 1 - s.re < mu_s ^ 2 := by
    linarith [min_le_right (1 : ℝ) (min (mu_s ^ 2) (a * c)), min_le_left (mu_s ^ 2) (a * c)]
  have hmin_ac : 1 - s.re < a * c := by
    linarith [min_le_right (1 : ℝ) (min (mu_s ^ 2) (a * c)), min_le_right (mu_s ^ 2) (a * c)]
  have hs_div_lt_a : (1 - s.re) / c < a := by rw [div_lt_iff₀ hc]; exact hmin_ac
  have hs_div_lt_mu : (1 - s.re) / c < mu_s ^ 2 / c := div_lt_div_of_pos_right hmin_mu hc
  let L₁ : ℝ := min 0 (-((s - 1) / (1 : ℂ)).re) - 1
  let L₂ : ℝ := min 0 (-((s - 1) / (c : ℂ)).re) - 1
  have hL₁_all : L₁ < min 1 (min (mu_s ^ 2) (a * c)) := by
    have := channelContour_lt_min_all ha hc hμ
    linarith [channelContour_pos ha hc hμ, min_le_left (0 : ℝ) (-((s - 1) / (1 : ℂ)).re)]
  have hL₁_sq : L₁ < min 1 (mu_s ^ 2) :=
    lt_of_lt_of_le hL₁_all (min_le_min le_rfl (min_le_left _ _))
  have hL₂_lt : L₂ < min a (mu_s ^ 2 / c) := by
    have := channelContour_div_lt_min ha hc hμ
    linarith [channelContour_div_pos ha hc hμ, min_le_left (0 : ℝ) (-((s - 1) / (c : ℂ)).re)]
  have hs₁_strip := isComplexFoxHOpenStrip_two_four_four_zero (nu := 1) (mu := mu_s ^ 2) hL₁_sq
  have hs₂_strip := isComplexFoxHOpenStrip_foxH_two_four_four_zero hc hL₁_all
  have hs₃_strip := isComplexFoxHOpenStrip_two_four_four_zero (nu := a) (mu := mu_s ^ 2 / c) hL₂_lt
  have hκ₁_sq_mem : channelContour a c mu_s ∈ Ioo L₁ (min 1 (mu_s ^ 2)) :=
    ⟨by linarith [channelContour_pos ha hc hμ, min_le_left (0 : ℝ) (-((s - 1) / (1 : ℂ)).re)],
      channelContour_lt_min_one_sq ha hc hμ⟩
  have hκ₁_all_mem : channelContour a c mu_s ∈ Ioo L₁ (min 1 (min (mu_s ^ 2) (a * c))) :=
    ⟨by linarith [channelContour_pos ha hc hμ, min_le_left (0 : ℝ) (-((s - 1) / (1 : ℂ)).re)],
      channelContour_lt_min_all ha hc hμ⟩
  have hκ₂_mem : channelContour a c mu_s / c ∈ Ioo L₂ (min a (mu_s ^ 2 / c)) :=
    ⟨by linarith [channelContour_div_pos ha hc hμ, min_le_left (0 : ℝ) (-((s - 1) / (c : ℂ)).re)],
      channelContour_div_lt_min ha hc hμ⟩
  have hs₁_re₀ : L₁ < -((s - 1) / (1 : ℂ)).re := by
    linarith [min_le_right (0 : ℝ) (-((s - 1) / (1 : ℂ)).re)]
  have hs₁_re₁ : -((s - 1) / (1 : ℂ)).re < min 1 (mu_s ^ 2) := by
    have heq : -((s - 1) / (1 : ℂ)).re = 1 - s.re := by simp
    rw [heq, lt_min_iff]
    exact ⟨hmin1, hmin_mu⟩
  have hs₁_all_re₁ : -((s - 1) / (1 : ℂ)).re < min 1 (min (mu_s ^ 2) (a * c)) := by
    have heq : -((s - 1) / (1 : ℂ)).re = 1 - s.re := by simp
    rw [heq, lt_min_iff, lt_min_iff]
    exact ⟨hmin1, hmin_mu, hmin_ac⟩
  have hs₂_re₀ : L₂ < -((s - 1) / (c : ℂ)).re := by
    linarith [min_le_right (0 : ℝ) (-((s - 1) / (c : ℂ)).re)]
  have hs₂_re₁ : -((s - 1) / (c : ℂ)).re < min a (mu_s ^ 2 / c) := by
    have heq : -((s - 1) / (c : ℂ)).re = (1 - s.re) / c := by
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]; ring
    rw [heq, lt_min_iff]
    exact ⟨hs_div_lt_a, hs_div_lt_mu⟩
  let a₁ : Fin 2 → ℂ × ℝ :=
    fun i ↦ ((![(((mu_s ^ 2 + 1 : ℝ) : ℂ)), (((mu_s ^ 2 + 1 : ℝ) : ℂ))] : Fin 2 → ℂ) i, 1)
  let b₁ : Fin 4 → ℂ × ℝ :=
    fun j ↦ ((![(((1 : ℝ) : ℂ)), (((mu_s ^ 2 : ℝ) : ℂ)), (((1 : ℝ) : ℂ)),
      (((mu_s ^ 2 : ℝ) : ℂ))] : Fin 4 → ℂ) j, 1)
  let a₂ : Fin 2 → ℂ × ℝ :=
    ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
  let b₂ : Fin 4 → ℂ × ℝ :=
    ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
      (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
  let a₃ : Fin 2 → ℂ × ℝ :=
    fun i ↦ ((![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ)), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ))] : Fin 2 → ℂ) i, 1)
  let b₃ : Fin 4 → ℂ × ℝ :=
    fun j ↦ ((![(((a : ℝ) : ℂ)), (((mu_s ^ 2 / c : ℝ) : ℂ)), (((a : ℝ) : ℂ)),
      (((mu_s ^ 2 / c : ℝ) : ℂ))] : Fin 4 → ℂ) j, 1)
  have hm₁ := hasMellin_ofReal_inv_mul_complexFoxH_rpow_re (a := a₁) (b := b₁)
    (fun i ↦ by fin_cases i <;> exact Complex.ofReal_im _)
    (fun j ↦ by fin_cases j <;> exact Complex.ofReal_im _)
    hs₁_strip hκ₁_sq_mem (inv_pos.mpr (sq_pos_of_pos (mul_pos (mul_pos hA hha) hbeta)))
    one_pos hs₁_re₀ hs₁_re₁
  have hm₂ := hasMellin_ofReal_inv_mul_complexFoxH_rpow_re (a := a₂) (b := b₂)
    (fun i ↦ by fin_cases i <;> simp [-Complex.ofReal_pow, a₂])
    (fun j ↦ by fin_cases j <;> simp [-Complex.ofReal_pow, b₂])
    hs₂_strip hκ₁_all_mem
    (inv_pos.mpr (mul_pos (mul_pos (sq_pos_of_pos (mul_pos hA hha)) hbeta) hb))
    one_pos hs₁_re₀ hs₁_all_re₁
  have hm₃ := hasMellin_ofReal_inv_mul_complexFoxH_rpow_re (a := a₃) (b := b₃)
    (fun i ↦ by fin_cases i <;> exact Complex.ofReal_im _)
    (fun j ↦ by fin_cases j <;> exact Complex.ofReal_im _)
    hs₃_strip hκ₂_mem
    (Real.rpow_pos_of_pos (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb)) (-c))
    hc hs₂_re₀ hs₂_re₁
  have hm_sum := hasMellin_add
    (hasMellin_add
      (hasMellin_const_mul (((alpha * mu_s ^ 2) ^ 2 : ℝ) : ℂ) hm₁)
      (hasMellin_const_mul ((2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2) : ℝ) : ℂ)
        hm₂))
    (hasMellin_const_mul ((((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c : ℝ) : ℂ) hm₃)
  have hcongr : EqOn
      (fun x : ℝ ↦ (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ))
      (fun x : ℝ ↦
        (((alpha * mu_s ^ 2) ^ 2 : ℝ) : ℂ) *
          ((if 0 < x then x⁻¹ * (Complex.foxH 2 4 4 0 a₁ b₁ (channelContour a c mu_s)
            (((((A0 * h_a * beta) ^ 2)⁻¹ * x ^ (1 : ℝ) : ℝ) : ℂ))).re else 0 : ℝ) : ℂ) +
        ((2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2) : ℝ) : ℂ) *
          ((if 0 < x then x⁻¹ * (Complex.foxH 2 4 4 0 a₂ b₂ (channelContour a c mu_s)
            (((((A0 * h_a) ^ 2 * beta * b)⁻¹ * x ^ (1 : ℝ) : ℝ) : ℂ))).re else 0 : ℝ) : ℂ) +
        ((((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c : ℝ) : ℂ) *
          ((if 0 < x then x⁻¹ * (Complex.foxH 2 4 4 0 a₃ b₃ (channelContour a c mu_s / c)
            (((((A0 * h_a * b) ^ 2) ^ (-c) * x ^ c : ℝ) : ℂ))).re else 0 : ℝ) : ℂ))
      (Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    rw [compositeGainPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hx]
    simp only [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Complex.meijerG_def]
    have ha1 : ((A0 * h_a * beta) ^ 2)⁻¹ * x ^ (1 : ℝ) = x / (A0 * h_a * beta) ^ 2 := by
      rw [Real.rpow_one]; ring
    have ha2 : ((A0 * h_a) ^ 2 * beta * b)⁻¹ * x ^ (1 : ℝ) =
        x / ((A0 * h_a) ^ 2 * beta * b) := by
      rw [Real.rpow_one]; ring
    have ha3 : ((A0 * h_a * b) ^ 2) ^ (-c) * x ^ c = (x / (A0 * h_a * b) ^ 2) ^ c := by
      rw [Real.div_rpow hx.le (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb)).le,
        Real.rpow_neg (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb)).le]
      ring
    dsimp only [a₁, b₁, a₂, b₂, a₃, b₃]
    rw [ha1, ha2, ha3]
    push_cast; simp [div_eq_inv_mul]; ring
  have hval :
      (((alpha * mu_s ^ 2) ^ 2 : ℝ) : ℂ) *
        ((((1 : ℝ) : ℂ)⁻¹ * ((((A0 * h_a * beta) ^ 2)⁻¹ : ℝ) : ℂ) ^ (-((s - 1) / ((1 : ℝ) : ℂ))) *
          Complex.mellinBarnesKernel 2 4 4 0 a₁ b₁ (-((s - 1) / ((1 : ℝ) : ℂ))))) +
      ((2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2) : ℝ) : ℂ) *
        ((((1 : ℝ) : ℂ)⁻¹ * ((((A0 * h_a) ^ 2 * beta * b)⁻¹ : ℝ) : ℂ) ^
            (-((s - 1) / ((1 : ℝ) : ℂ))) *
          Complex.mellinBarnesKernel 2 4 4 0 a₂ b₂ (-((s - 1) / ((1 : ℝ) : ℂ))))) +
      ((((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c : ℝ) : ℂ) *
        ((c : ℂ)⁻¹ * (((((A0 * h_a * b) ^ 2) ^ (-c) : ℝ) : ℂ)) ^ (-((s - 1) / (c : ℂ))) *
          Complex.mellinBarnesKernel 2 4 4 0 a₃ b₃ (-((s - 1) / (c : ℂ)))) =
      ((h_a : ℂ) ^ (s - 1) *
        ((alpha : ℂ) * (beta : ℂ) ^ (s - 1) * Complex.Gamma s +
          (1 - (alpha : ℂ)) * (b : ℂ) ^ (s - 1) *
            Complex.Gamma ((a : ℂ) + (s - 1) / (c : ℂ)) / (Real.Gamma a : ℂ)) *
        ((mu_s ^ 2 : ℂ) / ((mu_s ^ 2 : ℂ) + s - 1) * (A0 : ℂ) ^ (s - 1))) ^ 2 := by
    have hμw1 : 0 < mu_s ^ 2 + (s - 1).re := by
      rw [Complex.sub_re, Complex.one_re]; linarith
    have hk₁ : Complex.mellinBarnesKernel 2 4 4 0 a₁ b₁ (-((s - 1) / ((1 : ℝ) : ℂ))) =
        (Complex.Gamma s / ((mu_s ^ 2 : ℂ) + s - 1)) ^ 2 := by
      have hker := kernel_two_four_four_zero_eval (nu := 1) (mu := mu_s ^ 2)
        (w := (s - 1) / (1 : ℂ)) (by rw [div_one]; exact hμw1)
      dsimp only [a₁, b₁]
      simp only [Complex.ofReal_one] at hker ⊢
      rw [hker, div_one, div_eq_inv_mul]
      push_cast; ring_nf
    have hk₂ : Complex.mellinBarnesKernel 2 4 4 0 a₂ b₂ (-((s - 1) / ((1 : ℝ) : ℂ))) =
        Complex.Gamma s * Complex.Gamma ((a : ℂ) + (s - 1) / (c : ℂ)) *
          ((c : ℂ) / ((mu_s ^ 2 : ℂ) + s - 1)) ^ 2 := by
      have hker := kernel_foxH_two_four_four_zero_eval (a := a) hc (mu_s := mu_s)
        (w := (s - 1) / (1 : ℂ)) (by rw [div_one]; exact hμw1)
      dsimp only [a₂, b₂]
      rw [Complex.ofReal_one, hker, div_one, add_sub_cancel, ← add_sub_assoc]
    have hk₃ : Complex.mellinBarnesKernel 2 4 4 0 a₃ b₃ (-((s - 1) / (c : ℂ))) =
        (Complex.Gamma ((a : ℂ) + (s - 1) / (c : ℂ)) *
          ((c : ℂ) / ((mu_s ^ 2 : ℂ) + s - 1))) ^ 2 := by
      have hker := kernel_two_four_four_zero_eval (nu := a) (mu := mu_s ^ 2 / c)
        (w := (s - 1) / (c : ℂ)) (by
          rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
          have : mu_s ^ 2 / c + (s.re - 1) / c = (mu_s ^ 2 + s.re - 1) / c := by
            field_simp [hc.ne']; ring
          rw [this]
          exact div_pos (by linarith) hc)
      have hdiv : ((mu_s ^ 2 / c : ℝ) : ℂ) + (s - 1) / (c : ℂ) =
          ((mu_s ^ 2 : ℂ) + s - 1) / (c : ℂ) := by
        have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
        push_cast; field_simp [hcC]; ring
      dsimp only [a₃, b₃] at hker ⊢
      rw [hker, hdiv, inv_div]
    have hbase₁ : ((((A0 * h_a * beta) ^ 2)⁻¹ : ℝ) : ℂ) ^ (-((s - 1) / ((1 : ℝ) : ℂ))) =
        ((A0 : ℂ) ^ (s - 1) * (h_a : ℂ) ^ (s - 1) * (beta : ℂ) ^ (s - 1)) ^ 2 := by
      have hpos_m : 0 < A0 * h_a * beta := mul_pos (mul_pos hA hha) hbeta
      have harg : (((A0 * h_a * beta) ^ 2 : ℝ) : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg (sq_nonneg _)]; exact Real.pi_ne_zero.symm
      rw [Complex.ofReal_one, div_one, Complex.ofReal_inv,
        Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h harg),
        ← Complex.cpow_neg, neg_neg, sq, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hpos_m.le hpos_m.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (mul_pos hA hha).le hbeta.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA.le hha.le, sq]
    have hbase₂ : ((((A0 * h_a) ^ 2 * beta * b)⁻¹ : ℝ) : ℂ) ^ (-((s - 1) / ((1 : ℝ) : ℂ))) =
        ((A0 : ℂ) ^ (s - 1)) ^ 2 * ((h_a : ℂ) ^ (s - 1)) ^ 2 *
          (beta : ℂ) ^ (s - 1) * (b : ℂ) ^ (s - 1) := by
      have hpos_m : 0 < (A0 * h_a) ^ 2 * beta * b :=
        mul_pos (mul_pos (sq_pos_of_pos (mul_pos hA hha)) hbeta) hb
      have harg : (((A0 * h_a) ^ 2 * beta * b : ℝ) : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hpos_m.le]; exact Real.pi_ne_zero.symm
      rw [Complex.ofReal_one, div_one, Complex.ofReal_inv,
        Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h harg),
        ← Complex.cpow_neg, neg_neg, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (mul_pos (sq_pos_of_pos (mul_pos hA hha)) hbeta).le hb.le,
        Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (sq_pos_of_pos (mul_pos hA hha)).le hbeta.le,
        sq, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (mul_pos hA hha).le (mul_pos hA hha).le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA.le hha.le, sq, sq]
      ring
    have hbase₃ : (((((A0 * h_a * b) ^ 2) ^ (-c) : ℝ) : ℂ)) ^ (-((s - 1) / (c : ℂ))) =
        ((A0 : ℂ) ^ (s - 1) * (h_a : ℂ) ^ (s - 1) * (b : ℂ) ^ (s - 1)) ^ 2 := by
      have hpos_m : 0 < A0 * h_a * b := mul_pos (mul_pos hA hha) hb
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
      rw [Complex.ofReal_rpow_cpow (sq_pos_of_pos hpos_m) (-c) (-((s - 1) / (c : ℂ)))]
      have hexp : ((-c : ℝ) : ℂ) * (-((s - 1) / (c : ℂ))) = s - 1 := by
        push_cast; field_simp [hcC]
      rw [hexp, sq, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hpos_m.le hpos_m.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (mul_pos hA hha).le hb.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA.le hha.le, sq]
    rw [hk₁, hk₂, hk₃, hbase₁, hbase₂, hbase₃]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have hgaC : (Real.Gamma a : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos ha).ne'
    have hden_ne : (mu_s : ℂ) ^ 2 + s - 1 ≠ 0 :=
      Complex.ne_zero_of_re_pos (by
        have heq : ((mu_s : ℂ) ^ 2 + s - 1).re = mu_s ^ 2 + s.re - 1 := by
          rw [← Complex.ofReal_pow, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
            Complex.one_re]
        linarith)
    push_cast
    field_simp [hcC, hgaC, hden_ne]
    ring
  refine ⟨hm_sum.1.congr_fun (fun x hx ↦ congrArg ((x : ℂ) ^ (s - 1) • ·) (hcongr hx).symm)
      measurableSet_Ioi, ?_⟩
  rw [← hval, ← hm_sum.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
    congrArg ((x : ℂ) ^ (s - 1) • ·) (hcongr hx)

/-- Exact Mellin-square identity: on `1 - min 1 (min (mu_s ^ 2) (a * c)) < s.re`, the complex
Mellin transform of `compositeGainPDFReal` equals `(mellin forwardGainPDFReal s) ^ 2`. -/
theorem mellin_compositeGainPDFReal_eq_sq {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    {s : ℂ} (hs : 1 - min 1 (min (mu_s ^ 2) (a * c)) < s.re) :
    mellin (fun x : ℝ ↦ (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ)) s =
      (mellin (fun x : ℝ ↦ (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ)) s) ^ 2 := by
  rw [(hasMellin_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ hs).2,
    (hasMellin_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ hs).2]

end CompositeMellin

/-! ### 4. Normalization, `HasLaw`, and `HasPDF` for `h = h_1 h_2` -/

section CompositeLaw

private theorem compositeGainPDFReal_props_and_law
    {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    (∀ x, 0 ≤ compositeGainPDFReal alpha beta a b c A0 h_a mu_s x) ∧
    Integrable (compositeGainPDFReal alpha beta a b c A0 h_a mu_s) volume ∧
    ((volume.withDensity
        (fun x ↦ ENNReal.ofReal (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x))).prod
      (volume.withDensity
        (fun y ↦ ENNReal.ofReal (forwardGainPDFReal alpha beta a b c A0 h_a mu_s y)))).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x)) := by
  have hmin_pos : 0 < min 1 (min (mu_s ^ 2) (a * c)) :=
    lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))
  have hh_m1 : MellinConvergent
      (fun x : ℝ ↦ (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ)) 1 :=
    (hasMellin_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ
      (by rw [Complex.one_re]; linarith)).1
  have heq : ∀ y : ℝ,
      mellin (fun x : ℝ ↦ (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ))
        (1 + (y : ℂ) * Complex.I) =
      mellin (fun x : ℝ ↦ (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ))
        (1 + (y : ℂ) * Complex.I) *
        mellin (fun x : ℝ ↦ (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ))
          (1 + (y : ℂ) * Complex.I) := by
    intro y
    have hs : 1 - min 1 (min (mu_s ^ 2) (a * c)) < (1 + (y : ℂ) * Complex.I).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      linarith
    rw [mellin_compositeGainPDFReal_eq_sq h0 h1 hbeta ha hb hc hA hha hμ hs, sq]
  obtain ⟨hnn_Ioi, hint, hmap⟩ := map_mul_prod_withDensity_ofReal_eq_of_mellin_eq
    (measurable_forwardGainPDFReal alpha beta a b c A0 h_a mu_s)
    (measurable_forwardGainPDFReal alpha beta a b c A0 h_a mu_s)
    (measurable_compositeGainPDFReal alpha beta a b c A0 h_a mu_s)
    (forwardGainPDFReal_nonneg alpha beta a b c A0 h_a mu_s)
    (forwardGainPDFReal_nonneg alpha beta a b c A0 h_a mu_s)
    (fun _ hx ↦ forwardGainPDFReal_of_nonpos hx)
    (fun _ hx ↦ forwardGainPDFReal_of_nonpos hx)
    (fun _ hx ↦ compositeGainPDFReal_of_nonpos hx)
    (integrable_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
    (integrable_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
    (continuousOn_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
    hh_m1 heq
  refine ⟨fun x ↦ ?_, hint, hmap⟩
  by_cases hx : 0 < x
  · exact hnn_Ioi x hx
  · rw [compositeGainPDFReal_of_nonpos (not_lt.1 hx)]

/-- Everywhere nonnegativity of `compositeGainPDFReal`. -/
theorem compositeGainPDFReal_nonneg (alpha beta a b c A0 h_a mu_s x : ℝ) :
    0 ≤ compositeGainPDFReal alpha beta a b c A0 h_a mu_s x := by
  by_cases h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s
  · rcases h with ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ⟩
    exact (compositeGainPDFReal_props_and_law h0 h1 hbeta ha hb hc hA hha hμ).1 x
  · rw [compositeGainPDFReal_of_not_valid h]

@[simp]
theorem toReal_compositeGainPDF (alpha beta a b c A0 h_a mu_s x : ℝ) :
    (compositeGainPDF alpha beta a b c A0 h_a mu_s x).toReal =
      compositeGainPDFReal alpha beta a b c A0 h_a mu_s x :=
  ENNReal.toReal_ofReal (compositeGainPDFReal_nonneg alpha beta a b c A0 h_a mu_s x)

/-- Lebesgue integrability of `compositeGainPDFReal`. -/
theorem integrable_compositeGainPDFReal {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    Integrable (compositeGainPDFReal alpha beta a b c A0 h_a mu_s) volume :=
  (compositeGainPDFReal_props_and_law h0 h1 hbeta ha hb hc hA hha hμ).2.1

/-- Total integral normalization `∫ x, compositeGainPDFReal ... x = 1`. -/
theorem integral_compositeGainPDFReal {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    ∫ x, compositeGainPDFReal alpha beta a b c A0 h_a mu_s x = 1 := by
  have hmap := (compositeGainPDFReal_props_and_law h0 h1 hbeta ha hb hc hA hha hμ).2.2
  have hp_fg : IsProbabilityMeasure
      (volume.withDensity
        (fun x ↦ ENNReal.ofReal (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x))) := by
    have hfg := isProbabilityMeasure_forwardGainMeasure h0 h1 hbeta ha hb hc hA hha hμ
    rw [forwardGainMeasure_def,
      show forwardGainPDF alpha beta a b c A0 h_a mu_s =
        fun x ↦ ENNReal.ofReal (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x) from
        funext (forwardGainPDF_eq_ofReal alpha beta a b c A0 h_a mu_s)] at hfg
    exact hfg
  have hp_prod : IsProbabilityMeasure
      (((volume.withDensity
          (fun x ↦ ENNReal.ofReal (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x))).prod
        (volume.withDensity
          (fun y ↦ ENNReal.ofReal (forwardGainPDFReal alpha beta a b c A0 h_a mu_s y)))).map
          (fun p : ℝ × ℝ ↦ p.1 * p.2)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_mul.aemeasurable).mpr inferInstance
  rw [hmap] at hp_prod
  have huniv := hp_prod.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
      (ae_of_all _ (compositeGainPDFReal_nonneg alpha beta a b c A0 h_a mu_s))] at huniv
  exact ENNReal.ofReal_eq_one.1 huniv

/-- For valid positive parameters, `compositeGainMeasure` is a probability measure. -/
theorem isProbabilityMeasure_compositeGainMeasure {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    IsProbabilityMeasure (compositeGainMeasure alpha beta a b c A0 h_a mu_s) := by
  refine ⟨?_⟩
  rw [compositeGainMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [compositeGainPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
      (ae_of_all _ (compositeGainPDFReal_nonneg alpha beta a b c A0 h_a mu_s)),
    integral_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ, ENNReal.ofReal_one]

/-- Composite channel gain law: if `H_1` and `H_2` are independent and identically distributed
according to `forwardGainMeasure`, then `h = compositeGain H_1 H_2` has law
`compositeGainMeasure`. -/
theorem compositeGain_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    HasLaw (fun ω ↦ compositeGain (H_1 ω) (H_2 ω))
      (compositeGainMeasure alpha beta a b c A0 h_a mu_s) P := by
  rw [forwardGainMeasure_def,
    show forwardGainPDF alpha beta a b c A0 h_a mu_s =
      fun x ↦ ENNReal.ofReal (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x) from
      funext (forwardGainPDF_eq_ofReal alpha beta a b c A0 h_a mu_s)] at hH1 hH2
  have hmin_pos : 0 < min 1 (min (mu_s ^ 2) (a * c)) :=
    lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))
  have hh_m1 : MellinConvergent
      (fun x : ℝ ↦ (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ)) 1 :=
    (hasMellin_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ
      (by rw [Complex.one_re]; linarith)).1
  have heq : ∀ y : ℝ,
      mellin (fun x : ℝ ↦ (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ))
        (1 + (y : ℂ) * Complex.I) =
      mellin (fun x : ℝ ↦ (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ))
        (1 + (y : ℂ) * Complex.I) *
        mellin (fun x : ℝ ↦ (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ))
          (1 + (y : ℂ) * Complex.I) := by
    intro y
    have hs : 1 - min 1 (min (mu_s ^ 2) (a * c)) < (1 + (y : ℂ) * Complex.I).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      linarith
    rw [mellin_compositeGainPDFReal_eq_sq h0 h1 hbeta ha hb hc hA hha hμ hs, sq]
  have hlaw := hasLaw_mul_withDensity_of_mellin_eq
    (measurable_forwardGainPDFReal alpha beta a b c A0 h_a mu_s)
    (measurable_forwardGainPDFReal alpha beta a b c A0 h_a mu_s)
    (measurable_compositeGainPDFReal alpha beta a b c A0 h_a mu_s)
    (forwardGainPDFReal_nonneg alpha beta a b c A0 h_a mu_s)
    (forwardGainPDFReal_nonneg alpha beta a b c A0 h_a mu_s)
    (fun _ hx ↦ forwardGainPDFReal_of_nonpos hx)
    (fun _ hx ↦ forwardGainPDFReal_of_nonpos hx)
    (fun _ hx ↦ compositeGainPDFReal_of_nonpos hx)
    (integrable_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
    (integrable_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
    (continuousOn_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
    hh_m1 heq hH1 hH2 hIndep
  rw [compositeGainMeasure_def,
    show compositeGainPDF alpha beta a b c A0 h_a mu_s =
      fun x ↦ ENNReal.ofReal (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x) from
      funext (compositeGainPDF_eq_ofReal alpha beta a b c A0 h_a mu_s)]
  simpa only [compositeGain_apply] using hlaw

/-- Composite channel gain `h = h_1 h_2` admits a Lebesgue PDF under `P`. -/
theorem compositeGain_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    HasPDF (fun ω ↦ compositeGain (H_1 ω) (H_2 ω)) P volume := by
  have hlaw := compositeGain_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hH1 hH2 hIndep
  rw [compositeGainMeasure_def,
    show compositeGainPDF alpha beta a b c A0 h_a mu_s =
      fun x ↦ ENNReal.ofReal (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x) from
      funext (compositeGainPDF_eq_ofReal alpha beta a b c A0 h_a mu_s)] at hlaw
  exact hasPDF_of_hasLaw_withDensity_ofReal
    (measurable_compositeGainPDFReal alpha beta a b c A0 h_a mu_s) hlaw

/-- Lebesgue-a.e. PDF identification for `h = h_1 h_2`. -/
theorem compositeGain_pdf_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    pdf (fun ω ↦ compositeGain (H_1 ω) (H_2 ω)) P volume =ᵐ[volume]
      compositeGainPDF alpha beta a b c A0 h_a mu_s := by
  have hlaw := compositeGain_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hH1 hH2 hIndep
  rw [compositeGainMeasure_def,
    show compositeGainPDF alpha beta a b c A0 h_a mu_s =
      fun x ↦ ENNReal.ofReal (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x) from
      funext (compositeGainPDF_eq_ofReal alpha beta a b c A0 h_a mu_s)] at hlaw
  simpa only [← compositeGainPDF_eq_ofReal] using
    pdf_eq_of_hasLaw_withDensity_ofReal
      (measurable_compositeGainPDFReal alpha beta a b c A0 h_a mu_s) hlaw

end CompositeLaw

end Papers.arxiv_2511_09680

end
