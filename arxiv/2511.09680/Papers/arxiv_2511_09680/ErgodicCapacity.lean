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
public import Papers.arxiv_2511_09680.CompositeChannel
public import Papers.arxiv_2511_09680.FoxHBridge
public import Papers.arxiv_2511_09680.MellinDensityBridge
public import Papers.arxiv_2511_09680.ReturnSNR
public import Papers.arxiv_2511_09680.SingleLinkChannel
public import Papers.arxiv_2511_09680.SystemModel

import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ergodic Capacity for Underwater SLIPT

Formalizes Section III.G (`DefC`, Eq. (29)), Corollary 3.3 (repaired Eq. (28)
`\label{capacitygammau}`), and Appendix D (`\label{app:proof_C_gammau}`) of
*SLIPT for Underwater IoT: System Modeling and Performance Analysis* (`arXiv:2511.09680`).

## Main declarations

* `Papers.«arxiv-2511.09680».ergodicCapacityIntegral` (`ergodicCapacityIntegral_def`,
  `ergodicCapacityIntegral_apply`, `ergodicCapacityIntegral_nonneg`): ergodic capacity integral
  `\overline{C} = \int_0^\infty \ln(1 + \gamma) f_\gamma(\gamma)\, d\gamma` (Eq. (29)).
* `Papers.«arxiv-2511.09680».returnSNRCapacity` (`returnSNRCapacity_def`,
  `returnSNRCapacity_of_pos`, `returnSNRCapacity_of_not_valid`,
  `returnSNRCapacity_eq_at_contour`, `returnSNRCapacity_nonneg`, `returnSNRCapacity_pos`):
  repaired closed-form ergodic capacity formula (Eq. (28)) with open-strip validity on `Ioo (-1) 0`
  and contour invariance.
* `Papers.«arxiv-2511.09680».isComplexFoxHOpenStrip_foxH_two_four_four_zero_scaled`,
  `Papers.«arxiv-2511.09680».isComplexFoxHOpenStrip_capacity_term1`,
  `Papers.«arxiv-2511.09680».isComplexFoxHOpenStrip_capacity_term2`, and
  `Papers.«arxiv-2511.09680».isComplexFoxHOpenStrip_capacity_term3`: open-strip validity
  theorems for the scaled `(2, 4; 4, 0)` kernel and the three Eq. (28) capacity kernels.
* `Papers.«arxiv-2511.09680».integrableOn_log_one_add_mul_returnSNRPDFReal` and
  `Papers.«arxiv-2511.09680».ergodicCapacityIntegral_returnSNRPDFReal`: exact Mellin--Barnes
  evaluation of the capacity integral against `returnSNRPDFReal`.
* `Papers.«arxiv-2511.09680».integrable_log_one_add_returnSNR`,
  `Papers.«arxiv-2511.09680».integral_ergodicCapacity`,
  `Papers.«arxiv-2511.09680».instantaneousSNR_integrable_log_one_add`, and
  `Papers.«arxiv-2511.09680».instantaneousSNR_integral_ergodicCapacity`: closed-form ergodic
  capacity `\mathbb{E}[\ln(1 + \gamma_u)] = returnSNRCapacity` under `H_1, H_2` i.i.d.
  `forwardGainMeasure`.

## Source correspondence

* `FSO_HAP_IRS.tex`: Section III.G (`DefC` Eq. (29)), Corollary 3.3 (`\label{corollary33}`,
  Eq. (28) `\label{capacitygammau}`), and Appendix D (`\label{app:proof_C_gammau}`).

## Formalization notes

In tagged Eq. (28) (`FSO_HAP_IRS.tex:786-791`), the third term prints
`H_{6,1}^{4,6}` with 4 upper and 6 lower parameter pairs, violating `m ≤ q` (`4 ≤ 1`) and swapping
`(m, n)` / `(p, q)`; `returnSNRCapacity` uses the valid repaired order `H_{4,6}^{6,1}` matching
Appendix D.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09680

open MeasureTheory ProbabilityTheory Real Set
open scoped Topology Interval

/-! ### 1. Ergodic Capacity Integral and Repaired Eq. (28) Formula -/

section CapacityDefinitions

/-- Ergodic capacity integral
`\overline{C} = \int_0^\infty \ln(1 + \gamma) f_\gamma(\gamma)\, d\gamma`
(Section III.G, Eq. (29) `\label{DefC}`). -/
def ergodicCapacityIntegral (f : ℝ → ℝ) : ℝ :=
  ∫ gamma in Ioi (0 : ℝ), Real.log (1 + gamma) * f gamma

theorem ergodicCapacityIntegral_def :
    ergodicCapacityIntegral =
      fun f : ℝ → ℝ ↦ ∫ gamma in Ioi (0 : ℝ), Real.log (1 + gamma) * f gamma := by
  rfl

@[simp]
theorem ergodicCapacityIntegral_apply (f : ℝ → ℝ) :
    ergodicCapacityIntegral f =
      ∫ gamma in Ioi (0 : ℝ), Real.log (1 + gamma) * f gamma := by
  rfl

/-- Nonnegativity of `ergodicCapacityIntegral` for densities nonnegative on `(0, ∞)`. -/
theorem ergodicCapacityIntegral_nonneg {f : ℝ → ℝ}
    (hf : ∀ gamma ∈ Ioi (0 : ℝ), 0 ≤ f gamma) :
    0 ≤ ergodicCapacityIntegral f := by
  rw [ergodicCapacityIntegral_apply]
  refine setIntegral_nonneg measurableSet_Ioi fun gamma (hγ : 0 < gamma) ↦ ?_
  exact mul_nonneg (Real.log_nonneg (by linarith)) (hf gamma hγ)

/-- Closed-form ergodic capacity `\overline{C}` of the return-link SNR `\gamma_u`
(repaired Corollary 3.3 / Eq. (28) `\label{capacitygammau}` fixing `H_{6,1}^{4,6} → H_{4,6}^{6,1}`
in Term 3), evaluated along the vertical contour `κ = -1 / 2` and defaulting to `0` outside the
valid positive parameter domain. -/
def returnSNRCapacity (alpha beta a b c A0 h_a mu_s gammaBar : ℝ) : ℝ :=
  if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar then
    let κ : ℝ := -1 / 2
    (alpha * mu_s ^ 2) ^ 2 *
      (Complex.meijerG 3 5 5 1
        ![0, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
        ![((mu_s ^ 2 : ℝ) : ℂ), 1, ((mu_s ^ 2 : ℝ) : ℂ), 0, 0]
        κ ((gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
    2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2) *
      (Complex.foxH 3 5 5 1
        ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (0, 1), (0, 1)]
        κ (((beta * b * gammaBar)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re +
    ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c ^ 3 *
      (Complex.foxH 4 6 6 1
        ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (1, 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((a : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
          (0, 1 / c), (0, 1)]
        κ ((gammaBar⁻¹ / (A0 * h_a * b) ^ 2 : ℝ) : ℂ)).re
  else 0

theorem returnSNRCapacity_def (alpha beta a b c A0 h_a mu_s gammaBar : ℝ) :
    returnSNRCapacity alpha beta a b c A0 h_a mu_s gammaBar =
      if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
          0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar then
        let κ : ℝ := -1 / 2
        (alpha * mu_s ^ 2) ^ 2 *
          (Complex.meijerG 3 5 5 1
            ![0, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
            ![((mu_s ^ 2 : ℝ) : ℂ), 1, ((mu_s ^ 2 : ℝ) : ℂ), 0, 0]
            κ ((gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
        2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2) *
          (Complex.foxH 3 5 5 1
            ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
              (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
            ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
              (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (0, 1), (0, 1)]
            κ (((beta * b * gammaBar)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re +
        ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c ^ 3 *
          (Complex.foxH 4 6 6 1
            ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
              (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (1, 1 / c)]
            ![(((a : ℝ) : ℂ), 1 / c), (((a : ℝ) : ℂ), 1 / c),
              (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
              (0, 1 / c), (0, 1)]
            κ ((gammaBar⁻¹ / (A0 * h_a * b) ^ 2 : ℝ) : ℂ)).re
      else 0 := by
  rfl

@[simp]
theorem returnSNRCapacity_of_pos
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar) :
    returnSNRCapacity alpha beta a b c A0 h_a mu_s gammaBar =
      (alpha * mu_s ^ 2) ^ 2 *
        (Complex.meijerG 3 5 5 1
          ![0, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
          ![((mu_s ^ 2 : ℝ) : ℂ), 1, ((mu_s ^ 2 : ℝ) : ℂ), 0, 0]
          (-1 / 2) ((gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
      2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2) *
        (Complex.foxH 3 5 5 1
          ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
            (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
          ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
            (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (0, 1), (0, 1)]
          (-1 / 2) (((beta * b * gammaBar)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re +
      ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c ^ 3 *
        (Complex.foxH 4 6 6 1
          ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
            (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (1, 1 / c)]
          ![(((a : ℝ) : ℂ), 1 / c), (((a : ℝ) : ℂ), 1 / c),
            (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
            (0, 1 / c), (0, 1)]
          (-1 / 2) ((gammaBar⁻¹ / (A0 * h_a * b) ^ 2 : ℝ) : ℂ)).re := by
  rw [returnSNRCapacity_def]
  split_ifs with hp
  · rfl
  · exact (hp ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hγb⟩).elim

@[simp]
theorem returnSNRCapacity_of_not_valid
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (hinv : ¬ (0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar)) :
    returnSNRCapacity alpha beta a b c A0 h_a mu_s gammaBar = 0 := by
  rw [returnSNRCapacity_def, ite_eq_right_iff.mpr fun hp ↦ absurd hp hinv]

end CapacityDefinitions

/-! ### 2. Open-Strip Validity and Contour Independence on `(-1, 0)` -/

section OpenStripsAndContour

/-- Open-strip validity on `Ioo c₁ (min (mu_s ^ 2) (a * c))` for the `1 / c`-scaled
`H_{2,4}^{4,0}` kernel appearing in Term 3 after `Complex.foxH_rpow_arg`. -/
theorem isComplexFoxHOpenStrip_foxH_two_four_four_zero_scaled
    {a c mu_s c₁ : ℝ} (hc : 0 < c) (hc₁ : c₁ < min (mu_s ^ 2) (a * c)) :
    IsComplexFoxHOpenStrip 2 4 4 0
      (fun i ↦ ((![((mu_s ^ 2 / c + 1 : ℝ) : ℂ),
        ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, 1 / c))
      (fun j ↦ ((![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ),
        ((mu_s ^ 2 / c : ℝ) : ℂ)] : Fin 4 → ℂ) j, 1 / c))
      c₁ (min (mu_s ^ 2) (a * c)) := by
  rw [isComplexFoxHOpenStrip_iff]
  refine ⟨hc₁, by decide, by decide,
    fun i ↦ by fin_cases i <;> exact one_div_pos.mpr hc,
    fun j ↦ by fin_cases j <;> exact one_div_pos.mpr hc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Hypergeometric.foxHConvergenceCoeff_def,
      show Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < 0) = ∅ by decide,
      show Finset.univ.filter (fun i : Fin 2 ↦ 0 ≤ (i : ℕ)) = Finset.univ by decide,
      show Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 4) = Finset.univ by decide,
      show Finset.univ.filter (fun j : Fin 4 ↦ 4 ≤ (j : ℕ)) = ∅ by decide]
    simp only [Finset.sum_empty, Fin.sum_univ_succ, Fin.sum_univ_zero, one_div]
    have hpos : 0 < c⁻¹ := inv_pos.mpr hc
    linarith
  · intro j _
    have hle_a : c⁻¹ * min (mu_s ^ 2) (a * c) ≤ a := by
      have hle := mul_le_mul_of_nonneg_left (min_le_right (mu_s ^ 2) (a * c)) (inv_nonneg.mpr hc.le)
      have heq : c⁻¹ * (a * c) = a := by field_simp [hc.ne']
      linarith
    have hle_μ : c⁻¹ * min (mu_s ^ 2) (a * c) ≤ mu_s ^ 2 / c := by
      have hle := mul_le_mul_of_nonneg_left (min_le_left (mu_s ^ 2) (a * c)) (inv_nonneg.mpr hc.le)
      have heq : c⁻¹ * mu_s ^ 2 = mu_s ^ 2 / c := by rw [div_eq_inv_mul]
      linarith
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Complex.ofReal_re, one_div,
        sub_nonneg]
      exact hle_a
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Complex.ofReal_re, one_div, sub_nonneg]
      exact hle_μ
    · simp only [Fin.reduceFinMk, Matrix.cons_val, Complex.ofReal_re, one_div, sub_nonneg]
      exact hle_a
    · simp only [Fin.reduceFinMk, Matrix.cons_val, Complex.ofReal_re, one_div, sub_nonneg]
      exact hle_μ
  · intro i hi
    fin_cases i <;> simp at hi
  · intro j hj
    fin_cases j <;> simp at hj
  · intro i _
    have hle : c⁻¹ * min (mu_s ^ 2) (a * c) ≤ mu_s ^ 2 / c := by
      have hle := mul_le_mul_of_nonneg_left (min_le_left (mu_s ^ 2) (a * c)) (inv_nonneg.mpr hc.le)
      have heq : c⁻¹ * mu_s ^ 2 = mu_s ^ 2 / c := by rw [div_eq_inv_mul]
      linarith
    fin_cases i <;> simp [-Complex.ofReal_pow] <;> linarith

/-- Open-strip validity on `Ioo (-1) 0` for the Term 1 Meijer-$G$ kernel `G_{3,5}^{5,1}` in
Eq. (28). -/
theorem isComplexFoxHOpenStrip_capacity_term1 {mu_s : ℝ} :
    IsComplexFoxHOpenStrip 3 5 5 1
      (fun i ↦ ((![0, ((mu_s ^ 2 + 1 : ℝ) : ℂ),
        ((mu_s ^ 2 + 1 : ℝ) : ℂ)] : Fin 3 → ℂ) i, (1 : ℝ)))
      (fun j ↦ ((![((mu_s ^ 2 : ℝ) : ℂ), 1, ((mu_s ^ 2 : ℝ) : ℂ), 0, 0] : Fin 5 → ℂ) j,
        (1 : ℝ)))
      (-1) 0 := by
  rw [isComplexFoxHOpenStrip_iff]
  refine ⟨by norm_num, by decide, by decide,
    fun i ↦ by fin_cases i <;> exact zero_lt_one,
    fun j ↦ by fin_cases j <;> exact zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Hypergeometric.foxHConvergenceCoeff_def,
      show Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) < 1) = {0} by decide,
      show Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ (i : ℕ)) = {1, 2} by decide,
      show Finset.univ.filter (fun j : Fin 5 ↦ (j : ℕ) < 5) = Finset.univ by decide,
      show Finset.univ.filter (fun j : Fin 5 ↦ 5 ≤ (j : ℕ)) = ∅ by decide]
    simp
    norm_num
  · intro j _
    fin_cases j
    · simpa [-Complex.ofReal_pow] using sq_nonneg mu_s
    · simp
    · simpa [-Complex.ofReal_pow] using sq_nonneg mu_s
    · simp
    · simp
  · intro i hi
    fin_cases i <;> simp at hi ⊢
  · intro j hj
    fin_cases j <;> simp at hj
  · intro i hi
    fin_cases i
    · simp at hi
    · simpa [-Complex.ofReal_pow] using (add_pos_of_nonneg_of_pos (sq_nonneg mu_s) zero_lt_one).le
    · simpa [-Complex.ofReal_pow] using (add_pos_of_nonneg_of_pos (sq_nonneg mu_s) zero_lt_one).le

/-- Open-strip validity on `Ioo (-1) 0` for the Term 2 Fox-$H$ kernel `H_{3,5}^{5,1}` in
Eq. (28). -/
theorem isComplexFoxHOpenStrip_capacity_term2 {a c mu_s : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    IsComplexFoxHOpenStrip 3 5 5 1
      ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
        (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
      ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
        (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (0, 1), (0, 1)]
      (-1) 0 := by
  rw [isComplexFoxHOpenStrip_iff]
  refine ⟨by norm_num, by decide, by decide,
    fun i ↦ by fin_cases i <;> first | exact zero_lt_one | exact one_div_pos.mpr hc,
    fun j ↦ by fin_cases j <;> first | exact one_div_pos.mpr hc | exact zero_lt_one,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Hypergeometric.foxHConvergenceCoeff_def,
      show Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) < 1) = {0} by decide,
      show Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ (i : ℕ)) = {1, 2} by decide,
      show Finset.univ.filter (fun j : Fin 5 ↦ (j : ℕ) < 5) = Finset.univ by decide,
      show Finset.univ.filter (fun j : Fin 5 ↦ 5 ≤ (j : ℕ)) = ∅ by decide]
    simp only [Finset.sum_empty, Finset.sum_singleton,
      Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, one_div]
    have hpos : 0 < c⁻¹ := inv_pos.mpr hc
    linarith
  · intro j _
    fin_cases j
    · simpa using ha.le
    · simpa [-Complex.ofReal_pow] using div_nonneg (sq_nonneg mu_s) hc.le
    · simpa [-Complex.ofReal_pow] using div_nonneg (sq_nonneg mu_s) hc.le
    · simp
    · simp
  · intro i hi
    fin_cases i <;> simp at hi ⊢
  · intro j hj
    fin_cases j <;> simp at hj
  · intro i hi
    fin_cases i
    · simp at hi
    · simpa [-Complex.ofReal_pow] using
        (add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg mu_s) hc.le) zero_lt_one).le
    · simpa [-Complex.ofReal_pow] using
        (add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg mu_s) hc.le) zero_lt_one).le

/-- Open-strip validity on `Ioo (-1) 0` for the repaired Term 3 Fox-$H$ kernel `H_{4,6}^{6,1}` in
Eq. (28). -/
theorem isComplexFoxHOpenStrip_capacity_term3 {a c mu_s : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    IsComplexFoxHOpenStrip 4 6 6 1
      ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
        (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (1, 1 / c)]
      ![(((a : ℝ) : ℂ), 1 / c), (((a : ℝ) : ℂ), 1 / c),
        (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
        (0, 1 / c), (0, 1)]
      (-1) 0 := by
  rw [isComplexFoxHOpenStrip_iff]
  refine ⟨by norm_num, by decide, by decide,
    fun i ↦ by fin_cases i <;> first | exact zero_lt_one | exact one_div_pos.mpr hc,
    fun j ↦ by fin_cases j <;> first | exact one_div_pos.mpr hc | exact zero_lt_one,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Hypergeometric.foxHConvergenceCoeff_def,
      show Finset.univ.filter (fun i : Fin 4 ↦ (i : ℕ) < 1) = {0} by decide,
      show Finset.univ.filter (fun i : Fin 4 ↦ 1 ≤ (i : ℕ)) = {1, 2, 3} by decide,
      show Finset.univ.filter (fun j : Fin 6 ↦ (j : ℕ) < 6) = Finset.univ by decide,
      show Finset.univ.filter (fun j : Fin 6 ↦ 6 ≤ (j : ℕ)) = ∅ by decide]
    simp only [Finset.sum_empty, Finset.sum_singleton,
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.head_cons,
      Matrix.tail_cons, one_div]
    have hpos : 0 < c⁻¹ := inv_pos.mpr hc
    linarith
  · intro j _
    fin_cases j
    · simpa using ha.le
    · simpa using ha.le
    · simpa [-Complex.ofReal_pow] using div_nonneg (sq_nonneg mu_s) hc.le
    · simpa [-Complex.ofReal_pow] using div_nonneg (sq_nonneg mu_s) hc.le
    · simp
    · simp
  · intro i hi
    fin_cases i <;> simp at hi ⊢
  · intro j hj
    fin_cases j <;> simp at hj
  · intro i hi
    fin_cases i
    · simp at hi
    · simpa [-Complex.ofReal_pow] using
        (add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg mu_s) hc.le) zero_lt_one).le
    · simpa [-Complex.ofReal_pow] using
        (add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg mu_s) hc.le) zero_lt_one).le
    · simp

/-- Contour independence of `returnSNRCapacity`: any vertical contour `κ ∈ Ioo (-1) 0` yields the
exact same closed-form capacity value as `κ = -1 / 2`. -/
theorem returnSNRCapacity_eq_at_contour
    {alpha beta a b c A0 h_a mu_s gammaBar κ : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hκ : κ ∈ Ioo (-1 : ℝ) 0) :
    returnSNRCapacity alpha beta a b c A0 h_a mu_s gammaBar =
      (alpha * mu_s ^ 2) ^ 2 *
        (Complex.meijerG 3 5 5 1
          ![0, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
          ![((mu_s ^ 2 : ℝ) : ℂ), 1, ((mu_s ^ 2 : ℝ) : ℂ), 0, 0]
          κ ((gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
      2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2) *
        (Complex.foxH 3 5 5 1
          ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
            (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
          ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
            (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (0, 1), (0, 1)]
          κ (((beta * b * gammaBar)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re +
      ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c ^ 3 *
        (Complex.foxH 4 6 6 1
          ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
            (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (1, 1 / c)]
          ![(((a : ℝ) : ℂ), 1 / c), (((a : ℝ) : ℂ), 1 / c),
            (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
            (0, 1 / c), (0, 1)]
          κ ((gammaBar⁻¹ / (A0 * h_a * b) ^ 2 : ℝ) : ℂ)).re := by
  have hκ0 : (-1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 0 := by norm_num
  have hα₁ : 0 < gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 :=
    div_pos (inv_pos.mpr hγb) (sq_pos_of_pos (mul_pos (mul_pos hA hha) hbeta))
  have hα₂ : 0 < (beta * b * gammaBar)⁻¹ / (A0 * h_a) ^ 2 :=
    div_pos (inv_pos.mpr (mul_pos (mul_pos hbeta hb) hγb)) (sq_pos_of_pos (mul_pos hA hha))
  have hα₃ : 0 < gammaBar⁻¹ / (A0 * h_a * b) ^ 2 :=
    div_pos (inv_pos.mpr hγb) (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb))
  have heq₁ := complexMeijerG_contour_eq
    (isComplexFoxHOpenStrip_capacity_term1 (mu_s := mu_s)) hκ0 hκ hα₁
  have heq₂ := complexFoxH_contour_eq
    (isComplexFoxHOpenStrip_capacity_term2 (mu_s := mu_s) ha hc) hκ0 hκ hα₂
  have heq₃ := complexFoxH_contour_eq
    (isComplexFoxHOpenStrip_capacity_term3 (mu_s := mu_s) ha hc) hκ0 hκ hα₃
  rw [returnSNRCapacity_of_pos h0 h1 hbeta ha hb hc hA hha hμ hγb, heq₁, heq₂, heq₃]

end OpenStripsAndContour

/-! ### 3. Corollary 3.3 Evaluation and Probabilistic Ergodic Capacity -/

section Corollary33

private lemma integrableOn_log_one_add_inv_mul_complexFoxH_re {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {κ α : ℝ}
    (hα : 0 < α) (hκ : κ ∈ Ioo (-1 : ℝ) 0) (hstrip : IsComplexFoxHStrip p q m n a b κ) :
    IntegrableOn (fun γ : ℝ ↦
      Real.log (1 + γ) * (γ⁻¹ * (Complex.foxH p q m n a b κ ((α * γ : ℝ) : ℂ)).re))
      (Ioi 0) := by
  have hvi := hstrip.verticalIntegrable
  have hlog_int : IntegrableOn (fun γ : ℝ ↦ |Real.log (1 + γ)| * γ⁻¹ * γ ^ κ) (Ioi 0) := by
    have hm : IntegrableOn
        (fun γ : ℝ ↦ (γ : ℂ) ^ ((κ : ℂ) - 1) • (Real.log (1 + γ) : ℂ)) (Ioi 0) :=
      (hasMellin_log_one_add_complex (s := (κ : ℂ))
        (by simpa using hκ.1) (by simpa using hκ.2)).1
    refine IntegrableOn.congr_fun hm.norm (fun γ (hγ : 0 < γ) ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hγ,
      Complex.norm_real, Real.norm_eq_abs, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      sub_eq_add_neg, Real.rpow_add hγ, Real.rpow_neg_one]
    ring
  have hfox_cont : ContinuousOn
      (fun γ : ℝ ↦ (Complex.foxH p q m n a b κ ((α * γ : ℝ) : ℂ)).re) (Ioi 0) := by
    have harg : ContinuousOn (fun γ : ℝ ↦ α * γ) (Ioi 0) := continuousOn_const.mul continuousOn_id
    have hmaps : MapsTo (fun γ : ℝ ↦ α * γ) (Ioi 0) (Ioi 0) := fun _ hγ ↦ mul_pos hα hγ
    exact Complex.continuous_re.comp_continuousOn
      ((continuousOn_complexFoxH hstrip).comp harg hmaps)
  have hpre_cont : ContinuousOn (fun γ : ℝ ↦ Real.log (1 + γ) * γ⁻¹) (Ioi 0) := by
    intro γ (hγ : 0 < γ)
    have hlog : ContinuousAt (fun u : ℝ ↦ Real.log (1 + u)) γ :=
      (Real.continuousAt_log (by linarith)).comp (by fun_prop)
    exact (hlog.mul (continuousAt_inv₀ hγ.ne')).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun γ : ℝ ↦
      Real.log (1 + γ) * (γ⁻¹ * (Complex.foxH p q m n a b κ ((α * γ : ℝ) : ℂ)).re))
      (volume.restrict (Ioi 0)) := by
    refine ((hpre_cont.mul hfox_cont).aestronglyMeasurable measurableSet_Ioi).congr ?_
    filter_upwards with γ
    simp only [Pi.mul_apply]
    ring
  let K : ℝ := (2 * Real.pi)⁻¹ *
    (∫ t : ℝ, ‖Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I)‖) * α ^ κ
  refine (hlog_int.const_mul K).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
  have hαγ : 0 < α * γ := mul_pos hα hγ
  have hker_norm : ∀ t : ℝ,
      ‖Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I) *
          ((α * γ : ℝ) : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I)‖ =
        ‖Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I)‖ *
          (α ^ κ * γ ^ κ) := fun t ↦ by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hαγ]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    rw [Real.mul_rpow hα.le hγ.le]
  have hfox_bound : ‖Complex.foxH p q m n a b κ ((α * γ : ℝ) : ℂ)‖ ≤ K * γ ^ κ := by
    rw [Complex.foxH_def, norm_mul]
    have hpi : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    rw [hpi]
    calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, Complex.mellinBarnesKernel p q m n a b
            ((κ : ℂ) + (t : ℂ) * Complex.I) *
          ((α * γ : ℝ) : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖Complex.mellinBarnesKernel p q m n a b
            ((κ : ℂ) + (t : ℂ) * Complex.I) *
          ((α * γ : ℝ) : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I)‖ := by
          gcongr
          exact norm_integral_le_integral_norm _
      _ = (2 * Real.pi)⁻¹ * ∫ t : ℝ,
            ‖Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I)‖ *
              (α ^ κ * γ ^ κ) := by
          congr 1
          exact integral_congr_ae (.of_forall hker_norm)
      _ = K * γ ^ κ := by
          rw [integral_mul_const]
          dsimp only [K]
          ring
  have hre_bound : |(Complex.foxH p q m n a b κ ((α * γ : ℝ) : ℂ)).re| ≤ K * γ ^ κ :=
    (Complex.abs_re_le_norm _).trans hfox_bound
  have hpre_nn : 0 ≤ |Real.log (1 + γ)| * γ⁻¹ := mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hγ.le)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hγ)]
  calc |Real.log (1 + γ)| * (γ⁻¹ * |(Complex.foxH p q m n a b κ ((α * γ : ℝ) : ℂ)).re|)
      = (|Real.log (1 + γ)| * γ⁻¹) * |(Complex.foxH p q m n a b κ ((α * γ : ℝ) : ℂ)).re| := by
        ring
    _ ≤ (|Real.log (1 + γ)| * γ⁻¹) * (K * γ ^ κ) := mul_le_mul_of_nonneg_left hre_bound hpre_nn
    _ = K * (|Real.log (1 + γ)| * γ⁻¹ * γ ^ κ) := by ring

private lemma integral_Ioi_log_one_add_inv_mul_complexFoxH_re
    {p q m n p' q' m' n' : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ}
    {a' : Fin p' → ℂ × ℝ} {b' : Fin q' → ℂ × ℝ}
    {κ α scale : ℝ}
    (ha : ∀ i, (a i).1.im = 0) (hb : ∀ j, (b j).1.im = 0)
    (hα : 0 < α) (hκ : κ ∈ Ioo (-1 : ℝ) 0) (hstrip : IsComplexFoxHStrip p q m n a b κ)
    (hker : ∀ t : ℝ,
      Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I) *
        (-(Complex.Gamma ((κ : ℂ) + (t : ℂ) * Complex.I) *
          Complex.Gamma (-((κ : ℂ) + (t : ℂ) * Complex.I)))) =
      (scale : ℂ) *
        Complex.mellinBarnesKernel p' q' m' n' a' b' ((κ : ℂ) + (t : ℂ) * Complex.I)) :
    (∫ γ in Ioi (0 : ℝ),
        Real.log (1 + γ) * (γ⁻¹ * (Complex.foxH p q m n a b κ ((α * γ : ℝ) : ℂ)).re)) =
      scale * (Complex.foxH p' q' m' n' a' b' κ (α : ℂ)).re := by
  have hI := integral_Ioi_log_one_add_mul_complexFoxH hα hκ hstrip
  have hcongr_lhs : EqOn
      (fun γ : ℝ ↦ (Real.log (1 + γ) : ℂ) *
        ((γ : ℂ) ^ (-1 : ℂ) * Complex.foxH p q m n a b κ ((α * γ : ℝ) : ℂ)))
      (fun γ : ℝ ↦ ((Real.log (1 + γ) *
        (γ⁻¹ * (Complex.foxH p q m n a b κ ((α * γ : ℝ) : ℂ)).re) : ℝ) : ℂ))
      (Ioi 0) := by
    intro γ (hγ : 0 < γ)
    dsimp only
    have hre := complexFoxH_re_ofReal (m := m) (n := n) ha hb κ (mul_pos hα hγ)
    rw [Complex.cpow_neg_one, ← Complex.ofReal_inv]
    nth_rw 1 [← hre]
    push_cast
    ring
  have hcongr_rhs :
      (∫ t : ℝ,
        Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I) *
          (α : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I) *
          (-(Complex.Gamma ((κ : ℂ) + (t : ℂ) * Complex.I) *
            Complex.Gamma (-((κ : ℂ) + (t : ℂ) * Complex.I))))) =
      (scale : ℂ) * ∫ t : ℝ,
        Complex.mellinBarnesKernel p' q' m' n' a' b' ((κ : ℂ) + (t : ℂ) * Complex.I) *
          (α : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    calc Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I) *
          (α : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I) *
          (-(Complex.Gamma ((κ : ℂ) + (t : ℂ) * Complex.I) *
            Complex.Gamma (-((κ : ℂ) + (t : ℂ) * Complex.I))))
        = (Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I) *
            (-(Complex.Gamma ((κ : ℂ) + (t : ℂ) * Complex.I) *
              Complex.Gamma (-((κ : ℂ) + (t : ℂ) * Complex.I))))) *
            (α : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I) := by ring
      _ = (scale : ℂ) *
            (Complex.mellinBarnesKernel p' q' m' n' a' b' ((κ : ℂ) + (t : ℂ) * Complex.I) *
              (α : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I)) := by
            rw [hker t]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_lhs, Complex.integral_ofReal_set,
    hcongr_rhs, mul_left_comm, ← Complex.foxH_def] at hI
  have hIre := congrArg Complex.re hI
  rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at hIre

private lemma capacity_term1_kernel_eq (mu_s t : ℝ) :
    Complex.mellinBarnesKernel 2 4 4 0
        (fun i ↦ ((![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, 1))
        (fun j ↦ ((![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ),
          ((mu_s ^ 2 : ℝ) : ℂ)] : Fin 4 → ℂ) j, 1))
        (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      (-(Complex.Gamma (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        Complex.Gamma (-(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) =
    ((1 : ℝ) : ℂ) * Complex.mellinBarnesKernel 3 5 5 1
        (fun i ↦ ((![0, ((mu_s ^ 2 + 1 : ℝ) : ℂ),
          ((mu_s ^ 2 + 1 : ℝ) : ℂ)] : Fin 3 → ℂ) i, 1))
        (fun j ↦ ((![((mu_s ^ 2 : ℝ) : ℂ), 1, ((mu_s ^ 2 : ℝ) : ℂ), 0, 0] : Fin 5 → ℂ) j, 1))
        (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  let z : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  change Complex.mellinBarnesKernel 2 4 4 0 _ _ z *
      (-(Complex.Gamma z * Complex.Gamma (-z))) =
    ((1 : ℝ) : ℂ) * Complex.mellinBarnesKernel 3 5 5 1 _ _ z
  have hG_ne : Complex.Gamma (1 - z) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [z]; norm_num)
  rw [neg_gamma_mul_gamma_neg, Complex.mellinBarnesKernel_def, Complex.mellinBarnesKernel_def,
    show Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 4) = Finset.univ by decide,
    show Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < 0) = ∅ by decide,
    show Finset.univ.filter (fun j : Fin 4 ↦ 4 ≤ (j : ℕ)) = ∅ by decide,
    show Finset.univ.filter (fun i : Fin 2 ↦ 0 ≤ (i : ℕ)) = Finset.univ by decide,
    show Finset.univ.filter (fun j : Fin 5 ↦ (j : ℕ) < 5) = Finset.univ by decide,
    show Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) < 1) = {0} by decide,
    show Finset.univ.filter (fun j : Fin 5 ↦ 5 ≤ (j : ℕ)) = ∅ by decide,
    show Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ (i : ℕ)) = {1, 2} by decide]
  simp only [Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons,
    Complex.ofReal_one, one_mul, mul_one, sub_zero, zero_sub]
  field_simp [hG_ne]

private lemma capacity_term2_kernel_eq (a c mu_s t : ℝ) :
    Complex.mellinBarnesKernel 2 4 4 0
        ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
        (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      (-(Complex.Gamma (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        Complex.Gamma (-(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) =
    ((1 : ℝ) : ℂ) * Complex.mellinBarnesKernel 3 5 5 1
        ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (0, 1), (0, 1)]
        (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  let z : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  change Complex.mellinBarnesKernel 2 4 4 0 _ _ z *
      (-(Complex.Gamma z * Complex.Gamma (-z))) =
    ((1 : ℝ) : ℂ) * Complex.mellinBarnesKernel 3 5 5 1 _ _ z
  have hG_ne : Complex.Gamma (1 - z) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [z]; norm_num)
  rw [neg_gamma_mul_gamma_neg, Complex.mellinBarnesKernel_def, Complex.mellinBarnesKernel_def,
    show Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 4) = Finset.univ by decide,
    show Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < 0) = ∅ by decide,
    show Finset.univ.filter (fun j : Fin 4 ↦ 4 ≤ (j : ℕ)) = ∅ by decide,
    show Finset.univ.filter (fun i : Fin 2 ↦ 0 ≤ (i : ℕ)) = Finset.univ by decide,
    show Finset.univ.filter (fun j : Fin 5 ↦ (j : ℕ) < 5) = Finset.univ by decide,
    show Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) < 1) = {0} by decide,
    show Finset.univ.filter (fun j : Fin 5 ↦ 5 ≤ (j : ℕ)) = ∅ by decide,
    show Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ (i : ℕ)) = {1, 2} by decide]
  simp only [Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons,
    Complex.ofReal_one, one_mul, mul_one, sub_zero, zero_sub]
  field_simp [hG_ne]

private lemma capacity_term3_kernel_eq {c : ℝ} (hc : 0 < c) (a mu_s t : ℝ) :
    Complex.mellinBarnesKernel 2 4 4 0
        (fun i ↦ ((![((mu_s ^ 2 / c + 1 : ℝ) : ℂ),
          ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, 1 / c))
        (fun j ↦ ((![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ),
          ((mu_s ^ 2 / c : ℝ) : ℂ)] : Fin 4 → ℂ) j, 1 / c))
        (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      (-(Complex.Gamma (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        Complex.Gamma (-(((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) =
    ((c⁻¹ : ℝ) : ℂ) * Complex.mellinBarnesKernel 4 6 6 1
        ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (1, 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((a : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
          (0, 1 / c), (0, 1)]
        (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  let z : ℂ := ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  change Complex.mellinBarnesKernel 2 4 4 0 _ _ z *
      (-(Complex.Gamma z * Complex.Gamma (-z))) =
    ((c⁻¹ : ℝ) : ℂ) * Complex.mellinBarnesKernel 4 6 6 1 _ _ z
  have hz_re : z.re < 0 := by simp [z]; norm_num
  rw [neg_gamma_mul_gamma_neg_div_scale hc hz_re, Complex.ofReal_inv,
    Complex.mellinBarnesKernel_def, Complex.mellinBarnesKernel_def,
    show Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 4) = Finset.univ by decide,
    show Finset.univ.filter (fun i : Fin 2 ↦ (i : ℕ) < 0) = ∅ by decide,
    show Finset.univ.filter (fun j : Fin 4 ↦ 4 ≤ (j : ℕ)) = ∅ by decide,
    show Finset.univ.filter (fun i : Fin 2 ↦ 0 ≤ (i : ℕ)) = Finset.univ by decide,
    show Finset.univ.filter (fun j : Fin 6 ↦ (j : ℕ) < 6) = Finset.univ by decide,
    show Finset.univ.filter (fun i : Fin 4 ↦ (i : ℕ) < 1) = {0} by decide,
    show Finset.univ.filter (fun j : Fin 6 ↦ 6 ≤ (j : ℕ)) = ∅ by decide,
    show Finset.univ.filter (fun i : Fin 4 ↦ 1 ≤ (i : ℕ)) = {1, 2, 3} by decide]
  simp only [Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.tail_cons, Complex.ofReal_one, one_mul, mul_one, sub_zero, zero_sub]
  have hdiv : ((1 / c : ℝ) : ℂ) * z = z / (c : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, one_div, div_eq_mul_inv, mul_comm]
  rw [hdiv, neg_div]
  ring

/-- Integrability of `γ ↦ ln(1 + γ) * returnSNRPDFReal ... γ` on `(0, ∞)` for valid positive
parameters. -/
theorem integrableOn_log_one_add_mul_returnSNRPDFReal
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar) :
    IntegrableOn (fun gamma : ℝ ↦
      Real.log (1 + gamma) * returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma)
      (Ioi 0) := by
  let κ : ℝ := -1 / 2
  have hκ_mem : κ ∈ Ioo (-1 : ℝ) 0 := by norm_num [κ]
  let α₁ : ℝ := gammaBar⁻¹ / (A0 * h_a * beta) ^ 2
  let α₂ : ℝ := (beta * b * gammaBar)⁻¹ / (A0 * h_a) ^ 2
  let α₃ : ℝ := gammaBar⁻¹ / (A0 * h_a * b) ^ 2
  have hα₁ : 0 < α₁ := div_pos (inv_pos.mpr hγb) (sq_pos_of_pos (mul_pos (mul_pos hA hha) hbeta))
  have hα₂ : 0 < α₂ :=
    div_pos (inv_pos.mpr (mul_pos (mul_pos hbeta hb) hγb)) (sq_pos_of_pos (mul_pos hA hha))
  have hα₃ : 0 < α₃ := div_pos (inv_pos.mpr hγb) (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb))
  let a₁ : Fin 2 → ℂ × ℝ :=
    fun i ↦ ((![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, 1)
  let b₁ : Fin 4 → ℂ × ℝ :=
    fun j ↦ ((![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)] : Fin 4 → ℂ) j, 1)
  let a₂ : Fin 2 → ℂ × ℝ :=
    ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
  let b₂ : Fin 4 → ℂ × ℝ :=
    ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
      (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
  let a₃ : Fin 2 → ℂ × ℝ :=
    fun i ↦ ((![((mu_s ^ 2 / c + 1 : ℝ) : ℂ),
      ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, 1 / c)
  let b₃ : Fin 4 → ℂ × ℝ :=
    fun j ↦ ((![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ),
      ((mu_s ^ 2 / c : ℝ) : ℂ)] : Fin 4 → ℂ) j, 1 / c)
  have hs₁ := (isComplexFoxHOpenStrip_two_four_four_zero (nu := 1) (mu := mu_s ^ 2) (c₁ := -1)
    (by linarith [lt_min one_pos (sq_pos_of_pos hμ)])).isComplexFoxHStrip
    (c := κ) ⟨hκ_mem.1, hκ_mem.2.trans (lt_min one_pos (sq_pos_of_pos hμ))⟩
  have hs₂ := (isComplexFoxHOpenStrip_foxH_two_four_four_zero hc (c₁ := -1)
    (by linarith [lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))])).isComplexFoxHStrip
    (c := κ) ⟨hκ_mem.1, hκ_mem.2.trans (lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc)))⟩
  have hs₃ := (isComplexFoxHOpenStrip_foxH_two_four_four_zero_scaled hc (c₁ := -1)
    (by linarith [lt_min (sq_pos_of_pos hμ) (mul_pos ha hc)])).isComplexFoxHStrip
    (c := κ) ⟨hκ_mem.1, hκ_mem.2.trans (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))⟩
  have hi₁ := integrableOn_log_one_add_inv_mul_complexFoxH_re hα₁ hκ_mem hs₁
  have hi₂ := integrableOn_log_one_add_inv_mul_complexFoxH_re hα₂ hκ_mem hs₂
  have hi₃ := integrableOn_log_one_add_inv_mul_complexFoxH_re hα₃ hκ_mem hs₃
  have hsum_int : IntegrableOn (fun gamma : ℝ ↦
      ((alpha * mu_s ^ 2) ^ 2) *
        (Real.log (1 + gamma) *
          (gamma⁻¹ * (Complex.foxH 2 4 4 0 a₁ b₁ κ ((α₁ * gamma : ℝ) : ℂ)).re)) +
      (2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2)) *
        (Real.log (1 + gamma) *
          (gamma⁻¹ * (Complex.foxH 2 4 4 0 a₂ b₂ κ ((α₂ * gamma : ℝ) : ℂ)).re)) +
      (((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c ^ 2) *
        (Real.log (1 + gamma) *
          (gamma⁻¹ * (Complex.foxH 2 4 4 0 a₃ b₃ κ ((α₃ * gamma : ℝ) : ℂ)).re))) (Ioi 0) :=
    ((hi₁.const_mul _).add (hi₂.const_mul _)).add (hi₃.const_mul _)
  refine hsum_int.congr_fun (fun gamma (hγ : 0 < gamma) ↦ ?_) measurableSet_Ioi
  have hκ_sq : κ < min 1 (mu_s ^ 2) := hκ_mem.2.trans (lt_min one_pos (sq_pos_of_pos hμ))
  have hκ_all : κ < min 1 (min (mu_s ^ 2) (a * c)) :=
    hκ_mem.2.trans (lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc)))
  have hκ_sc : κ < min (mu_s ^ 2) (a * c) :=
    hκ_mem.2.trans (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))
  have hs₁_open := isComplexFoxHOpenStrip_two_four_four_zero (nu := 1) (mu := mu_s ^ 2)
    (c₁ := -1) (by linarith [lt_min one_pos (sq_pos_of_pos hμ)])
  have hs₂_open := isComplexFoxHOpenStrip_foxH_two_four_four_zero (a := a) (mu_s := mu_s) hc
    (c₁ := -1) (by linarith [lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))])
  have hs₃_open := isComplexFoxHOpenStrip_foxH_two_four_four_zero_scaled (a := a) (mu_s := mu_s)
    hc (c₁ := -1) (by linarith [lt_min (sq_pos_of_pos hμ) (mul_pos ha hc)])
  have hκc_sq : channelContour a c mu_s ∈ Ioo (-1 : ℝ) (min 1 (mu_s ^ 2)) :=
    ⟨by linarith [channelContour_pos ha hc hμ], channelContour_lt_min_one_sq ha hc hμ⟩
  have hκc_all : channelContour a c mu_s ∈ Ioo (-1 : ℝ) (min 1 (min (mu_s ^ 2) (a * c))) :=
    ⟨by linarith [channelContour_pos ha hc hμ], channelContour_lt_min_all ha hc hμ⟩
  have hκc_sc : channelContour a c mu_s ∈ Ioo (-1 : ℝ) (min (mu_s ^ 2) (a * c)) :=
    ⟨by linarith [channelContour_pos ha hc hμ],
      lt_of_lt_of_le (channelContour_lt_min_all ha hc hμ) (min_le_right _ _)⟩
  have heq₁ := complexMeijerG_contour_eq hs₁_open hκc_sq ⟨hκ_mem.1, hκ_sq⟩ (mul_pos hα₁ hγ)
  have heq₂ := complexFoxH_contour_eq hs₂_open hκc_all ⟨hκ_mem.1, hκ_all⟩ (mul_pos hα₂ hγ)
  have hrpow₃ : Complex.meijerG 2 4 4 0
      ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
      ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
      (channelContour a c mu_s / c) (((α₃ * gamma) ^ c : ℝ) : ℂ) =
      (c : ℂ)⁻¹ * Complex.foxH 2 4 4 0 a₃ b₃ κ ((α₃ * gamma : ℝ) : ℂ) := by
    rw [Complex.meijerG_def, Complex.foxH_rpow_arg (hx := mul_pos hα₃ hγ) (hk := hc)]
    congr 1
    have hck : c * (channelContour a c mu_s / c) = channelContour a c mu_s :=
      mul_div_cancel₀ _ hc.ne'
    have heq_a : (fun i : Fin 2 ↦ ((![((mu_s ^ 2 / c + 1 : ℝ) : ℂ),
        ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, (1 : ℝ) / c)) = a₃ := by
      ext i <;> rfl
    have heq_b : (fun j : Fin 4 ↦ ((![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ),
        ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)] : Fin 4 → ℂ) j, (1 : ℝ) / c)) = b₃ := by
      ext j <;> rfl
    rw [hck, heq_a, heq_b, complexFoxH_contour_eq hs₃_open hκc_sc ⟨hκ_mem.1, hκ_sc⟩
      (mul_pos hα₃ hγ)]
  have hrpow₃_re : (Complex.meijerG 2 4 4 0
      ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
      ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
      (channelContour a c mu_s / c) (((α₃ * gamma) ^ c : ℝ) : ℂ)).re =
      c⁻¹ * (Complex.foxH 2 4 4 0 a₃ b₃ κ ((α₃ * gamma : ℝ) : ℂ)).re := by
    rw [hrpow₃, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [returnSNRPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hγb hγ]
  have ha₁ : gamma * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 = α₁ * gamma := by dsimp [α₁]; ring
  have ha₂ : gamma * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 = α₂ * gamma := by
    dsimp [α₂]; field_simp [hγb.ne', hbeta.ne', hb.ne', hA.ne', hha.ne']
  have ha₃ : gamma * gammaBar⁻¹ / (A0 * h_a * b) ^ 2 = α₃ * gamma := by dsimp [α₃]; ring
  rw [ha₁, ha₂, ha₃]
  simp only [Complex.ofReal_one] at heq₁
  rw [heq₁, heq₂, hrpow₃_re, Complex.meijerG_def]
  dsimp only [a₁, b₁, a₂, b₂]
  simp only [div_eq_mul_inv]
  ring

/-- **Corollary 3.3 (Repaired Eq. (28) `\label{capacitygammau}`)**: evaluating
`ergodicCapacityIntegral` on `returnSNRPDFReal` yields `returnSNRCapacity`. -/
theorem ergodicCapacityIntegral_returnSNRPDFReal
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar) :
    ergodicCapacityIntegral (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar) =
      returnSNRCapacity alpha beta a b c A0 h_a mu_s gammaBar := by
  let κ : ℝ := -1 / 2
  have hκ_mem : κ ∈ Ioo (-1 : ℝ) 0 := by norm_num [κ]
  let α₁ : ℝ := gammaBar⁻¹ / (A0 * h_a * beta) ^ 2
  let α₂ : ℝ := (beta * b * gammaBar)⁻¹ / (A0 * h_a) ^ 2
  let α₃ : ℝ := gammaBar⁻¹ / (A0 * h_a * b) ^ 2
  have hα₁ : 0 < α₁ := div_pos (inv_pos.mpr hγb) (sq_pos_of_pos (mul_pos (mul_pos hA hha) hbeta))
  have hα₂ : 0 < α₂ :=
    div_pos (inv_pos.mpr (mul_pos (mul_pos hbeta hb) hγb)) (sq_pos_of_pos (mul_pos hA hha))
  have hα₃ : 0 < α₃ := div_pos (inv_pos.mpr hγb) (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb))
  let a₁ : Fin 2 → ℂ × ℝ :=
    fun i ↦ ((![((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, 1)
  let b₁ : Fin 4 → ℂ × ℝ :=
    fun j ↦ ((![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)] : Fin 4 → ℂ) j, 1)
  let a₂ : Fin 2 → ℂ × ℝ :=
    ![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
  let b₂ : Fin 4 → ℂ × ℝ :=
    ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
      (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c)]
  let a₃ : Fin 2 → ℂ × ℝ :=
    fun i ↦ ((![((mu_s ^ 2 / c + 1 : ℝ) : ℂ),
      ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, 1 / c)
  let b₃ : Fin 4 → ℂ × ℝ :=
    fun j ↦ ((![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ),
      ((mu_s ^ 2 / c : ℝ) : ℂ)] : Fin 4 → ℂ) j, 1 / c)
  have hs₁_open := isComplexFoxHOpenStrip_two_four_four_zero (nu := 1) (mu := mu_s ^ 2)
    (c₁ := -1) (by linarith [lt_min one_pos (sq_pos_of_pos hμ)])
  have hs₂_open := isComplexFoxHOpenStrip_foxH_two_four_four_zero (a := a) (mu_s := mu_s) hc
    (c₁ := -1) (by linarith [lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))])
  have hs₃_open := isComplexFoxHOpenStrip_foxH_two_four_four_zero_scaled (a := a) (mu_s := mu_s)
    hc (c₁ := -1) (by linarith [lt_min (sq_pos_of_pos hμ) (mul_pos ha hc)])
  have hκ_sq : κ ∈ Ioo (-1 : ℝ) (min 1 (mu_s ^ 2)) :=
    ⟨hκ_mem.1, hκ_mem.2.trans (lt_min one_pos (sq_pos_of_pos hμ))⟩
  have hκ_all : κ ∈ Ioo (-1 : ℝ) (min 1 (min (mu_s ^ 2) (a * c))) :=
    ⟨hκ_mem.1, hκ_mem.2.trans (lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc)))⟩
  have hκ_sc : κ ∈ Ioo (-1 : ℝ) (min (mu_s ^ 2) (a * c)) :=
    ⟨hκ_mem.1, hκ_mem.2.trans (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))⟩
  have hs₁ := hs₁_open.isComplexFoxHStrip hκ_sq
  have hs₂ := hs₂_open.isComplexFoxHStrip hκ_all
  have hs₃ := hs₃_open.isComplexFoxHStrip hκ_sc
  have hi₁ : IntegrableOn (fun gamma : ℝ ↦ Real.log (1 + gamma) *
      (gamma⁻¹ * (Complex.foxH 2 4 4 0 a₁ b₁ κ ((α₁ * gamma : ℝ) : ℂ)).re)) (Ioi 0) :=
    integrableOn_log_one_add_inv_mul_complexFoxH_re hα₁ hκ_mem hs₁
  have hi₂ : IntegrableOn (fun gamma : ℝ ↦ Real.log (1 + gamma) *
      (gamma⁻¹ * (Complex.foxH 2 4 4 0 a₂ b₂ κ ((α₂ * gamma : ℝ) : ℂ)).re)) (Ioi 0) :=
    integrableOn_log_one_add_inv_mul_complexFoxH_re hα₂ hκ_mem hs₂
  have hi₃ : IntegrableOn (fun gamma : ℝ ↦ Real.log (1 + gamma) *
      (gamma⁻¹ * (Complex.foxH 2 4 4 0 a₃ b₃ κ ((α₃ * gamma : ℝ) : ℂ)).re)) (Ioi 0) :=
    integrableOn_log_one_add_inv_mul_complexFoxH_re hα₃ hκ_mem hs₃
  have ht₁ := integral_Ioi_log_one_add_inv_mul_complexFoxH_re
    (p' := 3) (q' := 5) (m' := 5) (n' := 1) (a := a₁) (b := b₁)
    (a' := fun i ↦ ((![0, ((mu_s ^ 2 + 1 : ℝ) : ℂ),
      ((mu_s ^ 2 + 1 : ℝ) : ℂ)] : Fin 3 → ℂ) i, 1))
    (b' := fun j ↦ ((![((mu_s ^ 2 : ℝ) : ℂ), 1, ((mu_s ^ 2 : ℝ) : ℂ), 0, 0] : Fin 5 → ℂ) j, 1))
    (scale := 1)
    (fun i ↦ by fin_cases i <;> simp [-Complex.ofReal_pow, a₁])
    (fun j ↦ by fin_cases j <;> simp [-Complex.ofReal_pow, b₁])
    hα₁ hκ_mem hs₁ (fun t ↦ by dsimp only [κ]; exact capacity_term1_kernel_eq mu_s t)
  have ht₂ := integral_Ioi_log_one_add_inv_mul_complexFoxH_re
    (p' := 3) (q' := 5) (m' := 5) (n' := 1) (a := a₂) (b := b₂)
    (a' := ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
      (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)])
    (b' := ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
      (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (0, 1), (0, 1)])
    (scale := 1)
    (fun i ↦ by fin_cases i <;> simp [-Complex.ofReal_pow, a₂])
    (fun j ↦ by fin_cases j <;> simp [-Complex.ofReal_pow, b₂])
    hα₂ hκ_mem hs₂ (fun t ↦ by dsimp only [κ]; exact capacity_term2_kernel_eq a c mu_s t)
  have ht₃ := integral_Ioi_log_one_add_inv_mul_complexFoxH_re
    (p' := 4) (q' := 6) (m' := 6) (n' := 1) (a := a₃) (b := b₃)
    (a' := ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
      (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (1, 1 / c)])
    (b' := ![(((a : ℝ) : ℂ), 1 / c), (((a : ℝ) : ℂ), 1 / c),
      (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
      (0, 1 / c), (0, 1)])
    (scale := c⁻¹)
    (fun i ↦ by fin_cases i <;> simp [-Complex.ofReal_pow, a₃])
    (fun j ↦ by fin_cases j <;> simp [-Complex.ofReal_pow, b₃])
    hα₃ hκ_mem hs₃
    (fun t ↦ by dsimp only [κ, a₃, b₃]; exact capacity_term3_kernel_eq hc a mu_s t)
  have hcongr : EqOn
      (fun gamma : ℝ ↦
        Real.log (1 + gamma) * returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma)
      (fun gamma : ℝ ↦
        ((alpha * mu_s ^ 2) ^ 2) *
          (Real.log (1 + gamma) *
            (gamma⁻¹ * (Complex.foxH 2 4 4 0 a₁ b₁ κ ((α₁ * gamma : ℝ) : ℂ)).re)) +
        (2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2)) *
          (Real.log (1 + gamma) *
            (gamma⁻¹ * (Complex.foxH 2 4 4 0 a₂ b₂ κ ((α₂ * gamma : ℝ) : ℂ)).re)) +
        (((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c ^ 2) *
          (Real.log (1 + gamma) *
            (gamma⁻¹ * (Complex.foxH 2 4 4 0 a₃ b₃ κ ((α₃ * gamma : ℝ) : ℂ)).re)))
      (Ioi 0) := by
    intro gamma (hγ : 0 < gamma)
    dsimp only
    have hκc_sq : channelContour a c mu_s ∈ Ioo (-1 : ℝ) (min 1 (mu_s ^ 2)) :=
      ⟨by linarith [channelContour_pos ha hc hμ], channelContour_lt_min_one_sq ha hc hμ⟩
    have hκc_all : channelContour a c mu_s ∈ Ioo (-1 : ℝ) (min 1 (min (mu_s ^ 2) (a * c))) :=
      ⟨by linarith [channelContour_pos ha hc hμ], channelContour_lt_min_all ha hc hμ⟩
    have hκc_sc : channelContour a c mu_s ∈ Ioo (-1 : ℝ) (min (mu_s ^ 2) (a * c)) :=
      ⟨by linarith [channelContour_pos ha hc hμ],
        lt_of_lt_of_le (channelContour_lt_min_all ha hc hμ) (min_le_right _ _)⟩
    have heq₁ := complexMeijerG_contour_eq hs₁_open hκc_sq hκ_sq (mul_pos hα₁ hγ)
    have heq₂ := complexFoxH_contour_eq hs₂_open hκc_all hκ_all (mul_pos hα₂ hγ)
    have hrpow₃ : Complex.meijerG 2 4 4 0
        ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
        ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
        (channelContour a c mu_s / c) (((α₃ * gamma) ^ c : ℝ) : ℂ) =
        (c : ℂ)⁻¹ * Complex.foxH 2 4 4 0 a₃ b₃ κ ((α₃ * gamma : ℝ) : ℂ) := by
      rw [Complex.meijerG_def, Complex.foxH_rpow_arg (hx := mul_pos hα₃ hγ) (hk := hc)]
      congr 1
      have hck : c * (channelContour a c mu_s / c) = channelContour a c mu_s :=
        mul_div_cancel₀ _ hc.ne'
      have heq_a : (fun i : Fin 2 ↦ ((![((mu_s ^ 2 / c + 1 : ℝ) : ℂ),
          ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)] : Fin 2 → ℂ) i, (1 : ℝ) / c)) = a₃ := by
        ext i <;> rfl
      have heq_b : (fun j : Fin 4 ↦ ((![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ),
          ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)] : Fin 4 → ℂ) j, (1 : ℝ) / c)) = b₃ := by
        ext j <;> rfl
      rw [hck, heq_a, heq_b, complexFoxH_contour_eq hs₃_open hκc_sc hκ_sc (mul_pos hα₃ hγ)]
    have hrpow₃_re : (Complex.meijerG 2 4 4 0
        ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
        ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
        (channelContour a c mu_s / c) (((α₃ * gamma) ^ c : ℝ) : ℂ)).re =
        c⁻¹ * (Complex.foxH 2 4 4 0 a₃ b₃ κ ((α₃ * gamma : ℝ) : ℂ)).re := by
      rw [hrpow₃, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    rw [returnSNRPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hγb hγ]
    have ha₁ : gamma * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 = α₁ * gamma := by dsimp [α₁]; ring
    have ha₂ : gamma * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 = α₂ * gamma := by
      dsimp [α₂]; field_simp [hγb.ne', hbeta.ne', hb.ne', hA.ne', hha.ne']
    have ha₃ : gamma * gammaBar⁻¹ / (A0 * h_a * b) ^ 2 = α₃ * gamma := by dsimp [α₃]; ring
    rw [ha₁, ha₂, ha₃]
    simp only [Complex.ofReal_one] at heq₁
    rw [heq₁, heq₂, hrpow₃_re, Complex.meijerG_def]
    dsimp only [a₁, b₁, a₂, b₂]
    simp only [div_eq_mul_inv]
    ring
  have hi₁₂ : IntegrableOn (fun gamma : ℝ ↦
      ((alpha * mu_s ^ 2) ^ 2) *
        (Real.log (1 + gamma) *
          (gamma⁻¹ * (Complex.foxH 2 4 4 0 a₁ b₁ κ ((α₁ * gamma : ℝ) : ℂ)).re)) +
      (2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2)) *
        (Real.log (1 + gamma) *
          (gamma⁻¹ * (Complex.foxH 2 4 4 0 a₂ b₂ κ ((α₂ * gamma : ℝ) : ℂ)).re))) (Ioi 0) :=
    (hi₁.const_mul _).add (hi₂.const_mul _)
  rw [ergodicCapacityIntegral_apply, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add hi₁₂ (hi₃.const_mul _),
    integral_add (hi₁.const_mul _) (hi₂.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    ht₁, ht₂, ht₃,
    returnSNRCapacity_of_pos h0 h1 hbeta ha hb hc hA hha hμ hγb]
  dsimp only [α₁, α₂, α₃, κ]
  rw [one_mul, one_mul, ← Complex.meijerG_def,
    show (((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c ^ 2) * (c⁻¹ *
      (Complex.foxH 4 6 6 1
        ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (1, 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((a : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
          (0, 1 / c), (0, 1)]
        (-1 / 2) ((gammaBar⁻¹ / (A0 * h_a * b) ^ 2 : ℝ) : ℂ)).re) =
      ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) ^ 2 / c ^ 3 *
      (Complex.foxH 4 6 6 1
        ![(0, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c), (1, 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((a : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c),
          (0, 1 / c), (0, 1)]
        (-1 / 2) ((gammaBar⁻¹ / (A0 * h_a * b) ^ 2 : ℝ) : ℂ)).re by ring]

/-- Everywhere nonnegativity of `returnSNRCapacity`. -/
theorem returnSNRCapacity_nonneg (alpha beta a b c A0 h_a mu_s gammaBar : ℝ) :
    0 ≤ returnSNRCapacity alpha beta a b c A0 h_a mu_s gammaBar := by
  by_cases h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar
  · rcases h with ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hγb⟩
    rw [← ergodicCapacityIntegral_returnSNRPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb]
    exact ergodicCapacityIntegral_nonneg fun gamma _ ↦
      returnSNRPDFReal_nonneg alpha beta a b c A0 h_a mu_s gammaBar gamma
  · rw [returnSNRCapacity_of_not_valid h]

/-- Strict positivity of `returnSNRCapacity` for all valid positive system and channel parameters.
-/
theorem returnSNRCapacity_pos
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar) :
    0 < returnSNRCapacity alpha beta a b c A0 h_a mu_s gammaBar := by
  refine lt_of_le_of_ne (returnSNRCapacity_nonneg alpha beta a b c A0 h_a mu_s gammaBar) ?_
  intro heq
  have hzero : ergodicCapacityIntegral
      (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar) = 0 := by
    rw [ergodicCapacityIntegral_returnSNRPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb, ← heq]
  rw [ergodicCapacityIntegral_apply] at hzero
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun gamma : ℝ ↦
      Real.log (1 + gamma) * returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with gamma (hγ : 0 < gamma)
    exact mul_nonneg (Real.log_nonneg (by linarith)) (returnSNRPDFReal_nonneg _ _ _ _ _ _ _ _ _ _)
  have hint := integrableOn_log_one_add_mul_returnSNRPDFReal
    h0 h1 hbeta ha hb hc hA hha hμ hγb
  have hae : (fun gamma : ℝ ↦ Real.log (1 + gamma) *
      returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma) =ᵐ[volume.restrict (Ioi 0)]
      fun _ ↦ (0 : ℝ) := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hzero
  have hae_pdf_Ioi :
      returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar =ᵐ[volume.restrict (Ioi 0)]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with gamma hmem (hγ : 0 < gamma)
    have hlog : Real.log (1 + gamma) ≠ 0 := (Real.log_pos (by linarith)).ne'
    exact (mul_eq_zero.mp hmem).resolve_left hlog
  have hae_pdf_Iic :
      returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar =ᵐ[volume.restrict (Iic 0)]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with gamma hγ
    exact returnSNRPDFReal_of_nonpos hγ
  have hIoi_int : (∫ gamma in Ioi (0 : ℝ),
      returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma) = 0 := by
    rw [integral_congr_ae hae_pdf_Ioi, integral_zero]
  have hIic_int : (∫ gamma in Iic (0 : ℝ),
      returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma) = 0 := by
    rw [integral_congr_ae hae_pdf_Iic, integral_zero]
  have hint_tot := integrable_returnSNRPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb
  have htot := integral_returnSNRPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb
  rw [← setIntegral_univ, ← Iic_union_Ioi,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_tot.integrableOn hint_tot.integrableOn,
    hIic_int, hIoi_int, add_zero] at htot
  norm_num at htot

/-- Integrability of `ω ↦ ln(1 + γ_u(ω))` under the ambient probability measure `P` when
`H_1, H_2` are i.i.d. `forwardGainMeasure`. -/
theorem integrable_log_one_add_returnSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    Integrable (fun ω ↦ Real.log (1 + gammaBar * compositeGain (H_1 ω) (H_2 ω))) P := by
  have hlaw := returnSNR_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hγb hH1 hH2 hIndep
  have hmeas0 : Measurable (fun gamma : ℝ ↦ Real.log (1 + gamma)) :=
    Real.measurable_log.comp (measurable_const.add measurable_id)
  have hmeas_log : AEStronglyMeasurable (fun gamma : ℝ ↦ Real.log (1 + gamma))
      (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar) :=
    hmeas0.aemeasurable.aestronglyMeasurable
  have hmeas_map : AEStronglyMeasurable (fun gamma : ℝ ↦ Real.log (1 + gamma))
      (P.map (fun ω ↦ gammaBar * compositeGain (H_1 ω) (H_2 ω))) := by
    simpa only [hlaw.map_eq] using hmeas_log
  rw [← Function.comp_def (fun gamma : ℝ ↦ Real.log (1 + gamma))
      (fun ω ↦ gammaBar * compositeGain (H_1 ω) (H_2 ω)),
    ← integrable_map_measure hmeas_map hlaw.aemeasurable, hlaw.map_eq, returnSNRMeasure_def,
    integrable_withDensity_iff (measurable_returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar)
      (ae_of_all _ fun gamma ↦ by rw [returnSNRPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)]
  simp_rw [toReal_returnSNRPDF]
  have hIoi := integrableOn_log_one_add_mul_returnSNRPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb
  have hIic : IntegrableOn (fun gamma : ℝ ↦
      Real.log (1 + gamma) * returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma)
      (Iic 0) :=
    integrableOn_zero.congr_fun
      (fun gamma hγ ↦ by simp [returnSNRPDFReal_of_nonpos hγ]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hIic.union hIoi

/-- **Corollary 3.3 (Probabilistic Ergodic Capacity)**: for independent hops `H_1, H_2` with law
`forwardGainMeasure`, `\mathbb{E}[\ln(1 + \overline{\gamma}_u h_1 h_2)]` equals
`returnSNRCapacity`. -/
theorem integral_ergodicCapacity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    ∫ ω, Real.log (1 + gammaBar * compositeGain (H_1 ω) (H_2 ω)) ∂P =
      returnSNRCapacity alpha beta a b c A0 h_a mu_s gammaBar := by
  have hlaw := returnSNR_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hγb hH1 hH2 hIndep
  rw [returnSNRMeasure_def,
    show returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar = fun gamma ↦
      ENNReal.ofReal (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma) from
      funext (returnSNRPDF_eq_ofReal alpha beta a b c A0 h_a mu_s gammaBar)] at hlaw
  have hmeas_log : AEStronglyMeasurable (fun gamma : ℝ ↦ Real.log (1 + gamma))
      (volume.withDensity fun gamma ↦
        ENNReal.ofReal (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma)) :=
    (Real.measurable_log.comp
      (measurable_const.add measurable_id)).aemeasurable.aestronglyMeasurable
  rw [integral_comp_of_hasLaw_withDensity
      (measurable_returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar)
      (returnSNRPDFReal_nonneg alpha beta a b c A0 h_a mu_s gammaBar)
      (fun _ hγ ↦ returnSNRPDFReal_of_nonpos hγ)
      hmeas_log hlaw,
    ← ergodicCapacityIntegral_apply]
  exact ergodicCapacityIntegral_returnSNRPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb

/-- Integrability specialization for `instantaneousSNR` when `\overline{\gamma}_u = avgReturnSNR`.
-/
theorem instantaneousSNR_integrable_log_one_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    Integrable (fun ω ↦ Real.log (1 +
      instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
        (compositeGain (H_1 ω) (H_2 ω)))) P := by
  simpa only [instantaneousSNR_apply] using
    integrable_log_one_add_returnSNR h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hs hP hσ2) hH1 hH2 hIndep

/-- `instantaneousSNR` specialization of `integral_ergodicCapacity` when
`\overline{\gamma}_u = avgReturnSNR`. -/
theorem instantaneousSNR_integral_ergodicCapacity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    ∫ ω, Real.log (1 +
        instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
          (compositeGain (H_1 ω) (H_2 ω))) ∂P =
      returnSNRCapacity alpha beta a b c A0 h_a mu_s
        (avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq) := by
  simpa only [instantaneousSNR_apply] using
    integral_ergodicCapacity h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hs hP hσ2) hH1 hH2 hIndep

end Corollary33

end Papers.arxiv_2511_09680

end
