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
public import Papers.arxiv_2511_09680.FoxHBridge
public import Papers.arxiv_2511_09680.ModulationBER
public import Papers.arxiv_2511_09680.ReturnSNR
public import Papers.arxiv_2511_09680.SystemModel

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Closed-Form Average Bit-Error Rate for Underwater SLIPT

Formalizes Corollary 3.2 (repaired Eq. (27) `\label{Igammau}` and Appendix C
`\label{app:proof_I_gammau}`) and the Table III closed-form M-PSK, M-QAM, and OOK average
bit-error rate (BER) formulas of *SLIPT for Underwater IoT: System Modeling and Performance
Analysis* (`arXiv:2511.09680`).

## Main declarations

* `Papers.«arxiv-2511.09680».returnSNRBERIntegral`: repaired closed-form evaluation of the
  generalized BER integral `I(p_B, q_B)` for the return-link SNR `\gamma_u`, correcting the
  printed index orders `G_{4,2}^{4,5} → G_{4,5}^{4,2}` and `H_{4,1}^{3,5} → H_{4,5}^{4,2}` in
  all three terms of Eq. (27).
* `Papers.«arxiv-2511.09680».berIntegral_returnSNRCDF`: exact Laplace--Fox-$H$ evaluation
  `berIntegral (returnSNRCDF ...) pB qB = returnSNRBERIntegral ... pB qB`.
* `Papers.«arxiv-2511.09680».berIntegral_returnSNR_eq_expectation_regularizedUpperGamma` and
  `Papers.«arxiv-2511.09680».berIntegral_returnSNR_eq_expectation_erfc`: probabilistic
  identifications with the conditional regularized upper incomplete Gamma and `erfc` expectations
  under `H_1, H_2` i.i.d. `forwardGainMeasure`.
* `Papers.«arxiv-2511.09680».returnSNR_avgBER_eq`, `Papers.«arxiv-2511.09680».returnSNR_mpskBER_eq`,
  `Papers.«arxiv-2511.09680».returnSNR_mqamBER_eq`, and
  `Papers.«arxiv-2511.09680».returnSNR_ookBER_eq` (with measure and `erfc`-expectation forms):
  closed-form Table III average BER theorems for M-PSK, M-QAM, and OOK.

## Source correspondence

* `FSO_HAP_IRS.tex`: Section III.F, Eqs. (25)--(26) (`\label{DefI}`), Table III
  (`\label{tab:my_label}`), Corollary 3.2 (`\label{corollary32}`, Eq. (27) `\label{Igammau}`),
  and Appendix C (`\label{app:proof_I_gammau}`).

## Formalization notes

In Eq. (29) (`FSO_HAP_IRS.tex:745-761`), the printed Meijer-$G$ and Fox-$H$
orders `G_{4,2}^{4,5}` (term 1) and `H_{4,1}^{3,5}` (terms 2 and 3) violate `m ≤ q` and `n ≤ p`
and swap the `(m, n)` / `(p, q)` dimensions of the Laplace-augmented `(3, 5; 4, 1)` CDF kernels;
`returnSNRBERIntegral` uses the valid repaired orders `G_{4,5}^{4,2}` and `H_{4,5}^{4,2}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09680

open MeasureTheory ProbabilityTheory Real Set
open scoped Topology Interval

/-! ### 1. Repaired Closed-Form Generalized BER Integral (`Igammau`, Eq. (27)) -/

section ReturnSNRBERIntegral

/-- Closed-form evaluation `I(p_B, q_B)` of the generalized BER integral for the return-link SNR
`\gamma_u` (repaired Corollary 3.2 / Eq. (27) `\label{Igammau}` with valid index orders
`G_{4,5}^{4,2}` and `H_{4,5}^{4,2}`), evaluating to `0` outside the valid positive parameter
domain. -/
def returnSNRBERIntegral (alpha beta a b c A0 h_a mu_s gammaBar pB qB : ℝ) : ℝ :=
  if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar ∧ 0 < pB ∧ 0 < qB then
    let κ₁ := channelContour a c mu_s
    let κ₂ := channelContour a c mu_s / c
    (alpha * mu_s ^ 2) ^ 2 / (2 * Real.Gamma pB) *
      (Complex.meijerG 4 5 4 2
        ![1 - (pB : ℂ), 1, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
        ![1, ((mu_s ^ 2 : ℝ) : ℂ), 1, ((mu_s ^ 2 : ℝ) : ℂ), 0]
        κ₁ (((gammaBar * qB)⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
    ((1 - alpha) * mu_s ^ 2 / (Real.Gamma a * c)) ^ 2 / (2 * Real.Gamma pB) *
      (Complex.foxH 4 5 4 2
        ![(1 - (pB : ℂ), c), (1, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1),
          (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1)]
        ![(((a : ℝ) : ℂ), 1), (((mu_s ^ 2 / c : ℝ) : ℂ), 1), (((a : ℝ) : ℂ), 1),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1), (0, 1)]
        κ₂ ((((gammaBar * qB)⁻¹ / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re +
    alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * Real.Gamma pB * c ^ 2) *
      (Complex.foxH 4 5 4 2
        ![(1 - (pB : ℂ), 1), (1, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
        ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (1, 1),
          (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (0, 1)]
        κ₁ (((beta * b * gammaBar * qB)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re
  else 0

theorem returnSNRBERIntegral_def (alpha beta a b c A0 h_a mu_s gammaBar pB qB : ℝ) :
    returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar pB qB =
      if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
          0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar ∧ 0 < pB ∧ 0 < qB then
        let κ₁ := channelContour a c mu_s
        let κ₂ := channelContour a c mu_s / c
        (alpha * mu_s ^ 2) ^ 2 / (2 * Real.Gamma pB) *
          (Complex.meijerG 4 5 4 2
            ![1 - (pB : ℂ), 1, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
            ![1, ((mu_s ^ 2 : ℝ) : ℂ), 1, ((mu_s ^ 2 : ℝ) : ℂ), 0]
            κ₁ (((gammaBar * qB)⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
        ((1 - alpha) * mu_s ^ 2 / (Real.Gamma a * c)) ^ 2 / (2 * Real.Gamma pB) *
          (Complex.foxH 4 5 4 2
            ![(1 - (pB : ℂ), c), (1, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1),
              (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1)]
            ![(((a : ℝ) : ℂ), 1), (((mu_s ^ 2 / c : ℝ) : ℂ), 1), (((a : ℝ) : ℂ), 1),
              (((mu_s ^ 2 / c : ℝ) : ℂ), 1), (0, 1)]
            κ₂ ((((gammaBar * qB)⁻¹ / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re +
        alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * Real.Gamma pB * c ^ 2) *
          (Complex.foxH 4 5 4 2
            ![(1 - (pB : ℂ), 1), (1, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
              (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
            ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (1, 1),
              (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (0, 1)]
            κ₁ (((beta * b * gammaBar * qB)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re
      else 0 := by rfl

@[simp]
theorem returnSNRBERIntegral_of_pos
    {alpha beta a b c A0 h_a mu_s gammaBar pB qB : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hpB : 0 < pB) (hqB : 0 < qB) :
    returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar pB qB =
      (alpha * mu_s ^ 2) ^ 2 / (2 * Real.Gamma pB) *
        (Complex.meijerG 4 5 4 2
          ![1 - (pB : ℂ), 1, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
          ![1, ((mu_s ^ 2 : ℝ) : ℂ), 1, ((mu_s ^ 2 : ℝ) : ℂ), 0]
          (channelContour a c mu_s)
          (((gammaBar * qB)⁻¹ / (A0 * h_a * beta) ^ 2 : ℝ) : ℂ)).re +
      ((1 - alpha) * mu_s ^ 2 / (Real.Gamma a * c)) ^ 2 / (2 * Real.Gamma pB) *
        (Complex.foxH 4 5 4 2
          ![(1 - (pB : ℂ), c), (1, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1),
            (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1)]
          ![(((a : ℝ) : ℂ), 1), (((mu_s ^ 2 / c : ℝ) : ℂ), 1), (((a : ℝ) : ℂ), 1),
            (((mu_s ^ 2 / c : ℝ) : ℂ), 1), (0, 1)]
          (channelContour a c mu_s / c)
          ((((gammaBar * qB)⁻¹ / (A0 * h_a * b) ^ 2) ^ c : ℝ) : ℂ)).re +
      alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * Real.Gamma pB * c ^ 2) *
        (Complex.foxH 4 5 4 2
          ![(1 - (pB : ℂ), 1), (1, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
            (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
          ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (1, 1),
            (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), (0, 1)]
          (channelContour a c mu_s)
          (((beta * b * gammaBar * qB)⁻¹ / (A0 * h_a) ^ 2 : ℝ) : ℂ)).re := by
  rw [returnSNRBERIntegral_def]
  split_ifs with hp
  · rfl
  · exact (hp ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hγb, hpB, hqB⟩).elim

@[simp]
theorem returnSNRBERIntegral_of_not_valid
    {alpha beta a b c A0 h_a mu_s gammaBar pB qB : ℝ}
    (hinv : ¬ (0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar ∧ 0 < pB ∧ 0 < qB)) :
    returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar pB qB = 0 := by
  rw [returnSNRBERIntegral_def, ite_eq_right_iff.mpr fun hp ↦ absurd hp hinv]

end ReturnSNRBERIntegral

/-! ### 2. Corollary 3.2: Laplace--Fox-$H$ Evaluation and Probabilistic BER Bridge -/

section Corollary32

private lemma integrableOn_rpow_exp_neg_mul_complexFoxH_re {p q m n : ℕ}
    {a : Fin p → ℂ × ℝ} {b : Fin q → ℂ × ℝ} {κ alpha sigma pB qB : ℝ}
    (hstrip : IsComplexFoxHStrip p q m n a b κ)
    (hα : 0 < alpha) (_hσ : 0 < sigma) (_hpB : 0 < pB) (hqB : 0 < qB)
    (hw : 0 < pB + sigma * κ) :
    IntegrableOn (fun γ : ℝ ↦ γ ^ (pB - 1) * Real.exp (-qB * γ) *
      (Complex.foxH p q m n a b κ ((alpha * γ ^ sigma : ℝ) : ℂ)).re) (Ioi 0) := by
  have hvi := hstrip.verticalIntegrable
  have harg : ContinuousOn (fun γ : ℝ ↦ alpha * γ ^ sigma) (Ioi 0) := fun γ (hγ : 0 < γ) ↦
    (continuousAt_const.mul
      (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hγ.ne'))).continuousWithinAt
  have hmaps : MapsTo (fun γ : ℝ ↦ alpha * γ ^ sigma) (Ioi 0) (Ioi 0) :=
    fun _ hγ ↦ mul_pos hα (Real.rpow_pos_of_pos hγ sigma)
  have hfox_cont : ContinuousOn
      (fun γ : ℝ ↦ (Complex.foxH p q m n a b κ ((alpha * γ ^ sigma : ℝ) : ℂ)).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn ((continuousOn_complexFoxH hstrip).comp harg hmaps)
  have hpre_cont : ContinuousOn (fun γ : ℝ ↦ γ ^ (pB - 1) * Real.exp (-qB * γ)) (Ioi 0) :=
    fun γ (hγ : 0 < γ) ↦
      ((continuousAt_rpow_const γ (pB - 1) (Or.inl hγ.ne')).mul
        (continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  have hmeas : AEStronglyMeasurable
      (fun γ : ℝ ↦ γ ^ (pB - 1) * Real.exp (-qB * γ) *
        (Complex.foxH p q m n a b κ ((alpha * γ ^ sigma : ℝ) : ℂ)).re)
      (volume.restrict (Ioi 0)) :=
    (hpre_cont.mul hfox_cont).aestronglyMeasurable measurableSet_Ioi
  let K : ℝ := (2 * Real.pi)⁻¹ *
    (∫ t : ℝ, ‖Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I)‖) *
    alpha ^ κ
  have hdom : IntegrableOn
      (fun γ : ℝ ↦ K * (γ ^ (pB + sigma * κ - 1) * Real.exp (-(qB * γ)))) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hw hqB le_rfl).const_mul K
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
  have hz : 0 < alpha * γ ^ sigma := mul_pos hα (Real.rpow_pos_of_pos hγ sigma)
  have hker_norm : ∀ t : ℝ,
      ‖Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I) *
          ((alpha * γ ^ sigma : ℝ) : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I)‖ =
        ‖Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I)‖ *
          (alpha ^ κ * γ ^ (sigma * κ)) := fun t ↦ by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    rw [Real.mul_rpow hα.le (Real.rpow_nonneg hγ.le sigma), ← Real.rpow_mul hγ.le]
  have hfox_bound : ‖Complex.foxH p q m n a b κ ((alpha * γ ^ sigma : ℝ) : ℂ)‖ ≤
      K * γ ^ (sigma * κ) := by
    rw [Complex.foxH_def, norm_mul]
    have hpi : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    rw [hpi]
    calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, Complex.mellinBarnesKernel p q m n a b
            ((κ : ℂ) + (t : ℂ) * Complex.I) *
          ((alpha * γ ^ sigma : ℝ) : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖Complex.mellinBarnesKernel p q m n a b
            ((κ : ℂ) + (t : ℂ) * Complex.I) *
          ((alpha * γ ^ sigma : ℝ) : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I)‖ := by
          gcongr
          exact norm_integral_le_integral_norm _
      _ = (2 * Real.pi)⁻¹ * ∫ t : ℝ,
            ‖Complex.mellinBarnesKernel p q m n a b ((κ : ℂ) + (t : ℂ) * Complex.I)‖ *
              (alpha ^ κ * γ ^ (sigma * κ)) := by
          congr 1
          exact integral_congr_ae (.of_forall hker_norm)
      _ = K * γ ^ (sigma * κ) := by
          rw [integral_mul_const]
          dsimp only [K]
          ring
  have hre_bound :
      |(Complex.foxH p q m n a b κ ((alpha * γ ^ sigma : ℝ) : ℂ)).re| ≤
        K * γ ^ (sigma * κ) :=
    (Complex.abs_re_le_norm _).trans hfox_bound
  have hpre_nn : 0 ≤ γ ^ (pB - 1) * Real.exp (-qB * γ) :=
    mul_nonneg (Real.rpow_nonneg hγ.le _) (Real.exp_nonneg _)
  rw [norm_mul, Real.norm_of_nonneg hpre_nn, Real.norm_eq_abs]
  calc (γ ^ (pB - 1) * Real.exp (-qB * γ)) *
        |(Complex.foxH p q m n a b κ ((alpha * γ ^ sigma : ℝ) : ℂ)).re|
      ≤ (γ ^ (pB - 1) * Real.exp (-qB * γ)) * (K * γ ^ (sigma * κ)) :=
        mul_le_mul_of_nonneg_left hre_bound hpre_nn
    _ = K * (γ ^ (pB + sigma * κ - 1) * Real.exp (-(qB * γ))) := by
        have hrpow : γ ^ (pB - 1) * γ ^ (sigma * κ) = γ ^ (pB + sigma * κ - 1) := by
          rw [← Real.rpow_add hγ]
          congr 1
          ring
        calc (γ ^ (pB - 1) * Real.exp (-qB * γ)) * (K * γ ^ (sigma * κ))
            = K * ((γ ^ (pB - 1) * γ ^ (sigma * κ)) * Real.exp (-qB * γ)) := by ring
          _ = K * (γ ^ (pB + sigma * κ - 1) * Real.exp (-(qB * γ))) := by
              rw [hrpow, neg_mul]

private lemma cdf_term1_cons_eq_ber (pB mu_s : ℝ) :
    Fin.cons (1 - (pB : ℂ))
        ![1, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)] =
      ![1 - (pB : ℂ), 1, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)] := by
  ext i
  induction i using Fin.cases with
  | zero => simp
  | succ i' => fin_cases i' <;> rfl

private lemma cdf_term2_cons_eq_ber (pB c mu_s : ℝ) :
    Fin.cons (1 - (pB : ℂ), (1 : ℝ))
        ![((1 : ℂ), (1 : ℝ)), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
          (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)] =
      ![(1 - (pB : ℂ), 1), (1, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
        (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)] := by
  ext i
  · induction i using Fin.cases with
    | zero => simp
    | succ i' => fin_cases i' <;> rfl
  · induction i using Fin.cases with
    | zero => simp
    | succ i' => fin_cases i' <;> rfl

private lemma cdf_term3_cons_eq_ber (pB c mu_s : ℝ) :
    Fin.cons (1 - (pB : ℂ), c)
        (fun i ↦ ((![1, ((mu_s ^ 2 / c + 1 : ℝ) : ℂ),
          ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)] : Fin 3 → ℂ) i, (1 : ℝ))) =
      ![(1 - (pB : ℂ), c), (1, 1), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1),
        (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1)] := by
  ext i
  · induction i using Fin.cases with
    | zero => simp
    | succ i' => fin_cases i' <;> rfl
  · induction i using Fin.cases with
    | zero => simp
    | succ i' => fin_cases i' <;> rfl

private lemma cdf_term3_b_eq_ber (a c mu_s : ℝ) :
    (fun j ↦ ((![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ),
        ((mu_s ^ 2 / c : ℝ) : ℂ), 0] : Fin 5 → ℂ) j, (1 : ℝ))) =
      ![(((a : ℝ) : ℂ), 1), (((mu_s ^ 2 / c : ℝ) : ℂ), 1), (((a : ℝ) : ℂ), 1),
        (((mu_s ^ 2 / c : ℝ) : ℂ), 1), (0, 1)] := by
  ext j <;> fin_cases j <;> rfl

/-- **Corollary 3.2 (Repaired Eq. (27) `\label{Igammau}`)**: evaluating the generalized BER
integral `berIntegral (returnSNRCDF ...) pB qB` yields `returnSNRBERIntegral ... pB qB`. -/
theorem berIntegral_returnSNRCDF
    {alpha beta a b c A0 h_a mu_s gammaBar pB qB : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hpB : 0 < pB) (hqB : 0 < qB) :
    berIntegral (returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar) pB qB =
      returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar pB qB := by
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
  have hs₁ := isComplexFoxHStrip_cdf_term1 ha hc hμ
  have hs₂ := isComplexFoxHStrip_cdf_term2 ha hc hμ
  have hs₃ := isComplexFoxHStrip_cdf_term3 ha hc hμ
  have hκ₁_pos : 0 < κ₁ := channelContour_pos ha hc hμ
  have hw₁ : 0 < pB + 1 * κ₁ := by linarith
  have hw₃ : 0 < pB + c * κ₂ := by
    have hck : c * κ₂ = κ₁ := mul_div_cancel₀ _ hc.ne'
    linarith
  let a₀₁ : Fin 3 → ℂ := ![1, ((mu_s ^ 2 + 1 : ℝ) : ℂ), ((mu_s ^ 2 + 1 : ℝ) : ℂ)]
  let b₀₁ : Fin 5 → ℂ := ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), (1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ), 0]
  let a₂ : Fin 3 → ℂ × ℝ :=
    ![((1 : ℂ), (1 : ℝ)), (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c),
      (((mu_s ^ 2 / c + 1 : ℝ) : ℂ), 1 / c)]
  let b₂ : Fin 5 → ℂ × ℝ :=
    ![(((a : ℝ) : ℂ), 1 / c), (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((1 : ℂ), (1 : ℝ)),
      (((mu_s ^ 2 / c : ℝ) : ℂ), 1 / c), ((0 : ℂ), (1 : ℝ))]
  let a₀₃ : Fin 3 → ℂ := ![1, ((mu_s ^ 2 / c + 1 : ℝ) : ℂ), ((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
  let b₀₃ : Fin 5 → ℂ :=
    ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), ((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ), 0]
  let f₁ : ℝ → ℝ := fun γ ↦ (Complex.meijerG 3 5 4 1 a₀₁ b₀₁ κ₁ ((α₁ * γ : ℝ) : ℂ)).re
  let f₂ : ℝ → ℝ :=
    fun γ ↦ (Complex.foxH 3 5 4 1 a₂ b₂ κ₁ ((α₂ * γ ^ (1 : ℝ) : ℝ) : ℂ)).re
  let f₃ : ℝ → ℝ := fun γ ↦
    (Complex.foxH 3 5 4 1 (fun i ↦ (a₀₃ i, (1 : ℝ))) (fun j ↦ (b₀₃ j, (1 : ℝ))) κ₂
      ((α₃ * γ ^ c : ℝ) : ℂ)).re
  have hint₁ : IntegrableOn (fun γ : ℝ ↦ γ ^ (pB - 1) * Real.exp (-qB * γ) * f₁ γ) (Ioi 0) := by
    have h := integrableOn_rpow_exp_neg_mul_complexFoxH_re hs₁ hα₁ one_pos hpB hqB hw₁
    refine h.congr_fun (fun γ _ ↦ ?_) measurableSet_Ioi
    dsimp only [f₁]
    rw [Complex.meijerG_def, Real.rpow_one]
  have hint₂ : IntegrableOn (fun γ : ℝ ↦ γ ^ (pB - 1) * Real.exp (-qB * γ) * f₂ γ) (Ioi 0) :=
    integrableOn_rpow_exp_neg_mul_complexFoxH_re hs₂ hα₂ one_pos hpB hqB hw₁
  have hint₃ : IntegrableOn (fun γ : ℝ ↦ γ ^ (pB - 1) * Real.exp (-qB * γ) * f₃ γ) (Ioi 0) :=
    integrableOn_rpow_exp_neg_mul_complexFoxH_re hs₃ hα₃ hc hpB hqB hw₃
  let c₁ : ℝ := (alpha * mu_s ^ 2) ^ 2
  let c₂ : ℝ := 2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2)
  let c₃ : ℝ := ((1 - alpha) * mu_s ^ 2 / (Real.Gamma a * c)) ^ 2
  have hcongr : EqOn
      (fun γ : ℝ ↦ γ ^ (pB - 1) * Real.exp (-qB * γ) *
        returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar γ)
      (fun γ : ℝ ↦
        c₁ * (γ ^ (pB - 1) * Real.exp (-qB * γ) * f₁ γ) +
        c₂ * (γ ^ (pB - 1) * Real.exp (-qB * γ) * f₂ γ) +
        c₃ * (γ ^ (pB - 1) * Real.exp (-qB * γ) * f₃ γ))
      (Ioi 0) := by
    intro γ (hγ : 0 < γ)
    dsimp only
    rw [returnSNRCDF_of_pos h0 h1 hbeta ha hb hc hA hha hμ hγb hγ]
    have hx₁ : γ * gammaBar⁻¹ / (A0 * h_a * beta) ^ 2 = α₁ * γ := by
      dsimp only [α₁]; ring
    have hx₂ : γ * (gammaBar * beta * b)⁻¹ / (A0 * h_a) ^ 2 = α₂ * γ ^ (1 : ℝ) := by
      dsimp only [α₂]; rw [Real.rpow_one]; ring
    have hx₃ : (γ * gammaBar⁻¹ / (A0 * h_a * b) ^ 2) ^ c = α₃ * γ ^ c := by
      dsimp only [α₃]
      rw [← Real.mul_rpow
        (div_pos (inv_pos.mpr hγb) (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb))).le hγ.le]
      congr 1; ring
    dsimp only [f₁, f₂, f₃, a₀₁, b₀₁, a₂, b₂, a₀₃, b₀₃, κ₁, κ₂, c₁, c₂, c₃]
    rw [hx₁, hx₂, hx₃, ← Complex.meijerG_def]
    ring
  have hb₁ : berIntegral f₁ pB qB =
      (2 * Real.Gamma pB)⁻¹ *
        (Complex.meijerG 4 5 4 2 (Fin.cons (1 - (pB : ℂ)) a₀₁) b₀₁ κ₁
          ((α₁ / qB : ℝ) : ℂ)).re :=
    berIntegral_meijerG_unit_term
      (fun i ↦ by fin_cases i <;> simp [-Complex.ofReal_pow, a₀₁])
      (fun j ↦ by fin_cases j <;> simp [-Complex.ofReal_pow, b₀₁])
      hs₁ hα₁ hpB hqB (by simpa using hw₁)
  have hb₂ : berIntegral f₂ pB qB =
      (2 * Real.Gamma pB)⁻¹ *
        (Complex.foxH 4 5 4 2 (Fin.cons (1 - (pB : ℂ), (1 : ℝ)) a₂) b₂ κ₁
          ((α₂ * qB ^ (-(1 : ℝ)) : ℝ) : ℂ)).re :=
    berIntegral_foxH_term
      (fun i ↦ by fin_cases i <;> simp [-Complex.ofReal_pow, a₂])
      (fun j ↦ by fin_cases j <;> simp [-Complex.ofReal_pow, b₂])
      hs₂ hα₂ one_pos hpB hqB hw₁
  have hb₃ : berIntegral f₃ pB qB =
      (2 * Real.Gamma pB)⁻¹ *
        (Complex.foxH 4 5 4 2 (Fin.cons (1 - (pB : ℂ), c) (fun i ↦ (a₀₃ i, (1 : ℝ))))
          (fun j ↦ (b₀₃ j, (1 : ℝ))) κ₂ ((α₃ * qB ^ (-c) : ℝ) : ℂ)).re :=
    berIntegral_foxH_term
      (fun i ↦ by fin_cases i <;> simp [-Complex.ofReal_pow, a₀₃])
      (fun j ↦ by fin_cases j <;> simp [-Complex.ofReal_pow, b₀₃])
      hs₃ hα₃ hc hpB hqB hw₃
  have harg₁ : α₁ / qB = (gammaBar * qB)⁻¹ / (A0 * h_a * beta) ^ 2 := by
    dsimp only [α₁]
    field_simp [hγb.ne', hqB.ne', hA.ne', hha.ne', hbeta.ne']
  have harg₂ : α₂ * qB ^ (-(1 : ℝ)) = (beta * b * gammaBar * qB)⁻¹ / (A0 * h_a) ^ 2 := by
    dsimp only [α₂]
    rw [Real.rpow_neg_one]
    field_simp [hγb.ne', hbeta.ne', hb.ne', hqB.ne', hA.ne', hha.ne']
  have harg₃ : α₃ * qB ^ (-c) = ((gammaBar * qB)⁻¹ / (A0 * h_a * b) ^ 2) ^ c := by
    dsimp only [α₃]
    have hbase : 0 ≤ gammaBar⁻¹ / (A0 * h_a * b) ^ 2 :=
      (div_pos (inv_pos.mpr hγb) (sq_pos_of_pos (mul_pos (mul_pos hA hha) hb))).le
    rw [Real.rpow_neg hqB.le, ← Real.inv_rpow hqB.le, ← Real.mul_rpow hbase (inv_nonneg.mpr hqB.le)]
    congr 1
    field_simp [hγb.ne', hqB.ne', hA.ne', hha.ne', hb.ne']
  have hint₁₂ : IntegrableOn (fun γ : ℝ ↦
      c₁ * (γ ^ (pB - 1) * Real.exp (-qB * γ) * f₁ γ) +
      c₂ * (γ ^ (pB - 1) * Real.exp (-qB * γ) * f₂ γ)) (Ioi 0) :=
    (hint₁.const_mul c₁).add (hint₂.const_mul c₂)
  rw [berIntegral_apply, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add hint₁₂ (hint₃.const_mul c₃),
    integral_add (hint₁.const_mul c₁) (hint₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul,
    mul_add, mul_add, ← mul_assoc _ c₁, mul_comm (qB ^ pB / (2 * Real.Gamma pB)) c₁, mul_assoc c₁,
    ← mul_assoc _ c₂, mul_comm (qB ^ pB / (2 * Real.Gamma pB)) c₂, mul_assoc c₂,
    ← mul_assoc _ c₃, mul_comm (qB ^ pB / (2 * Real.Gamma pB)) c₃, mul_assoc c₃,
    ← berIntegral_apply f₁ pB qB, ← berIntegral_apply f₂ pB qB, ← berIntegral_apply f₃ pB qB,
    hb₁, hb₂, hb₃, harg₁, harg₂, harg₃,
    returnSNRBERIntegral_of_pos h0 h1 hbeta ha hb hc hA hha hμ hγb hpB hqB]
  dsimp only [a₀₁, b₀₁, a₂, b₂, a₀₃, b₀₃, κ₁, κ₂, c₁, c₂, c₃]
  rw [cdf_term1_cons_eq_ber, cdf_term2_cons_eq_ber, cdf_term3_cons_eq_ber, cdf_term3_b_eq_ber]
  have hGpB : Real.Gamma pB ≠ 0 := (Real.Gamma_pos_of_pos hpB).ne'
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hc₁_eq : (alpha * mu_s ^ 2) ^ 2 * (2 * Real.Gamma pB)⁻¹ =
      (alpha * mu_s ^ 2) ^ 2 / (2 * Real.Gamma pB) := by
    rw [div_eq_mul_inv]
  have hc₂_eq : 2 * alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * c ^ 2) *
      (2 * Real.Gamma pB)⁻¹ =
      alpha * (1 - alpha) * mu_s ^ 4 / (Real.Gamma a * Real.Gamma pB * c ^ 2) := by
    field_simp [hGa, hGpB, hc.ne']
  have hc₃_eq : ((1 - alpha) * mu_s ^ 2 / (Real.Gamma a * c)) ^ 2 * (2 * Real.Gamma pB)⁻¹ =
      ((1 - alpha) * mu_s ^ 2 / (Real.Gamma a * c)) ^ 2 / (2 * Real.Gamma pB) :=
    (div_eq_mul_inv _ _).symm
  rw [← mul_assoc, hc₁_eq, ← mul_assoc, hc₂_eq, ← mul_assoc, hc₃_eq]
  ring

/-- Everywhere nonnegativity of `returnSNRBERIntegral`. -/
theorem returnSNRBERIntegral_nonneg
    (alpha beta a b c A0 h_a mu_s gammaBar pB qB : ℝ) :
    0 ≤ returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar pB qB := by
  by_cases h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < gammaBar ∧ 0 < pB ∧ 0 < qB
  · rcases h with ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hγb, hpB, hqB⟩
    rw [← berIntegral_returnSNRCDF h0 h1 hbeta ha hb hc hA hha hμ hγb hpB hqB, berIntegral_apply]
    refine mul_nonneg (div_nonneg (Real.rpow_nonneg hqB.le pB)
      (mul_nonneg two_pos.le (Real.Gamma_pos_of_pos hpB).le)) ?_
    refine setIntegral_nonneg measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hγ.le _) (Real.exp_nonneg _))
      (returnSNRCDF_nonneg _ _ _ _ _ _ _ _ _ γ)
  · rw [returnSNRBERIntegral_of_not_valid h]

/-- Probabilistic identification of `returnSNRBERIntegral` with the conditional regularized
upper incomplete Gamma expectation under `H_1, H_2` i.i.d. `forwardGainMeasure`. -/
theorem berIntegral_returnSNR_eq_expectation_regularizedUpperGamma
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar pB qB : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hpB : 0 < pB) (hqB : 0 < qB)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    (1 / 2) * ∫ ω, Real.regularizedUpperGamma pB
        (qB * (gammaBar * compositeGain (H_1 ω) (H_2 ω))) ∂P =
      returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar pB qB := by
  let μ := returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_returnSNRMeasure h0 h1 hbeta ha hb hc hA hha hμ hγb
  have hlaw : HasLaw (fun ω ↦ gammaBar * compositeGain (H_1 ω) (H_2 ω)) μ P :=
    returnSNR_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hγb hH1 hH2 hIndep
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.regularizedUpperGamma pB (qB * x)) μ :=
    ((Real.continuous_regularizedUpperGamma pB).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  rw [show (fun ω ↦ Real.regularizedUpperGamma pB
      (qB * (gammaBar * compositeGain (H_1 ω) (H_2 ω)))) =
      (fun x ↦ Real.regularizedUpperGamma pB (qB * x)) ∘
        (fun ω ↦ gammaBar * compositeGain (H_1 ω) (H_2 ω)) by rfl,
    hlaw.integral_comp hmeas,
    ← berIntegral_cdf_eq_half_expectation_regularizedUpperGamma
      (returnSNRMeasure_Iic_zero alpha beta a b c A0 h_a mu_s gammaBar) hpB hqB,
    show cdf μ = returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar from
      funext (cdf_returnSNRMeasure_eq h0 h1 hbeta ha hb hc hA hha hμ hγb)]
  exact berIntegral_returnSNRCDF h0 h1 hbeta ha hb hc hA hha hμ hγb hpB hqB

/-- Specialization of `berIntegral_returnSNR_eq_expectation_regularizedUpperGamma` at
`pB = 1 / 2`: `(1 / 2) * E[erfc(√(q_B γ_u))] = returnSNRBERIntegral ... (1 / 2) qB`. -/
theorem berIntegral_returnSNR_eq_expectation_erfc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar qB : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hqB : 0 < qB)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    (1 / 2) * ∫ ω, TauCeti.Real.erfc
        (Real.sqrt (qB * (gammaBar * compositeGain (H_1 ω) (H_2 ω)))) ∂P =
      returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar (1 / 2) qB := by
  let μ := returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_returnSNRMeasure h0 h1 hbeta ha hb hc hA hha hμ hγb
  have hlaw : HasLaw (fun ω ↦ gammaBar * compositeGain (H_1 ω) (H_2 ω)) μ P :=
    returnSNR_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hγb hH1 hH2 hIndep
  rw [← berIntegral_cdf_half_hasLaw_eq hlaw
      (returnSNRMeasure_Iic_zero alpha beta a b c A0 h_a mu_s gammaBar) hqB,
    show cdf μ = returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar from
      funext (cdf_returnSNRMeasure_eq h0 h1 hbeta ha hb hc hA hha hμ hγb)]
  exact berIntegral_returnSNRCDF h0 h1 hbeta ha hb hc hA hha hμ hγb
    (by norm_num : (0 : ℝ) < 1 / 2) hqB

/-- `instantaneousSNR` specialization of `berIntegral_returnSNR_eq_expectation_erfc` when
`\overline{\gamma}_u = avgReturnSNR`. -/
theorem instantaneousSNR_berIntegral_eq_expectation_erfc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq qB : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq) (hqB : 0 < qB)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    (1 / 2) * ∫ ω, TauCeti.Real.erfc (Real.sqrt (qB *
        instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
          (compositeGain (H_1 ω) (H_2 ω)))) ∂P =
      returnSNRBERIntegral alpha beta a b c A0 h_a mu_s
        (avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq) (1 / 2) qB := by
  simpa only [instantaneousSNR_apply] using
    berIntegral_returnSNR_eq_expectation_erfc h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hs hP hσ2) hqB hH1 hH2 hIndep

end Corollary32

/-! ### 3. Table III Closed-Form M-PSK, M-QAM, and OOK Average BER Theorems -/

section TableIIIClosedForm

/-- Closed-form unified average BER `avgBER` (Eq. (25)) evaluated at `returnSNRCDF`. -/
theorem returnSNR_avgBER_eq
    {alpha beta a b c A0 h_a mu_s gammaBar deltaB pB : ℝ} {NB : ℕ} {qB : ℕ → ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hpB : 0 < pB) (hqB : ∀ k ∈ Finset.Icc 1 NB, 0 < qB k) :
    avgBER deltaB NB pB qB (returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar) =
      deltaB * ∑ k ∈ Finset.Icc 1 NB,
        returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar pB (qB k) := by
  rw [avgBER_apply]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    berIntegral_returnSNRCDF h0 h1 hbeta ha hb hc hA hha hμ hγb hpB (hqB k hk)

/-- Closed-form unified average BER `avgBER` evaluated at `cdf (returnSNRMeasure ...)`. -/
theorem returnSNR_avgBER_measure_eq
    {alpha beta a b c A0 h_a mu_s gammaBar deltaB pB : ℝ} {NB : ℕ} {qB : ℕ → ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hpB : 0 < pB) (hqB : ∀ k ∈ Finset.Icc 1 NB, 0 < qB k) :
    avgBER deltaB NB pB qB (cdf (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar)) =
      deltaB * ∑ k ∈ Finset.Icc 1 NB,
        returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar pB (qB k) := by
  rw [show cdf (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar) =
      returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar from
      funext (cdf_returnSNRMeasure_eq h0 h1 hbeta ha hb hc hA hha hμ hγb)]
  exact returnSNR_avgBER_eq h0 h1 hbeta ha hb hc hA hha hμ hγb hpB hqB

/-- Conditional `erfc` expectation equality for `avgBER` at `pB = 1 / 2`. -/
theorem returnSNR_avgBER_eq_expectation_erfc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar deltaB : ℝ} {NB : ℕ}
    {qB : ℕ → ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hqB : ∀ k ∈ Finset.Icc 1 NB, 0 < qB k)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    (deltaB / 2) * ∑ k ∈ Finset.Icc 1 NB,
        ∫ ω, TauCeti.Real.erfc
          (Real.sqrt (qB k * (gammaBar * compositeGain (H_1 ω) (H_2 ω)))) ∂P =
      deltaB * ∑ k ∈ Finset.Icc 1 NB,
        returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar (1 / 2) (qB k) := by
  let μ := returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_returnSNRMeasure h0 h1 hbeta ha hb hc hA hha hμ hγb
  have hlaw := returnSNR_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hγb hH1 hH2 hIndep
  rw [← avgBER_cdf_half_hasLaw_eq hlaw
    (returnSNRMeasure_Iic_zero alpha beta a b c A0 h_a mu_s gammaBar) deltaB NB hqB]
  exact returnSNR_avgBER_measure_eq h0 h1 hbeta ha hb hc hA hha hμ hγb
    (by norm_num : (0 : ℝ) < 1 / 2) hqB

/-- **Closed-form M-PSK average BER** (`2 ≤ M`, Table III & Eq. (27)) evaluated at
`returnSNRCDF`. -/
theorem returnSNR_mpskBER_eq
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ} {M : ℕ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hM : 2 ≤ M) :
    mpskBER M (returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar) =
      mpskDelta M * ∑ k ∈ Finset.Icc 1 (mpskNumTerms M),
        returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar (1 / 2) (mpskQ M k) := by
  rw [mpskBER_apply]
  exact returnSNR_avgBER_eq h0 h1 hbeta ha hb hc hA hha hμ hγb
    (by norm_num : (0 : ℝ) < 1 / 2)
    fun _ hk ↦ mpskQ_pos hM (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2

/-- Closed-form M-PSK average BER evaluated at `cdf (returnSNRMeasure ...)`. -/
theorem returnSNR_mpskBER_measure_eq
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ} {M : ℕ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hM : 2 ≤ M) :
    mpskBER M (cdf (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar)) =
      mpskDelta M * ∑ k ∈ Finset.Icc 1 (mpskNumTerms M),
        returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar (1 / 2) (mpskQ M k) := by
  rw [mpskBER_apply]
  exact returnSNR_avgBER_measure_eq h0 h1 hbeta ha hb hc hA hha hμ hγb
    (by norm_num : (0 : ℝ) < 1 / 2)
    fun _ hk ↦ mpskQ_pos hM (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2

/-- Conditional `erfc` expectation equality for M-PSK average BER (`2 ≤ M`). -/
theorem returnSNR_mpskBER_eq_expectation_erfc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar : ℝ} {M : ℕ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hM : 2 ≤ M)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    (mpskDelta M / 2) * ∑ k ∈ Finset.Icc 1 (mpskNumTerms M),
        ∫ ω, TauCeti.Real.erfc
          (Real.sqrt (mpskQ M k * (gammaBar * compositeGain (H_1 ω) (H_2 ω)))) ∂P =
      mpskDelta M * ∑ k ∈ Finset.Icc 1 (mpskNumTerms M),
        returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar (1 / 2) (mpskQ M k) :=
  returnSNR_avgBER_eq_expectation_erfc h0 h1 hbeta ha hb hc hA hha hμ hγb
    (fun _ hk ↦ mpskQ_pos hM (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2) hH1 hH2 hIndep

/-- `instantaneousSNR` specialization of `returnSNR_mpskBER_eq_expectation_erfc`. -/
theorem instantaneousSNR_mpskBER_eq_expectation_erfc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq : ℝ} {M : ℕ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq) (hM : 2 ≤ M)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    (mpskDelta M / 2) * ∑ k ∈ Finset.Icc 1 (mpskNumTerms M),
        ∫ ω, TauCeti.Real.erfc (Real.sqrt (mpskQ M k *
          instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
            (compositeGain (H_1 ω) (H_2 ω)))) ∂P =
      mpskDelta M * ∑ k ∈ Finset.Icc 1 (mpskNumTerms M),
        returnSNRBERIntegral alpha beta a b c A0 h_a mu_s
          (avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq) (1 / 2) (mpskQ M k) := by
  simpa only [instantaneousSNR_apply] using
    returnSNR_mpskBER_eq_expectation_erfc h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hs hP hσ2) hM hH1 hH2 hIndep

/-- **Closed-form M-QAM average BER** (`2 ≤ M`, Table III & Eq. (27)) evaluated at
`returnSNRCDF`. -/
theorem returnSNR_mqamBER_eq
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ} {M : ℕ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hM : 2 ≤ M) :
    mqamBER M (returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar) =
      mqamDelta M * ∑ k ∈ Finset.Icc 1 (mqamNumTerms M),
        returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar (1 / 2) (mqamQ M k) := by
  rw [mqamBER_apply]
  exact returnSNR_avgBER_eq h0 h1 hbeta ha hb hc hA hha hμ hγb
    (by norm_num : (0 : ℝ) < 1 / 2)
    fun _ hk ↦ mqamQ_pos hM (Finset.mem_Icc.1 hk).1

/-- Closed-form M-QAM average BER evaluated at `cdf (returnSNRMeasure ...)`. -/
theorem returnSNR_mqamBER_measure_eq
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ} {M : ℕ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hM : 2 ≤ M) :
    mqamBER M (cdf (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar)) =
      mqamDelta M * ∑ k ∈ Finset.Icc 1 (mqamNumTerms M),
        returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar (1 / 2) (mqamQ M k) := by
  rw [mqamBER_apply]
  exact returnSNR_avgBER_measure_eq h0 h1 hbeta ha hb hc hA hha hμ hγb
    (by norm_num : (0 : ℝ) < 1 / 2)
    fun _ hk ↦ mqamQ_pos hM (Finset.mem_Icc.1 hk).1

/-- Conditional `erfc` expectation equality for M-QAM average BER (`2 ≤ M`). -/
theorem returnSNR_mqamBER_eq_expectation_erfc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar : ℝ} {M : ℕ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hM : 2 ≤ M)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    (mqamDelta M / 2) * ∑ k ∈ Finset.Icc 1 (mqamNumTerms M),
        ∫ ω, TauCeti.Real.erfc
          (Real.sqrt (mqamQ M k * (gammaBar * compositeGain (H_1 ω) (H_2 ω)))) ∂P =
      mqamDelta M * ∑ k ∈ Finset.Icc 1 (mqamNumTerms M),
        returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar (1 / 2) (mqamQ M k) :=
  returnSNR_avgBER_eq_expectation_erfc h0 h1 hbeta ha hb hc hA hha hμ hγb
    (fun _ hk ↦ mqamQ_pos hM (Finset.mem_Icc.1 hk).1) hH1 hH2 hIndep

/-- `instantaneousSNR` specialization of `returnSNR_mqamBER_eq_expectation_erfc`. -/
theorem instantaneousSNR_mqamBER_eq_expectation_erfc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq : ℝ} {M : ℕ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq) (hM : 2 ≤ M)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    (mqamDelta M / 2) * ∑ k ∈ Finset.Icc 1 (mqamNumTerms M),
        ∫ ω, TauCeti.Real.erfc (Real.sqrt (mqamQ M k *
          instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
            (compositeGain (H_1 ω) (H_2 ω)))) ∂P =
      mqamDelta M * ∑ k ∈ Finset.Icc 1 (mqamNumTerms M),
        returnSNRBERIntegral alpha beta a b c A0 h_a mu_s
          (avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq) (1 / 2) (mqamQ M k) := by
  simpa only [instantaneousSNR_apply] using
    returnSNR_mqamBER_eq_expectation_erfc h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hs hP hσ2) hM hH1 hH2 hIndep

/-- **Closed-form OOK average BER** (Table III & Eq. (27)) evaluated at `returnSNRCDF`. -/
theorem returnSNR_ookBER_eq
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar) :
    ookBER (returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar) =
      returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar (1 / 2) (1 / 2) := by
  rw [ookBER_eq]
  exact berIntegral_returnSNRCDF h0 h1 hbeta ha hb hc hA hha hμ hγb
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)

/-- Closed-form OOK average BER evaluated at `cdf (returnSNRMeasure ...)`. -/
theorem returnSNR_ookBER_measure_eq
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar) :
    ookBER (cdf (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar)) =
      returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar (1 / 2) (1 / 2) := by
  rw [show cdf (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar) =
      returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar from
      funext (cdf_returnSNRMeasure_eq h0 h1 hbeta ha hb hc hA hha hμ hγb)]
  exact returnSNR_ookBER_eq h0 h1 hbeta ha hb hc hA hha hμ hγb

/-- Conditional `erfc` expectation equality for OOK average BER. -/
theorem returnSNR_ookBER_eq_expectation_erfc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    (1 / 2) * ∫ ω, TauCeti.Real.erfc
        (Real.sqrt ((1 / 2) * (gammaBar * compositeGain (H_1 ω) (H_2 ω)))) ∂P =
      returnSNRBERIntegral alpha beta a b c A0 h_a mu_s gammaBar (1 / 2) (1 / 2) :=
  berIntegral_returnSNR_eq_expectation_erfc h0 h1 hbeta ha hb hc hA hha hμ hγb
    (by norm_num : (0 : ℝ) < 1 / 2) hH1 hH2 hIndep

/-- `instantaneousSNR` specialization of `returnSNR_ookBER_eq_expectation_erfc`. -/
theorem instantaneousSNR_ookBER_eq_expectation_erfc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    (1 / 2) * ∫ ω, TauCeti.Real.erfc (Real.sqrt ((1 / 2) *
        instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
          (compositeGain (H_1 ω) (H_2 ω)))) ∂P =
      returnSNRBERIntegral alpha beta a b c A0 h_a mu_s
        (avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq) (1 / 2) (1 / 2) := by
  simpa only [instantaneousSNR_apply] using
    returnSNR_ookBER_eq_expectation_erfc h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hs hP hσ2) hH1 hH2 hIndep

end TableIIIClosedForm

end Papers.arxiv_2511_09680

end
