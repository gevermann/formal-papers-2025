module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songita Das and Gourab Ghatak, "Analysis of Age-Energy Trade-off in IoT Networks Using Stochastic
Geometry", arXiv:2501.10743 (v1), https://arxiv.org/abs/2501.10743. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_10743.PlanarNetworkBridge

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Explicit Counterexamples Refuting Literal Theorems 1, 2, and 3 Display Formulas

This module provides explicit positive-parameter counterexamples (`counterJspParams`) proving under
standard Lean axioms that the literal Theorems 1–3 display formulas in `arXiv:2501.10743v1`
(`paperJspLowerCaseB`, `paperJspUpper`, `paperJspLowerCaseC`, which multiply unnormalized Lemma 1
marginals `paperNearestDistPDF` and `paperFarthestDistPDF` and use Erlang shape `k` instead of
`k - 1`) disagree strictly with both the repaired Poisson-order-statistic expressions
(`repairedJspLowerCaseB`, `repairedJspUpper`, `repairedJspLowerCaseC`) and the whole-$\mathbb{R}^2$
planar-network JSP bounds (`jointSuccessProbLower`, `jointSuccessProbUpper`,
`jointSuccessProbLowerCaseC` on `planarNetworkMeasure`).

## Main declarations

- `Papers.arxiv_2501_10743.counterJspParams`
- `Papers.arxiv_2501_10743.counterJspParams_isPositive`
- `Papers.arxiv_2501_10743.paperJspLowerCaseB_ne_repairedJspLowerCaseB`
- `Papers.arxiv_2501_10743.paperJspLowerCaseB_ne_jointSuccessProbLower_planarNetwork`
- `Papers.arxiv_2501_10743.paperJspUpper_ne_repairedJspUpper`
- `Papers.arxiv_2501_10743.paperJspUpper_ne_jointSuccessProbUpper_planarNetwork`
- `Papers.arxiv_2501_10743.paperJspLowerCaseC_ne_repairedJspLowerCaseC`
- `Papers.arxiv_2501_10743.paperJspLowerCaseC_ne_jointSuccessProbLowerCaseC_planarNetwork`

## Source correspondence

- Section III, Theorem 1 (`\eqref{theorem1eq}`, `Main_Document_Double_Column.tex:336-358`):
  `paperJspLowerCaseB_ne_repairedJspLowerCaseB`,
  `paperJspLowerCaseB_ne_jointSuccessProbLower_planarNetwork`.
- Section III, Theorem 2 (`\eqref{theoremUeq}`, `Main_Document_Double_Column.tex:359-373`):
  `paperJspUpper_ne_repairedJspUpper`,
  `paperJspUpper_ne_jointSuccessProbUpper_planarNetwork`.
- Section III, Theorem 3 (`\eqref{theorem1eqC}`, `Main_Document_Double_Column.tex:374-387`):
  `paperJspLowerCaseC_ne_repairedJspLowerCaseC`,
  `paperJspLowerCaseC_ne_jointSuccessProbLowerCaseC_planarNetwork`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_10743

open Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-- Explicit positive parameter tuple (`lam = 1 / (2 * π)`, `radius = 1`, mean disk count
$\lambda \pi R^2 = 1/2$, small $E_{\mathrm{th}} = 1/100$ and $\beta = 2^{1/5} - 1 < 1/4$) used to
refute the literal Theorems 1–3 display formulas (`paperJspLowerCaseB`, `paperJspUpper`,
`paperJspLowerCaseC`). -/
@[expose] def counterJspParams : NetworkParams where
  lam := 1 / (2 * Real.pi)
  radius := 1
  pathLoss := 2
  txPower := 100
  efficiency := 1
  slotDuration := 1
  slotFraction := 1 / 2
  bandwidth := 10
  packetBits := 1
  energyThreshold := 1 / 100

/-- `counterJspParams` satisfies `NetworkParams.IsPositive`. -/
theorem counterJspParams_isPositive : counterJspParams.IsPositive := by
  rw [networkParams_isPositive_iff]
  dsimp [counterJspParams]
  refine ⟨div_pos one_pos (mul_pos two_pos Real.pi_pos), ?_⟩
  norm_num

private lemma counterJspParams_mean :
    counterJspParams.lam * Real.pi * counterJspParams.radius ^ 2 = 1 / 2 := by
  dsimp [counterJspParams]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma exp_neg_half_bounds :
    (20 : ℝ) / 33 < Real.exp (-(1 / 2 : ℝ)) ∧ Real.exp (-(1 / 2 : ℝ)) < 25 / 41 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hlow : (41 : ℝ) / 25 < Real.exp (1 / 2 : ℝ) := by
    nlinarith [Real.exp_one_gt_d9]
  have hhigh : Real.exp (1 / 2 : ℝ) < 33 / 20 := by
    nlinarith [Real.exp_one_lt_d9]
  rw [Real.exp_neg]
  constructor
  · have : (33 / 20 : ℝ)⁻¹ < (Real.exp (1 / 2 : ℝ))⁻¹ :=
      inv_strictAnti₀ hexp_pos hhigh
    linarith
  · have : (Real.exp (1 / 2 : ℝ))⁻¹ < (41 / 25 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hlow
    linarith

private lemma sirThreshold_counterJspParams_lt :
    sirThreshold counterJspParams < 1 / 4 := by
  rw [sirThreshold_def, requiredRate_def]
  dsimp [counterJspParams]
  have hexp : (1 : ℝ) / ((1 - 1 / 2) * 1) / 10 = 1 / 5 := by norm_num
  rw [hexp]
  have hrpow : ((5 / 4 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 5 / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : (2 : ℝ) ^ (1 / 5 : ℝ) < ((5 / 4 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [hrpow] at hlt
  linarith

private lemma gammaMeasure_two_Ioc_zero_two :
    (gammaMeasure (2 : ℝ) 1).real (Set.Ioc 0 2) = 1 - 3 * Real.exp (-2) := by
  let _ : IsProbabilityMeasure (gammaMeasure (2 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure two_pos one_pos
  have h1 : (gammaMeasure (2 : ℝ) 1).real (Set.Ioc 0 2) =
      ∫ z, (Set.Ioc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) z ∂gammaMeasure 2 1 := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, TauCeti.Probability.integral_gammaMeasure_eq two_pos one_pos]
  have hcongr : (fun x : ℝ ↦
      gammaPDFReal 2 1 x • (Set.Ioc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x) =
      (Set.Ioc (0 : ℝ) 2).indicator (gammaPDFReal 2 1) := by
    ext x
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 2
    · simp [hx]
    · simp [hx]
  rw [hcongr, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hpdf : Set.EqOn (gammaPDFReal 2 1) (fun z : ℝ ↦ z * Real.exp (-z)) (Set.uIcc 0 2) := by
    intro z hz
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hz
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, TauCeti.Probability.gammaPDFReal_nat_eq (by omega : 1 ≤ 2) hz.1]
    simp
  have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 2,
      HasDerivAt (fun x : ℝ ↦ -(x + 1) * Real.exp (-x)) (z * Real.exp (-z)) z := by
    intro z _
    have ha : HasDerivAt (fun x : ℝ ↦ -(x + 1)) (-1) z :=
      ((hasDerivAt_id z).add_const 1).neg
    have hb : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-z) * (-1)) z :=
      (hasDerivAt_neg z).exp
    convert ha.mul hb using 1
    ring
  have hcont : Continuous (fun x : ℝ ↦ -(x + 1) * Real.exp (-x)) := by fun_prop
  have hint : IntervalIntegrable (fun z : ℝ ↦ z * Real.exp (-z)) volume 0 2 :=
    (by fun_prop : Continuous (fun z : ℝ ↦ z * Real.exp (-z))).intervalIntegrable 0 2
  rw [intervalIntegral.integral_congr hpdf,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 2)
      hcont.continuousOn hderiv hint]
  norm_num
  ring

private lemma condFadingProbLower_counterJspParams_ge {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hd₁_le : d₁ ≤ 1)
    (hdK : 0 < dK) :
    (80 : ℝ) / 231 < condFadingProbLower counterJspParams 2 d₁ dK := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (2 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure two_pos one_pos
  let Box : Set (ℝ × ℝ) := Set.Ioi (1 / 2 : ℝ) ×ˢ Set.Ioc (0 : ℝ) 2
  have hβ : sirThreshold counterJspParams < 1 / 4 := sirThreshold_counterJspParams_lt
  have hsub : Box ⊆ {q : ℝ × ℝ |
      counterJspParams.energyThreshold <
        minHarvestedEnergyRadial counterJspParams d₁ dK q.1 q.2 ∧
      sirThreshold counterJspParams < minSirRadial q.1 q.2} := by
    rintro ⟨g₁, z⟩ ⟨hg₁, hz0, hz2⟩
    rw [Set.mem_Ioi] at hg₁
    have hd₁_sq : d₁ ^ (2 : ℝ) ≤ 1 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    have hd₁_neg : 1 ≤ d₁ ^ (-counterJspParams.pathLoss) := by
      change 1 ≤ d₁ ^ (-(2 : ℝ))
      rw [Real.rpow_neg hd₁.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hd₁ 2)).mpr hd₁_sq
    constructor
    · rw [minHarvestedEnergyRadial_def]
      change (1 : ℝ) / 100 < 1 * (1 / 2) * 1 * 100 *
        (g₁ * d₁ ^ (-counterJspParams.pathLoss) + dK ^ (-counterJspParams.pathLoss) * z)
      have hg₁_pos : 0 < g₁ := by linarith
      have hdK_term : 0 ≤ dK ^ (-counterJspParams.pathLoss) * z :=
        mul_nonneg (Real.rpow_nonneg hdK.le _) hz0.le
      have hterm1 : (1 / 2 : ℝ) < g₁ * d₁ ^ (-counterJspParams.pathLoss) := by
        nlinarith
      linarith
    · rw [minSirRadial_def, lt_div_iff₀ hz0]
      have hz2' : sirThreshold counterJspParams * z ≤ (1 / 4 : ℝ) * 2 := by
        have hβ0 : 0 ≤ sirThreshold counterJspParams :=
          (sirThreshold_pos counterJspParams_isPositive).le
        nlinarith
      linarith
  have hbox_meas : ((expMeasure 1).prod (gammaMeasure (2 : ℝ) 1)).real Box =
      Real.exp (-(1 / 2 : ℝ)) * (1 - 3 * Real.exp (-2)) := by
    dsimp [Box]
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, TauCeti.Probability.measureReal_Ioi_expMeasure one_pos (1 / 2),
      ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), gammaMeasure_two_Ioc_zero_two]
    norm_num
  have hexp_b := exp_neg_half_bounds
  have hexp2 : Real.exp (-2) < 1 / 7 := by
    have hpow : Real.exp (-2) = (Real.exp (-(1 / 2 : ℝ))) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hlt4 : (Real.exp (-(1 / 2 : ℝ))) ^ 4 < (25 / 41 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hexp_b.2 (Real.exp_pos _).le (by norm_num)
    linarith [show (25 / 41 : ℝ) ^ 4 < 1 / 7 by norm_num]
  have hprod_lt : (80 : ℝ) / 231 < Real.exp (-(1 / 2 : ℝ)) * (1 - 3 * Real.exp (-2)) := by
    have hgam_lt : (4 : ℝ) / 7 < 1 - 3 * Real.exp (-2) := by linarith
    nlinarith [hexp_b.1]
  rw [condFadingProbLower_def, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
  exact hprod_lt.trans_le (hbox_meas ▸ measureReal_mono hsub)

private lemma paperNearestDistPDF_nonneg {lam R r : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    (hr : 0 ≤ r) : 0 ≤ paperNearestDistPDF lam R r := by
  have hden := probReal_diskCount_ge_two_pos hlam hR
  have hpi := Real.pi_pos
  rw [paperNearestDistPDF_def]
  exact div_nonneg (by positivity) hden.le

private lemma paperFarthestDistPDF_nonneg {lam R r : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    (hr : 0 ≤ r) : 0 ≤ paperFarthestDistPDF lam R r := by
  have hden := probReal_diskCount_ge_two_pos hlam hR
  have hpi := Real.pi_pos
  rw [paperFarthestDistPDF_def]
  exact div_nonneg (by positivity) hden.le

private lemma paperNearestDistPDF_le {lam R r : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    paperNearestDistPDF lam R r ≤
      (2 * lam * Real.pi * R) /
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) := by
  have hden := probReal_diskCount_ge_two_pos hlam hR
  have hpi := Real.pi_pos
  rw [paperNearestDistPDF_def]
  refine div_le_div_of_nonneg_right ?_ hden.le
  have hexp : Real.exp (-(lam * Real.pi * r ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc 2 * lam * Real.pi * r * Real.exp (-(lam * Real.pi * r ^ 2))
      ≤ 2 * lam * Real.pi * r * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 * lam * Real.pi * r := mul_one _
    _ ≤ 2 * lam * Real.pi * R :=
        mul_le_mul_of_nonneg_left hrR (by positivity)

private lemma paperFarthestDistPDF_le {lam R r : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    paperFarthestDistPDF lam R r ≤
      (2 * lam * Real.pi * R) /
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) := by
  have hden := probReal_diskCount_ge_two_pos hlam hR
  have hpi := Real.pi_pos
  rw [paperFarthestDistPDF_def]
  refine div_le_div_of_nonneg_right ?_ hden.le
  have hdiff : 0 ≤ lam * Real.pi * (R ^ 2 - r ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by nlinarith))
  have hexp : Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  calc 2 * lam * Real.pi * r * Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2)))
      ≤ 2 * lam * Real.pi * r * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 * lam * Real.pi * r := mul_one _
    _ ≤ 2 * lam * Real.pi * R :=
        mul_le_mul_of_nonneg_left hrR (by positivity)

private lemma integral_triangle_paperNearest_mul_paperFarthest {lam R : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) :
    ∫ r₁ in (0 : ℝ)..R, ∫ rK in r₁..R,
      paperNearestDistPDF lam R r₁ * paperFarthestDistPDF lam R rK =
      (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))⁻¹ := by
  let denom : ℝ := 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))
  have hden_pos : 0 < denom := probReal_diskCount_ge_two_pos hlam hR
  have hden : denom ≠ 0 := hden_pos.ne'
  have hinner : ∀ r₁ ∈ Set.uIcc (0 : ℝ) R,
      ∫ rK in r₁..R, paperNearestDistPDF lam R r₁ * paperFarthestDistPDF lam R rK =
        (2 * lam * Real.pi * r₁ * Real.exp (-(lam * Real.pi * r₁ ^ 2)) -
          2 * lam * Real.pi * r₁ * Real.exp (-(lam * Real.pi * R ^ 2))) / denom ^ 2 := by
    intro r₁ hr₁
    rw [Set.uIcc_of_le hR.le] at hr₁
    rw [intervalIntegral.integral_const_mul]
    have hderivK : ∀ x ∈ Set.Ioo r₁ R,
        HasDerivAt (fun t : ℝ ↦ Real.exp (-(lam * Real.pi * (R ^ 2 - t ^ 2))) / denom)
          (paperFarthestDistPDF lam R x) x := by
      intro x _
      have hd : HasDerivAt (fun t : ℝ ↦ -(lam * Real.pi * (R ^ 2 - t ^ 2)))
          (2 * lam * Real.pi * x) x := by
        convert (((hasDerivAt_pow 2 x).const_sub (R ^ 2)).const_mul (lam * Real.pi)).neg using 1
        ring
      convert hd.exp.div_const denom using 1
      rw [paperFarthestDistPDF_def]
      dsimp [denom]
      ring
    have hcontK : Continuous (fun t : ℝ ↦ Real.exp (-(lam * Real.pi * (R ^ 2 - t ^ 2))) / denom) :=
      by fun_prop
    have hcontPDF : Continuous (paperFarthestDistPDF lam R) := by
      rw [funext (paperFarthestDistPDF_def lam R)]
      fun_prop
    have hintK : IntervalIntegrable (paperFarthestDistPDF lam R) volume r₁ R :=
      hcontPDF.intervalIntegrable r₁ R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr₁.2
      hcontK.continuousOn hderivK hintK]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
    rw [paperNearestDistPDF_def]
    change (2 * lam * Real.pi * r₁ * Real.exp (-(lam * Real.pi * r₁ ^ 2)) / denom) *
        (1 / denom - Real.exp (-(lam * Real.pi * (R ^ 2 - r₁ ^ 2))) / denom) = _
    have hexp_mul : Real.exp (-(lam * Real.pi * r₁ ^ 2)) *
        Real.exp (-(lam * Real.pi * (R ^ 2 - r₁ ^ 2))) =
        Real.exp (-(lam * Real.pi * R ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (2 * lam * Real.pi * r₁ * Real.exp (-(lam * Real.pi * r₁ ^ 2)) / denom) *
          (1 / denom - Real.exp (-(lam * Real.pi * (R ^ 2 - r₁ ^ 2))) / denom)
        = (2 * lam * Real.pi * r₁ * Real.exp (-(lam * Real.pi * r₁ ^ 2)) -
            2 * lam * Real.pi * r₁ *
              (Real.exp (-(lam * Real.pi * r₁ ^ 2)) *
                Real.exp (-(lam * Real.pi * (R ^ 2 - r₁ ^ 2))))) / denom ^ 2 := by ring
      _ = (2 * lam * Real.pi * r₁ * Real.exp (-(lam * Real.pi * r₁ ^ 2)) -
            2 * lam * Real.pi * r₁ * Real.exp (-(lam * Real.pi * R ^ 2))) / denom ^ 2 := by
          rw [hexp_mul]
  let g : ℝ → ℝ := fun r₁ ↦
    (2 * lam * Real.pi * r₁ * Real.exp (-(lam * Real.pi * r₁ ^ 2)) -
      2 * lam * Real.pi * r₁ * Real.exp (-(lam * Real.pi * R ^ 2))) / denom ^ 2
  let G : ℝ → ℝ := fun r₁ ↦
    (-Real.exp (-(lam * Real.pi * r₁ ^ 2)) -
      lam * Real.pi * r₁ ^ 2 * Real.exp (-(lam * Real.pi * R ^ 2))) / denom ^ 2
  have hderiv1 : ∀ r₁ ∈ Set.Ioo (0 : ℝ) R, HasDerivAt G (g r₁) r₁ := by
    intro r₁ _
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(lam * Real.pi * t ^ 2))
        (-(2 * lam * Real.pi * r₁)) r₁ := by
      convert ((hasDerivAt_pow 2 r₁).const_mul (lam * Real.pi)).neg using 1
      ring
    have hd2 : HasDerivAt (fun t : ℝ ↦
        lam * Real.pi * t ^ 2 * Real.exp (-(lam * Real.pi * R ^ 2)))
        (2 * lam * Real.pi * r₁ * Real.exp (-(lam * Real.pi * R ^ 2))) r₁ := by
      convert ((hasDerivAt_pow 2 r₁).const_mul (lam * Real.pi)).mul_const
        (Real.exp (-(lam * Real.pi * R ^ 2))) using 1
      ring
    convert (hd1.exp.neg.sub hd2).div_const (denom ^ 2) using 1
    dsimp [g]
    ring
  have hcontG : Continuous G := by dsimp [G]; fun_prop
  have hintG : IntervalIntegrable g volume 0 R :=
    (by dsimp [g]; fun_prop : Continuous g).intervalIntegrable 0 R
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hcontG.continuousOn hderiv1 hintG]
  have hdiv : G R - G 0 = denom / denom ^ 2 := by
    dsimp [G, denom]
    simp only [zero_pow two_ne_zero, mul_zero, neg_zero, Real.exp_zero]
    ring
  rw [hdiv, show (denom / denom ^ 2 : ℝ) = denom⁻¹ by field_simp [hden]]

private lemma paperJsp_triangle_bounds {lam R c : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    {f g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_bounds : ∀ x y, 0 ≤ g x y ∧ g x y ≤ 1)
    (hfg : ∀ r₁ rK, 0 < r₁ → 0 < rK → f r₁ rK = g r₁ rK)
    (hc : ∀ r₁ rK, 0 < r₁ → r₁ ≤ rK → rK ≤ R → c ≤ g r₁ rK) :
    0 ≤ (∫ r₁ in (0 : ℝ)..R, ∫ rK in r₁..R,
          f r₁ rK * paperNearestDistPDF lam R r₁ * paperFarthestDistPDF lam R rK) ∧
      (∫ r₁ in (0 : ℝ)..R, ∫ rK in r₁..R,
          f r₁ rK * paperNearestDistPDF lam R r₁ * paperFarthestDistPDF lam R rK) ≤
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))⁻¹ ∧
      c * (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))⁻¹ ≤
        (∫ r₁ in (0 : ℝ)..R, ∫ rK in r₁..R,
          f r₁ rK * paperNearestDistPDF lam R r₁ * paperFarthestDistPDF lam R rK) := by
  let denom : ℝ := 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))
  let M : ℝ := (2 * lam * Real.pi * R) / denom
  have hden : 0 < denom := probReal_diskCount_ge_two_pos hlam hR
  have hpi := Real.pi_pos
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 ≤ R}
  have hT_meas : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have hT_sub : T ⊆ Set.Ioc 0 R ×ˢ Set.Ioc 0 R := by
    rintro ⟨r₁, rK⟩ ⟨hr₁, h1K, hKR⟩
    exact ⟨⟨hr₁, h1K.le.trans hKR⟩, ⟨hr₁.trans h1K, hKR⟩⟩
  have hvol : (volume.prod volume) (Set.Ioc 0 R ×ˢ Set.Ioc 0 R) < ⊤ := by
    rw [Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hbox_int : Integrable
      ((Set.Ioc 0 R ×ˢ Set.Ioc 0 R).indicator (fun _ : ℝ × ℝ ↦ M * M))
      (volume.prod volume) :=
    (integrableOn_const hvol.ne).integrable_indicator
      (measurableSet_Ioc.prod measurableSet_Ioc)
  have hnear_cont : Continuous (paperNearestDistPDF lam R) := by
    rw [funext (paperNearestDistPDF_def lam R)]
    fun_prop
  have hfar_cont : Continuous (paperFarthestDistPDF lam R) := by
    rw [funext (paperFarthestDistPDF_def lam R)]
    fun_prop
  have hnear_meas : Measurable (paperNearestDistPDF lam R) := hnear_cont.measurable
  have hfar_meas : Measurable (paperFarthestDistPDF lam R) := hfar_cont.measurable
  let F : ℝ × ℝ → ℝ := T.indicator fun q ↦
    g q.1 q.2 * paperNearestDistPDF lam R q.1 * paperFarthestDistPDF lam R q.2
  let G : ℝ × ℝ → ℝ := T.indicator fun q ↦
    paperNearestDistPDF lam R q.1 * paperFarthestDistPDF lam R q.2
  have hF_meas : Measurable F :=
    ((hg_meas.mul (hnear_meas.comp measurable_fst)).mul
      (hfar_meas.comp measurable_snd)).indicator hT_meas
  have hG_meas : Measurable G :=
    ((hnear_meas.comp measurable_fst).mul
      (hfar_meas.comp measurable_snd)).indicator hT_meas
  have hF_nonneg : ∀ q, 0 ≤ F q := fun q ↦ Set.indicator_nonneg (fun p hp ↦ by
    have hp' := hT_sub hp
    exact mul_nonneg (mul_nonneg (hg_bounds p.1 p.2).1
      (paperNearestDistPDF_nonneg hlam hR hp'.1.1.le))
      (paperFarthestDistPDF_nonneg hlam hR hp'.2.1.le)) _
  have hG_nonneg : ∀ q, 0 ≤ G q := fun q ↦ Set.indicator_nonneg (fun p hp ↦ by
    have hp' := hT_sub hp
    exact mul_nonneg (paperNearestDistPDF_nonneg hlam hR hp'.1.1.le)
      (paperFarthestDistPDF_nonneg hlam hR hp'.2.1.le)) _
  have hF_le_G : ∀ q, F q ≤ G q := fun q ↦ by
    by_cases hq : q ∈ T
    · simp only [F, G, Set.indicator_of_mem hq]
      have hq' := hT_sub hq
      have h1 := paperNearestDistPDF_nonneg hlam hR hq'.1.1.le
      have h2 := paperFarthestDistPDF_nonneg hlam hR hq'.2.1.le
      calc g q.1 q.2 * paperNearestDistPDF lam R q.1 * paperFarthestDistPDF lam R q.2
          ≤ 1 * paperNearestDistPDF lam R q.1 * paperFarthestDistPDF lam R q.2 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hg_bounds q.1 q.2).2 h1) h2
        _ = paperNearestDistPDF lam R q.1 * paperFarthestDistPDF lam R q.2 := by ring
    · simp [F, G, Set.indicator_of_notMem hq]
  have hG_le_box : ∀ q, ‖G q‖ ≤
      ((Set.Ioc 0 R ×ˢ Set.Ioc 0 R).indicator (fun _ : ℝ × ℝ ↦ M * M)) q := fun q ↦ by
    rw [Real.norm_of_nonneg (hG_nonneg q)]
    by_cases hq : q ∈ T
    · have hq' := hT_sub hq
      dsimp only [G]
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq']
      exact mul_le_mul (paperNearestDistPDF_le hlam hR hq'.1.1.le hq'.1.2)
        (paperFarthestDistPDF_le hlam hR hq'.2.1.le hq'.2.2)
        (paperFarthestDistPDF_nonneg hlam hR hq'.2.1.le) hM
    · dsimp only [G]
      rw [Set.indicator_of_notMem hq]
      exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hM hM) _
  have hG_int : Integrable G (volume.prod volume) :=
    hbox_int.mono' hG_meas.aestronglyMeasurable (Filter.Eventually.of_forall hG_le_box)
  have hF_int : Integrable F (volume.prod volume) :=
    hG_int.mono' hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (hF_nonneg q)]
      exact hF_le_G q)
  have hF_eq : ∫ q, F q ∂(volume.prod volume) =
      ∫ r₁ in (0 : ℝ)..R, ∫ rK in r₁..R,
        f r₁ rK * paperNearestDistPDF lam R r₁ * paperFarthestDistPDF lam R rK := by
    rw [MeasureTheory.integral_prod _ hF_int, intervalIntegral.integral_of_le hR.le,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r₁ ↦ ?_)
    by_cases hr₁ : r₁ ∈ Set.Ioc 0 R
    · dsimp only
      rw [Set.indicator_of_mem hr₁, intervalIntegral.integral_of_le hr₁.2,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun rK ↦ ?_)
      by_cases hrK : rK ∈ Set.Ioc r₁ R
      · have hmem : (r₁, rK) ∈ T := ⟨hr₁.1, hrK.1, hrK.2⟩
        dsimp only [F]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hrK,
          hfg r₁ rK hr₁.1 (hr₁.1.trans hrK.1)]
      · have hnot : (r₁, rK) ∉ T := fun ⟨_, h1K, hKR⟩ ↦ hrK ⟨h1K, hKR⟩
        dsimp only [F]
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hrK]
    · dsimp only
      rw [Set.indicator_of_notMem hr₁]
      have hzero : ∀ rK, F (r₁, rK) = 0 := fun rK ↦ Set.indicator_of_notMem
        (fun hmem ↦ hr₁ (hT_sub hmem).1) _
      simp_rw [hzero, integral_zero]
  have hG_eq : ∫ q, G q ∂(volume.prod volume) =
      ∫ r₁ in (0 : ℝ)..R, ∫ rK in r₁..R,
        paperNearestDistPDF lam R r₁ * paperFarthestDistPDF lam R rK := by
    rw [MeasureTheory.integral_prod _ hG_int, intervalIntegral.integral_of_le hR.le,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r₁ ↦ ?_)
    by_cases hr₁ : r₁ ∈ Set.Ioc 0 R
    · dsimp only
      rw [Set.indicator_of_mem hr₁, intervalIntegral.integral_of_le hr₁.2,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun rK ↦ ?_)
      by_cases hrK : rK ∈ Set.Ioc r₁ R
      · have hmem : (r₁, rK) ∈ T := ⟨hr₁.1, hrK.1, hrK.2⟩
        dsimp only [G]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hrK]
      · have hnot : (r₁, rK) ∉ T := fun ⟨_, h1K, hKR⟩ ↦ hrK ⟨h1K, hKR⟩
        dsimp only [G]
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hrK]
    · dsimp only
      rw [Set.indicator_of_notMem hr₁]
      have hzero : ∀ rK, G (r₁, rK) = 0 := fun rK ↦ Set.indicator_of_notMem
        (fun hmem ↦ hr₁ (hT_sub hmem).1) _
      simp_rw [hzero, integral_zero]
  have hG_val : ∫ q, G q ∂(volume.prod volume) = denom⁻¹ := by
    rw [hG_eq, integral_triangle_paperNearest_mul_paperFarthest hlam hR]
  have hc_le : ∀ q, c * G q ≤ F q := fun q ↦ by
    by_cases hq : q ∈ T
    · simp only [F, G, Set.indicator_of_mem hq]
      have hq' := hT_sub hq
      have h1 := paperNearestDistPDF_nonneg hlam hR hq'.1.1.le
      have h2 := paperFarthestDistPDF_nonneg hlam hR hq'.2.1.le
      have hc' : c ≤ g q.1 q.2 := hc q.1 q.2 hq.1 hq.2.1.le hq.2.2
      calc c * (paperNearestDistPDF lam R q.1 * paperFarthestDistPDF lam R q.2)
          = (c * paperNearestDistPDF lam R q.1) * paperFarthestDistPDF lam R q.2 := by ring
        _ ≤ (g q.1 q.2 * paperNearestDistPDF lam R q.1) * paperFarthestDistPDF lam R q.2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' h1) h2
    · simp [F, G, Set.indicator_of_notMem hq]
  rw [← hF_eq]
  refine ⟨integral_nonneg hF_nonneg, ?_, ?_⟩
  · calc ∫ q, F q ∂(volume.prod volume)
        ≤ ∫ q, G q ∂(volume.prod volume) := integral_mono hF_int hG_int hF_le_G
      _ = denom⁻¹ := hG_val
  · calc c * denom⁻¹
        = c * ∫ q, G q ∂(volume.prod volume) := by rw [hG_val]
      _ = ∫ q, c * G q ∂(volume.prod volume) := (integral_const_mul c G).symm
      _ ≤ ∫ q, F q ∂(volume.prod volume) :=
          integral_mono (hG_int.const_mul c) hF_int hc_le

private lemma paperJsp_nearest_bounds {lam R c : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    {f g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bounds : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hfg : ∀ r₁, 0 < r₁ → f r₁ = g r₁) (hc : ∀ r₁, 0 < r₁ → r₁ ≤ R → c ≤ g r₁) :
    0 ≤ (∫ r₁ in (0 : ℝ)..R, f r₁ * paperNearestDistPDF lam R r₁) ∧
      (∫ r₁ in (0 : ℝ)..R, f r₁ * paperNearestDistPDF lam R r₁) ≤
        (1 - Real.exp (-(lam * Real.pi * R ^ 2))) /
          (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) ∧
      c * ((1 - Real.exp (-(lam * Real.pi * R ^ 2))) /
          (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))) ≤
        (∫ r₁ in (0 : ℝ)..R, f r₁ * paperNearestDistPDF lam R r₁) := by
  let denom : ℝ := 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))
  have hden : 0 < denom := probReal_diskCount_ge_two_pos hlam hR
  have hnear_cont : Continuous (paperNearestDistPDF lam R) := by
    rw [funext (paperNearestDistPDF_def lam R)]
    fun_prop
  have hnear_int : IntegrableOn (paperNearestDistPDF lam R) (Set.Ioc 0 R) :=
    hnear_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_int : IntegrableOn (fun r₁ ↦ g r₁ * paperNearestDistPDF lam R r₁) (Set.Ioc 0 R) := by
    refine hnear_int.mono' (hg_meas.mul hnear_cont.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r₁ hr₁
    have hnn := paperNearestDistPDF_nonneg hlam hR hr₁.1.le
    rw [Real.norm_of_nonneg (mul_nonneg (hg_bounds r₁).1 hnn)]
    exact mul_le_of_le_one_left hnn (hg_bounds r₁).2
  have hcongr : ∫ r₁ in (0 : ℝ)..R, f r₁ * paperNearestDistPDF lam R r₁ =
      ∫ r₁ in Set.Ioc 0 R, g r₁ * paperNearestDistPDF lam R r₁ := by
    rw [intervalIntegral.integral_of_le hR.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun r₁ hr₁ ↦ ?_
    rw [hfg r₁ hr₁.1]
  have hnear_val : ∫ r₁ in Set.Ioc 0 R, paperNearestDistPDF lam R r₁ =
      (1 - Real.exp (-(lam * Real.pi * R ^ 2))) / denom := by
    rw [← intervalIntegral.integral_of_le hR.le, integral_paperNearestDistPDF_eq hlam hR]
  rw [hcongr]
  refine ⟨setIntegral_nonneg measurableSet_Ioc fun r₁ hr₁ ↦
      mul_nonneg (hg_bounds r₁).1 (paperNearestDistPDF_nonneg hlam hR hr₁.1.le), ?_, ?_⟩
  · calc ∫ r₁ in Set.Ioc 0 R, g r₁ * paperNearestDistPDF lam R r₁
        ≤ ∫ r₁ in Set.Ioc 0 R, paperNearestDistPDF lam R r₁ :=
          setIntegral_mono_on hg_int hnear_int measurableSet_Ioc fun r₁ hr₁ ↦
            mul_le_of_le_one_left (paperNearestDistPDF_nonneg hlam hR hr₁.1.le) (hg_bounds r₁).2
      _ = (1 - Real.exp (-(lam * Real.pi * R ^ 2))) / denom := hnear_val
  · calc c * ((1 - Real.exp (-(lam * Real.pi * R ^ 2))) / denom)
        = c * ∫ r₁ in Set.Ioc 0 R, paperNearestDistPDF lam R r₁ := by rw [hnear_val]
      _ = ∫ r₁ in Set.Ioc 0 R, c * paperNearestDistPDF lam R r₁ :=
          (integral_const_mul c (paperNearestDistPDF lam R)).symm
      _ ≤ ∫ r₁ in Set.Ioc 0 R, g r₁ * paperNearestDistPDF lam R r₁ :=
          setIntegral_mono_on (hnear_int.const_mul c) hg_int measurableSet_Ioc
            fun r₁ hr₁ ↦ mul_le_mul_of_nonneg_right (hc r₁ hr₁.1 hr₁.2)
              (paperNearestDistPDF_nonneg hlam hR hr₁.1.le)

private lemma counterJspParams_denom_lt :
    1 - (1 + counterJspParams.lam * Real.pi * counterJspParams.radius ^ 2) *
      Real.exp (-(counterJspParams.lam * Real.pi * counterJspParams.radius ^ 2)) < 1 / 11 := by
  rw [counterJspParams_mean]
  linarith [exp_neg_half_bounds.1]

private lemma counterJspParams_pmf2_gt :
    (5 : ℝ) / 66 < diskPoissonPMF counterJspParams.lam counterJspParams.radius 2 := by
  rw [diskPoissonPMF_def, counterJspParams_mean]
  norm_num
  linarith [exp_neg_half_bounds.1]

private lemma counterJsp_triangle_series_gt {I g : ℕ → ℝ → ℝ → ℝ}
    (hg_meas : ∀ {k}, 1 ≤ k → Measurable (Function.uncurry (g k)))
    (hg_bounds : ∀ {k}, 1 ≤ k → ∀ x y, 0 ≤ g k x y ∧ g k x y ≤ 1)
    (hfg : ∀ {k}, 1 ≤ k → ∀ r₁ rK, 0 < r₁ → 0 < rK → I k r₁ rK = g k r₁ rK)
    (hc2 : ∀ r₁ rK, 0 < r₁ → r₁ ≤ rK → rK ≤ counterJspParams.radius →
      (80 : ℝ) / 231 ≤ g 2 r₁ rK) :
    (1 : ℝ) / 11 < ∑' k : ℕ, if 2 ≤ k then
      diskPoissonPMF counterJspParams.lam counterJspParams.radius k *
        ∫ r₁ in (0 : ℝ)..counterJspParams.radius, ∫ rK in r₁..counterJspParams.radius,
          I k r₁ rK * paperNearestDistPDF counterJspParams.lam counterJspParams.radius r₁ *
            paperFarthestDistPDF counterJspParams.lam counterJspParams.radius rK
    else 0 := by
  let p := counterJspParams
  have hp := counterJspParams_isPositive
  have hlam : 0 < p.lam := hp.1
  have hR : 0 < p.radius := hp.2.1
  let denom : ℝ := 1 - (1 + p.lam * Real.pi * p.radius ^ 2) *
    Real.exp (-(p.lam * Real.pi * p.radius ^ 2))
  let term : ℕ → ℝ := fun k ↦
    if 2 ≤ k then
      diskPoissonPMF p.lam p.radius k *
        ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
          I k r₁ rK * paperNearestDistPDF p.lam p.radius r₁ * paperFarthestDistPDF p.lam p.radius rK
    else 0
  have hbnd : ∀ k : ℕ, 0 ≤ term k ∧ term k ≤ diskPoissonPMF p.lam p.radius k * denom⁻¹ := by
    intro k
    dsimp [term]
    split_ifs with hk
    · have hk1 : 1 ≤ k := by omega
      have ht := paperJsp_triangle_bounds (c := 0) hlam hR (hg_meas hk1) (hg_bounds hk1)
        (hfg hk1) (fun x y _ _ _ ↦ (hg_bounds hk1 x y).1)
      have hpmf := diskPoissonPMF_nonneg hlam.le p.radius k
      exact ⟨mul_nonneg hpmf ht.1, mul_le_mul_of_nonneg_left ht.2.1 hpmf⟩
    · have hpmf := diskPoissonPMF_nonneg hlam.le p.radius k
      have hden := probReal_diskCount_ge_two_pos hlam hR
      exact ⟨le_rfl, mul_nonneg hpmf (inv_nonneg.mpr hden.le)⟩
  have hsum : Summable term := by
    have hs : Summable (fun k : ℕ ↦
        (if 2 ≤ k then diskPoissonPMF p.lam p.radius k else 0) * denom⁻¹) :=
      (summable_diskPoissonPMF_ge_two hlam.le p.radius).mul_right denom⁻¹
    refine Summable.of_nonneg_of_le (fun k ↦ (hbnd k).1) (fun k ↦ ?_) hs
    by_cases hk : 2 ≤ k
    · rw [ite_eq_left hk]; exact (hbnd k).2
    · rw [ite_eq_right hk, zero_mul]; dsimp [term]; rw [ite_eq_right hk]
  have hterm2_le : term 2 ≤ ∑' k : ℕ, term k := hsum.le_tsum 2 (fun k _ ↦ (hbnd k).1)
  have ht2 := paperJsp_triangle_bounds (c := (80 : ℝ) / 231) hlam hR
    (hg_meas (by norm_num : 1 ≤ 2)) (hg_bounds (by norm_num : 1 ≤ 2))
    (hfg (by norm_num : 1 ≤ 2)) hc2
  have hden_pos : 0 < denom := probReal_diskCount_ge_two_pos hlam hR
  have hden_inv : (11 : ℝ) < denom⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hden_pos]
    dsimp [denom]; linarith [counterJspParams_denom_lt]
  have hpmf2 : (5 : ℝ) / 66 < diskPoissonPMF p.lam p.radius 2 := counterJspParams_pmf2_gt
  have hterm2_gt : (1 : ℝ) / 11 < term 2 := by
    have h1 : (80 : ℝ) / 231 * 11 < (80 : ℝ) / 231 * denom⁻¹ := by linarith
    have hlow : (5 : ℝ) / 66 * ((80 : ℝ) / 231 * 11) <
        diskPoissonPMF p.lam p.radius 2 * ((80 : ℝ) / 231 * denom⁻¹) := by
      have h2 : (0 : ℝ) ≤ (80 : ℝ) / 231 * 11 := by norm_num
      nlinarith [hpmf2, h1]
    have hlow_q : (1 : ℝ) / 11 < (5 : ℝ) / 66 * ((80 : ℝ) / 231 * 11) := by norm_num
    have ht_eq : term 2 = diskPoissonPMF p.lam p.radius 2 *
        ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
          I 2 r₁ rK * paperNearestDistPDF p.lam p.radius r₁ *
            paperFarthestDistPDF p.lam p.radius rK := by
      dsimp [term]
    rw [ht_eq]
    have hmul : diskPoissonPMF p.lam p.radius 2 * ((80 : ℝ) / 231 * denom⁻¹) ≤
        diskPoissonPMF p.lam p.radius 2 *
          ∫ r₁ in (0 : ℝ)..p.radius, ∫ rK in r₁..p.radius,
            I 2 r₁ rK * paperNearestDistPDF p.lam p.radius r₁ *
              paperFarthestDistPDF p.lam p.radius rK :=
      mul_le_mul_of_nonneg_left ht2.2.2 (diskPoissonPMF_nonneg hlam.le p.radius 2)
    linarith
  exact hterm2_gt.trans_le hterm2_le

/-- Counterexample refuting the literal Theorem 1 formula `paperJspLowerCaseB`
(`\eqref{theorem1eq}`, `Main_Document_Double_Column.tex:336-358`): on `counterJspParams` (which
satisfies `NetworkParams.IsPositive`), `paperJspLowerCaseB counterJspParams` strictly exceeds
`1 - (1 + λπR²) e^{-λπR²} ≥ repairedJspLowerCaseB counterJspParams`. -/
theorem paperJspLowerCaseB_ne_repairedJspLowerCaseB :
    paperJspLowerCaseB counterJspParams ≠ repairedJspLowerCaseB counterJspParams := by
  let p := counterJspParams
  have hp := counterJspParams_isPositive
  have hgt : (1 : ℝ) / 11 < paperJspLowerCaseB p := by
    rw [paperJspLowerCaseB_def]
    exact counterJsp_triangle_series_gt
      (I := fun k r₁ rK ↦ r1Integral p k r₁ rK + r2Integral p k r₁ rK)
      (g := condFadingProbLower p)
      (fun hk ↦ measurable_uncurry_condFadingProbLower p hk)
      (fun hk x y ↦ ⟨(condFadingProb_bounds p hk x y).1, (condFadingProb_bounds p hk x y).2.1⟩)
      (fun hk r₁ rK hr₁ hrK ↦ (fadingProbLower_eq_r1_add_r2 hp hk hr₁ hrK).symm)
      (fun r₁ rK hr₁ h1K hKR ↦ (condFadingProbLower_counterJspParams_ge hr₁
        (h1K.trans (by simpa [p, counterJspParams] using hKR)) (hr₁.trans_le h1K)).le)
  have hrep := repairedJsp_sandwich hp
  have hrep_lt : repairedJspLowerCaseB p < 1 / 11 := by
    have h1 : repairedJspLowerCaseB p ≤
        1 - (1 + p.lam * Real.pi * p.radius ^ 2) * Real.exp (-(p.lam * Real.pi * p.radius ^ 2)) :=
      hrep.2.1.trans (hrep.2.2.1.trans hrep.2.2.2.1)
    exact h1.trans_lt counterJspParams_denom_lt
  exact ne_of_gt (hrep_lt.trans hgt)

/-- Counterexample refuting equality between the literal Theorem 1 formula `paperJspLowerCaseB`
and the planar-network JSP lower bound `jointSuccessProbLower (planarNetworkMeasure ...)` on
`counterJspParams`. -/
theorem paperJspLowerCaseB_ne_jointSuccessProbLower_planarNetwork
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    paperJspLowerCaseB counterJspParams ≠
      jointSuccessProbLower (planarNetworkMeasure counterJspParams s₁)
        (planarNetworkState s₁) counterJspParams := by
  rw [jointSuccessProbLower_planarNetwork_eq counterJspParams_isPositive s₁]
  exact paperJspLowerCaseB_ne_repairedJspLowerCaseB

/-- Counterexample refuting the literal Theorem 2 formula `paperJspUpper` (`\eqref{theoremUeq}`,
`Main_Document_Double_Column.tex:359-373`): on `counterJspParams` (which satisfies
`NetworkParams.IsPositive`), `paperJspUpper counterJspParams` strictly exceeds
`1 - (1 + λπR²) e^{-λπR²} ≥ repairedJspUpper counterJspParams`. -/
theorem paperJspUpper_ne_repairedJspUpper :
    paperJspUpper counterJspParams ≠ repairedJspUpper counterJspParams := by
  let p := counterJspParams
  have hp := counterJspParams_isPositive
  have hlower_le_upper : ∀ r₁ rK, 0 < r₁ → r₁ ≤ rK → rK ≤ p.radius →
      (80 : ℝ) / 231 ≤ condFadingProbUpper p 2 r₁ rK := by
    intro r₁ rK hr₁ h1K hKR
    have hord := r1_add_r2_le_r5_add_r6_le_r3_add_r4 hp (m := 2) (by omega) hr₁ h1K
    rw [← fadingProbLower_eq_r1_add_r2 hp (m := 2) (by omega) hr₁ (hr₁.trans_le h1K),
      ← fadingProbUpper_eq_r3_add_r4 hp (m := 2) (by omega) hr₁ (hr₁.trans_le h1K)] at hord
    have hlow := condFadingProbLower_counterJspParams_ge hr₁
      (h1K.trans (by simpa [p, counterJspParams] using hKR)) (hr₁.trans_le h1K)
    exact hlow.le.trans (hord.2.1.trans hord.2.2.1)
  have hgt : (1 : ℝ) / 11 < paperJspUpper p := by
    rw [paperJspUpper_def]
    exact counterJsp_triangle_series_gt
      (I := fun k r₁ rK ↦ r3Integral p k r₁ rK + r4Integral p k r₁ rK)
      (g := condFadingProbUpper p)
      (fun hk ↦ measurable_uncurry_condFadingProbUpper p hk)
      (fun hk x y ↦ ⟨(condFadingProb_bounds p hk x y).2.2.1,
        (condFadingProb_bounds p hk x y).2.2.2.1⟩)
      (fun hk r₁ rK hr₁ hrK ↦ (fadingProbUpper_eq_r3_add_r4 hp hk hr₁ hrK).symm)
      hlower_le_upper
  have hrep_lt : repairedJspUpper p < 1 / 11 :=
    (repairedJsp_sandwich hp).2.2.2.1.trans_lt counterJspParams_denom_lt
  exact ne_of_gt (hrep_lt.trans hgt)

/-- Counterexample refuting equality between the literal Theorem 2 formula `paperJspUpper` and the
planar-network JSP upper bound `jointSuccessProbUpper (planarNetworkMeasure ...)` on
`counterJspParams`. -/
theorem paperJspUpper_ne_jointSuccessProbUpper_planarNetwork
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    paperJspUpper counterJspParams ≠
      jointSuccessProbUpper (planarNetworkMeasure counterJspParams s₁)
        (planarNetworkState s₁) counterJspParams := by
  rw [jointSuccessProbUpper_planarNetwork_eq counterJspParams_isPositive s₁]
  exact paperJspUpper_ne_repairedJspUpper

/-- Counterexample refuting the literal Theorem 3 formula `paperJspLowerCaseC`
(`\eqref{theorem1eqC}`, `Main_Document_Double_Column.tex:374-387`): on `counterJspParams` (which
satisfies `NetworkParams.IsPositive`), `paperJspLowerCaseC counterJspParams` strictly exceeds
`1 - (1 + λπR²) e^{-λπR²} ≥ repairedJspLowerCaseC counterJspParams`. -/
theorem paperJspLowerCaseC_ne_repairedJspLowerCaseC :
    paperJspLowerCaseC counterJspParams ≠ repairedJspLowerCaseC counterJspParams := by
  let p := counterJspParams
  have hp := counterJspParams_isPositive
  have hlam : 0 < p.lam := hp.1
  have hR : 0 < p.radius := hp.2.1
  have hm : p.lam * Real.pi * p.radius ^ 2 = 1 / 2 := counterJspParams_mean
  let denom : ℝ := 1 - (1 + p.lam * Real.pi * p.radius ^ 2) *
    Real.exp (-(p.lam * Real.pi * p.radius ^ 2))
  let frac : ℝ := (1 - Real.exp (-(p.lam * Real.pi * p.radius ^ 2))) / denom
  let term : ℕ → ℝ := fun k ↦
    if 2 ≤ k then
      diskPoissonPMF p.lam p.radius k *
        ∫ r₁ in (0 : ℝ)..p.radius,
          (r5Integral p k r₁ + r6Integral p k r₁) * paperNearestDistPDF p.lam p.radius r₁
    else 0
  have hden_pos : 0 < denom := probReal_diskCount_ge_two_pos hlam hR
  have hfrac_nonneg : 0 ≤ frac := by
    dsimp [frac]
    refine div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)) hden_pos.le
    have := Real.pi_pos
    exact neg_nonpos.mpr (by positivity)
  have hbnd : ∀ k : ℕ, 0 ≤ term k ∧ term k ≤ diskPoissonPMF p.lam p.radius k * frac := by
    intro k
    dsimp [term]
    split_ifs with hk
    · have hk1 : 1 ≤ k := by omega
      have ht := paperJsp_nearest_bounds (c := 0) hlam hR
        (measurable_condFadingProbCaseC p hk1)
        (fun x ↦ ⟨(condFadingProb_bounds p hk1 x x).2.2.2.2.1,
          (condFadingProb_bounds p hk1 x x).2.2.2.2.2⟩)
        (fun r₁ hr₁ ↦ (fadingProbCaseC_eq_r5_add_r6 hp hk1 hr₁).symm)
        (fun x _ _ ↦ (condFadingProb_bounds p hk1 x x).2.2.2.2.1)
      have hpmf := diskPoissonPMF_nonneg hlam.le p.radius k
      exact ⟨mul_nonneg hpmf ht.1, mul_le_mul_of_nonneg_left ht.2.1 hpmf⟩
    · have hpmf := diskPoissonPMF_nonneg hlam.le p.radius k
      exact ⟨le_rfl, mul_nonneg hpmf hfrac_nonneg⟩
  have hsum : Summable term := by
    have hs : Summable (fun k : ℕ ↦
        (if 2 ≤ k then diskPoissonPMF p.lam p.radius k else 0) * frac) :=
      (summable_diskPoissonPMF_ge_two hlam.le p.radius).mul_right frac
    refine Summable.of_nonneg_of_le (fun k ↦ (hbnd k).1) (fun k ↦ ?_) hs
    by_cases hk : 2 ≤ k
    · rw [ite_eq_left hk]; exact (hbnd k).2
    · rw [ite_eq_right hk, zero_mul]; dsimp [term]; rw [ite_eq_right hk]
  have hterm2_le : term 2 ≤ paperJspLowerCaseC p := by
    rw [paperJspLowerCaseC_def]
    exact hsum.le_tsum 2 (fun k _ ↦ (hbnd k).1)
  have hlower_le_caseC : ∀ r₁, 0 < r₁ → r₁ ≤ p.radius →
      (80 : ℝ) / 231 ≤ condFadingProbCaseC p 2 r₁ := by
    intro r₁ hr₁ hr₁R
    have hord := r1_add_r2_le_r5_add_r6_le_r3_add_r4 hp (m := 2) (by omega) hr₁ le_rfl
    rw [← fadingProbLower_eq_r1_add_r2 hp (m := 2) (by omega) hr₁ hr₁,
      ← fadingProbCaseC_eq_r5_add_r6 hp (m := 2) (by omega) hr₁] at hord
    have hlow := condFadingProbLower_counterJspParams_ge hr₁
      (by simpa [p, counterJspParams] using hr₁R) hr₁
    exact hlow.le.trans hord.2.1
  have ht2 := paperJsp_nearest_bounds (c := (80 : ℝ) / 231) hlam hR
    (measurable_condFadingProbCaseC p (by norm_num : 1 ≤ 2))
    (fun x ↦ ⟨(condFadingProb_bounds p (by norm_num : 1 ≤ 2) x x).2.2.2.2.1,
      (condFadingProb_bounds p (by norm_num : 1 ≤ 2) x x).2.2.2.2.2⟩)
    (fun r₁ hr₁ ↦ (fadingProbCaseC_eq_r5_add_r6 hp (by norm_num : 1 ≤ 2) hr₁).symm)
    hlower_le_caseC
  have hden_inv : (11 : ℝ) < denom⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hden_pos]
    dsimp [denom]; linarith [counterJspParams_denom_lt]
  have hfrac_gt : (16 : ℝ) / 41 * 11 < frac := by
    have hnum_gt : (16 : ℝ) / 41 < 1 - Real.exp (-(p.lam * Real.pi * p.radius ^ 2)) := by
      rw [hm]; linarith [exp_neg_half_bounds.2]
    have hprod : (16 : ℝ) / 41 * 11 <
        (1 - Real.exp (-(p.lam * Real.pi * p.radius ^ 2))) * denom⁻¹ := by
      nlinarith [hnum_gt, hden_inv]
    dsimp [frac]
    rwa [← div_eq_mul_inv] at hprod
  have hpmf2 : (5 : ℝ) / 66 < diskPoissonPMF p.lam p.radius 2 := counterJspParams_pmf2_gt
  have hterm2_gt : (1 : ℝ) / 11 < term 2 := by
    have h1 : (80 : ℝ) / 231 * ((16 : ℝ) / 41 * 11) < (80 : ℝ) / 231 * frac := by linarith
    have h2 : (5 : ℝ) / 66 * ((80 : ℝ) / 231 * ((16 : ℝ) / 41 * 11)) <
        diskPoissonPMF p.lam p.radius 2 * ((80 : ℝ) / 231 * frac) := by
      have hpos : (0 : ℝ) ≤ (80 : ℝ) / 231 * ((16 : ℝ) / 41 * 11) := by norm_num
      nlinarith [hpmf2, h1]
    have hlow_q : (1 : ℝ) / 11 < (5 : ℝ) / 66 * ((80 : ℝ) / 231 * ((16 : ℝ) / 41 * 11)) := by
      norm_num
    have ht_eq : term 2 = diskPoissonPMF p.lam p.radius 2 *
        ∫ r₁ in (0 : ℝ)..p.radius,
          (r5Integral p 2 r₁ + r6Integral p 2 r₁) * paperNearestDistPDF p.lam p.radius r₁ := by
      dsimp [term]
    rw [ht_eq]
    have hmul : diskPoissonPMF p.lam p.radius 2 * ((80 : ℝ) / 231 * frac) ≤
        diskPoissonPMF p.lam p.radius 2 *
          ∫ r₁ in (0 : ℝ)..p.radius,
            (r5Integral p 2 r₁ + r6Integral p 2 r₁) * paperNearestDistPDF p.lam p.radius r₁ :=
      mul_le_mul_of_nonneg_left ht2.2.2 (diskPoissonPMF_nonneg hlam.le p.radius 2)
    linarith
  have hrep_lt : repairedJspLowerCaseC p < 1 / 11 :=
    ((repairedJsp_sandwich hp).2.2.1.trans (repairedJsp_sandwich hp).2.2.2.1).trans_lt
      counterJspParams_denom_lt
  exact ne_of_gt (hrep_lt.trans (hterm2_gt.trans_le hterm2_le))

/-- Counterexample refuting equality between the literal Theorem 3 formula `paperJspLowerCaseC`
and the planar-network Case C JSP lower bound
`jointSuccessProbLowerCaseC (planarNetworkMeasure ...)` on `counterJspParams`. -/
theorem paperJspLowerCaseC_ne_jointSuccessProbLowerCaseC_planarNetwork
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    paperJspLowerCaseC counterJspParams ≠
      jointSuccessProbLowerCaseC (planarNetworkMeasure counterJspParams s₁)
        (planarNetworkState s₁) counterJspParams := by
  rw [jointSuccessProbLowerCaseC_planarNetwork_eq counterJspParams_isPositive s₁]
  exact paperJspLowerCaseC_ne_repairedJspLowerCaseC

end Papers.arxiv_2501_10743
