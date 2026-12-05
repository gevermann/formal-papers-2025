module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shikun Cui and Dmitry E. Pelinovsky, "Instability bands for periodic traveling waves in the
modified Korteweg-de Vries equation", arXiv:2501.15621 (v1), https://arxiv.org/abs/2501.15621.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2501_15621.TravelingWaves

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Periodic Traveling-Wave Waveforms of the Focusing mKdV Equation

This file formalizes the explicit periodic traveling-wave waveforms of the focusing modified
Korteweg-de Vries (mKdV) equation in terms of the four roots of
$Q(u) - d = u^4 - c u^2 - 2 b u - d = 0$:

1. **Four real roots $u_4 \le u_3 \le u_2 \le u_1$**:
   `Papers.arxiv_2501_15621.periodicWaveform1` (values in $[u_2, u_1]$) and its companion
   `Papers.arxiv_2501_15621.periodicWaveform3` (values in $[u_4, u_3]$, obtained by swapping
   $u_1 \leftrightarrow u_3$ and $u_2 \leftrightarrow u_4$), both with frequency
   $\nu = \frac{1}{2}\sqrt{(u_1 - u_3)(u_2 - u_4)}$, modulus
   $k = \sqrt{(u_1 - u_2)(u_3 - u_4)} / \sqrt{(u_1 - u_3)(u_2 - u_4)}$, and period
   $L = 2 K(k) \nu^{-1}$.
2. **Two real roots $u_2 \le u_1$ and complex-conjugate roots $u_3 = \bar{u}_4 = \gamma + i \eta$
   ($\eta > 0$)**:
   `Papers.arxiv_2501_15621.periodicWaveform2` (values in $[u_2, u_1]$) with parameters
   $(\delta, \mu, k)$ and period $L = 4 K(k) \mu^{-1}$.

For all three families we prove real analyticity, $C^\infty$ smoothness, evenness, special values,
exact range intervals $[u_2, u_1]$ and $[u_4, u_3]$, positive periods, the first-order invariant
$(U')^2 + Q(U) = d$, the second- and third-order traveling-wave ODEs, and the full focusing mKdV
PDE, all under standard Lean axioms.

## Source correspondence

* `MKDVstabilityPerWave.tex` (`arXiv:2501.15621v1`):
  - Proposition 1 (`\label{pro_periodic}`, L267–278):
    `realRootNu`, `realRootModulus`, `periodicWaveform1`,
    `isFirstOrderInvariant_periodicWaveform1`, `isTravelingProfile2_periodicWaveform1`,
    `isTravelingProfile3_periodicWaveform1`, `isMKdVSolution_periodicWaveform1`.
  - Proposition 1 (`\label{pro_periodic}`, L279–295):
    `complexRootDelta`, `complexRootMu`, `complexRootModulus`, `periodicWaveform2`,
    `hasDerivAt_periodicWaveform2`, `isFirstOrderInvariant_periodicWaveform2`,
    `isTravelingProfile2_periodicWaveform2`, `isTravelingProfile3_periodicWaveform2`,
    `isMKdVSolution_periodicWaveform2`.
  - Remark 1 (`\label{solution_3}`, L297–303):
    `periodicWaveform3`, `periodicWaveform3_eq_periodicWaveform1_swap`,
    `isFirstOrderInvariant_periodicWaveform3`, `isTravelingProfile2_periodicWaveform3`,
    `isTravelingProfile3_periodicWaveform3`, `isMKdVSolution_periodicWaveform3`.
  - Remark 2 (L305–307):
    `periodicWaveform1_mem_Icc`, `periodicWaveform3_mem_Icc`, `periodicWaveform2_mem_Icc`,
    `range_periodicWaveform1_eq_Icc`, `range_periodicWaveform3_eq_Icc`,
    `range_periodicWaveform2_eq_Icc`, `periodic_periodicWaveform1`, `periodic_periodicWaveform3`,
    `periodic_periodicWaveform2`, `periodicWaveform1_period_pos`, `periodicWaveform2_period_pos`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15621

open TauCeti.Real
open scoped Topology

private lemma abs_jacobiSn_le_one (k u : ℝ) : |jacobiSn k u| ≤ 1 := by
  rw [jacobiSn_def]
  exact Real.abs_sin_le_one _

private lemma abs_jacobiCn_le_one (k u : ℝ) : |jacobiCn k u| ≤ 1 := by
  rw [jacobiCn_def]
  exact Real.abs_cos_le_one _

/-! ### Four-real-root periodic waveform -/

/-- The spatial frequency parameter $\nu = \frac{1}{2}\sqrt{(u_1 - u_3)(u_2 - u_4)}$ for the
four-real-root periodic traveling waves. -/
def realRootNu (u₁ u₂ u₃ u₄ : ℝ) : ℝ :=
  (1 / 2) * √((u₁ - u₃) * (u₂ - u₄))

theorem realRootNu_def (u₁ u₂ u₃ u₄ : ℝ) :
    realRootNu u₁ u₂ u₃ u₄ = (1 / 2) * √((u₁ - u₃) * (u₂ - u₄)) := by rfl

@[simp, grind =]
theorem realRootNu_apply (u₁ u₂ u₃ u₄ : ℝ) :
    realRootNu u₁ u₂ u₃ u₄ = (1 / 2) * √((u₁ - u₃) * (u₂ - u₄)) := by rfl

/-- The elliptic modulus
$k = \frac{\sqrt{(u_1 - u_2)(u_3 - u_4)}}{\sqrt{(u_1 - u_3)(u_2 - u_4)}}$
for the four-real-root periodic traveling waves. -/
def realRootModulus (u₁ u₂ u₃ u₄ : ℝ) : ℝ :=
  √((u₁ - u₂) * (u₃ - u₄)) / √((u₁ - u₃) * (u₂ - u₄))

theorem realRootModulus_def (u₁ u₂ u₃ u₄ : ℝ) :
    realRootModulus u₁ u₂ u₃ u₄ = √((u₁ - u₂) * (u₃ - u₄)) / √((u₁ - u₃) * (u₂ - u₄)) := by rfl

@[simp, grind =]
theorem realRootModulus_apply (u₁ u₂ u₃ u₄ : ℝ) :
    realRootModulus u₁ u₂ u₃ u₄ = √((u₁ - u₂) * (u₃ - u₄)) / √((u₁ - u₃) * (u₂ - u₄)) := by rfl

/-- The first four-real-root periodic traveling-wave profile
$$U(x) = u_4 + \frac{(u_1 - u_4)(u_2 - u_4)}{(u_2 - u_4) + (u_1 - u_2)\,\mathrm{sn}^2(\nu x, k)}$$
for roots ordered as $u_4 \le u_3 \le u_2 \le u_1$. -/
def periodicWaveform1 (u₁ u₂ u₃ u₄ x : ℝ) : ℝ :=
  u₄ + (u₁ - u₄) * (u₂ - u₄) /
    ((u₂ - u₄) + (u₁ - u₂) *
      jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x) ^ 2)

theorem periodicWaveform1_def (u₁ u₂ u₃ u₄ x : ℝ) :
    periodicWaveform1 u₁ u₂ u₃ u₄ x =
      u₄ + (u₁ - u₄) * (u₂ - u₄) /
        ((u₂ - u₄) + (u₁ - u₂) *
          jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x) ^ 2) := by rfl

@[simp, grind =]
theorem periodicWaveform1_apply (u₁ u₂ u₃ u₄ x : ℝ) :
    periodicWaveform1 u₁ u₂ u₃ u₄ x =
      u₄ + (u₁ - u₄) * (u₂ - u₄) /
        ((u₂ - u₄) + (u₁ - u₂) *
          jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x) ^ 2) := by rfl

/-- For any $u_1, u_2, u_3, u_4 \in \mathbb{R}$, $\nu = \mathrm{realRootNu}(u_1, u_2, u_3, u_4)$
is nonnegative. -/
theorem realRootNu_nonneg (u₁ u₂ u₃ u₄ : ℝ) : 0 ≤ realRootNu u₁ u₂ u₃ u₄ := by
  rw [realRootNu_apply]
  positivity

/-- For any $u_1, u_2, u_3, u_4 \in \mathbb{R}$, $k = \mathrm{realRootModulus}(u_1, u_2, u_3, u_4)$
is nonnegative. -/
theorem realRootModulus_nonneg (u₁ u₂ u₃ u₄ : ℝ) : 0 ≤ realRootModulus u₁ u₂ u₃ u₄ := by
  rw [realRootModulus_apply]
  positivity

/-- If $(u_1 - u_3)(u_2 - u_4) \ge 0$, then $4 \nu^2 = (u_1 - u_3)(u_2 - u_4)$. -/
theorem four_mul_realRootNu_sq {u₁ u₂ u₃ u₄ : ℝ} (h : 0 ≤ (u₁ - u₃) * (u₂ - u₄)) :
    4 * realRootNu u₁ u₂ u₃ u₄ ^ 2 = (u₁ - u₃) * (u₂ - u₄) := by
  rw [realRootNu_apply, mul_pow, Real.sq_sqrt h]
  ring

/-- For ordered roots $u_4 \le u_3 \le u_2 \le u_1$ with $u_4 < u_2$ and $u_3 < u_1$, the spatial
frequency $\nu$ is strictly positive. -/
theorem realRootNu_pos {u₁ u₂ u₃ u₄ : ℝ} (h₄₂ : u₄ < u₂) (h₃₁ : u₃ < u₁) :
    0 < realRootNu u₁ u₂ u₃ u₄ := by
  rw [realRootNu_apply]
  have h1 : 0 < u₁ - u₃ := sub_pos.mpr h₃₁
  have h2 : 0 < u₂ - u₄ := sub_pos.mpr h₄₂
  positivity

/-- If $0 \le (u_1 - u_2)(u_3 - u_4)$ and $0 \le (u_1 - u_3)(u_2 - u_4)$, then
$k^2 = \frac{(u_1 - u_2)(u_3 - u_4)}{(u_1 - u_3)(u_2 - u_4)}$. -/
theorem realRootModulus_sq {u₁ u₂ u₃ u₄ : ℝ}
    (hnum : 0 ≤ (u₁ - u₂) * (u₃ - u₄)) (hden : 0 ≤ (u₁ - u₃) * (u₂ - u₄)) :
    realRootModulus u₁ u₂ u₃ u₄ ^ 2 = ((u₁ - u₂) * (u₃ - u₄)) / ((u₁ - u₃) * (u₂ - u₄)) := by
  rw [realRootModulus_apply, div_pow, Real.sq_sqrt hnum, Real.sq_sqrt hden]

/-- If $0 \le (u_1 - u_2)(u_3 - u_4)$ and $0 < (u_1 - u_3)(u_2 - u_4)$, then
$(u_1 - u_3)(u_2 - u_4) k^2 = (u_1 - u_2)(u_3 - u_4)$. -/
theorem mul_realRootModulus_sq {u₁ u₂ u₃ u₄ : ℝ}
    (hnum : 0 ≤ (u₁ - u₂) * (u₃ - u₄)) (hden : 0 < (u₁ - u₃) * (u₂ - u₄)) :
    (u₁ - u₃) * (u₂ - u₄) * realRootModulus u₁ u₂ u₃ u₄ ^ 2 = (u₁ - u₂) * (u₃ - u₄) := by
  rw [realRootModulus_sq hnum hden.le, mul_div_cancel₀ _ hden.ne']

/-- For ordered roots $u_4 \le u_3 \le u_2 \le u_1$, the squared modulus satisfies $k^2 \le 1$. -/
theorem realRootModulus_sq_le_one {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ ≤ u₂) (h₂₁ : u₂ ≤ u₁) :
    realRootModulus u₁ u₂ u₃ u₄ ^ 2 ≤ 1 := by
  have hnum : 0 ≤ (u₁ - u₂) * (u₃ - u₄) :=
    mul_nonneg (sub_nonneg.mpr h₂₁) (sub_nonneg.mpr h₄₃)
  have hden : 0 ≤ (u₁ - u₃) * (u₂ - u₄) :=
    mul_nonneg (sub_nonneg.mpr (h₃₂.trans h₂₁)) (sub_nonneg.mpr (h₄₃.trans h₃₂))
  rw [realRootModulus_sq hnum hden]
  have h0 : 0 ≤ (u₁ - u₄) * (u₂ - u₃) :=
    mul_nonneg (sub_nonneg.mpr ((h₄₃.trans h₃₂).trans h₂₁)) (sub_nonneg.mpr h₃₂)
  exact div_le_one_of_le₀ (by linarith) hden

/-- For ordered roots $u_4 \le u_3 < u_2 \le u_1$, the squared modulus satisfies $k^2 < 1$. -/
theorem realRootModulus_sq_lt_one {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁) :
    realRootModulus u₁ u₂ u₃ u₄ ^ 2 < 1 := by
  have hnum : 0 ≤ (u₁ - u₂) * (u₃ - u₄) :=
    mul_nonneg (sub_nonneg.mpr h₂₁) (sub_nonneg.mpr h₄₃)
  have hden : 0 < (u₁ - u₃) * (u₂ - u₄) :=
    mul_pos (sub_pos.mpr (h₃₂.trans_le h₂₁)) (sub_pos.mpr (h₄₃.trans_lt h₃₂))
  rw [realRootModulus_sq hnum hden.le, div_lt_one hden]
  have h0 : 0 < (u₁ - u₄) * (u₂ - u₃) :=
    mul_pos (sub_pos.mpr ((h₄₃.trans_lt h₃₂).trans_le h₂₁)) (sub_pos.mpr h₃₂)
  linarith

/-- For ordered roots $u_4 \le u_3 < u_2 \le u_1$, `periodicWaveform1 u₁ u₂ u₃ u₄` is
real-analytic everywhere on $\mathbb{R}$. -/
theorem analyticOnNhd_periodicWaveform1 {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁) :
    AnalyticOnNhd ℝ (periodicWaveform1 u₁ u₂ u₃ u₄) Set.univ := by
  have hk : realRootModulus u₁ u₂ u₃ u₄ ^ 2 < 1 := realRootModulus_sq_lt_one h₄₃ h₃₂ h₂₁
  have h₄₂ : u₄ < u₂ := h₄₃.trans_lt h₃₂
  set k := realRootModulus u₁ u₂ u₃ u₄
  set ν := realRootNu u₁ u₂ u₃ u₄
  intro x _
  rw [funext (periodicWaveform1_apply u₁ u₂ u₃ u₄)]
  have hsn : AnalyticAt ℝ (fun y ↦ jacobiSn k (ν * y)) x :=
    (analyticAt_jacobiSn hk (ν * x)).comp (analyticAt_const.mul analyticAt_id)
  have hden : AnalyticAt ℝ (fun y ↦ (u₂ - u₄) + (u₁ - u₂) * jacobiSn k (ν * y) ^ 2) x :=
    analyticAt_const.add (analyticAt_const.mul (hsn.pow 2))
  have hD : (u₂ - u₄) + (u₁ - u₂) * jacobiSn k (ν * x) ^ 2 ≠ 0 := by
    have h2 : 0 ≤ (u₁ - u₂) * jacobiSn k (ν * x) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr h₂₁) (sq_nonneg _)
    linarith
  exact analyticAt_const.add (analyticAt_const.div hden hD)

/-- For ordered roots $u_4 \le u_3 < u_2 \le u_1$, `periodicWaveform1 u₁ u₂ u₃ u₄` is $C^\infty$
on $\mathbb{R}$. -/
theorem contDiff_periodicWaveform1 {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicWaveform1 u₁ u₂ u₃ u₄) :=
  contDiffOn_univ.mp
    ((analyticOnNhd_periodicWaveform1 h₄₃ h₃₂ h₂₁).contDiffOn uniqueDiffOn_univ)

/-- `periodicWaveform1 u₁ u₂ u₃ u₄` is an even function of $x$. -/
theorem periodicWaveform1_neg (u₁ u₂ u₃ u₄ x : ℝ) :
    periodicWaveform1 u₁ u₂ u₃ u₄ (-x) = periodicWaveform1 u₁ u₂ u₃ u₄ x := by
  simp [periodicWaveform1_apply, mul_neg, jacobiSn_neg]

/-- For $u_4 < u_2$, the value of `periodicWaveform1 u₁ u₂ u₃ u₄` at $x = 0$ is $u_1$. -/
theorem periodicWaveform1_zero {u₁ u₂ u₃ u₄ : ℝ} (h₄₂ : u₄ < u₂) :
    periodicWaveform1 u₁ u₂ u₃ u₄ 0 = u₁ := by
  have hne : u₂ - u₄ ≠ 0 := sub_ne_zero.mpr h₄₂.ne'
  rw [periodicWaveform1_apply, mul_zero, jacobiSn_zero, zero_pow two_ne_zero, mul_zero,
    add_zero, mul_div_cancel_right₀ _ hne, add_sub_cancel]

/-- For $u_4 \le u_3 < u_2 \le u_1$, the value of `periodicWaveform1 u₁ u₂ u₃ u₄` at the
half-period $K(k) \nu^{-1}$ is $u_2$. -/
theorem periodicWaveform1_half_period {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁) :
    periodicWaveform1 u₁ u₂ u₃ u₄
        (legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹) = u₂ := by
  have hk : realRootModulus u₁ u₂ u₃ u₄ ^ 2 < 1 := realRootModulus_sq_lt_one h₄₃ h₃₂ h₂₁
  have hν : 0 < realRootNu u₁ u₂ u₃ u₄ :=
    realRootNu_pos (h₄₃.trans_lt h₃₂) (h₃₂.trans_le h₂₁)
  have hmul :
      realRootNu u₁ u₂ u₃ u₄ *
        (legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹) =
        legendreK (realRootModulus u₁ u₂ u₃ u₄) := by
    rw [mul_comm (legendreK _), ← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul]
  have hne : u₁ - u₄ ≠ 0 := sub_ne_zero.mpr ((h₄₃.trans_lt h₃₂).trans_le h₂₁).ne'
  rw [periodicWaveform1_apply, hmul, jacobiSn_legendreK hk, one_pow,
    mul_one, show (u₂ - u₄) + (u₁ - u₂) = u₁ - u₄ by ring, mul_div_cancel_left₀ _ hne,
    add_sub_cancel]

private lemma hasDerivAt_fractionalSnProfile {u₁ u₂ u₄ ν k x : ℝ}
    (hk_lt : k ^ 2 < 1)
    (hD : (u₂ - u₄) + (u₁ - u₂) * jacobiSn k (ν * x) ^ 2 ≠ 0) :
    HasDerivAt
      (fun y ↦ u₄ + (u₁ - u₄) * (u₂ - u₄) /
        ((u₂ - u₄) + (u₁ - u₂) * jacobiSn k (ν * y) ^ 2))
      (-(2 * (u₁ - u₄) * (u₂ - u₄) * (u₁ - u₂) * ν *
          jacobiSn k (ν * x) * jacobiCn k (ν * x) * jacobiDn k (ν * x)) /
        ((u₂ - u₄) + (u₁ - u₂) * jacobiSn k (ν * x) ^ 2) ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ ν * y) ν x := by
    simpa using (hasDerivAt_id x).const_mul ν
  have hsn : HasDerivAt (fun y ↦ jacobiSn k (ν * y))
      (jacobiCn k (ν * x) * jacobiDn k (ν * x) * ν) x :=
    (hasDerivAt_jacobiSn hk_lt (ν * x)).comp x hlin
  have hsq : HasDerivAt (fun y ↦ jacobiSn k (ν * y) ^ 2)
      ((2 : ℕ) * jacobiSn k (ν * x) ^ (2 - 1) *
        (jacobiCn k (ν * x) * jacobiDn k (ν * x) * ν)) x :=
    hsn.pow 2
  have hden : HasDerivAt
      (fun y ↦ (u₂ - u₄) + (u₁ - u₂) * jacobiSn k (ν * y) ^ 2)
      (0 + (u₁ - u₂) * ((2 : ℕ) * jacobiSn k (ν * x) ^ (2 - 1) *
        (jacobiCn k (ν * x) * jacobiDn k (ν * x) * ν))) x :=
    (hasDerivAt_const x (u₂ - u₄)).add (hsq.const_mul (u₁ - u₂))
  have hquot := (hasDerivAt_const x ((u₁ - u₄) * (u₂ - u₄))).div hden hD
  convert (hasDerivAt_const x u₄).add hquot using 1
  ring

private lemma fractionalSnProfile_firstOrder_eq_zero {u₁ u₂ u₃ u₄ ν k x : ℝ}
    (hk_lt : k ^ 2 < 1)
    (hD : (u₂ - u₄) + (u₁ - u₂) * jacobiSn k (ν * x) ^ 2 ≠ 0)
    (hν : 4 * ν ^ 2 = (u₁ - u₃) * (u₂ - u₄))
    (hk : (u₁ - u₃) * (u₂ - u₄) * k ^ 2 = (u₁ - u₂) * (u₃ - u₄)) :
    let U := fun y ↦ u₄ + (u₁ - u₄) * (u₂ - u₄) /
      ((u₂ - u₄) + (u₁ - u₂) * jacobiSn k (ν * y) ^ 2)
    deriv U x ^ 2 + (U x - u₁) * (U x - u₂) * (U x - u₃) * (U x - u₄) = 0 := by
  intro U
  have hd : deriv U x =
      -(2 * (u₁ - u₄) * (u₂ - u₄) * (u₁ - u₂) * ν *
          jacobiSn k (ν * x) * jacobiCn k (ν * x) * jacobiDn k (ν * x)) /
        ((u₂ - u₄) + (u₁ - u₂) * jacobiSn k (ν * x) ^ 2) ^ 2 :=
    (hasDerivAt_fractionalSnProfile hk_lt hD).deriv
  set s := jacobiSn k (ν * x)
  set cn := jacobiCn k (ν * x)
  set dn := jacobiDn k (ν * x)
  set D := (u₂ - u₄) + (u₁ - u₂) * s ^ 2
  have hU : U x = u₄ + (u₁ - u₄) * (u₂ - u₄) / D := rfl
  have hD_def : D = (u₂ - u₄) + (u₁ - u₂) * s ^ 2 := rfl
  have hs : s ^ 2 + cn ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k (ν * x)
  have hdn : dn ^ 2 + k ^ 2 * s ^ 2 = 1 :=
    jacobiDn_sq_add_sq_mul_jacobiSn_sq hk_lt.le (ν * x)
  have hU4 : U x - u₄ = (u₁ - u₄) * (u₂ - u₄) / D := by rw [hU, add_sub_cancel_left]
  have hU1 : U x - u₁ = -(u₁ - u₄) * (u₁ - u₂) * s ^ 2 / D := by
    rw [hU, eq_div_iff hD, sub_mul, add_mul, div_mul_cancel₀ _ hD]
    linear_combination (u₄ - u₁) * hD_def
  have hU2 : U x - u₂ = (u₂ - u₄) * (u₁ - u₂) * cn ^ 2 / D := by
    rw [hU, eq_div_iff hD, sub_mul, add_mul, div_mul_cancel₀ _ hD]
    linear_combination (u₄ - u₂) * hD_def - (u₂ - u₄) * (u₁ - u₂) * hs
  have hU3 : U x - u₃ = (u₁ - u₃) * (u₂ - u₄) * dn ^ 2 / D := by
    rw [hU, eq_div_iff hD, sub_mul, add_mul, div_mul_cancel₀ _ hD]
    linear_combination (u₄ - u₃) * hD_def + s ^ 2 * hk - (u₁ - u₃) * (u₂ - u₄) * hdn
  rw [hd, hU1, hU2, hU3, hU4]
  have hD4 : D ^ 4 ≠ 0 := pow_ne_zero 4 hD
  apply mul_right_cancel₀ hD4
  rw [zero_mul]
  have h1 :
      (-(2 * (u₁ - u₄) * (u₂ - u₄) * (u₁ - u₂) * ν * s * cn * dn) / D ^ 2) ^ 2 * D ^ 4 =
        4 * ν ^ 2 * ((u₁ - u₄) ^ 2 * (u₂ - u₄) ^ 2 * (u₁ - u₂) ^ 2 * s ^ 2 * cn ^ 2 * dn ^ 2) := by
    rw [div_pow, ← pow_mul, div_mul_cancel₀ _ hD4]; ring
  have h2 :
      (-(u₁ - u₄) * (u₁ - u₂) * s ^ 2 / D) * ((u₂ - u₄) * (u₁ - u₂) * cn ^ 2 / D) *
        ((u₁ - u₃) * (u₂ - u₄) * dn ^ 2 / D) * ((u₁ - u₄) * (u₂ - u₄) / D) * D ^ 4 =
        -((u₁ - u₃) * (u₂ - u₄)) *
          ((u₁ - u₄) ^ 2 * (u₂ - u₄) ^ 2 * (u₁ - u₂) ^ 2 * s ^ 2 * cn ^ 2 * dn ^ 2) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      show D * D * D * D = D ^ 4 by ring, div_mul_cancel₀ _ hD4]; ring
  rw [add_mul, h1, h2]
  linear_combination
    ((u₁ - u₄) ^ 2 * (u₂ - u₄) ^ 2 * (u₁ - u₂) ^ 2 * s ^ 2 * cn ^ 2 * dn ^ 2) * hν

/-- If the four real roots $u_4 \le u_3 < u_2 \le u_1$ satisfy the Vieta relations for
$(c, b, d)$, then the first periodic waveform `periodicWaveform1 u₁ u₂ u₃ u₄` satisfies the
first-order invariant $(U')^2 + Q(U) = d$. -/
theorem isFirstOrderInvariant_periodicWaveform1 {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁)
    (hV : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    IsFirstOrderInvariant c b d (periodicWaveform1 u₁ u₂ u₃ u₄) := by
  rw [isFirstOrderInvariant_iff]
  refine ⟨(contDiff_periodicWaveform1 h₄₃ h₃₂ h₂₁).differentiable (by simp), fun x ↦ ?_⟩
  rw [← sub_eq_zero, add_sub_assoc, quarticQ_sub_eq_prod_of_satisfiesVietaRelations hV]
  have h₄₂ : u₄ < u₂ := h₄₃.trans_lt h₃₂
  rcases h₂₁.eq_or_lt with h₁₂ | h₂₁'
  · have hconst : periodicWaveform1 u₁ u₂ u₃ u₄ = fun _ ↦ u₂ := by
      ext y
      rw [periodicWaveform1_apply, ← h₁₂, sub_self, zero_mul, add_zero,
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr h₄₂.ne'), add_sub_cancel]
    rw [hconst, deriv_const]; ring
  · have hnum : 0 ≤ (u₁ - u₂) * (u₃ - u₄) :=
      mul_nonneg (sub_nonneg.mpr h₂₁) (sub_nonneg.mpr h₄₃)
    have hden : 0 < (u₁ - u₃) * (u₂ - u₄) :=
      mul_pos (sub_pos.mpr (h₃₂.trans h₂₁')) (sub_pos.mpr h₄₂)
    have hD :
        (u₂ - u₄) + (u₁ - u₂) *
          jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x) ^ 2 ≠ 0 := by
      have h2 : 0 ≤ (u₁ - u₂) *
          jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr h₂₁) (sq_nonneg _)
      linarith
    exact fractionalSnProfile_firstOrder_eq_zero (realRootModulus_sq_lt_one h₄₃ h₃₂ h₂₁) hD
      (four_mul_realRootNu_sq hden.le) (mul_realRootModulus_sq hnum hden)

/-! ### Complex-conjugate root periodic waveform -/

/-- The ratio parameter
$$\delta = \frac{\sqrt{(u_1 - \gamma)^2 + \eta^2}}{\sqrt{(u_2 - \gamma)^2 + \eta^2}}$$
for the periodic waveform with two real roots $u_1, u_2$ and complex-conjugate roots
$\gamma \pm i \eta$. -/
def complexRootDelta (u₁ u₂ γ η : ℝ) : ℝ :=
  √((u₁ - γ) ^ 2 + η ^ 2) / √((u₂ - γ) ^ 2 + η ^ 2)

theorem complexRootDelta_def (u₁ u₂ γ η : ℝ) :
    complexRootDelta u₁ u₂ γ η = √((u₁ - γ) ^ 2 + η ^ 2) / √((u₂ - γ) ^ 2 + η ^ 2) := by rfl

@[simp, grind =]
theorem complexRootDelta_apply (u₁ u₂ γ η : ℝ) :
    complexRootDelta u₁ u₂ γ η = √((u₁ - γ) ^ 2 + η ^ 2) / √((u₂ - γ) ^ 2 + η ^ 2) := by rfl

/-- The spatial frequency parameter
$$\mu = \sqrt[4]{((u_1 - \gamma)^2 + \eta^2)((u_2 - \gamma)^2 + \eta^2)}$$
for the periodic waveform with two real roots $u_1, u_2$ and complex-conjugate roots
$\gamma \pm i \eta$. -/
def complexRootMu (u₁ u₂ γ η : ℝ) : ℝ :=
  √(√(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2)))

theorem complexRootMu_def (u₁ u₂ γ η : ℝ) :
    complexRootMu u₁ u₂ γ η = √(√(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2))) := by rfl

@[simp, grind =]
theorem complexRootMu_apply (u₁ u₂ γ η : ℝ) :
    complexRootMu u₁ u₂ γ η = √(√(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2))) := by rfl

/-- Equivalence between the nested square-root definition of `complexRootMu` and the fourth-root
power $(((u_1 - \gamma)^2 + \eta^2)((u_2 - \gamma)^2 + \eta^2))^{1/4}$. -/
theorem complexRootMu_eq_rpow_one_fourth (u₁ u₂ γ η : ℝ) :
    complexRootMu u₁ u₂ γ η =
      (((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2)) ^ (1 / 4 : ℝ) := by
  rw [complexRootMu_apply, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The elliptic modulus $k$ for the complex-conjugate root periodic waveform, defined by
$$2 k^2 = 1 - \frac{(u_1 - \gamma)(u_2 - \gamma) +
  \eta^2}{\sqrt{((u_1 - \gamma)^2 + \eta^2)((u_2 - \gamma)^2 + \eta^2)}}.$$ -/
def complexRootModulus (u₁ u₂ γ η : ℝ) : ℝ :=
  √((1 - ((u₁ - γ) * (u₂ - γ) + η ^ 2) /
      √(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2))) / 2)

theorem complexRootModulus_def (u₁ u₂ γ η : ℝ) :
    complexRootModulus u₁ u₂ γ η =
      √((1 - ((u₁ - γ) * (u₂ - γ) + η ^ 2) /
          √(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2))) / 2) := by rfl

@[simp, grind =]
theorem complexRootModulus_apply (u₁ u₂ γ η : ℝ) :
    complexRootModulus u₁ u₂ γ η =
      √((1 - ((u₁ - γ) * (u₂ - γ) + η ^ 2) /
          √(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2))) / 2) := by rfl

/-- The periodic traveling-wave profile
$$U(x) = u_2 + \frac{(u_1 - u_2)(1 - \mathrm{cn}(\mu x, k))}{(\delta + 1) +
  (\delta - 1)\,\mathrm{cn}(\mu x, k)}$$
for two real roots $u_2 \le u_1$ and a complex-conjugate root pair $\gamma \pm i \eta$ with
$\eta > 0$. -/
def periodicWaveform2 (u₁ u₂ γ η x : ℝ) : ℝ :=
  u₂ + (u₁ - u₂) *
    (1 - jacobiCn (complexRootModulus u₁ u₂ γ η) (complexRootMu u₁ u₂ γ η * x)) /
    ((complexRootDelta u₁ u₂ γ η + 1) +
      (complexRootDelta u₁ u₂ γ η - 1) *
        jacobiCn (complexRootModulus u₁ u₂ γ η) (complexRootMu u₁ u₂ γ η * x))

theorem periodicWaveform2_def (u₁ u₂ γ η x : ℝ) :
    periodicWaveform2 u₁ u₂ γ η x =
      u₂ + (u₁ - u₂) *
        (1 - jacobiCn (complexRootModulus u₁ u₂ γ η) (complexRootMu u₁ u₂ γ η * x)) /
        ((complexRootDelta u₁ u₂ γ η + 1) +
          (complexRootDelta u₁ u₂ γ η - 1) *
            jacobiCn (complexRootModulus u₁ u₂ γ η) (complexRootMu u₁ u₂ γ η * x)) := by rfl

@[simp, grind =]
theorem periodicWaveform2_apply (u₁ u₂ γ η x : ℝ) :
    periodicWaveform2 u₁ u₂ γ η x =
      u₂ + (u₁ - u₂) *
        (1 - jacobiCn (complexRootModulus u₁ u₂ γ η) (complexRootMu u₁ u₂ γ η * x)) /
        ((complexRootDelta u₁ u₂ γ η + 1) +
          (complexRootDelta u₁ u₂ γ η - 1) *
            jacobiCn (complexRootModulus u₁ u₂ γ η) (complexRootMu u₁ u₂ γ η * x)) := by rfl

/-- For $\eta > 0$, $\delta = \mathrm{complexRootDelta}(u_1, u_2, \gamma, \eta)$ is strictly
positive. -/
theorem complexRootDelta_pos {u₁ u₂ γ η : ℝ} (hη : 0 < η) :
    0 < complexRootDelta u₁ u₂ γ η := by
  rw [complexRootDelta_apply]; positivity

/-- For $\eta > 0$, $\mu = \mathrm{complexRootMu}(u_1, u_2, \gamma, \eta)$ is strictly positive. -/
theorem complexRootMu_pos {u₁ u₂ γ η : ℝ} (hη : 0 < η) :
    0 < complexRootMu u₁ u₂ γ η := by
  rw [complexRootMu_apply]; positivity

/-- For all $u_1, u_2, \gamma, \eta \in \mathbb{R}$,
$\mu^2 = \sqrt{((u_1 - \gamma)^2 + \eta^2)((u_2 - \gamma)^2 + \eta^2)}$. -/
theorem complexRootMu_sq (u₁ u₂ γ η : ℝ) :
    complexRootMu u₁ u₂ γ η ^ 2 =
      √(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2)) := by
  rw [complexRootMu_apply, Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- For $\eta > 0$, $\mu^2 \delta = (u_1 - \gamma)^2 + \eta^2$. -/
theorem complexRootMu_sq_mul_complexRootDelta {u₁ u₂ γ η : ℝ} (hη : 0 < η) :
    complexRootMu u₁ u₂ γ η ^ 2 * complexRootDelta u₁ u₂ γ η = (u₁ - γ) ^ 2 + η ^ 2 := by
  have h1 : 0 ≤ (u₁ - γ) ^ 2 + η ^ 2 := by positivity
  have h2 : √((u₂ - γ) ^ 2 + η ^ 2) ≠ 0 := by positivity
  rw [complexRootMu_sq, complexRootDelta_apply, Real.sqrt_mul h1, mul_div_assoc',
    mul_right_comm, mul_div_cancel_right₀ _ h2, ← sq, Real.sq_sqrt h1]

/-- For $\eta > 0$, $((u_2 - \gamma)^2 + \eta^2) \delta = \mu^2$. -/
theorem mul_complexRootDelta_eq_complexRootMu_sq {u₁ u₂ γ η : ℝ} (hη : 0 < η) :
    ((u₂ - γ) ^ 2 + η ^ 2) * complexRootDelta u₁ u₂ γ η = complexRootMu u₁ u₂ γ η ^ 2 := by
  rw [complexRootMu_sq, complexRootDelta_apply,
    Real.sqrt_mul (by positivity : 0 ≤ (u₁ - γ) ^ 2 + η ^ 2)]
  have h2 : 0 ≤ (u₂ - γ) ^ 2 + η ^ 2 := by positivity
  have h2ne : √((u₂ - γ) ^ 2 + η ^ 2) ≠ 0 := by positivity
  nth_rw 1 [← Real.sq_sqrt h2]
  rw [sq, mul_div_assoc', mul_assoc, mul_div_cancel_left₀ _ h2ne, mul_comm]

/-- Cauchy-Schwarz / Lagrange identity for the complex-root radicand:
$\big|(u_1 - \gamma)(u_2 - \gamma) + \eta^2\big| \le
\sqrt{((u_1 - \gamma)^2 + \eta^2)((u_2 - \gamma)^2 + \eta^2)}$. -/
theorem abs_inner_le_complexRootMu_sq (u₁ u₂ γ η : ℝ) :
    |(u₁ - γ) * (u₂ - γ) + η ^ 2| ≤
      √(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2)) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h :
      ((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2) -
        ((u₁ - γ) * (u₂ - γ) + η ^ 2) ^ 2 = η ^ 2 * (u₁ - u₂) ^ 2 := by ring
  linarith [sq_nonneg (η * (u₁ - u₂)), mul_pow η (u₁ - u₂) 2]

/-- Defining relation for the complex-root elliptic modulus:
$2 k^2 = 1 - \frac{(u_1 - \gamma)(u_2 - \gamma) +
  \eta^2}{\sqrt{((u_1 - \gamma)^2 + \eta^2)((u_2 - \gamma)^2 + \eta^2)}}$. -/
theorem two_mul_complexRootModulus_sq (u₁ u₂ γ η : ℝ) :
    2 * complexRootModulus u₁ u₂ γ η ^ 2 =
      1 - ((u₁ - γ) * (u₂ - γ) + η ^ 2) /
        √(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2)) := by
  have hle :
      ((u₁ - γ) * (u₂ - γ) + η ^ 2) /
        √(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2)) ≤ 1 :=
    div_le_one_of_le₀ ((le_abs_self _).trans (abs_inner_le_complexRootMu_sq u₁ u₂ γ η))
      (Real.sqrt_nonneg _)
  rw [complexRootModulus_apply, Real.sq_sqrt (by linarith)]
  ring

/-- Product form of the complex-root elliptic modulus relation:
$\mu^2 (1 - 2 k^2) = (u_1 - \gamma)(u_2 - \gamma) + \eta^2$ for $\eta > 0$. -/
theorem complexRootMu_sq_mul_one_sub_two_sq {u₁ u₂ γ η : ℝ} (hη : 0 < η) :
    complexRootMu u₁ u₂ γ η ^ 2 * (1 - 2 * complexRootModulus u₁ u₂ γ η ^ 2) =
      (u₁ - γ) * (u₂ - γ) + η ^ 2 := by
  have hpos : 0 < √(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2)) := by positivity
  rw [complexRootMu_sq, two_mul_complexRootModulus_sq, sub_sub_cancel,
    mul_div_cancel₀ _ hpos.ne']

/-- For $\eta > 0$, the squared elliptic modulus
$k^2 = \mathrm{complexRootModulus}(u_1, u_2, \gamma, \eta)^2$ is strictly less than $1$. -/
theorem complexRootModulus_sq_lt_one {u₁ u₂ γ η : ℝ} (hη : 0 < η) :
    complexRootModulus u₁ u₂ γ η ^ 2 < 1 := by
  have h2 := two_mul_complexRootModulus_sq u₁ u₂ γ η
  have hS : 0 < √(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2)) := by positivity
  have hlt : -√(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2)) <
      (u₁ - γ) * (u₂ - γ) + η ^ 2 := by
    have hle : -√(((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2)) ≤
        (u₁ - γ) * (u₂ - γ) + η ^ 2 :=
      (abs_le.mp (abs_inner_le_complexRootMu_sq u₁ u₂ γ η)).1
    rcases hle.lt_or_eq with hstrict | heq
    · exact hstrict
    · exfalso
      have hsq : ((u₁ - γ) * (u₂ - γ) + η ^ 2) ^ 2 =
          ((u₁ - γ) ^ 2 + η ^ 2) * ((u₂ - γ) ^ 2 + η ^ 2) := by
        rw [← heq, neg_sq, Real.sq_sqrt (by positivity)]
      have hzero : η ^ 2 * (u₁ - u₂) ^ 2 = 0 := by nlinarith
      have hu : u₁ = u₂ := by
        rcases mul_eq_zero.mp hzero with hη0 | hu0
        · exact absurd hη0 (pow_ne_zero 2 hη.ne')
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hu0)
      subst hu
      nlinarith [mul_self_nonneg (u₁ - γ), sq_pos_of_pos hη]
  have hdiv := div_lt_div_of_pos_right hlt hS
  rw [neg_div, div_self hS.ne'] at hdiv
  linarith

/-- For $\eta > 0$, the denominator
$(\delta + 1) + (\delta - 1)\,\mathrm{cn}(\mu x, k)$ of `periodicWaveform2` is strictly positive
for all $x \in \mathbb{R}$. -/
theorem periodicWaveform2_denom_pos {u₁ u₂ γ η : ℝ} (hη : 0 < η) (x : ℝ) :
    0 < (complexRootDelta u₁ u₂ γ η + 1) +
      (complexRootDelta u₁ u₂ γ η - 1) *
        jacobiCn (complexRootModulus u₁ u₂ γ η) (complexRootMu u₁ u₂ γ η * x) := by
  set δ := complexRootDelta u₁ u₂ γ η
  set k := complexRootModulus u₁ u₂ γ η
  set μ := complexRootMu u₁ u₂ γ η
  set cn := jacobiCn k (μ * x)
  have hδ : 0 < δ := complexRootDelta_pos hη
  have hcn_abs := abs_le.mp (abs_jacobiCn_le_one k (μ * x))
  have hcn_lo : -1 ≤ cn := hcn_abs.1
  have hcn_hi : cn ≤ 1 := hcn_abs.2
  rw [show (δ + 1) + (δ - 1) * cn = δ * (1 + cn) + (1 - cn) by ring]
  rcases le_or_gt 0 cn with hcn | hcn
  · linarith [le_mul_of_one_le_right hδ.le (by linarith : 1 ≤ 1 + cn)]
  · linarith [mul_nonneg hδ.le (by linarith : 0 ≤ 1 + cn)]

/-- Classical `jacobiCn` form of `periodicWaveform2_denom_pos` for $\eta > 0$. -/
theorem periodicWaveform2_denom_jacobiCn_pos {u₁ u₂ γ η : ℝ} (hη : 0 < η) (x : ℝ) :
    0 < (complexRootDelta u₁ u₂ γ η + 1) +
      (complexRootDelta u₁ u₂ γ η - 1) *
        jacobiCn (complexRootModulus u₁ u₂ γ η) (complexRootMu u₁ u₂ γ η * x) :=
  periodicWaveform2_denom_pos hη x

/-- For $\eta > 0$, `periodicWaveform2 u₁ u₂ γ η` is real-analytic everywhere on $\mathbb{R}$. -/
theorem analyticOnNhd_periodicWaveform2 {u₁ u₂ γ η : ℝ} (hη : 0 < η) :
    AnalyticOnNhd ℝ (periodicWaveform2 u₁ u₂ γ η) Set.univ := by
  have hk : complexRootModulus u₁ u₂ γ η ^ 2 < 1 := complexRootModulus_sq_lt_one hη
  set δ := complexRootDelta u₁ u₂ γ η
  set μ := complexRootMu u₁ u₂ γ η
  set k := complexRootModulus u₁ u₂ γ η
  intro x _
  rw [funext (periodicWaveform2_apply u₁ u₂ γ η)]
  have hcn : AnalyticAt ℝ (fun y ↦ jacobiCn k (μ * y)) x :=
    (analyticAt_jacobiCn hk (μ * x)).comp (analyticAt_const.mul analyticAt_id)
  have hnum : AnalyticAt ℝ (fun y ↦ (u₁ - u₂) * (1 - jacobiCn k (μ * y))) x :=
    analyticAt_const.mul (analyticAt_const.sub hcn)
  have hden : AnalyticAt ℝ (fun y ↦ (δ + 1) + (δ - 1) * jacobiCn k (μ * y)) x :=
    analyticAt_const.add (analyticAt_const.mul hcn)
  exact analyticAt_const.add (hnum.div hden (periodicWaveform2_denom_pos hη x).ne')

/-- For $\eta > 0$, `periodicWaveform2 u₁ u₂ γ η` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_periodicWaveform2 {u₁ u₂ γ η : ℝ} (hη : 0 < η) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicWaveform2 u₁ u₂ γ η) :=
  contDiffOn_univ.mp ((analyticOnNhd_periodicWaveform2 hη).contDiffOn uniqueDiffOn_univ)

/-- `periodicWaveform2 u₁ u₂ γ η` is an even function of $x$. -/
theorem periodicWaveform2_neg (u₁ u₂ γ η x : ℝ) :
    periodicWaveform2 u₁ u₂ γ η (-x) = periodicWaveform2 u₁ u₂ γ η x := by
  simp [periodicWaveform2_apply, mul_neg, jacobiCn_neg]

/-- The value of `periodicWaveform2 u₁ u₂ γ η` at $x = 0$ is $u_2$. -/
theorem periodicWaveform2_zero (u₁ u₂ γ η : ℝ) :
    periodicWaveform2 u₁ u₂ γ η 0 = u₂ := by
  simp [periodicWaveform2_apply, jacobiCn_zero]

/-- For $\eta > 0$, the value of `periodicWaveform2 u₁ u₂ γ η` at the half-period
$2 K(k) \mu^{-1}$ is $u_1$. -/
theorem periodicWaveform2_half_period {u₁ u₂ γ η : ℝ} (hη : 0 < η) :
    periodicWaveform2 u₁ u₂ γ η
        (2 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹) = u₁ := by
  have hk : complexRootModulus u₁ u₂ γ η ^ 2 < 1 := complexRootModulus_sq_lt_one hη
  have hμ : 0 < complexRootMu u₁ u₂ γ η := complexRootMu_pos hη
  have hmul :
      complexRootMu u₁ u₂ γ η *
        (2 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹) =
        0 + 2 * legendreK (complexRootModulus u₁ u₂ γ η) := by
    rw [zero_add, mul_comm (2 * _), ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
  rw [periodicWaveform2_apply, hmul, jacobiCn_antiperiodic hk 0, jacobiCn_zero]
  ring

/-- Explicit first derivative of `periodicWaveform2 u₁ u₂ γ η` for $\eta > 0$:
$$U'(x) = \frac{2 \mu \delta (u_1 - u_2)\,\mathrm{sn}(\mu x, k)\,\mathrm{dn}(\mu x, k)}
  {((\delta + 1) + (\delta - 1)\,\mathrm{cn}(\mu x, k))^2}.$$ -/
theorem hasDerivAt_periodicWaveform2 {u₁ u₂ γ η : ℝ} (hη : 0 < η) (x : ℝ) :
    HasDerivAt (periodicWaveform2 u₁ u₂ γ η)
      (2 * complexRootMu u₁ u₂ γ η * complexRootDelta u₁ u₂ γ η * (u₁ - u₂) *
          jacobiSn (complexRootModulus u₁ u₂ γ η) (complexRootMu u₁ u₂ γ η * x) *
          jacobiDn (complexRootModulus u₁ u₂ γ η) (complexRootMu u₁ u₂ γ η * x) /
        ((complexRootDelta u₁ u₂ γ η + 1) +
          (complexRootDelta u₁ u₂ γ η - 1) *
            jacobiCn (complexRootModulus u₁ u₂ γ η) (complexRootMu u₁ u₂ γ η * x)) ^ 2) x := by
  set δ := complexRootDelta u₁ u₂ γ η
  set μ := complexRootMu u₁ u₂ γ η
  set k := complexRootModulus u₁ u₂ γ η
  have hk : k ^ 2 < 1 := complexRootModulus_sq_lt_one hη
  have hD : (δ + 1) + (δ - 1) * jacobiCn k (μ * x) ≠ 0 :=
    (periodicWaveform2_denom_jacobiCn_pos hη x).ne'
  have hlin : HasDerivAt (fun y : ℝ ↦ μ * y) μ x := by
    simpa using (hasDerivAt_id x).const_mul μ
  have hcn : HasDerivAt (fun y ↦ jacobiCn k (μ * y))
      (-jacobiSn k (μ * x) * jacobiDn k (μ * x) * μ) x :=
    (hasDerivAt_jacobiCn hk (μ * x)).comp x hlin
  have hnum : HasDerivAt (fun y ↦ (u₁ - u₂) * (1 - jacobiCn k (μ * y)))
      ((u₁ - u₂) * (0 - (-jacobiSn k (μ * x) * jacobiDn k (μ * x) * μ))) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hcn).const_mul (u₁ - u₂)
  have hden : HasDerivAt (fun y ↦ (δ + 1) + (δ - 1) * jacobiCn k (μ * y))
      (0 + (δ - 1) * (-jacobiSn k (μ * x) * jacobiDn k (μ * x) * μ)) x :=
    (hasDerivAt_const x (δ + 1)).add (hcn.const_mul (δ - 1))
  rw [funext (periodicWaveform2_apply u₁ u₂ γ η)]
  convert (hasDerivAt_const x u₂).add (hnum.div hden hD) using 1
  ring

/-- If two real roots $u_1, u_2$ and a complex-conjugate root pair $\gamma \pm i \eta$ with
$\eta > 0$ satisfy `SatisfiesComplexVietaRelations u₁ u₂ γ η c b d`, then
`periodicWaveform2 u₁ u₂ γ η` satisfies the first-order invariant $(U')^2 + Q(U) = d$. -/
theorem isFirstOrderInvariant_periodicWaveform2 {u₁ u₂ γ η c b d : ℝ}
    (hη : 0 < η) (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    IsFirstOrderInvariant c b d (periodicWaveform2 u₁ u₂ γ η) := by
  rw [isFirstOrderInvariant_iff]
  refine ⟨fun x ↦ (hasDerivAt_periodicWaveform2 hη x).differentiableAt, fun x ↦ ?_⟩
  rw [← sub_eq_zero, add_sub_assoc,
    quarticQ_sub_eq_prod_of_satisfiesComplexVietaRelations hV]
  set δ := complexRootDelta u₁ u₂ γ η
  set μ := complexRootMu u₁ u₂ γ η
  set k := complexRootModulus u₁ u₂ γ η
  set sn := jacobiSn k (μ * x)
  set cn := jacobiCn k (μ * x)
  set dn := jacobiDn k (μ * x)
  set D := (δ + 1) + (δ - 1) * cn
  have hk : k ^ 2 < 1 := complexRootModulus_sq_lt_one hη
  have hD : D ≠ 0 := (periodicWaveform2_denom_jacobiCn_pos hη x).ne'
  have hd : deriv (periodicWaveform2 u₁ u₂ γ η) x =
      2 * μ * δ * (u₁ - u₂) * sn * dn / D ^ 2 :=
    (hasDerivAt_periodicWaveform2 hη x).deriv
  have hU : periodicWaveform2 u₁ u₂ γ η x = u₂ + (u₁ - u₂) * (1 - cn) / D :=
    periodicWaveform2_apply u₁ u₂ γ η x
  have hD_def : D = (δ + 1) + (δ - 1) * cn := rfl
  have hsn_cn : sn ^ 2 + cn ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k (μ * x)
  have hdn_sn : dn ^ 2 = 1 - k ^ 2 * sn ^ 2 := jacobiDn_sq hk.le (μ * x)
  have hA1 : (u₁ - γ) ^ 2 + η ^ 2 = μ ^ 2 * δ :=
    (complexRootMu_sq_mul_complexRootDelta hη).symm
  have hA2 : ((u₂ - γ) ^ 2 + η ^ 2) * δ = μ ^ 2 := mul_complexRootDelta_eq_complexRootMu_sq hη
  have hB : (u₁ - γ) * (u₂ - γ) + η ^ 2 = μ ^ 2 * (1 - 2 * k ^ 2) :=
    (complexRootMu_sq_mul_one_sub_two_sq hη).symm
  have hU2 : periodicWaveform2 u₁ u₂ γ η x - u₂ = (u₁ - u₂) * (1 - cn) / D := by
    rw [hU, add_sub_cancel_left]
  have hU1 : periodicWaveform2 u₁ u₂ γ η x - u₁ = -δ * (u₁ - u₂) * (1 + cn) / D := by
    rw [hU, eq_div_iff hD, sub_mul, add_mul, div_mul_cancel₀ _ hD]
    linear_combination (u₂ - u₁) * hD_def
  have hUγ : periodicWaveform2 u₁ u₂ γ η x - γ =
      ((u₂ - γ) * δ * (1 + cn) + (u₁ - γ) * (1 - cn)) / D := by
    rw [hU, eq_div_iff hD, sub_mul, add_mul, div_mul_cancel₀ _ hD]
    linear_combination (u₂ - γ) * hD_def
  rw [hd, hU1, hU2, hUγ]
  have hD4 : D ^ 4 ≠ 0 := pow_ne_zero 4 hD
  apply mul_right_cancel₀ hD4
  rw [zero_mul]
  have h1 : (2 * μ * δ * (u₁ - u₂) * sn * dn / D ^ 2) ^ 2 * D ^ 4 =
      4 * μ ^ 2 * δ ^ 2 * (u₁ - u₂) ^ 2 * sn ^ 2 * dn ^ 2 := by
    rw [div_pow, ← pow_mul, div_mul_cancel₀ _ hD4]; ring
  have h2 :
      (-δ * (u₁ - u₂) * (1 + cn) / D) * ((u₁ - u₂) * (1 - cn) / D) *
        ((((u₂ - γ) * δ * (1 + cn) + (u₁ - γ) * (1 - cn)) / D) ^ 2 + η ^ 2) * D ^ 4 =
        -δ * (u₁ - u₂) ^ 2 * (1 - cn ^ 2) *
          (((u₂ - γ) * δ * (1 + cn) + (u₁ - γ) * (1 - cn)) ^ 2 + η ^ 2 * D ^ 2) := by
    have hquad :
        ((((u₂ - γ) * δ * (1 + cn) + (u₁ - γ) * (1 - cn)) / D) ^ 2 + η ^ 2) =
          (((u₂ - γ) * δ * (1 + cn) + (u₁ - γ) * (1 - cn)) ^ 2 + η ^ 2 * D ^ 2) / D ^ 2 := by
      rw [div_pow, div_add' _ _ _ (pow_ne_zero 2 hD)]
    rw [hquad, div_mul_div_comm, div_mul_div_comm,
      show D * D * D ^ 2 = D ^ 4 by ring, div_mul_cancel₀ _ hD4]; ring
  rw [add_mul, h1, h2]
  linear_combination
    -δ * (u₁ - u₂) ^ 2 * (1 - cn ^ 2) * η ^ 2 * (D + (δ + 1) + (δ - 1) * cn) * hD_def -
    δ ^ 2 * (u₁ - u₂) ^ 2 * (1 - cn ^ 2) * (1 + cn) ^ 2 * hA2 -
    δ * (u₁ - u₂) ^ 2 * (1 - cn ^ 2) * (1 - cn) ^ 2 * hA1 -
    2 * δ ^ 2 * (u₁ - u₂) ^ 2 * (1 - cn ^ 2) ^ 2 * hB +
    4 * μ ^ 2 * δ ^ 2 * (u₁ - u₂) ^ 2 * sn ^ 2 * hdn_sn +
    4 * μ ^ 2 * δ ^ 2 * (u₁ - u₂) ^ 2 * (1 - k ^ 2 * (1 - cn ^ 2) - k ^ 2 * sn ^ 2) * hsn_cn

/-! ### Companion real-root waveform -/

/-- The companion four-real-root periodic traveling-wave profile
$$U(x) = u_2 + \frac{(u_2 - u_3)(u_2 - u_4)}{(u_4 - u_2) + (u_3 - u_4)\,\mathrm{sn}^2(\nu x, k)}$$
obtained from `periodicWaveform1` by exchanging $u_1 \leftrightarrow u_3$ and
$u_2 \leftrightarrow u_4$. -/
def periodicWaveform3 (u₁ u₂ u₃ u₄ x : ℝ) : ℝ :=
  u₂ + (u₂ - u₃) * (u₂ - u₄) /
    ((u₄ - u₂) + (u₃ - u₄) *
      jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x) ^ 2)

theorem periodicWaveform3_def (u₁ u₂ u₃ u₄ x : ℝ) :
    periodicWaveform3 u₁ u₂ u₃ u₄ x =
      u₂ + (u₂ - u₃) * (u₂ - u₄) /
        ((u₄ - u₂) + (u₃ - u₄) *
          jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x) ^ 2) := by rfl

@[simp, grind =]
theorem periodicWaveform3_apply (u₁ u₂ u₃ u₄ x : ℝ) :
    periodicWaveform3 u₁ u₂ u₃ u₄ x =
      u₂ + (u₂ - u₃) * (u₂ - u₄) /
        ((u₄ - u₂) + (u₃ - u₄) *
          jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x) ^ 2) := by rfl

/-- Exchanging $u_1 \leftrightarrow u_3$ and $u_2 \leftrightarrow u_4$ leaves the spatial frequency
parameter $\nu$ invariant. -/
theorem realRootNu_swap (u₁ u₂ u₃ u₄ : ℝ) :
    realRootNu u₃ u₄ u₁ u₂ = realRootNu u₁ u₂ u₃ u₄ := by
  simp only [realRootNu_apply]; congr 2; ring

/-- Exchanging $u_1 \leftrightarrow u_3$ and $u_2 \leftrightarrow u_4$ leaves the elliptic modulus
$k$ invariant. -/
theorem realRootModulus_swap (u₁ u₂ u₃ u₄ : ℝ) :
    realRootModulus u₃ u₄ u₁ u₂ = realRootModulus u₁ u₂ u₃ u₄ := by
  simp only [realRootModulus_apply]; congr 2 <;> ring

/-- `periodicWaveform3 u₁ u₂ u₃ u₄` is obtained from `periodicWaveform1` by exchanging
$u_1 \leftrightarrow u_3$ and $u_2 \leftrightarrow u_4$. -/
theorem periodicWaveform3_eq_periodicWaveform1_swap (u₁ u₂ u₃ u₄ x : ℝ) :
    periodicWaveform3 u₁ u₂ u₃ u₄ x = periodicWaveform1 u₃ u₄ u₁ u₂ x := by
  simp only [periodicWaveform3_apply, periodicWaveform1_apply, realRootModulus_swap,
    realRootNu_swap]
  ring

private lemma realRootModulus_sq_lt_one_of_lt {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) :
    realRootModulus u₁ u₂ u₃ u₄ ^ 2 < 1 := by
  rcases le_or_gt u₂ u₁ with h₂₁ | h₁₂
  · exact realRootModulus_sq_lt_one h₄₃ h₃₂ h₂₁
  · have hnonpos : (u₁ - u₂) * (u₃ - u₄) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁₂.le) (sub_nonneg.mpr h₄₃)
    rw [realRootModulus_apply, Real.sqrt_eq_zero_of_nonpos hnonpos, zero_div, zero_pow two_ne_zero]
    exact one_pos

private lemma periodicWaveform3_denom_neg {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (x : ℝ) :
    (u₄ - u₂) + (u₃ - u₄) *
      jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x) ^ 2 < 0 := by
  have habs := abs_le.mp (abs_jacobiSn_le_one
    (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x))
  have hs : jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x) ^ 2 ≤ 1 := by
    nlinarith
  have hle := mul_le_of_le_one_right (sub_nonneg.mpr h₄₃) hs
  linarith

/-- For ordered roots $u_4 \le u_3 < u_2$, `periodicWaveform3 u₁ u₂ u₃ u₄` is real-analytic
everywhere on $\mathbb{R}$. -/
theorem analyticOnNhd_periodicWaveform3 {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) :
    AnalyticOnNhd ℝ (periodicWaveform3 u₁ u₂ u₃ u₄) Set.univ := by
  have hk : realRootModulus u₁ u₂ u₃ u₄ ^ 2 < 1 := realRootModulus_sq_lt_one_of_lt h₄₃ h₃₂
  set k := realRootModulus u₁ u₂ u₃ u₄
  set ν := realRootNu u₁ u₂ u₃ u₄
  intro x _
  rw [funext (periodicWaveform3_apply u₁ u₂ u₃ u₄)]
  have hsn : AnalyticAt ℝ (fun y ↦ jacobiSn k (ν * y)) x :=
    (analyticAt_jacobiSn hk (ν * x)).comp (analyticAt_const.mul analyticAt_id)
  have hden : AnalyticAt ℝ (fun y ↦ (u₄ - u₂) + (u₃ - u₄) * jacobiSn k (ν * y) ^ 2) x :=
    analyticAt_const.add (analyticAt_const.mul (hsn.pow 2))
  exact analyticAt_const.add
    (analyticAt_const.div hden (periodicWaveform3_denom_neg h₄₃ h₃₂ x).ne)

/-- For ordered roots $u_4 \le u_3 < u_2$, `periodicWaveform3 u₁ u₂ u₃ u₄` is $C^\infty$ on
$\mathbb{R}$. -/
theorem contDiff_periodicWaveform3 {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicWaveform3 u₁ u₂ u₃ u₄) :=
  contDiffOn_univ.mp ((analyticOnNhd_periodicWaveform3 h₄₃ h₃₂).contDiffOn uniqueDiffOn_univ)

/-- `periodicWaveform3 u₁ u₂ u₃ u₄` is an even function of $x$. -/
theorem periodicWaveform3_neg (u₁ u₂ u₃ u₄ x : ℝ) :
    periodicWaveform3 u₁ u₂ u₃ u₄ (-x) = periodicWaveform3 u₁ u₂ u₃ u₄ x := by
  simp [periodicWaveform3_apply, mul_neg, jacobiSn_neg]

/-- For $u_4 < u_2$, the value of `periodicWaveform3 u₁ u₂ u₃ u₄` at $x = 0$ is $u_3$. -/
theorem periodicWaveform3_zero {u₁ u₂ u₃ u₄ : ℝ} (h₄₂ : u₄ < u₂) :
    periodicWaveform3 u₁ u₂ u₃ u₄ 0 = u₃ := by
  rw [periodicWaveform3_apply, mul_zero, jacobiSn_zero, zero_pow two_ne_zero, mul_zero,
    add_zero]
  have hq : (u₂ - u₃) * (u₂ - u₄) / (u₄ - u₂) = -(u₂ - u₃) := by
    rw [div_eq_iff (sub_ne_zero.mpr h₄₂.ne)]; ring
  rw [hq]; ring

/-- For $u_4 \le u_3 < u_2 \le u_1$, the value of `periodicWaveform3 u₁ u₂ u₃ u₄` at the
half-period $K(k) \nu^{-1}$ is $u_4$. -/
theorem periodicWaveform3_half_period {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁) :
    periodicWaveform3 u₁ u₂ u₃ u₄
        (legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹) = u₄ := by
  have hk : realRootModulus u₁ u₂ u₃ u₄ ^ 2 < 1 := realRootModulus_sq_lt_one h₄₃ h₃₂ h₂₁
  have hν : 0 < realRootNu u₁ u₂ u₃ u₄ :=
    realRootNu_pos (h₄₃.trans_lt h₃₂) (h₃₂.trans_le h₂₁)
  have hmul :
      realRootNu u₁ u₂ u₃ u₄ *
        (legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹) =
        legendreK (realRootModulus u₁ u₂ u₃ u₄) := by
    rw [mul_comm (legendreK _), ← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul]
  rw [periodicWaveform3_apply, hmul, jacobiSn_legendreK hk, one_pow,
    mul_one, show (u₄ - u₂) + (u₃ - u₄) = u₃ - u₂ by ring]
  have hq : (u₂ - u₃) * (u₂ - u₄) / (u₃ - u₂) = -(u₂ - u₄) := by
    rw [div_eq_iff (sub_ne_zero.mpr h₃₂.ne)]; ring
  rw [hq]; ring

/-- If the four real roots $u_4 \le u_3 \le u_2 \le u_1$ satisfy the Vieta relations for
$(c, b, d)$, then the companion periodic waveform `periodicWaveform3 u₁ u₂ u₃ u₄` satisfies the
first-order invariant $(U')^2 + Q(U) = d$. -/
theorem isFirstOrderInvariant_periodicWaveform3 {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ ≤ u₂) (h₂₁ : u₂ ≤ u₁)
    (hV : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    IsFirstOrderInvariant c b d (periodicWaveform3 u₁ u₂ u₃ u₄) := by
  rw [isFirstOrderInvariant_iff]
  rcases h₃₂.eq_or_lt with h₂₃ | h₃₂'
  · have hconst : periodicWaveform3 u₁ u₂ u₃ u₄ = fun _ ↦ u₂ := by
      ext y; rw [periodicWaveform3_apply, ← h₂₃, sub_self, zero_mul, zero_div, add_zero]
    refine ⟨hconst ▸ differentiable_const u₂, fun x ↦ ?_⟩
    rw [← sub_eq_zero, add_sub_assoc, quarticQ_sub_eq_prod_of_satisfiesVietaRelations hV,
      hconst, deriv_const]; ring
  · refine ⟨(contDiff_periodicWaveform3 h₄₃ h₃₂').differentiable (by simp), fun x ↦ ?_⟩
    rw [← sub_eq_zero, add_sub_assoc, quarticQ_sub_eq_prod_of_satisfiesVietaRelations hV]
    rcases h₄₃.eq_or_lt with h₃₄ | h₄₃'
    · have hconst : periodicWaveform3 u₁ u₂ u₃ u₄ = fun _ ↦ u₃ := by
        ext y
        rw [periodicWaveform3_apply, h₃₄, sub_self, zero_mul, add_zero]
        have hq : (u₂ - u₃) * (u₂ - u₃) / (u₃ - u₂) = -(u₂ - u₃) := by
          rw [div_eq_iff (sub_ne_zero.mpr h₃₂'.ne)]; ring
        rw [hq]; ring
      rw [hconst, deriv_const]; ring
    · have hnum : 0 ≤ (u₁ - u₂) * (u₃ - u₄) :=
        mul_nonneg (sub_nonneg.mpr h₂₁) (sub_nonneg.mpr h₄₃)
      have hden : 0 < (u₁ - u₃) * (u₂ - u₄) :=
        mul_pos (sub_pos.mpr (h₃₂'.trans_le h₂₁)) (sub_pos.mpr (h₄₃'.trans h₃₂'))
      have hν' : 4 * realRootNu u₁ u₂ u₃ u₄ ^ 2 = (u₃ - u₁) * (u₄ - u₂) := by
        linarith [four_mul_realRootNu_sq hden.le]
      have hk' : (u₃ - u₁) * (u₄ - u₂) * realRootModulus u₁ u₂ u₃ u₄ ^ 2 =
          (u₃ - u₄) * (u₁ - u₂) := by
        linarith [mul_realRootModulus_sq hnum hden]
      have hzero := fractionalSnProfile_firstOrder_eq_zero (u₁ := u₃) (u₂ := u₄) (u₃ := u₁)
        (u₄ := u₂) (realRootModulus_sq_lt_one h₄₃ h₃₂' h₂₁)
        (periodicWaveform3_denom_neg h₄₃ h₃₂' x).ne hν' hk'
      have hfun :
          (fun y ↦ u₂ + (u₃ - u₂) * (u₄ - u₂) /
            ((u₄ - u₂) + (u₃ - u₄) *
              jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * y) ^ 2)) =
            periodicWaveform3 u₁ u₂ u₃ u₄ := by
        ext y; rw [periodicWaveform3_apply]; ring
      rw [hfun] at hzero
      linarith

/-! ### Range intervals, exact ranges, and fundamental periods -/

/-- For ordered roots $u_4 \le u_3 \le u_2 \le u_1$, the periodic waveform
`periodicWaveform1 u₁ u₂ u₃ u₄ x` lies in the interval $[u_2, u_1]$ for all $x \in \mathbb{R}$. -/
theorem periodicWaveform1_mem_Icc {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ ≤ u₂) (h₂₁ : u₂ ≤ u₁) (x : ℝ) :
    periodicWaveform1 u₁ u₂ u₃ u₄ x ∈ Set.Icc u₂ u₁ := by
  rw [periodicWaveform1_apply, Set.mem_Icc]
  rcases (h₄₃.trans h₃₂).eq_or_lt with h₂₄ | h₄₂
  · rw [← h₂₄, sub_self, mul_zero, zero_div, add_zero]
    exact ⟨le_rfl, h₂₄ ▸ h₂₁⟩
  · set s := jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x)
    have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
    have hs1 : s ^ 2 ≤ 1 := by
      have habs := abs_le.mp (abs_jacobiSn_le_one
        (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x))
      nlinarith
    have hD : 0 < (u₂ - u₄) + (u₁ - u₂) * s ^ 2 := by
      linarith [mul_nonneg (sub_nonneg.mpr h₂₁) hs0]
    constructor
    · rw [← sub_nonneg, show u₄ + (u₁ - u₄) * (u₂ - u₄) / ((u₂ - u₄) + (u₁ - u₂) * s ^ 2) - u₂ =
          (u₂ - u₄) * (u₁ - u₂) * (1 - s ^ 2) / ((u₂ - u₄) + (u₁ - u₂) * s ^ 2) by
        rw [eq_div_iff hD.ne', sub_mul, add_mul, div_mul_cancel₀ _ hD.ne']; ring]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr h₄₂.le) (sub_nonneg.mpr h₂₁)) (by linarith)) hD.le
    · rw [← sub_nonneg, show u₁ - (u₄ + (u₁ - u₄) * (u₂ - u₄) / ((u₂ - u₄) + (u₁ - u₂) * s ^ 2)) =
          (u₁ - u₄) * (u₁ - u₂) * s ^ 2 / ((u₂ - u₄) + (u₁ - u₂) * s ^ 2) by
        rw [eq_div_iff hD.ne', sub_mul, add_mul, div_mul_cancel₀ _ hD.ne']; ring]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr ((h₄₃.trans h₃₂).trans h₂₁)) (sub_nonneg.mpr h₂₁))
          hs0) hD.le

/-- For ordered roots $u_4 \le u_3 < u_2$, the companion periodic waveform
`periodicWaveform3 u₁ u₂ u₃ u₄ x` lies in the interval $[u_4, u_3]$ for all $x \in \mathbb{R}$. -/
theorem periodicWaveform3_mem_Icc {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (x : ℝ) :
    periodicWaveform3 u₁ u₂ u₃ u₄ x ∈ Set.Icc u₄ u₃ := by
  rw [periodicWaveform3_apply, Set.mem_Icc]
  set s := jacobiSn (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x)
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hs1 : s ^ 2 ≤ 1 := by
    have habs := abs_le.mp (abs_jacobiSn_le_one
      (realRootModulus u₁ u₂ u₃ u₄) (realRootNu u₁ u₂ u₃ u₄ * x))
    nlinarith
  have hD_pos : 0 < (u₂ - u₄) - (u₃ - u₄) * s ^ 2 := by
    linarith [periodicWaveform3_denom_neg (u₁ := u₁) h₄₃ h₃₂ x]
  rw [show (u₂ - u₃) * (u₂ - u₄) / ((u₄ - u₂) + (u₃ - u₄) * s ^ 2) =
      -((u₂ - u₃) * (u₂ - u₄)) / ((u₂ - u₄) - (u₃ - u₄) * s ^ 2) by
    rw [neg_div, ← div_neg]; congr 1; ring]
  constructor
  · rw [← sub_nonneg,
      show u₂ + -((u₂ - u₃) * (u₂ - u₄)) / ((u₂ - u₄) - (u₃ - u₄) * s ^ 2) - u₄ =
        (u₂ - u₄) * (u₃ - u₄) * (1 - s ^ 2) / ((u₂ - u₄) - (u₃ - u₄) * s ^ 2) by
      rw [eq_div_iff hD_pos.ne', sub_mul, add_mul, div_mul_cancel₀ _ hD_pos.ne']; ring]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr (h₄₃.trans h₃₂.le)) (sub_nonneg.mpr h₄₃))
        (by linarith)) hD_pos.le
  · rw [← sub_nonneg,
      show u₃ - (u₂ + -((u₂ - u₃) * (u₂ - u₄)) / ((u₂ - u₄) - (u₃ - u₄) * s ^ 2)) =
        (u₂ - u₃) * (u₃ - u₄) * s ^ 2 / ((u₂ - u₄) - (u₃ - u₄) * s ^ 2) by
      rw [eq_div_iff hD_pos.ne', sub_mul, add_mul, div_mul_cancel₀ _ hD_pos.ne']; ring]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr h₃₂.le) (sub_nonneg.mpr h₄₃)) hs0) hD_pos.le

/-- For $u_2 \le u_1$ and $\eta > 0$, the complex-pair periodic waveform
`periodicWaveform2 u₁ u₂ γ η x` lies in the interval $[u_2, u_1]$ for all $x \in \mathbb{R}$. -/
theorem periodicWaveform2_mem_Icc {u₁ u₂ γ η : ℝ}
    (hu : u₂ ≤ u₁) (hη : 0 < η) (x : ℝ) :
    periodicWaveform2 u₁ u₂ γ η x ∈ Set.Icc u₂ u₁ := by
  rw [periodicWaveform2_apply, Set.mem_Icc]
  set δ := complexRootDelta u₁ u₂ γ η
  set k := complexRootModulus u₁ u₂ γ η
  set μ := complexRootMu u₁ u₂ γ η
  set cn := jacobiCn k (μ * x)
  have hδ : 0 < δ := complexRootDelta_pos hη
  have hD : 0 < (δ + 1) + (δ - 1) * cn := periodicWaveform2_denom_pos hη x
  have hcn_abs := abs_le.mp (abs_jacobiCn_le_one k (μ * x))
  have hcn_lo : -1 ≤ cn := hcn_abs.1
  have hcn_hi : cn ≤ 1 := hcn_abs.2
  constructor
  · rw [le_add_iff_nonneg_right]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu) (by linarith)) hD.le
  · rw [← sub_nonneg, show u₁ - (u₂ + (u₁ - u₂) * (1 - cn) / ((δ + 1) + (δ - 1) * cn)) =
        δ * (u₁ - u₂) * (1 + cn) / ((δ + 1) + (δ - 1) * cn) by
      rw [eq_div_iff hD.ne', sub_mul, add_mul, div_mul_cancel₀ _ hD.ne']; ring]
    exact div_nonneg (mul_nonneg (mul_nonneg hδ.le (sub_nonneg.mpr hu)) (by linarith)) hD.le

/-- For $u_4 \le u_3 < u_2 \le u_1$, the exact range of `periodicWaveform1 u₁ u₂ u₃ u₄` is
$[u_2, u_1]$. -/
theorem range_periodicWaveform1_eq_Icc {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁) :
    Set.range (periodicWaveform1 u₁ u₂ u₃ u₄) = Set.Icc u₂ u₁ := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (periodicWaveform1_mem_Icc h₄₃ h₃₂.le h₂₁))
    ?_
  set x₁ := legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹
  have hx₁ : 0 ≤ x₁ := by
    have hK := legendreK_pos (realRootModulus_sq_lt_one h₄₃ h₃₂ h₂₁)
    have hν := realRootNu_pos (h₄₃.trans_lt h₃₂) (h₃₂.trans_le h₂₁)
    positivity
  have hivt := intermediate_value_Icc' hx₁
    (contDiff_periodicWaveform1 h₄₃ h₃₂ h₂₁).continuous.continuousOn
  rw [periodicWaveform1_half_period h₄₃ h₃₂ h₂₁,
    periodicWaveform1_zero (h₄₃.trans_lt h₃₂)] at hivt
  exact hivt.trans (Set.image_subset_range _ _)

/-- For $u_4 \le u_3 < u_2 \le u_1$, the exact range of `periodicWaveform3 u₁ u₂ u₃ u₄` is
$[u_4, u_3]$. -/
theorem range_periodicWaveform3_eq_Icc {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁) :
    Set.range (periodicWaveform3 u₁ u₂ u₃ u₄) = Set.Icc u₄ u₃ := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (periodicWaveform3_mem_Icc h₄₃ h₃₂)) ?_
  set x₁ := legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹
  have hx₁ : 0 ≤ x₁ := by
    have hK := legendreK_pos (realRootModulus_sq_lt_one h₄₃ h₃₂ h₂₁)
    have hν := realRootNu_pos (h₄₃.trans_lt h₃₂) (h₃₂.trans_le h₂₁)
    positivity
  have hivt := intermediate_value_Icc' hx₁
    (contDiff_periodicWaveform3 (u₁ := u₁) h₄₃ h₃₂).continuous.continuousOn
  rw [periodicWaveform3_half_period h₄₃ h₃₂ h₂₁,
    periodicWaveform3_zero (h₄₃.trans_lt h₃₂)] at hivt
  exact hivt.trans (Set.image_subset_range _ _)

/-- For $u_2 \le u_1$ and $\eta > 0$, the exact range of `periodicWaveform2 u₁ u₂ γ η` is
$[u_2, u_1]$. -/
theorem range_periodicWaveform2_eq_Icc {u₁ u₂ γ η : ℝ} (hu : u₂ ≤ u₁) (hη : 0 < η) :
    Set.range (periodicWaveform2 u₁ u₂ γ η) = Set.Icc u₂ u₁ := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (periodicWaveform2_mem_Icc hu hη)) ?_
  set x₁ := 2 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹
  have hx₁ : 0 ≤ x₁ := by
    have hK : 0 < legendreK (complexRootModulus u₁ u₂ γ η) :=
      legendreK_pos (complexRootModulus_sq_lt_one hη)
    have hμ : 0 < complexRootMu u₁ u₂ γ η := complexRootMu_pos hη
    positivity
  have hivt := intermediate_value_Icc hx₁
    (contDiff_periodicWaveform2 (u₁ := u₁) (u₂ := u₂) (γ := γ) hη).continuous.continuousOn
  rw [periodicWaveform2_zero, periodicWaveform2_half_period hη] at hivt
  exact hivt.trans (Set.image_subset_range _ _)

/-- For $u_4 \le u_3 < u_2 \le u_1$, the period $L = 2 K(k) \nu^{-1}$ of the four-real-root
periodic waveforms is strictly positive. -/
theorem periodicWaveform1_period_pos {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁) :
    0 < 2 * legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹ := by
  have hK := legendreK_pos (realRootModulus_sq_lt_one h₄₃ h₃₂ h₂₁)
  have hν := realRootNu_pos (h₄₃.trans_lt h₃₂) (h₃₂.trans_le h₂₁)
  positivity

/-- For $\eta > 0$, the period $L = 4 K(k) \mu^{-1}$ of `periodicWaveform2 u₁ u₂ γ η` is strictly
positive. -/
theorem periodicWaveform2_period_pos {u₁ u₂ γ η : ℝ} (hη : 0 < η) :
    0 < 4 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹ := by
  have hK : 0 < legendreK (complexRootModulus u₁ u₂ γ η) :=
    legendreK_pos (complexRootModulus_sq_lt_one hη)
  have hμ : 0 < complexRootMu u₁ u₂ γ η := complexRootMu_pos hη
  positivity

/-- For $u_4 \le u_3 < u_2 \le u_1$, `periodicWaveform1 u₁ u₂ u₃ u₄` is periodic with period
$L = 2 K(k) \nu^{-1}$. -/
theorem periodic_periodicWaveform1 {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁) :
    Function.Periodic (periodicWaveform1 u₁ u₂ u₃ u₄)
      (2 * legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹) := by
  intro x
  have hk := realRootModulus_sq_lt_one h₄₃ h₃₂ h₂₁
  have hν := realRootNu_pos (h₄₃.trans_lt h₃₂) (h₃₂.trans_le h₂₁)
  have hmul :
      realRootNu u₁ u₂ u₃ u₄ *
        (x + 2 * legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹) =
        realRootNu u₁ u₂ u₃ u₄ * x + 2 * legendreK (realRootModulus u₁ u₂ u₃ u₄) := by
    rw [mul_add, mul_comm (2 * _), ← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul]
  simp only [periodicWaveform1_apply, hmul,
    jacobiSn_antiperiodic hk (realRootNu u₁ u₂ u₃ u₄ * x), neg_sq]

/-- For $u_4 \le u_3 < u_2 \le u_1$, `periodicWaveform3 u₁ u₂ u₃ u₄` is periodic with period
$L = 2 K(k) \nu^{-1}$. -/
theorem periodic_periodicWaveform3 {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁) :
    Function.Periodic (periodicWaveform3 u₁ u₂ u₃ u₄)
      (2 * legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹) := by
  intro x
  have hk := realRootModulus_sq_lt_one h₄₃ h₃₂ h₂₁
  have hν := realRootNu_pos (h₄₃.trans_lt h₃₂) (h₃₂.trans_le h₂₁)
  have hmul :
      realRootNu u₁ u₂ u₃ u₄ *
        (x + 2 * legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹) =
        realRootNu u₁ u₂ u₃ u₄ * x + 2 * legendreK (realRootModulus u₁ u₂ u₃ u₄) := by
    rw [mul_add, mul_comm (2 * _), ← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul]
  simp only [periodicWaveform3_apply, hmul,
    jacobiSn_antiperiodic hk (realRootNu u₁ u₂ u₃ u₄ * x), neg_sq]

/-- For $\eta > 0$, `periodicWaveform2 u₁ u₂ γ η` is periodic with period
$L = 4 K(k) \mu^{-1}$. -/
theorem periodic_periodicWaveform2 {u₁ u₂ γ η : ℝ} (hη : 0 < η) :
    Function.Periodic (periodicWaveform2 u₁ u₂ γ η)
      (4 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹) := by
  intro x
  have hk : complexRootModulus u₁ u₂ γ η ^ 2 < 1 := complexRootModulus_sq_lt_one hη
  have hμ : 0 < complexRootMu u₁ u₂ γ η := complexRootMu_pos hη
  have hmul :
      complexRootMu u₁ u₂ γ η *
        (x + 4 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹) =
        complexRootMu u₁ u₂ γ η * x + 4 * legendreK (complexRootModulus u₁ u₂ γ η) := by
    rw [mul_add, mul_comm (4 * _), ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
  simp only [periodicWaveform2_apply, hmul,
    jacobiCn_periodic hk (complexRootMu u₁ u₂ γ η * x)]

/-! ### Second-order ODE, third-order ODE, and focusing mKdV PDE solutions -/

private lemma dense_deriv_ne_zero_of_analyticOnNhd_of_ne {U : ℝ → ℝ}
    (hU : AnalyticOnNhd ℝ U Set.univ) {x₁ x₂ : ℝ} (hne : U x₁ ≠ U x₂) :
    Dense {x : ℝ | deriv U x ≠ 0} := by
  rw [dense_iff_inter_open]
  intro V hV ⟨x₀, hx₀⟩
  by_contra hdisj
  have hzero_on : ∀ y ∈ V, deriv U y = 0 := by
    intro y hy; by_contra hne0; exact hdisj ⟨y, hy, hne0⟩
  have hev : deriv U =ᶠ[𝓝 x₀] 0 := Filter.eventually_of_mem (hV.mem_nhds hx₀) hzero_on
  have hderiv_zero : Set.EqOn (deriv U) 0 Set.univ :=
    hU.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ x₀) hev
  have hcont : ContDiff ℝ (⊤ : ℕ∞) U := contDiffOn_univ.mp (hU.contDiffOn uniqueDiffOn_univ)
  have hdiff : Differentiable ℝ U := hcont.differentiable (by simp)
  exact hne (is_const_of_deriv_eq_zero hdiff (fun y ↦ hderiv_zero (Set.mem_univ y)) x₁ x₂)

/-- For four real roots $u_4 \le u_3 < u_2 \le u_1$ satisfying the Vieta relations for $(c, b, d)$,
`periodicWaveform1 u₁ u₂ u₃ u₄` satisfies the second-order traveling-wave profile ODE
$U'' + 2 U^3 - c U = b$. -/
theorem isTravelingProfile2_periodicWaveform1 {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁)
    (hV : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    IsTravelingProfile2 c b (periodicWaveform1 u₁ u₂ u₃ u₄) := by
  rcases h₂₁.eq_or_lt with h₁₂ | h₂₁'
  · rw [isTravelingProfile2_iff]
    have hconst : periodicWaveform1 u₁ u₂ u₃ u₄ = fun _ ↦ u₁ := by
      ext y
      rw [periodicWaveform1_apply, ← h₁₂, sub_self, zero_mul, add_zero,
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr (h₄₃.trans_lt h₃₂).ne'), add_sub_cancel]
    refine ⟨(contDiff_periodicWaveform1 h₄₃ h₃₂ h₂₁).of_le (by simp), fun x ↦ ?_⟩
    rw [hconst, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (deriv (fun _ : ℝ ↦ u₁)) x = 0 by simp]
    rw [satisfiesVietaRelations_iff] at hV
    rcases hV with ⟨h1, h2, h3, _⟩
    subst h₁₂
    linear_combination (3 / 2 : ℝ) * u₂ ^ 2 * h1 - u₂ * h2 + (1 / 2 : ℝ) * h3
  · have hne :
        periodicWaveform1 u₁ u₂ u₃ u₄ 0 ≠
          periodicWaveform1 u₁ u₂ u₃ u₄
            (legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹) := by
      rw [periodicWaveform1_zero (h₄₃.trans_lt h₃₂),
        periodicWaveform1_half_period h₄₃ h₃₂ h₂₁]
      exact h₂₁'.ne'
    exact (isFirstOrderInvariant_periodicWaveform1 h₄₃ h₃₂ h₂₁ hV
        ).isTravelingProfile2_of_dense_deriv_ne_zero
      ((contDiff_periodicWaveform1 h₄₃ h₃₂ h₂₁).of_le (by simp))
      (dense_deriv_ne_zero_of_analyticOnNhd_of_ne
        (analyticOnNhd_periodicWaveform1 h₄₃ h₃₂ h₂₁) hne)

/-- For four real roots $u_4 \le u_3 < u_2 \le u_1$ satisfying the Vieta relations for $(c, b, d)$,
`periodicWaveform1 u₁ u₂ u₃ u₄` satisfies the third-order traveling-wave profile ODE
$U''' + 6 U^2 U' - c U' = 0$. -/
theorem isTravelingProfile3_periodicWaveform1 {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁)
    (hV : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    IsTravelingProfile3 c (periodicWaveform1 u₁ u₂ u₃ u₄) :=
  (isTravelingProfile2_periodicWaveform1 h₄₃ h₃₂ h₂₁ hV).isTravelingProfile3

/-- For four real roots $u_4 \le u_3 < u_2 \le u_1$ satisfying the Vieta relations for $(c, b, d)$,
$u(x, t) = U(x - c t)$ with $U = \mathrm{periodicWaveform1}(u_1, u_2, u_3, u_4)$ is a classical
solution of the focusing mKdV equation. -/
theorem isMKdVSolution_periodicWaveform1 {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁)
    (hV : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    IsMKdVSolution (travelingWave c (periodicWaveform1 u₁ u₂ u₃ u₄)) :=
  (isTravelingProfile3_periodicWaveform1 h₄₃ h₃₂ h₂₁ hV).isMKdVSolution

/-- For four real roots $u_4 \le u_3 < u_2 \le u_1$ satisfying the Vieta relations for $(c, b, d)$,
`periodicWaveform3 u₁ u₂ u₃ u₄` satisfies the second-order traveling-wave profile ODE
$U'' + 2 U^3 - c U = b$. -/
theorem isTravelingProfile2_periodicWaveform3 {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁)
    (hV : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    IsTravelingProfile2 c b (periodicWaveform3 u₁ u₂ u₃ u₄) := by
  rcases h₄₃.eq_or_lt with h₃₄ | h₄₃'
  · rw [isTravelingProfile2_iff]
    have hconst : periodicWaveform3 u₁ u₂ u₃ u₄ = fun _ ↦ u₃ := by
      ext y
      rw [periodicWaveform3_apply, h₃₄, sub_self, zero_mul, add_zero]
      have hq : (u₂ - u₃) * (u₂ - u₃) / (u₃ - u₂) = -(u₂ - u₃) := by
        rw [div_eq_iff (sub_ne_zero.mpr h₃₂.ne)]; ring
      rw [hq]; ring
    refine ⟨(contDiff_periodicWaveform3 h₄₃ h₃₂).of_le (by simp), fun x ↦ ?_⟩
    rw [hconst, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (deriv (fun _ : ℝ ↦ u₃)) x = 0 by simp]
    rw [satisfiesVietaRelations_iff] at hV
    rcases hV with ⟨h1, h2, h3, _⟩
    subst h₃₄
    linear_combination (3 / 2 : ℝ) * u₄ ^ 2 * h1 - u₄ * h2 + (1 / 2 : ℝ) * h3
  · have hne :
        periodicWaveform3 u₁ u₂ u₃ u₄ 0 ≠
          periodicWaveform3 u₁ u₂ u₃ u₄
            (legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹) := by
      rw [periodicWaveform3_zero (h₄₃.trans_lt h₃₂),
        periodicWaveform3_half_period h₄₃ h₃₂ h₂₁]
      exact h₄₃'.ne'
    exact (isFirstOrderInvariant_periodicWaveform3 h₄₃ h₃₂.le h₂₁ hV
        ).isTravelingProfile2_of_dense_deriv_ne_zero
      ((contDiff_periodicWaveform3 h₄₃ h₃₂).of_le (by simp))
      (dense_deriv_ne_zero_of_analyticOnNhd_of_ne
        (analyticOnNhd_periodicWaveform3 h₄₃ h₃₂) hne)

/-- For four real roots $u_4 \le u_3 < u_2 \le u_1$ satisfying the Vieta relations for $(c, b, d)$,
`periodicWaveform3 u₁ u₂ u₃ u₄` satisfies the third-order traveling-wave profile ODE
$U''' + 6 U^2 U' - c U' = 0$. -/
theorem isTravelingProfile3_periodicWaveform3 {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁)
    (hV : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    IsTravelingProfile3 c (periodicWaveform3 u₁ u₂ u₃ u₄) :=
  (isTravelingProfile2_periodicWaveform3 h₄₃ h₃₂ h₂₁ hV).isTravelingProfile3

/-- For four real roots $u_4 \le u_3 < u_2 \le u_1$ satisfying the Vieta relations for $(c, b, d)$,
$u(x, t) = U(x - c t)$ with $U = \mathrm{periodicWaveform3}(u_1, u_2, u_3, u_4)$ is a classical
solution of the focusing mKdV equation. -/
theorem isMKdVSolution_periodicWaveform3 {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ ≤ u₁)
    (hV : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d) :
    IsMKdVSolution (travelingWave c (periodicWaveform3 u₁ u₂ u₃ u₄)) :=
  (isTravelingProfile3_periodicWaveform3 h₄₃ h₃₂ h₂₁ hV).isMKdVSolution

/-- For two real roots $u_1, u_2$ and a complex-conjugate root pair $\gamma \pm i \eta$ with
$\eta > 0$ satisfying `SatisfiesComplexVietaRelations u₁ u₂ γ η c b d`,
`periodicWaveform2 u₁ u₂ γ η` satisfies the second-order traveling-wave profile ODE
$U'' + 2 U^3 - c U = b$. -/
theorem isTravelingProfile2_periodicWaveform2 {u₁ u₂ γ η c b d : ℝ}
    (hη : 0 < η) (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    IsTravelingProfile2 c b (periodicWaveform2 u₁ u₂ γ η) := by
  rcases eq_or_ne u₁ u₂ with rfl | hne
  · rw [isTravelingProfile2_iff]
    have hconst : periodicWaveform2 u₁ u₁ γ η = fun _ ↦ u₁ := by
      ext y; simp [periodicWaveform2_apply]
    refine ⟨(contDiff_periodicWaveform2 hη).of_le (by simp), fun x ↦ ?_⟩
    rw [hconst, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (deriv (fun _ : ℝ ↦ u₁)) x = 0 by simp]
    rw [satisfiesComplexVietaRelations_iff] at hV
    rcases hV with ⟨h1, h2, h3, _⟩
    linear_combination (3 / 2 : ℝ) * u₁ ^ 2 * h1 - u₁ * h2 + (1 / 2 : ℝ) * h3
  · have hval :
        periodicWaveform2 u₁ u₂ γ η 0 ≠
          periodicWaveform2 u₁ u₂ γ η
            (2 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹) := by
      rw [periodicWaveform2_zero, periodicWaveform2_half_period hη]
      exact hne.symm
    exact (isFirstOrderInvariant_periodicWaveform2 hη hV
        ).isTravelingProfile2_of_dense_deriv_ne_zero
      ((contDiff_periodicWaveform2 hη).of_le (by simp))
      (dense_deriv_ne_zero_of_analyticOnNhd_of_ne
        (analyticOnNhd_periodicWaveform2 hη) hval)

/-- For two real roots $u_1, u_2$ and a complex-conjugate root pair $\gamma \pm i \eta$ with
$\eta > 0$ satisfying `SatisfiesComplexVietaRelations u₁ u₂ γ η c b d`,
`periodicWaveform2 u₁ u₂ γ η` satisfies the third-order traveling-wave profile ODE
$U''' + 6 U^2 U' - c U' = 0$. -/
theorem isTravelingProfile3_periodicWaveform2 {u₁ u₂ γ η c b d : ℝ}
    (hη : 0 < η) (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    IsTravelingProfile3 c (periodicWaveform2 u₁ u₂ γ η) :=
  (isTravelingProfile2_periodicWaveform2 hη hV).isTravelingProfile3

/-- For two real roots $u_1, u_2$ and a complex-conjugate root pair $\gamma \pm i \eta$ with
$\eta > 0$ satisfying `SatisfiesComplexVietaRelations u₁ u₂ γ η c b d`,
$u(x, t) = U(x - c t)$ with $U = \mathrm{periodicWaveform2}(u_1, u_2, \gamma, \eta)$ is a
classical solution of the focusing mKdV equation. -/
theorem isMKdVSolution_periodicWaveform2 {u₁ u₂ γ η c b d : ℝ}
    (hη : 0 < η) (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d) :
    IsMKdVSolution (travelingWave c (periodicWaveform2 u₁ u₂ γ η)) :=
  (isTravelingProfile3_periodicWaveform2 hη hV).isMKdVSolution

end Papers.arxiv_2501_15621
