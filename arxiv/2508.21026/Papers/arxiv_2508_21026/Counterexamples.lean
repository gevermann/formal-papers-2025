module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, David
   González-Sánchez, "A first-order condition for discrete-time distribution steering",
   arXiv:2508.21026, https://arxiv.org/abs/2508.21026. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21026.SyntheticGradient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Sum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Counterexamples for the Discrete-Time Steering Variational Principle and Synthetic Gradient

This module formalizes counterexamples to two statements in Corella and González-Sánchez
(arXiv:2508.21026) under their stated hypotheses, together with verification of the repaired
claims on the same witnesses.

## Main declarations

- `Papers.arxiv_2508_21026.erratumOneStep`: one-dimensional nonlinear step function
  $g(y) = y + \sqrt{y^2 + 1}\sin((y^2 + 1)^{1/4})$ with linear growth and bounded second
  derivative (`abs_erratumOneStep_le`, `lipschitzWith_deriv_erratumOneStep`,
  `uniformContinuous_deriv_erratumOneStep`).
- `Papers.arxiv_2508_21026.erratumOnePt`: sequence $y_{j+1} = \sqrt{(2\pi \cdot 2^{j+1})^4 - 1}$
  of fixed points of `erratumOneStep` where $g'(y_{j+1}) \ge 2^{j+1}$.
- `Papers.arxiv_2508_21026.erratumOneProb`, `Papers.arxiv_2508_21026.erratumOneDyn`,
  `Papers.arxiv_2508_21026.erratumOneTgt`: the `T = 4, n = 2, m = 1, U = Set.univ` steering
  problem witnessing failure of adjoint integrability and conditional adjoint recurrence.
- `Papers.arxiv_2508_21026.not_adjointVar_integrable_of_pontryagin_hyps`: theorem verifying
  all stated hypotheses of Theorem `\label{Pontryagin}` for the `T = 4` problem while proving
  `¬ Integrable (adjointVar P 4 f x₀ tgt φ 1) P` and infinite `L¹`-norm
  `∫⁻ ω, ‖adjointVar P 4 f x₀ tgt φ 1 ω‖ₑ ∂P = ⊤`.
- `Papers.arxiv_2508_21026.erratum_two_condAdjointFun_prev_vs_curr`: `T = 1, n = m = 1`
  boundary-active counterexample verifying all standing assumptions, the repaired previous-state
  identity $p_1^\varphi = \lambda_1^\varphi(x_0^\varphi)$ almost surely, and strictly positive
  probability of disagreement with $\lambda_1^\varphi(x_1^\varphi)$.

## Source correspondence

- Section 2.2, Theorem `\label{Pontryagin}`(a), equation `\label{MPXms}`, and Section 3.2 Step 4
  (`pafa.tex` lines 211–214 & 520–526): `erratumOneStep`, `erratumOnePt`, `erratumOneProb`,
  `erratumOneDyn`, `erratumOneTgt`, `not_adjointVar_integrable_of_pontryagin_hyps`.
- Section 2.3 (`pafa.tex` line 244): `erratum_two_condAdjointFun_prev_vs_curr`.

## Formalization Notes

- **Adjoint integrability for `\label{MPXms}` (`pafa.tex` lines 211–214 & 520–526)**: Theorem
  `\label{Pontryagin}`(a) assumes differentiability of `f_t` and `\varphi_t` with uniformly
  continuous partial derivatives and linear growth of `f_t`, which does not prevent the first
  derivatives from growing unboundedly in the state. On the `T = 4, n = 2, m = 1` unconstrained
  problem (`erratumOneProb`, `erratumOneDyn`, `erratumOneTgt`) with optimal zero policy, every
  stated hypothesis holds, yet $\mathbb{E}|p_1| = +\infty$ (`¬ Integrable (adjointVar ... 1) P`),
  so the $L^1$ conditional expectation $\mathbb{E}[p_1 \mid x_1]$ in `\label{MPXms}` is undefined.
- **Conditional adjoint evaluation state (`pafa.tex` line 244)**: Section 2.3 states
  $p_t^\varphi = \lambda_t^\varphi(x_t^\varphi)$, whereas $\lambda_t^\varphi(x)$ conditions on
  $x_{t-1}^\varphi = x$. The repaired identity $p_t^\varphi = \lambda_t^\varphi(x_{t-1}^\varphi)$
  holds almost surely (`adjointVar_ae_eq_condAdjointFun_prev`), while evaluation at $x_t^\varphi$
  differs on a set of strictly positive probability (`erratum_two_condAdjointFun_prev_vs_curr`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2508_21026

/-! ### Erratum 1: One-Dimensional Step Function and Derivative Bounds -/

section ErratumOneStep

/-- One-dimensional smooth step function
$g(y) = y + \sqrt{y^2 + 1} \sin((y^2 + 1)^{1/4})$ with linear growth and globally Lipschitz
derivative. -/
noncomputable def erratumOneStep (y : ℝ) : ℝ :=
  y + Real.sqrt (y ^ 2 + 1) * Real.sin (Real.sqrt (Real.sqrt (y ^ 2 + 1)))

/-- Definitional unfolding of `erratumOneStep`. -/
theorem erratumOneStep_def (y : ℝ) :
    erratumOneStep y =
      y + Real.sqrt (y ^ 2 + 1) * Real.sin (Real.sqrt (Real.sqrt (y ^ 2 + 1))) :=
  rfl

private noncomputable def hAux (y : ℝ) : ℝ := Real.sqrt (y ^ 2 + 1)

private noncomputable def sAux (y : ℝ) : ℝ := Real.sqrt (hAux y)

private lemma hAux_ge_one (y : ℝ) : 1 ≤ hAux y := by
  simpa [hAux] using Real.sqrt_le_sqrt (by linarith [sq_nonneg y] : (1 : ℝ) ≤ y ^ 2 + 1)

private lemma hAux_pos (y : ℝ) : 0 < hAux y :=
  zero_lt_one.trans_le (hAux_ge_one y)

private lemma hAux_sq (y : ℝ) : hAux y ^ 2 = y ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

private lemma hAux_le (y : ℝ) : hAux y ≤ |y| + 1 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs y, abs_nonneg y]⟩

private lemma abs_le_hAux (y : ℝ) : |y| ≤ hAux y := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma sAux_ge_one (y : ℝ) : 1 ≤ sAux y := by
  simpa [sAux] using Real.sqrt_le_sqrt (hAux_ge_one y)

private lemma sAux_pos (y : ℝ) : 0 < sAux y :=
  zero_lt_one.trans_le (sAux_ge_one y)

private lemma sAux_sq (y : ℝ) : sAux y ^ 2 = hAux y :=
  Real.sq_sqrt (hAux_pos y).le

private lemma sAux_pow_four (y : ℝ) : sAux y ^ 4 = y ^ 2 + 1 := by
  calc
    sAux y ^ 4 = (sAux y ^ 2) ^ 2 := by ring
    _ = hAux y ^ 2 := by rw [sAux_sq]
    _ = y ^ 2 + 1 := hAux_sq y

private lemma hasDerivAt_hAux (y : ℝ) : HasDerivAt hAux (y / hAux y) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).add_const 1
  have h2 := h1.sqrt (by positivity : y ^ 2 + 1 ≠ 0)
  refine h2.congr_deriv ?_
  have hh_ne : hAux y ≠ 0 := (hAux_pos y).ne'
  change 2 * y / (2 * hAux y) = y / hAux y
  field_simp

private lemma hasDerivAt_sAux (y : ℝ) : HasDerivAt sAux (y / (2 * sAux y ^ 3)) y := by
  have h2 := (hasDerivAt_hAux y).sqrt (hAux_pos y).ne'
  refine h2.congr_deriv ?_
  have hs_ne : sAux y ≠ 0 := (sAux_pos y).ne'
  have hh_eq : hAux y = sAux y ^ 2 := (sAux_sq y).symm
  change (y / hAux y) / (2 * sAux y) = y / (2 * sAux y ^ 3)
  rw [hh_eq]
  field_simp

private lemma hasDerivAt_erratumOneStep (y : ℝ) :
    HasDerivAt erratumOneStep
      (1 + (y / hAux y) * Real.sin (sAux y) + (y / (2 * sAux y)) * Real.cos (sAux y)) y := by
  have hsin : HasDerivAt (fun t ↦ Real.sin (sAux t))
      (Real.cos (sAux y) * (y / (2 * sAux y ^ 3))) y :=
    (Real.hasDerivAt_sin (sAux y)).comp y (hasDerivAt_sAux y)
  have hsum : HasDerivAt (fun t ↦ t + hAux t * Real.sin (sAux t))
      (1 + ((y / hAux y) * Real.sin (sAux y) +
        hAux y * (Real.cos (sAux y) * (y / (2 * sAux y ^ 3))))) y :=
    (hasDerivAt_id y).add ((hasDerivAt_hAux y).mul hsin)
  refine hsum.congr_deriv ?_
  have hs_ne : sAux y ≠ 0 := (sAux_pos y).ne'
  have hh_eq : hAux y = sAux y ^ 2 := (sAux_sq y).symm
  rw [hh_eq]
  field_simp
  ring

/-- Global differentiability of `erratumOneStep`. -/
theorem differentiable_erratumOneStep : Differentiable ℝ erratumOneStep :=
  fun y ↦ (hasDerivAt_erratumOneStep y).differentiableAt

/-- Explicit formula for the derivative of `erratumOneStep`. -/
theorem deriv_erratumOneStep (y : ℝ) :
    deriv erratumOneStep y =
      1 + (y / Real.sqrt (y ^ 2 + 1)) * Real.sin (Real.sqrt (Real.sqrt (y ^ 2 + 1))) +
        (y / (2 * Real.sqrt (Real.sqrt (y ^ 2 + 1)))) *
          Real.cos (Real.sqrt (Real.sqrt (y ^ 2 + 1))) :=
  (hasDerivAt_erratumOneStep y).deriv

/-- Linear growth bound `|erratumOneStep y| ≤ 1 + 2 * |y|`. -/
theorem abs_erratumOneStep_le (y : ℝ) : |erratumOneStep y| ≤ 1 + 2 * |y| := by
  change |y + hAux y * Real.sin (sAux y)| ≤ 1 + 2 * |y|
  have hsin : |hAux y * Real.sin (sAux y)| ≤ hAux y := by
    rw [abs_mul, abs_of_pos (hAux_pos y)]
    exact mul_le_of_le_one_right (hAux_pos y).le (Real.abs_sin_le_one _)
  exact (abs_add_le _ _).trans (by linarith [hAux_le y])

private noncomputable def d2Aux (y : ℝ) : ℝ :=
  (1 / hAux y ^ 3) * Real.sin (sAux y) +
    (y / hAux y) * (Real.cos (sAux y) * (y / (2 * sAux y ^ 3))) +
    ((y ^ 2 + 2) / (4 * sAux y ^ 5)) * Real.cos (sAux y) +
    (y / (2 * sAux y)) * (-Real.sin (sAux y) * (y / (2 * sAux y ^ 3)))

private lemma hasDerivAt_deriv_erratumOneStep (y : ℝ) :
    HasDerivAt (deriv erratumOneStep) (d2Aux y) y := by
  have heq : deriv erratumOneStep = fun t ↦
      1 + (t / hAux t) * Real.sin (sAux t) + (t / (2 * sAux t)) * Real.cos (sAux t) :=
    funext deriv_erratumOneStep
  rw [heq]
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
  have hq1 : HasDerivAt (fun t ↦ t / hAux t) (1 / hAux y ^ 3) y := by
    refine (hid.div (hasDerivAt_hAux y) (hAux_pos y).ne').congr_deriv ?_
    have hh_ne : hAux y ≠ 0 := (hAux_pos y).ne'
    have hsq := hAux_sq y
    field_simp
    linear_combination hsq
  have hq2 : HasDerivAt (fun t ↦ t / (2 * sAux t)) ((y ^ 2 + 2) / (4 * sAux y ^ 5)) y := by
    refine (hid.div ((hasDerivAt_sAux y).const_mul 2)
      (mul_ne_zero two_ne_zero (sAux_pos y).ne')).congr_deriv ?_
    have hs_ne : sAux y ≠ 0 := (sAux_pos y).ne'
    have hs4 := sAux_pow_four y
    field_simp
    rw [hs4]
    ring
  have hsin : HasDerivAt (fun t ↦ Real.sin (sAux t))
      (Real.cos (sAux y) * (y / (2 * sAux y ^ 3))) y :=
    (Real.hasDerivAt_sin (sAux y)).comp y (hasDerivAt_sAux y)
  have hcos : HasDerivAt (fun t ↦ Real.cos (sAux t))
      (-Real.sin (sAux y) * (y / (2 * sAux y ^ 3))) y :=
    (Real.hasDerivAt_cos (sAux y)).comp y (hasDerivAt_sAux y)
  refine (((hasDerivAt_const y (1 : ℝ)).add (hq1.mul hsin)).add (hq2.mul hcos)).congr_deriv ?_
  simp only [d2Aux, zero_add]
  ring

private lemma abs_d2Aux_le (y : ℝ) : |d2Aux y| ≤ 3 := by
  have hh1 := hAux_ge_one y
  have hs1 := sAux_ge_one y
  have hhp := hAux_pos y
  have hsp := sAux_pos y
  have h1 : |(1 / hAux y ^ 3) * Real.sin (sAux y)| ≤ 1 := by
    rw [abs_mul, abs_div, abs_one, abs_of_pos (pow_pos hhp 3)]
    have hpow : (1 : ℝ) ≤ hAux y ^ 3 := one_le_pow₀ hh1
    exact (mul_le_mul (div_le_one_of_le₀ hpow (by positivity)) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have h2 : |(y / hAux y) * (Real.cos (sAux y) * (y / (2 * sAux y ^ 3)))| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hhp,
      abs_of_pos (mul_pos two_pos (pow_pos hsp 3))]
    have hyh : |y| / hAux y ≤ 1 := div_le_one_of_le₀ (abs_le_hAux y) hhp.le
    have hys : |y| / (2 * sAux y ^ 3) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hy_le_s3 : |y| ≤ sAux y ^ 3 := by
        calc |y| ≤ hAux y := abs_le_hAux y
          _ = sAux y ^ 2 := (sAux_sq y).symm
          _ ≤ sAux y ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
      linarith
    calc (|y| / hAux y) * (|Real.cos (sAux y)| * (|y| / (2 * sAux y ^ 3)))
        ≤ 1 * (1 * (1 / 2)) :=
          mul_le_mul hyh (mul_le_mul (Real.abs_cos_le_one _) hys (by positivity) zero_le_one)
            (by positivity) zero_le_one
      _ = 1 / 2 := by ring
  have h3 : |((y ^ 2 + 2) / (4 * sAux y ^ 5)) * Real.cos (sAux y)| ≤ 1 / 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < y ^ 2 + 2),
      abs_of_pos (by positivity : 0 < 4 * sAux y ^ 5)]
    have hnum : (y ^ 2 + 2) / (4 * sAux y ^ 5) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hs4 := sAux_pow_four y
      have hs4_le : sAux y ^ 4 ≤ sAux y ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
      have hs5_ge : (1 : ℝ) ≤ sAux y ^ 5 := one_le_pow₀ hs1
      linarith
    exact (mul_le_mul hnum (Real.abs_cos_le_one _) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one (1 / 2))
  have h4 : |(y / (2 * sAux y)) * (-Real.sin (sAux y) * (y / (2 * sAux y ^ 3)))| ≤ 1 / 4 := by
    have hrw : (y / (2 * sAux y)) * (-Real.sin (sAux y) * (y / (2 * sAux y ^ 3))) =
        (-Real.sin (sAux y)) * (y ^ 2 / (4 * sAux y ^ 4)) := by ring
    rw [hrw, abs_mul, abs_neg, abs_div, abs_of_nonneg (sq_nonneg y),
      abs_of_pos (by positivity : 0 < 4 * sAux y ^ 4)]
    have hy4 : y ^ 2 / (4 * sAux y ^ 4) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [sAux_pow_four y]
    exact (mul_le_mul (Real.abs_sin_le_one _) hy4 (by positivity) zero_le_one).trans_eq
      (one_mul (1 / 4))
  dsimp only [d2Aux]
  calc
    |(1 / hAux y ^ 3) * Real.sin (sAux y) +
        (y / hAux y) * (Real.cos (sAux y) * (y / (2 * sAux y ^ 3))) +
        ((y ^ 2 + 2) / (4 * sAux y ^ 5)) * Real.cos (sAux y) +
        (y / (2 * sAux y)) * (-Real.sin (sAux y) * (y / (2 * sAux y ^ 3)))|
      ≤ |(1 / hAux y ^ 3) * Real.sin (sAux y) +
          (y / hAux y) * (Real.cos (sAux y) * (y / (2 * sAux y ^ 3))) +
          ((y ^ 2 + 2) / (4 * sAux y ^ 5)) * Real.cos (sAux y)| +
          |(y / (2 * sAux y)) * (-Real.sin (sAux y) * (y / (2 * sAux y ^ 3)))| := abs_add_le _ _
    _ ≤ |(1 / hAux y ^ 3) * Real.sin (sAux y) +
          (y / hAux y) * (Real.cos (sAux y) * (y / (2 * sAux y ^ 3)))| +
          |((y ^ 2 + 2) / (4 * sAux y ^ 5)) * Real.cos (sAux y)| +
          |(y / (2 * sAux y)) * (-Real.sin (sAux y) * (y / (2 * sAux y ^ 3)))| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |(1 / hAux y ^ 3) * Real.sin (sAux y)| +
          |(y / hAux y) * (Real.cos (sAux y) * (y / (2 * sAux y ^ 3)))| +
          |((y ^ 2 + 2) / (4 * sAux y ^ 5)) * Real.cos (sAux y)| +
          |(y / (2 * sAux y)) * (-Real.sin (sAux y) * (y / (2 * sAux y ^ 3)))| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ 1 + 1 / 2 + 1 / 2 + 1 / 4 := by linarith
    _ ≤ 3 := by norm_num

/-- Global `3`-Lipschitz continuity of `deriv erratumOneStep`. -/
theorem lipschitzWith_deriv_erratumOneStep : LipschitzWith 3 (deriv erratumOneStep) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun y ↦ (hasDerivAt_deriv_erratumOneStep y).differentiableAt) fun y ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    (hasDerivAt_deriv_erratumOneStep y).deriv]
  exact abs_d2Aux_le y

/-- Global uniform continuity of `deriv erratumOneStep`. -/
theorem uniformContinuous_deriv_erratumOneStep : UniformContinuous (deriv erratumOneStep) :=
  lipschitzWith_deriv_erratumOneStep.uniformContinuous

end ErratumOneStep

/-! ### Erratum 1: Fixed-Point Sequence and Growth Estimates -/

section ErratumOnePt

/-- Sequence $y_{j+1} = \sqrt{(2\pi \cdot 2^{j+1})^4 - 1}$ of fixed points of `erratumOneStep`. -/
noncomputable def erratumOnePt (j : ℕ) : ℝ :=
  Real.sqrt ((2 * Real.pi * (2 : ℝ) ^ (j + 1)) ^ 4 - 1)

/-- Definitional unfolding of `erratumOnePt`. -/
theorem erratumOnePt_def (j : ℕ) :
    erratumOnePt j = Real.sqrt ((2 * Real.pi * (2 : ℝ) ^ (j + 1)) ^ 4 - 1) :=
  rfl

private noncomputable def rAux (j : ℕ) : ℝ := 2 * Real.pi * (2 : ℝ) ^ (j + 1)

private lemma rAux_gt_twelve (j : ℕ) : 12 < rAux j := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using this
  dsimp only [rAux]
  nlinarith

private lemma rAux_nonneg (j : ℕ) : 0 ≤ rAux j := by linarith [rAux_gt_twelve j]

private lemma erratumOnePt_nonneg (j : ℕ) : 0 ≤ erratumOnePt j :=
  Real.sqrt_nonneg _

private lemma erratumOnePt_sq (j : ℕ) : erratumOnePt j ^ 2 = rAux j ^ 4 - 1 := by
  rw [erratumOnePt_def]
  refine Real.sq_sqrt ?_
  have hr := rAux_gt_twelve j
  have hr4 : 1 ≤ rAux j ^ 4 := one_le_pow₀ (by linarith)
  dsimp only [rAux] at hr4
  linarith

private lemma hAux_erratumOnePt (j : ℕ) : hAux (erratumOnePt j) = rAux j ^ 2 := by
  rw [hAux, erratumOnePt_sq, sub_add_cancel]
  rw [show rAux j ^ 4 = (rAux j ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]

private lemma sAux_erratumOnePt (j : ℕ) : sAux (erratumOnePt j) = rAux j := by
  rw [sAux, hAux_erratumOnePt, Real.sqrt_sq (rAux_nonneg j)]

private lemma sin_rAux (j : ℕ) : Real.sin (rAux j) = 0 := by
  have hr : rAux j = ((2 ^ (j + 2) : ℕ) : ℝ) * Real.pi := by
    dsimp only [rAux]
    push_cast
    ring
  rw [hr]
  exact Real.sin_nat_mul_pi _

private lemma cos_rAux (j : ℕ) : Real.cos (rAux j) = 1 := by
  have hr : rAux j = ((2 ^ (j + 1) : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp only [rAux]
    push_cast
    ring
  rw [hr]
  exact Real.cos_nat_mul_two_pi _

/-- Every `erratumOnePt j` is a fixed point of `erratumOneStep`. -/
theorem erratumOneStep_erratumOnePt (j : ℕ) : erratumOneStep (erratumOnePt j) = erratumOnePt j := by
  change erratumOnePt j + hAux (erratumOnePt j) * Real.sin (sAux (erratumOnePt j)) = erratumOnePt j
  rw [sAux_erratumOnePt, sin_rAux, mul_zero, add_zero]

private lemma erratumOnePt_ge_mul (j : ℕ) :
    2 * rAux j * (2 : ℝ) ^ (j + 1) ≤ erratumOnePt j := by
  rw [erratumOnePt_def]
  refine Real.le_sqrt_of_sq_le ?_
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi_sq : 9 < Real.pi ^ 2 := by nlinarith
  have h16_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (4 * (j + 1)) := by
    have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * (j + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa [show (2 : ℝ) ^ 4 = 16 by norm_num] using this
  have h1 : 16 * 9 * 8 ≤ 16 * Real.pi ^ 2 * (Real.pi ^ 2 - 1) := by nlinarith
  have hsub :
      16 * 9 * 8 * 16 ≤ 16 * Real.pi ^ 2 * (Real.pi ^ 2 - 1) * (2 : ℝ) ^ (4 * (j + 1)) :=
    mul_le_mul h1 h16_ge (by positivity) (by positivity)
  have hdiff :
      ((2 * Real.pi * (2 : ℝ) ^ (j + 1)) ^ 4 - 1) - (2 * rAux j * (2 : ℝ) ^ (j + 1)) ^ 2 =
        16 * Real.pi ^ 2 * (Real.pi ^ 2 - 1) * (2 : ℝ) ^ (4 * (j + 1)) - 1 := by
    dsimp only [rAux]
    have hpow : ((2 : ℝ) ^ (j + 1)) ^ 4 = (2 : ℝ) ^ (4 * (j + 1)) := by
      rw [← pow_mul]
      ring_nf
    calc
      (2 * Real.pi * (2 : ℝ) ^ (j + 1)) ^ 4 - 1 -
          (2 * (2 * Real.pi * (2 : ℝ) ^ (j + 1)) * (2 : ℝ) ^ (j + 1)) ^ 2
        = 16 * Real.pi ^ 4 * ((2 : ℝ) ^ (j + 1)) ^ 4 - 1 -
            16 * Real.pi ^ 2 * ((2 : ℝ) ^ (j + 1)) ^ 4 := by ring
      _ = 16 * Real.pi ^ 2 * (Real.pi ^ 2 - 1) * ((2 : ℝ) ^ (j + 1)) ^ 4 - 1 := by ring
      _ = 16 * Real.pi ^ 2 * (Real.pi ^ 2 - 1) * (2 : ℝ) ^ (4 * (j + 1)) - 1 := by rw [hpow]
  linarith

/-- Lower bound `(2 : ℝ) ^ (2 * (j + 1)) ≤ erratumOnePt j`. -/
theorem erratumOnePt_ge (j : ℕ) : (2 : ℝ) ^ (2 * (j + 1)) ≤ erratumOnePt j := by
  have hr : (2 : ℝ) ^ (j + 1) ≤ 2 * rAux j := by
    have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    dsimp only [rAux]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (j + 1)]
  calc
    (2 : ℝ) ^ (2 * (j + 1)) = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (j + 1) := by
      rw [two_mul, pow_add]
    _ ≤ (2 * rAux j) * (2 : ℝ) ^ (j + 1) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ erratumOnePt j := erratumOnePt_ge_mul j

/-- Lower bound `1 + (2 : ℝ) ^ (j + 1) ≤ deriv erratumOneStep (erratumOnePt j)`. -/
theorem deriv_erratumOneStep_erratumOnePt_ge (j : ℕ) :
    1 + (2 : ℝ) ^ (j + 1) ≤ deriv erratumOneStep (erratumOnePt j) := by
  rw [deriv_erratumOneStep]
  change 1 + (erratumOnePt j / hAux (erratumOnePt j)) * Real.sin (sAux (erratumOnePt j)) +
    (erratumOnePt j / (2 * sAux (erratumOnePt j))) * Real.cos (sAux (erratumOnePt j)) ≥ _
  rw [sAux_erratumOnePt, sin_rAux, cos_rAux, mul_zero, add_zero, mul_one]
  have h2r : 0 < 2 * rAux j := by linarith [rAux_gt_twelve j]
  have hdiv : (2 : ℝ) ^ (j + 1) ≤ erratumOnePt j / (2 * rAux j) :=
    (le_div_iff₀ h2r).mpr (by linarith [erratumOnePt_ge_mul j])
  linarith

/-- Upper bound `erratumOnePt j ^ 2 ≤ (2 * Real.pi) ^ 4 * (16 : ℝ) ^ (j + 1)`. -/
theorem erratumOnePt_sq_le (j : ℕ) :
    erratumOnePt j ^ 2 ≤ (2 * Real.pi) ^ 4 * (16 : ℝ) ^ (j + 1) := by
  rw [erratumOnePt_sq]
  have hr4 : rAux j ^ 4 = (2 * Real.pi) ^ 4 * (16 : ℝ) ^ (j + 1) := by
    dsimp only [rAux]
    rw [mul_pow, ← pow_mul, show (j + 1) * 4 = 4 * (j + 1) by ring, pow_mul,
      show (2 : ℝ) ^ 4 = 16 by norm_num]
  linarith

private lemma erratumOnePt_strictMono : StrictMono erratumOnePt := by
  intro a b hab
  rw [erratumOnePt_def, erratumOnePt_def]
  refine Real.sqrt_lt_sqrt ?_ ?_
  · have := rAux_gt_twelve a
    have h1 : (1 : ℝ) ≤ (2 * Real.pi * (2 : ℝ) ^ (a + 1)) ^ 4 :=
      one_le_pow₀ (by dsimp only [rAux] at this; linarith)
    linarith
  · have hpow : (2 : ℝ) ^ (a + 1) < (2 : ℝ) ^ (b + 1) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hr : rAux a < rAux b := by
      dsimp only [rAux]
      exact mul_lt_mul_of_pos_left hpow (by positivity)
    have h4 : rAux a ^ 4 < rAux b ^ 4 :=
      pow_lt_pow_left₀ hr (rAux_nonneg a) (by norm_num)
    dsimp only [rAux] at h4
    linarith

end ErratumOnePt

/-! ### Erratum 1: Concrete Four-Step Steering Problem -/

section ErratumOneSystem

/-- Probability measure $P = \sum_{j=0}^\infty 23 \cdot 24^{-(j+1)} \delta_{y_{j+1} e_0}$ on
$\mathbb{R}^2$. -/
noncomputable def erratumOneProb : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.sum (fun j : ℕ ↦
    (23 * (24 : ℝ≥0∞)⁻¹ ^ (j + 1)) •
      Measure.dirac (erratumOnePt j • EuclideanSpace.basisFun (Fin 2) ℝ 0))

/-- Definitional unfolding of `erratumOneProb`. -/
theorem erratumOneProb_def :
    erratumOneProb = Measure.sum (fun j : ℕ ↦
      (23 * (24 : ℝ≥0∞)⁻¹ ^ (j + 1)) •
        Measure.dirac (erratumOnePt j • EuclideanSpace.basisFun (Fin 2) ℝ 0)) :=
  rfl

/-- Four-step dynamics in $\mathbb{R}^2 \times \mathbb{R}$: linear at $t = 0$ and governed by
`erratumOneStep` along $e_0$ for $t \ge 1$. -/
noncomputable def erratumOneDyn :
    ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  fun t x u ↦
    if t = 0 then
      (x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 + (u 0) • EuclideanSpace.basisFun (Fin 2) ℝ 1
    else
      erratumOneStep (x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (u 0) • EuclideanSpace.basisFun (Fin 2) ℝ 1

/-- Definitional unfolding of `erratumOneDyn`. -/
theorem erratumOneDyn_def (t : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    erratumOneDyn t x u =
      if t = 0 then
        (x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 + (u 0) • EuclideanSpace.basisFun (Fin 2) ℝ 1
      else
        erratumOneStep (x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          (u 0) • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
  rfl

private lemma erratumOneDyn_zero (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    erratumOneDyn 0 x u =
      (x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (u 0) • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
  rfl

private lemma erratumOneDyn_of_ne_zero {t : ℕ} (ht : t ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    erratumOneDyn t x u =
      erratumOneStep (x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (u 0) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  rw [erratumOneDyn_def]
  split_ifs with h
  · exact absurd h ht
  · rfl

/-- Target map $\mathfrak{t}(x) = -x_1 e_0$ on $\mathbb{R}^2$. -/
noncomputable def erratumOneTgt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ (-(x 0)) • EuclideanSpace.basisFun (Fin 2) ℝ 0

/-- Definitional unfolding of `erratumOneTgt`. -/
theorem erratumOneTgt_def (x : EuclideanSpace ℝ (Fin 2)) :
    erratumOneTgt x = (-(x 0)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 :=
  rfl

private lemma erratumOneProb_isProb : IsProbabilityMeasure erratumOneProb := by
  refine ⟨?_⟩
  rw [erratumOneProb_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric_add_one]
  have h24 : (24 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (24 : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hsub : (1 : ℝ≥0∞) - (24 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - (24 : ℝ)⁻¹) := by
    rw [h24, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (by norm_num)]
  have hinv_sub : ((1 : ℝ≥0∞) - (24 : ℝ≥0∞)⁻¹)⁻¹ = ENNReal.ofReal ((1 - (24 : ℝ)⁻¹)⁻¹) := by
    rw [hsub, ENNReal.ofReal_inv_of_pos (by norm_num)]
  rw [hinv_sub, h24, ← ENNReal.ofReal_ofNat (n := 23), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),
    show (23 : ℝ) * ((24 : ℝ)⁻¹ * (1 - (24 : ℝ)⁻¹)⁻¹) = 1 by norm_num, ENNReal.ofReal_one]

private lemma erratumOneProb_ne_dirac (a : EuclideanSpace ℝ (Fin 2)) :
    erratumOneProb ≠ Measure.dirac a := by
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let p0 : EuclideanSpace ℝ (Fin 2) := erratumOnePt 0 • e0
  let p1 : EuclideanSpace ℝ (Fin 2) := erratumOnePt 1 • e0
  have he00 : e0 0 = 1 := by simp [e0, EuclideanSpace.basisFun_apply]
  have hp_ne : p0 ≠ p1 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp only [p0, p1, PiLp.smul_apply, smul_eq_mul, he00, mul_one] at h0
    exact (erratumOnePt_strictMono zero_lt_one).ne h0
  have hle0 : (23 * (24 : ℝ≥0∞)⁻¹ ^ 1) ≤ erratumOneProb {p0} := by
    have hsum := Measure.le_sum (fun j : ℕ ↦
      (23 * (24 : ℝ≥0∞)⁻¹ ^ (j + 1)) • Measure.dirac (erratumOnePt j • e0)) 0 {p0}
    rw [← erratumOneProb_def] at hsum
    simpa [p0, Measure.dirac_apply' _ (MeasurableSet.singleton _)] using hsum
  have hle1 : (23 * (24 : ℝ≥0∞)⁻¹ ^ 2) ≤ erratumOneProb {p1} := by
    have hsum := Measure.le_sum (fun j : ℕ ↦
      (23 * (24 : ℝ≥0∞)⁻¹ ^ (j + 1)) • Measure.dirac (erratumOnePt j • e0)) 1 {p1}
    rw [← erratumOneProb_def] at hsum
    simpa [p1, Measure.dirac_apply' _ (MeasurableSet.singleton _)] using hsum
  intro hdir
  rw [hdir] at hle0 hle1
  by_cases ha : a = p0
  · have hne1 : a ≠ p1 := fun h ↦ hp_ne (ha.symm.trans h)
    rw [Measure.dirac_apply' _ (MeasurableSet.singleton _),
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne1)] at hle1
    exact absurd hle1 (by norm_num)
  · rw [Measure.dirac_apply' _ (MeasurableSet.singleton _),
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using ha)] at hle0
    exact absurd hle0 (by norm_num)

private lemma lintegral_erratumOneProb_le_of_bound {F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hF : ∀ j : ℕ, F (erratumOnePt j • EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤
      C * (16 : ℝ≥0∞) ^ (j + 1)) :
    ∫⁻ ω, F ω ∂erratumOneProb < ⊤ := by
  rw [erratumOneProb_def, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have h23_eq : (2 : ℝ≥0∞) / 3 = ENNReal.ofReal (2 / 3 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hterm : ∀ j : ℕ,
      (23 * (24 : ℝ≥0∞)⁻¹ ^ (j + 1)) *
        F (erratumOnePt j • EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤
        (23 * C) * ((2 / 3 : ℝ≥0∞) ^ (j + 1)) := fun j ↦ by
    have hratio : (24 : ℝ≥0∞)⁻¹ ^ (j + 1) * (16 : ℝ≥0∞) ^ (j + 1) = (2 / 3 : ℝ≥0∞) ^ (j + 1) := by
      rw [← mul_pow]
      congr 1
      have h24 : (24 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (24 : ℝ)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      rw [h24, ← ENNReal.ofReal_ofNat (n := 16), ← ENNReal.ofReal_mul (by norm_num),
        show (24 : ℝ)⁻¹ * 16 = 2 / 3 by norm_num, h23_eq]
    calc
      (23 * (24 : ℝ≥0∞)⁻¹ ^ (j + 1)) *
          F (erratumOnePt j • EuclideanSpace.basisFun (Fin 2) ℝ 0)
        ≤ (23 * (24 : ℝ≥0∞)⁻¹ ^ (j + 1)) * (C * (16 : ℝ≥0∞) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left (hF j) zero_le
      _ = (23 * C) * ((24 : ℝ≥0∞)⁻¹ ^ (j + 1) * (16 : ℝ≥0∞) ^ (j + 1)) := by ring
      _ = (23 * C) * ((2 / 3 : ℝ≥0∞) ^ (j + 1)) := by rw [hratio]
  refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hC) ?_
  have hsub : (1 : ℝ≥0∞) - (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 - 2 / 3 : ℝ) := by
    rw [h23_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (by norm_num)]
  have hinv : ((1 : ℝ≥0∞) - (2 / 3 : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((1 - 2 / 3 : ℝ)⁻¹) := by
    rw [hsub, ENNReal.ofReal_inv_of_pos (by norm_num)]
  rw [hinv, h23_eq, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_lt_top

private lemma memLp_id_erratumOneProb :
    MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 erratumOneProb := by
  have hm : AEStronglyMeasurable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      erratumOneProb := measurable_id.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm]
  have he0_norm : ‖EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0
  have hcast :
      (fun ω : EuclideanSpace ℝ (Fin 2) ↦ (‖id ω‖ₑ) ^ (2 : ℝ≥0∞).toReal) =
        fun ω ↦ (‖ω‖ₑ) ^ (2 : ℕ) := by
    ext ω
    simp
  rw [hcast]
  refine lintegral_erratumOneProb_le_of_bound (C := ENNReal.ofReal ((2 * Real.pi) ^ 4))
    ENNReal.ofReal_lt_top fun j ↦ ?_
  rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (erratumOnePt_nonneg j), he0_norm, mul_one,
    ← ENNReal.ofReal_pow (erratumOnePt_nonneg j)]
  calc
    ENNReal.ofReal (erratumOnePt j ^ 2)
      ≤ ENNReal.ofReal ((2 * Real.pi) ^ 4 * (16 : ℝ) ^ (j + 1)) :=
        ENNReal.ofReal_le_ofReal (erratumOnePt_sq_le j)
    _ = ENNReal.ofReal ((2 * Real.pi) ^ 4) * ENNReal.ofReal ((16 : ℝ) ^ (j + 1)) :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal ((2 * Real.pi) ^ 4) * (16 : ℝ≥0∞) ^ (j + 1) := by
        rw [show ENNReal.ofReal ((16 : ℝ) ^ (j + 1)) = (16 : ℝ≥0∞) ^ (j + 1) by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]]

private lemma memLp_erratumOneTgt :
    MemLp erratumOneTgt 2 (erratumOneProb.map id) := by
  rw [Measure.map_id]
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let c0 := innerSL ℝ e0
  have hc0 (x : EuclideanSpace ℝ (Fin 2)) : c0 x = x 0 :=
    EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0
  have htgt_cont : Continuous erratumOneTgt := by
    have heq : erratumOneTgt = fun x ↦ (-(c0 x)) • e0 := funext fun x ↦ by
      rw [erratumOneTgt_def, hc0]
    rw [heq]
    exact c0.continuous.neg.smul continuous_const
  refine memLp_id_erratumOneProb.norm.mono' htgt_cont.measurable.aestronglyMeasurable
    (ae_of_all erratumOneProb fun x ↦ ?_)
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0
  rw [erratumOneTgt_def, norm_smul, Real.norm_eq_abs, abs_neg, he0_norm, mul_one]
  simpa only [id_eq, Real.norm_eq_abs] using PiLp.norm_apply_le x 0

private lemma erratumOneDyn_differentiable (t : ℕ) :
    Differentiable ℝ (Function.uncurry (erratumOneDyn t)) := by
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let c0 := innerSL ℝ e0
  let cu := innerSL ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  have hc0 (x : EuclideanSpace ℝ (Fin 2)) : c0 x = x 0 :=
    EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0
  have hcu (u : EuclideanSpace ℝ (Fin 1)) : cu u = u 0 :=
    EuclideanSpace.basisFun_inner (Fin 1) ℝ u 0
  by_cases ht : t = 0
  · subst ht
    have heq : Function.uncurry (erratumOneDyn 0) =
        fun p ↦ c0 p.1 • e0 + cu p.2 • e1 := funext fun p ↦ by
      rw [Function.uncurry_apply_pair, erratumOneDyn_zero, hc0, hcu]
    rw [heq]
    exact ((c0.differentiable.comp differentiable_fst).smul_const e0).add
      ((cu.differentiable.comp differentiable_snd).smul_const e1)
  · have heq : Function.uncurry (erratumOneDyn t) =
        fun p ↦ erratumOneStep (c0 p.1) • e0 + cu p.2 • e1 := funext fun p ↦ by
      rw [Function.uncurry_apply_pair, erratumOneDyn_of_ne_zero ht, hc0, hcu]
    rw [heq]
    exact ((differentiable_erratumOneStep.comp
      (c0.differentiable.comp differentiable_fst)).smul_const e0).add
      ((cu.differentiable.comp differentiable_snd).smul_const e1)

private lemma partialX_erratumOneDyn_zero (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    partialX (erratumOneDyn 0) x u =
      (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let c0 := innerSL ℝ e0
  have hc0 (y : EuclideanSpace ℝ (Fin 2)) : c0 y = y 0 :=
    EuclideanSpace.basisFun_inner (Fin 2) ℝ y 0
  rw [partialX_def]
  have heq : (fun y ↦ erratumOneDyn 0 y u) = fun y ↦ c0 y • e0 + (u 0) • e1 :=
    funext fun y ↦ by rw [erratumOneDyn_zero, hc0]
  rw [heq]
  exact ((c0.hasFDerivAt.smul_const e0).add_const ((u 0) • e1)).fderiv

private lemma partialX_erratumOneDyn_pos {t : ℕ} (ht : t ≠ 0) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    partialX (erratumOneDyn t) x u =
      (deriv erratumOneStep (x 0) • innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let c0 := innerSL ℝ e0
  have hc0 (y : EuclideanSpace ℝ (Fin 2)) : c0 y = y 0 :=
    EuclideanSpace.basisFun_inner (Fin 2) ℝ y 0
  rw [partialX_def]
  have heq : (fun y ↦ erratumOneDyn t y u) = fun y ↦ erratumOneStep (c0 y) • e0 + (u 0) • e1 :=
    funext fun y ↦ by rw [erratumOneDyn_of_ne_zero ht, hc0]
  rw [heq]
  have hcomp : HasFDerivAt (fun y ↦ erratumOneStep (c0 y))
      (deriv erratumOneStep (c0 x) • c0) x :=
    ((differentiable_erratumOneStep (c0 x)).hasDerivAt.comp_hasFDerivAt x
      c0.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hc0] at hcomp
  exact ((hcomp.smul_const e0).add_const ((u 0) • e1)).fderiv

private lemma partialU_erratumOneDyn (t : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    partialU (erratumOneDyn t) x u =
      (innerSL ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0)).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e1 := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let cu := innerSL ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  have hcu (v : EuclideanSpace ℝ (Fin 1)) : cu v = v 0 :=
    EuclideanSpace.basisFun_inner (Fin 1) ℝ v 0
  rw [partialU_def]
  by_cases ht : t = 0
  · subst ht
    have heq : (fun v ↦ erratumOneDyn 0 x v) = fun v ↦ (x 0) • e0 + cu v • e1 :=
      funext fun v ↦ by rw [erratumOneDyn_zero, hcu]
    rw [heq]
    exact ((cu.hasFDerivAt.smul_const e1).const_add ((x 0) • e0)).fderiv
  · have heq : (fun v ↦ erratumOneDyn t x v) = fun v ↦ erratumOneStep (x 0) • e0 + cu v • e1 :=
      funext fun v ↦ by rw [erratumOneDyn_of_ne_zero ht, hcu]
    rw [heq]
    exact ((cu.hasFDerivAt.smul_const e1).const_add (erratumOneStep (x 0) • e0)).fderiv

private lemma uniformContinuous_partialX_erratumOneDyn (t : ℕ) :
    UniformContinuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      partialX (erratumOneDyn t) p.1 p.2) := by
  by_cases ht : t = 0
  · subst ht
    simp_rw [partialX_erratumOneDyn_zero]
    exact uniformContinuous_const
  · simp_rw [partialX_erratumOneDyn_pos ht]
    let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let c0 := innerSL ℝ e0
    have hc0 (x : EuclideanSpace ℝ (Fin 2)) : c0 x = x 0 :=
      EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0
    let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := c0.smulRight e0
    have hsmul : ∀ r : ℝ, (r • c0).smulRight e0 = r • L0 := fun r ↦
      ContinuousLinearMap.ext fun v ↦ by simp [L0, smul_smul]
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
        (deriv erratumOneStep (p.1 0) • c0).smulRight e0) =
        fun p ↦ deriv erratumOneStep (c0 p.1) • L0 :=
      funext fun p ↦ by rw [hc0, hsmul]
    rw [heq]
    let S : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight L0
    exact S.uniformContinuous.comp (uniformContinuous_deriv_erratumOneStep.comp
      (c0.uniformContinuous.comp uniformContinuous_fst))

private lemma uniformContinuous_partialU_erratumOneDyn (t : ℕ) :
    UniformContinuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
      partialU (erratumOneDyn t) p.1 p.2) := by
  simp_rw [partialU_erratumOneDyn]
  exact uniformContinuous_const

private lemma erratumOneDyn_linear_growth (t : ℕ) :
    ∃ m_t : ℝ, 0 < m_t ∧ ∀ x u, ‖erratumOneDyn t x u‖ ≤ m_t * (1 + ‖x‖ + ‖u‖) := by
  refine ⟨2, by norm_num, fun x u ↦ ?_⟩
  have he0_norm : ‖EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0
  have he1_norm : ‖EuclideanSpace.basisFun (Fin 2) ℝ 1‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 1
  have hx0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hu0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
  rw [erratumOneDyn_def]
  split_ifs
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he0_norm, he1_norm, mul_one,
      mul_one]
    linarith [norm_nonneg x, norm_nonneg u]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he0_norm, he1_norm, mul_one,
      mul_one]
    linarith [abs_erratumOneStep_le (x 0), norm_nonneg x, norm_nonneg u]

private lemma closedLoopState_erratumOneDyn_coord0
    (ψ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (closedLoopState erratumOneDyn ψ x 1) 0 = x 0 ∧
      (closedLoopState erratumOneDyn ψ x 2) 0 = erratumOneStep (x 0) ∧
      (closedLoopState erratumOneDyn ψ x 3) 0 = erratumOneStep (erratumOneStep (x 0)) ∧
      (closedLoopState erratumOneDyn ψ x 4) 0 =
        erratumOneStep (erratumOneStep (erratumOneStep (x 0))) := by
  have he00 : (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  have he10 : (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = 0 := by
    simp [EuclideanSpace.basisFun_apply]
  have h1 : (closedLoopState erratumOneDyn ψ x 1) 0 = x 0 := by
    rw [closedLoopState_succ, closedLoopState_zero, erratumOneDyn_zero]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he00, he10, mul_one, mul_zero,
      add_zero]
  have h2 : (closedLoopState erratumOneDyn ψ x 2) 0 = erratumOneStep (x 0) := by
    rw [closedLoopState_succ, erratumOneDyn_of_ne_zero (by omega)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he00, he10, mul_one, mul_zero,
      add_zero]
    rw [h1]
  have h3 : (closedLoopState erratumOneDyn ψ x 3) 0 = erratumOneStep (erratumOneStep (x 0)) := by
    rw [closedLoopState_succ, erratumOneDyn_of_ne_zero (by omega)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he00, he10, mul_one, mul_zero,
      add_zero]
    rw [h2]
  have h4 : (closedLoopState erratumOneDyn ψ x 4) 0 =
      erratumOneStep (erratumOneStep (erratumOneStep (x 0))) := by
    rw [closedLoopState_succ, erratumOneDyn_of_ne_zero (by omega)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he00, he10, mul_one, mul_zero,
      add_zero]
    rw [h3]
  exact ⟨h1, h2, h3, h4⟩

private lemma closedLoopState_erratumOneDyn_zeroPolicy (x : EuclideanSpace ℝ (Fin 2)) :
    let φ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
    closedLoopState erratumOneDyn φ x 1 = (x 0) • e0 ∧
      closedLoopState erratumOneDyn φ x 2 = erratumOneStep (x 0) • e0 ∧
      closedLoopState erratumOneDyn φ x 3 = erratumOneStep (erratumOneStep (x 0)) • e0 ∧
      closedLoopState erratumOneDyn φ x 4 =
        erratumOneStep (erratumOneStep (erratumOneStep (x 0))) • e0 := by
  dsimp only
  have he00 : (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  have h1 : closedLoopState erratumOneDyn (fun _ _ ↦ 0) x 1 =
      (x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    rw [closedLoopState_succ, closedLoopState_zero, erratumOneDyn_zero]
    simp only [PiLp.zero_apply, zero_smul, add_zero]
  have h2 : closedLoopState erratumOneDyn (fun _ _ ↦ 0) x 2 =
      erratumOneStep (x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    rw [closedLoopState_succ, h1, erratumOneDyn_of_ne_zero (by omega)]
    simp only [PiLp.zero_apply, zero_smul, add_zero, PiLp.smul_apply, smul_eq_mul, he00, mul_one]
  have h3 : closedLoopState erratumOneDyn (fun _ _ ↦ 0) x 3 =
      erratumOneStep (erratumOneStep (x 0)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    rw [closedLoopState_succ, h2, erratumOneDyn_of_ne_zero (by omega)]
    simp only [PiLp.zero_apply, zero_smul, add_zero, PiLp.smul_apply, smul_eq_mul, he00, mul_one]
  have h4 : closedLoopState erratumOneDyn (fun _ _ ↦ 0) x 4 =
      erratumOneStep (erratumOneStep (erratumOneStep (x 0))) •
        EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    rw [closedLoopState_succ, h3, erratumOneDyn_of_ne_zero (by omega)]
    simp only [PiLp.zero_apply, zero_smul, add_zero, PiLp.smul_apply, smul_eq_mul, he00, mul_one]
  exact ⟨h1, h2, h3, h4⟩

private lemma steeringCost_erratumOne_lt_top :
    steeringCost erratumOneProb 4 erratumOneDyn id erratumOneTgt (fun _ _ ↦ 0) < ⊤ := by
  rw [steeringCost_def]
  refine ENNReal.mul_lt_top (by norm_num) ?_
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he00 : e0 0 = 1 := by simp [e0, EuclideanSpace.basisFun_apply]
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0
  refine lintegral_erratumOneProb_le_of_bound (C := ENNReal.ofReal (4 * (2 * Real.pi) ^ 4))
    ENNReal.ofReal_lt_top fun j ↦ ?_
  have h4 := (closedLoopState_erratumOneDyn_zeroPolicy (erratumOnePt j • e0)).2.2.2
  have hx0 : (erratumOnePt j • e0) 0 = erratumOnePt j := by
    simp [he00]
  rw [id_eq, h4, erratumOneTgt_def, hx0, erratumOneStep_erratumOnePt,
    erratumOneStep_erratumOnePt, erratumOneStep_erratumOnePt]
  have hdiff : erratumOnePt j • e0 - (-erratumOnePt j) • e0 = (2 * erratumOnePt j) • e0 := by
    module
  rw [hdiff, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (by linarith [erratumOnePt_nonneg j]),
    he0_norm, mul_one, ← ENNReal.ofReal_pow (by linarith [erratumOnePt_nonneg j])]
  have hsq : (2 * erratumOnePt j) ^ 2 ≤ 4 * (2 * Real.pi) ^ 4 * (16 : ℝ) ^ (j + 1) := by
    linarith [erratumOnePt_sq_le j]
  calc
    ENNReal.ofReal ((2 * erratumOnePt j) ^ 2)
      ≤ ENNReal.ofReal (4 * (2 * Real.pi) ^ 4 * (16 : ℝ) ^ (j + 1)) :=
        ENNReal.ofReal_le_ofReal hsq
    _ = ENNReal.ofReal (4 * (2 * Real.pi) ^ 4) * ENNReal.ofReal ((16 : ℝ) ^ (j + 1)) :=
        ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (4 * (2 * Real.pi) ^ 4) * (16 : ℝ≥0∞) ^ (j + 1) := by
        rw [show ENNReal.ofReal ((16 : ℝ) ^ (j + 1)) = (16 : ℝ≥0∞) ^ (j + 1) by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]]

private lemma isOptimalPolicy_erratumOne :
    IsOptimalPolicy erratumOneProb 4 Set.univ erratumOneDyn id erratumOneTgt (fun _ _ ↦ 0) := by
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he01 : e0 1 = 0 := by simp [e0, EuclideanSpace.basisFun_apply]
  have hpol : IsMarkovPolicy 4 Set.univ φ := fun _ _ ↦ ⟨measurable_const, fun _ ↦ Set.mem_univ _⟩
  refine ⟨hpol, steeringCost_erratumOne_lt_top, fun ψ _ ↦ ?_⟩
  rw [steeringCost_def, steeringCost_def]
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun ω ↦ ?_) (by positivity)
  have hnorm_sq : ‖closedLoopState erratumOneDyn φ ω 4 - erratumOneTgt ω‖ ^ 2 ≤
      ‖closedLoopState erratumOneDyn ψ ω 4 - erratumOneTgt ω‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    have h4φ := (closedLoopState_erratumOneDyn_zeroPolicy ω).2.2.2
    have hc4φ := (closedLoopState_erratumOneDyn_coord0 φ ω).2.2.2
    have hc4ψ := (closedLoopState_erratumOneDyn_coord0 ψ ω).2.2.2
    have h0_eq : (closedLoopState erratumOneDyn φ ω 4 - erratumOneTgt ω) 0 =
        (closedLoopState erratumOneDyn ψ ω 4 - erratumOneTgt ω) 0 := by
      simp only [PiLp.sub_apply, hc4φ, hc4ψ]
    have h1_zero : (closedLoopState erratumOneDyn φ ω 4 - erratumOneTgt ω) 1 = 0 := by
      rw [PiLp.sub_apply, h4φ, erratumOneTgt_def, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      change _ * (e0 1) - _ * (e0 1) = 0
      rw [he01, mul_zero, mul_zero, sub_zero]
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs, h1_zero, zero_pow (by norm_num), add_zero, h0_eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hnorm_sq

private lemma smulRight_e0_adjoint (r : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ((r • innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).adjoint w =
      (r * w 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let c0 := innerSL ℝ e0
  have hc0 (v : EuclideanSpace ℝ (Fin 2)) : c0 v = v 0 :=
    EuclideanSpace.basisFun_inner (Fin 2) ℝ v 0
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, hc0, real_inner_smul_right, real_inner_smul_left,
    real_inner_comm _ w,
    EuclideanSpace.basisFun_inner (Fin 2) ℝ w 0, EuclideanSpace.basisFun_inner (Fin 2) ℝ v 0]
  ring

private lemma erratumOne_res_condExp_eq (t : ℕ) (ht : t = 0 ∨ t = 1) :
    let φ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    erratumOneProb[fun ω' ↦ closedLoopState erratumOneDyn φ (id ω') 4 - erratumOneTgt (id ω') |
      MeasurableSpace.comap (fun ω' ↦ closedLoopState erratumOneDyn φ (id ω') t) inferInstance] =
      fun ω' ↦ closedLoopState erratumOneDyn φ (id ω') 4 - erratumOneTgt (id ω') := by
  have : IsProbabilityMeasure erratumOneProb := erratumOneProb_isProb
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let c0 := innerSL ℝ e0
  have hc0 (x : EuclideanSpace ℝ (Fin 2)) : c0 x = x 0 :=
    EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0
  let g₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun ω' ↦ closedLoopState erratumOneDyn φ (id ω') 4 - erratumOneTgt (id ω')
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ (erratumOneStep (erratumOneStep (erratumOneStep (c0 y))) + c0 y) • e0
  have hF_cont : Continuous F := by
    have hstep := differentiable_erratumOneStep.continuous
    exact (((hstep.comp (hstep.comp (hstep.comp c0.continuous))).add
      c0.continuous)).smul continuous_const
  have hg₀_eq : g₀ = fun ω' ↦ F (closedLoopState erratumOneDyn φ (id ω') t) := by
    funext ω'
    have h4 := (closedLoopState_erratumOneDyn_zeroPolicy ω').2.2.2
    have hco : (closedLoopState erratumOneDyn φ (id ω') t) 0 = ω' 0 := by
      rcases ht with rfl | rfl
      · simp [closedLoopState_zero]
      · exact (closedLoopState_erratumOneDyn_coord0 φ ω').1
    change closedLoopState erratumOneDyn φ ω' 4 - erratumOneTgt ω' =
      (erratumOneStep (erratumOneStep (erratumOneStep
        (c0 (closedLoopState erratumOneDyn φ (id ω') t)))) +
        c0 (closedLoopState erratumOneDyn φ (id ω') t)) • e0
    rw [h4, erratumOneTgt_def, hc0, hco]
    dsimp only [e0]
    module
  have hg₀_meas : Measurable g₀ := by
    have heq : g₀ = F := funext fun ω' ↦ by
      have h4 := (closedLoopState_erratumOneDyn_zeroPolicy ω').2.2.2
      dsimp only [g₀, F, id_eq]
      rw [h4, erratumOneTgt_def, hc0]
      module
    rw [heq]
    exact hF_cont.measurable
  have hg₀_int : Integrable g₀ erratumOneProb :=
    ((steeringCost_lt_top_iff_memLp hg₀_meas.aestronglyMeasurable).mp
      steeringCost_erratumOne_lt_top).integrable one_le_two
  have hXt_meas : Measurable (fun ω' ↦ closedLoopState erratumOneDyn φ (id ω') t) := by
    rcases ht with rfl | rfl
    · simp_rw [closedLoopState_zero]; exact measurable_id
    · exact measurable_closedLoopState (t := 1)
        (fun s _ ↦ (erratumOneDyn_differentiable s).continuous.measurable)
        (fun _ _ ↦ measurable_const)
  have hg₀_sm : StronglyMeasurable[MeasurableSpace.comap
      (fun ω' ↦ closedLoopState erratumOneDyn φ (id ω') t) inferInstance] g₀ := by
    rw [hg₀_eq]
    exact hF_cont.measurable.stronglyMeasurable.comp_measurable (comap_measurable _)
  exact condExp_of_stronglyMeasurable hXt_meas.comap_le hg₀_sm hg₀_int

private lemma adjointVar_erratumOne_at_pt (j : ℕ) :
    let φ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
    adjointVar erratumOneProb 4 erratumOneDyn id erratumOneTgt φ 1 (erratumOnePt j • e0) =
      (deriv erratumOneStep (erratumOnePt j) ^ 3 * (2 * erratumOnePt j)) • e0 ∧
    adjointVar erratumOneProb 4 erratumOneDyn id erratumOneTgt φ 2 (erratumOnePt j • e0) =
      (deriv erratumOneStep (erratumOnePt j) ^ 2 * (2 * erratumOnePt j)) • e0 := by
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let pt : EuclideanSpace ℝ (Fin 2) := erratumOnePt j • e0
  have he00 : e0 0 = 1 := by simp [e0, EuclideanSpace.basisFun_apply]
  have hpt0 : pt 0 = erratumOnePt j := by simp [pt, he00]
  have hstates : ∀ s : ℕ, 1 ≤ s → s ≤ 3 → closedLoopState erratumOneDyn φ pt s = pt := by
    intro s hs1 hs3
    have hpol := closedLoopState_erratumOneDyn_zeroPolicy pt
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl
    · rw [hpol.1, hpt0]
    · rw [hpol.2.1, hpt0, erratumOneStep_erratumOnePt]
    · rw [hpol.2.2.1, hpt0, erratumOneStep_erratumOnePt, erratumOneStep_erratumOnePt]
  have hQ : ∀ s : ℕ, 1 ≤ s → s ≤ 3 →
      closedLoopDeriv (erratumOneDyn s) (φ s) (closedLoopState erratumOneDyn φ pt s) =
        (deriv erratumOneStep (erratumOnePt j) • innerSL ℝ e0).smulRight e0 := by
    intro s hs1 hs3
    rw [hstates s hs1 hs3, closedLoopDeriv_def, partialX_erratumOneDyn_pos (by omega), hpt0]
    have hf0 : fderiv ℝ (φ s) pt = 0 := fderiv_const_apply _
    rw [hf0, ContinuousLinearMap.comp_zero, add_zero]
  have hres : closedLoopState erratumOneDyn φ pt 4 - erratumOneTgt pt =
      (2 * erratumOnePt j) • e0 := by
    have h4 := (closedLoopState_erratumOneDyn_zeroPolicy pt).2.2.2
    rw [h4, erratumOneTgt_def, hpt0, erratumOneStep_erratumOnePt,
      erratumOneStep_erratumOnePt, erratumOneStep_erratumOnePt]
    module
  let Q : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ closedLoopDeriv (erratumOneDyn s) (φ s) (closedLoopState erratumOneDyn φ pt s)
  have hQ1 : Q 1 = (deriv erratumOneStep (erratumOnePt j) • innerSL ℝ e0).smulRight e0 :=
    hQ 1 (by norm_num) (by norm_num)
  have hQ2 : Q 2 = (deriv erratumOneStep (erratumOnePt j) • innerSL ℝ e0).smulRight e0 :=
    hQ 2 (by norm_num) (by norm_num)
  have hQ3 : Q 3 = (deriv erratumOneStep (erratumOnePt j) • innerSL ℝ e0).smulRight e0 :=
    hQ 3 (by norm_num) (by norm_num)
  have hadj2 : adjointTransition Q 2 4 ((2 * erratumOnePt j) • e0) =
      (deriv erratumOneStep (erratumOnePt j) ^ 2 * (2 * erratumOnePt j)) • e0 := by
    rw [adjointTransition_succ_left Q (by norm_num : 2 < 4),
      adjointTransition_succ_left Q (by norm_num : 3 < 4),
      adjointTransition_self Q 4, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.comp_apply, hQ3, hQ2, smulRight_e0_adjoint, smulRight_e0_adjoint]
    dsimp only [e0] at he00 ⊢
    simp only [PiLp.smul_apply, smul_eq_mul, he00, mul_one]
    congr 1
    ring
  have hadj1 : adjointTransition Q 1 4 ((2 * erratumOnePt j) • e0) =
      (deriv erratumOneStep (erratumOnePt j) ^ 3 * (2 * erratumOnePt j)) • e0 := by
    rw [adjointTransition_succ_left Q (by norm_num : 1 < 4),
      ContinuousLinearMap.comp_apply, hadj2, hQ1, smulRight_e0_adjoint]
    dsimp only [e0] at he00 ⊢
    simp only [PiLp.smul_apply, smul_eq_mul, he00, mul_one]
    congr 1
    ring
  have h1 : adjointVar erratumOneProb 4 erratumOneDyn id erratumOneTgt φ 1 pt =
      (deriv erratumOneStep (erratumOnePt j) ^ 3 * (2 * erratumOnePt j)) • e0 := by
    rw [adjointVar_def]
    change adjointTransition Q 1 4
      (erratumOneProb[fun ω' ↦ closedLoopState erratumOneDyn φ (id ω') 4 - erratumOneTgt (id ω') |
        MeasurableSpace.comap (fun ω' ↦ closedLoopState erratumOneDyn φ (id ω') (1 - 1))
          inferInstance] pt) = _
    rw [show (1 - 1 : ℕ) = 0 from rfl, erratumOne_res_condExp_eq 0 (Or.inl rfl)]
    dsimp only [id_eq]
    rw [hres]
    exact hadj1
  have h2 : adjointVar erratumOneProb 4 erratumOneDyn id erratumOneTgt φ 2 pt =
      (deriv erratumOneStep (erratumOnePt j) ^ 2 * (2 * erratumOnePt j)) • e0 := by
    rw [adjointVar_def]
    change adjointTransition Q 2 4
      (erratumOneProb[fun ω' ↦ closedLoopState erratumOneDyn φ (id ω') 4 - erratumOneTgt (id ω') |
        MeasurableSpace.comap (fun ω' ↦ closedLoopState erratumOneDyn φ (id ω') (2 - 1))
          inferInstance] pt) = _
    rw [show (2 - 1 : ℕ) = 1 from rfl, erratumOne_res_condExp_eq 1 (Or.inr rfl)]
    dsimp only [id_eq]
    rw [hres]
    exact hadj2
  exact ⟨h1, h2⟩

private lemma lintegral_adjointVar_erratumOne_eq_top :
    ∫⁻ ω, ‖adjointVar erratumOneProb 4 erratumOneDyn id erratumOneTgt
      (fun _ _ ↦ 0) 1 ω‖ₑ ∂erratumOneProb = ⊤ := by
  by_contra hne
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let p1 := adjointVar erratumOneProb 4 erratumOneDyn id erratumOneTgt φ 1
  have hfin : ∫⁻ ω, ‖p1 ω‖ₑ ∂erratumOneProb < ⊤ := lt_top_iff_ne_top.mpr hne
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0
  have hbound : ∀ j : ℕ,
      23 * (4 / 3 : ℝ) ^ (j + 1) ≤ (∫⁻ ω, ‖p1 ω‖ₑ ∂erratumOneProb).toReal := fun j ↦ by
    let aj : EuclideanSpace ℝ (Fin 2) := erratumOnePt j • e0
    let cj : ℝ≥0∞ := ENNReal.ofReal ((32 : ℝ) ^ (j + 1))
    have hnorm_ge : (32 : ℝ) ^ (j + 1) ≤ ‖p1 aj‖ := by
      have hpj := (adjointVar_erratumOne_at_pt j).1
      change p1 aj = (deriv erratumOneStep (erratumOnePt j) ^ 3 * (2 * erratumOnePt j)) • e0
        at hpj
      have hdn : 0 ≤ deriv erratumOneStep (erratumOnePt j) := by
        have : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (j + 1) := by positivity
        linarith [deriv_erratumOneStep_erratumOnePt_ge j]
      rw [hpj, norm_smul, he0_norm, mul_one,
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg hdn 3) (by linarith [erratumOnePt_nonneg j]))]
      have hd : (2 : ℝ) ^ (j + 1) ≤ deriv erratumOneStep (erratumOnePt j) := by
        linarith [deriv_erratumOneStep_erratumOnePt_ge j]
      have h24 : (4 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (2 * (j + 1)) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      have hy : (4 : ℝ) ^ (j + 1) ≤ 2 * erratumOnePt j := by
        rw [h24]
        linarith [erratumOnePt_ge j, erratumOnePt_nonneg j]
      calc
        (32 : ℝ) ^ (j + 1) = (2 ^ 3 * 4 : ℝ) ^ (j + 1) := by norm_num
        _ = ((2 : ℝ) ^ (j + 1)) ^ 3 * (4 : ℝ) ^ (j + 1) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1) 3]
        _ ≤ deriv erratumOneStep (erratumOnePt j) ^ 3 * (2 * erratumOnePt j) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hd 3) hy (by positivity)
              (pow_nonneg hdn 3)
    have hind_le : ({aj} : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ cj) ≤
        fun ω ↦ ‖p1 ω‖ₑ := fun ω ↦ by
      by_cases hω : ω = aj
      · subst hω
        simpa [cj, ← ofReal_norm] using ENNReal.ofReal_le_ofReal hnorm_ge
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hω)]
        exact zero_le
    have hmeas_aj : (23 * (24 : ℝ≥0∞)⁻¹ ^ (j + 1)) ≤ erratumOneProb {aj} := by
      have hsum := Measure.le_sum (fun k : ℕ ↦
        (23 * (24 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac (erratumOnePt k • e0)) j {aj}
      rw [← erratumOneProb_def] at hsum
      simpa [aj, Measure.dirac_apply' _ (MeasurableSet.singleton _)] using hsum
    have hprod_le : cj * (23 * (24 : ℝ≥0∞)⁻¹ ^ (j + 1)) ≤ ∫⁻ ω, ‖p1 ω‖ₑ ∂erratumOneProb :=
      calc
        cj * (23 * (24 : ℝ≥0∞)⁻¹ ^ (j + 1))
          ≤ cj * erratumOneProb {aj} := mul_le_mul_of_nonneg_left hmeas_aj zero_le
        _ = ∫⁻ ω, ({aj} : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ cj) ω
              ∂erratumOneProb :=
            (lintegral_indicator_const (MeasurableSet.singleton aj) cj).symm
        _ ≤ ∫⁻ ω, ‖p1 ω‖ₑ ∂erratumOneProb := lintegral_mono hind_le
    have htoReal := ENNReal.toReal_mono hfin.ne hprod_le
    have h_lhs : (cj * (23 * (24 : ℝ≥0∞)⁻¹ ^ (j + 1))).toReal = 23 * (4 / 3 : ℝ) ^ (j + 1) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_inv, show (24 : ℝ≥0∞).toReal = 24 by norm_num,
        show (23 : ℝ≥0∞).toReal = 23 by norm_num,
        ENNReal.toReal_ofReal (by positivity)]
      calc
        (32 : ℝ) ^ (j + 1) * (23 * (24 : ℝ)⁻¹ ^ (j + 1))
          = 23 * ((32 * 24⁻¹ : ℝ) ^ (j + 1)) := by rw [mul_pow]; ring
        _ = 23 * (4 / 3 : ℝ) ^ (j + 1) := by norm_num
    linarith [h_lhs, htoReal]
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt
    ((∫⁻ ω, ‖p1 ω‖ₑ ∂erratumOneProb).toReal / 23) (by norm_num : (1 : ℝ) < 4 / 3)
  have hN1 : (4 / 3 : ℝ) ^ N < (4 / 3 : ℝ) ^ (N + 1) :=
    pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self N)
  linarith [hbound N]

private lemma not_integrable_adjointVar_erratumOne :
    ¬ Integrable (adjointVar erratumOneProb 4 erratumOneDyn id erratumOneTgt (fun _ _ ↦ 0) 1)
      erratumOneProb :=
  fun hint ↦ absurd lintegral_adjointVar_erratumOne_eq_top hint.hasFiniteIntegral.ne

/-- Concrete `T = 4, n = 2, m = 1, U = Set.univ` steering problem satisfying every stated
hypothesis of the variational principle (non-Dirac probability law, convex control set, smooth
dynamics with uniformly continuous partial derivatives and linear growth, smooth optimal policy
with uniformly continuous derivative), yet failing adjoint integrability at `t = 1` with infinite
`L¹`-norm `∫⁻ ω, ‖adjointVar P 4 f x₀ tgt φ 1 ω‖ₑ ∂P = ⊤`. -/
theorem not_adjointVar_integrable_of_pontryagin_hyps :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (x₀ tgt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (φ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧ (∀ a, P ≠ Measure.dirac a) ∧
      Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      Measurable x₀ ∧ MemLp x₀ 2 P ∧ Measurable tgt ∧ MemLp tgt 2 (P.map x₀) ∧
      (∀ t < 4, Differentiable ℝ (Function.uncurry (f t))) ∧
      (∀ t < 4, UniformContinuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
        partialX (f t) p.1 p.2)) ∧
      (∀ t < 4, UniformContinuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) ↦
        partialU (f t) p.1 p.2)) ∧
      (∀ t < 4, ∃ m_t : ℝ, 0 < m_t ∧ ∀ x u, ‖f t x u‖ ≤ m_t * (1 + ‖x‖ + ‖u‖)) ∧
      (∀ t < 4, Differentiable ℝ (φ t) ∧ UniformContinuous (fderiv ℝ (φ t))) ∧
      IsOptimalPolicy P 4 Set.univ f x₀ tgt φ ∧
      ¬ Integrable (adjointVar P 4 f x₀ tgt φ 1) P ∧
      ∫⁻ ω, ‖adjointVar P 4 f x₀ tgt φ 1 ω‖ₑ ∂P = ⊤ := by
  let e0 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let c0 := innerSL ℝ e0
  have hc0 (x : EuclideanSpace ℝ (Fin 2)) : c0 x = x 0 :=
    EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0
  have htgt_meas : Measurable erratumOneTgt := by
    have heq : erratumOneTgt = fun x ↦ (-(c0 x)) • e0 := funext fun x ↦ by
      rw [erratumOneTgt_def, hc0]
    rw [heq]
    exact (c0.continuous.neg.smul continuous_const).measurable
  refine ⟨erratumOneProb, id, erratumOneTgt, erratumOneDyn, (fun _ _ ↦ 0),
    erratumOneProb_isProb, erratumOneProb_ne_dirac, convex_univ, measurable_id,
    memLp_id_erratumOneProb, htgt_meas, memLp_erratumOneTgt,
    fun t _ ↦ erratumOneDyn_differentiable t,
    fun t _ ↦ uniformContinuous_partialX_erratumOneDyn t,
    fun t _ ↦ uniformContinuous_partialU_erratumOneDyn t,
    fun t _ ↦ erratumOneDyn_linear_growth t,
    fun _ _ ↦ ⟨differentiable_const _, by
      have hf0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 1))) =
          0 := funext fun _ ↦ fderiv_const_apply _
      rw [hf0]
      exact uniformContinuous_const⟩,
    isOptimalPolicy_erratumOne, not_integrable_adjointVar_erratumOne,
    lintegral_adjointVar_erratumOne_eq_top⟩

end ErratumOneSystem

/-! ### Erratum 2: Conditional Adjoint Evaluation State (`x_{t-1}^\varphi` vs `x_t^\varphi`) -/

section ErratumTwo

private lemma ae_eval_two_diracs {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {a b : X} {Q : X → Prop}
    (h : ∀ᵐ x ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b), Q x) :
    Q a ∧ Q b := by
  have hnull : ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) {x | ¬ Q x} = 0 :=
    ae_iff.mp h
  have hpt : ∀ z, z = a ∨ z = b → Q z := fun z hz ↦ by
    by_contra hnz
    have hle := (measure_mono (Set.singleton_subset_iff.mpr hnz)).trans_eq hnull
    have hdir : Measure.dirac z {z} = 1 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton z)]
      simp
    rcases hz with rfl | rfl
    · have hpos : (2⁻¹ : ℝ≥0∞) ≤ 0 := by
        calc (2⁻¹ : ℝ≥0∞) ≤ (2⁻¹ : ℝ≥0∞) * 1 + (2⁻¹ : ℝ≥0∞) * Measure.dirac b {z} := by simp
          _ = ((2⁻¹ : ℝ≥0∞) • Measure.dirac z + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) {z} := by
            simp only [add_apply, smul_apply, smul_eq_mul, hdir]
          _ ≤ 0 := hle
      exact absurd hpos (by norm_num)
    · have hpos : (2⁻¹ : ℝ≥0∞) ≤ 0 := by
        calc (2⁻¹ : ℝ≥0∞) ≤ (2⁻¹ : ℝ≥0∞) * Measure.dirac a {z} + (2⁻¹ : ℝ≥0∞) * 1 := by simp
          _ = ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac z) {z} := by
            simp only [add_apply, smul_apply, smul_eq_mul, hdir]
          _ ≤ 0 := hle
      exact absurd hpos (by norm_num)
  exact ⟨hpt a (Or.inl rfl), hpt b (Or.inr rfl)⟩

/-- Concrete `T = 1, n = m = 1` counterexample satisfying all standing assumptions (non-Dirac
probability law, closed convex control set, smooth linear dynamics with bounded uniformly
continuous partial derivatives and linear growth, smooth optimal policy with bounded derivative),
proving both:
1. the repaired previous-state identity `p_1^φ = λ_1^φ(x_0^φ)` almost surely;
2. strictly positive probability of disagreement with the current-state evaluation
   `λ_1^φ(x_1^φ)`. -/
theorem erratum_two_condAdjointFun_prev_vs_curr :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1)))
      (x₀ tgt : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (φ : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | |u 0| ≤ 1}
      IsProbabilityMeasure P ∧ (∀ a, P ≠ Measure.dirac a) ∧ IsClosed U ∧ Convex ℝ U ∧
      Measurable x₀ ∧ MemLp x₀ 2 P ∧ Measurable tgt ∧ MemLp tgt 2 (P.map x₀) ∧
      (∀ t < 1, Differentiable ℝ (Function.uncurry (f t))) ∧
      (∀ t < 1, UniformContinuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        partialX (f t) p.1 p.2)) ∧
      (∀ t < 1, UniformContinuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        partialU (f t) p.1 p.2)) ∧
      (∀ t < 1, ∃ C : ℝ, ∀ x u, ‖partialX (f t) x u‖ ≤ C) ∧
      (∀ t < 1, ∃ C : ℝ, ∀ x u, ‖partialU (f t) x u‖ ≤ C) ∧
      (∀ t < 1, ∃ m_t : ℝ, 0 < m_t ∧ ∀ x u, ‖f t x u‖ ≤ m_t * (1 + ‖x‖ + ‖u‖)) ∧
      (∀ t < 1, Differentiable ℝ (φ t) ∧ UniformContinuous (fderiv ℝ (φ t)) ∧
        ∃ C : ℝ, ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ C) ∧
      IsOptimalPolicy P 1 U f x₀ tgt φ ∧
      ∀ [IsFiniteMeasure P],
        (adjointVar P 1 f x₀ tgt φ 1 =ᵐ[P]
          fun ω ↦ condAdjointFun P 1 f x₀ tgt φ 1 (closedLoopState f φ (x₀ ω) 0)) ∧
        0 < P {ω | adjointVar P 1 f x₀ tgt φ 1 ω ≠
          condAdjointFun P 1 f x₀ tgt φ 1 (closedLoopState f φ (x₀ ω) 1)} := by
  let e0 := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let ce := innerSL ℝ e0
  have hce (x : EuclideanSpace ℝ (Fin 1)) : ce x = x 0 :=
    EuclideanSpace.basisFun_inner (Fin 1) ℝ x 0
  have he00 : e0 0 = 1 := by simp [e0, EuclideanSpace.basisFun_apply]
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac e0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac ((2 : ℝ) • e0)
  let f : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ u ↦ u
  let φ : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e0
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {u | |u 0| ≤ 1}
  have hprob : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  have hne : ∀ a, P ≠ Measure.dirac a := fun a h ↦ by
    have he0_ne : e0 ≠ (2 : ℝ) • e0 := fun heq ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
      simp only [PiLp.smul_apply, smul_eq_mul, he00] at h0
      linarith
    have hP0 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ {e0}) h
    have hd1 : Measure.dirac e0 {e0} = 1 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton e0)]
      simp
    have hd2 : Measure.dirac ((2 : ℝ) • e0) {e0} = 0 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton e0),
        Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using he0_ne.symm)]
    simp only [P, add_apply, smul_apply, smul_eq_mul, hd1, hd2, mul_one, mul_zero,
      add_zero] at hP0
    by_cases ha : a = e0
    · rw [ha, hd1] at hP0
      exact absurd hP0 (by norm_num)
    · have hda : Measure.dirac a {e0} = 0 := by
        rw [Measure.dirac_apply' _ (MeasurableSet.singleton e0),
          Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using ha)]
      rw [hda] at hP0
      exact absurd hP0 (by norm_num)
  have hU_closed : IsClosed U :=
    isClosed_le (continuous_abs.comp (ce.continuous.congr (fun x ↦ hce x))) continuous_const
  have hU_conv : Convex ℝ U := convex_iff_add_mem.mpr fun u hu v hv a b ha hb hab ↦ by
    change |u 0| ≤ 1 at hu
    change |v 0| ≤ 1 at hv
    change |(a • u + b • v) 0| ≤ 1
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    calc |a * u 0 + b * v 0| ≤ a * |u 0| + b * |v 0| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ ≤ 1 := by nlinarith
  have hsupp : ∀ᵐ x ∂P, x = e0 ∨ x = (2 : ℝ) • e0 := ae_iff.mpr (by
    simp [P, Measure.dirac_apply])
  have hid_P : MemLp (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 2 P := by
    refine (memLp_const (2 : ℝ)).mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [hsupp] with x hx
    rcases hx with rfl | rfl
    · change ‖e0‖ ≤ 2
      rw [he0_norm]
      norm_num
    · change ‖(2 : ℝ) • e0‖ ≤ 2
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one]
  have hid_map : MemLp (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 2 (P.map id) := by
    rw [Measure.map_id]
    exact hid_P
  have hf_diff : ∀ t < 1, Differentiable ℝ (Function.uncurry (f t)) := fun _ _ ↦ differentiable_snd
  have hpX (t : ℕ) (x u : EuclideanSpace ℝ (Fin 1)) : partialX (f t) x u = 0 := by
    rw [partialX_def]
    exact (hasFDerivAt_const u x).fderiv
  have hpU (t : ℕ) (x u : EuclideanSpace ℝ (Fin 1)) :
      partialU (f t) x u = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [partialU_def]
    exact (hasFDerivAt_id u).fderiv
  have hφ_pol : IsMarkovPolicy 1 U φ := fun _ _ ↦ ⟨measurable_const, fun _ ↦ by simp [U, φ, he00]⟩
  have hcost : steeringCost P 1 f id id φ < ⊤ := by
    rw [steeringCost_lt_top_iff_memLp (measurable_const.sub measurable_id).aestronglyMeasurable]
    exact (memLp_const e0).sub hid_P
  have hopt_min : ∀ ψ, IsMarkovPolicy 1 U ψ →
      steeringCost P 1 f id id φ ≤ steeringCost P 1 f id id ψ := fun ψ hψ ↦ by
    rw [steeringCost_def, steeringCost_def]
    refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) (by positivity)
    filter_upwards [hsupp] with x hx
    have hψ1 : (ψ 0 x) 0 ≤ 1 := (abs_le.mp (hψ.mem Nat.zero_lt_one x)).2
    have hnorm_le : ‖closedLoopState f φ x 1 - x‖ ≤ ‖closedLoopState f ψ x 1 - x‖ := by
      rw [closedLoopState_succ, closedLoopState_succ]
      simp only [f, φ, closedLoopState_zero]
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rw [PiLp.sub_apply, PiLp.sub_apply, he00]
      rcases hx with rfl | rfl
      · simp [he00]
      · simp only [PiLp.smul_apply, smul_eq_mul, he00]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    refine pow_le_pow_left' ?_ 2
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  have hopt : IsOptimalPolicy P 1 U f id id φ := ⟨hφ_pol, hcost, hopt_min⟩
  have hfderiv0 : ∀ t < 1, fderiv ℝ (φ t) = 0 := fun _ _ ↦ funext fun _ ↦ fderiv_const_apply _
  refine ⟨P, id, id, f, φ, hprob, hne, hU_closed, hU_conv, measurable_id, hid_P, measurable_id,
    hid_map, hf_diff,
    fun t _ ↦ by simp_rw [hpX]; exact uniformContinuous_const,
    fun t _ ↦ by simp_rw [hpU]; exact uniformContinuous_const,
    fun (t : ℕ) _ ↦ ⟨0, fun x u ↦ by rw [hpX t]; simp⟩,
    fun (t : ℕ) _ ↦ ⟨1, fun x u ↦ by rw [hpU t]; exact ContinuousLinearMap.norm_id_le⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, fun x u ↦ by dsimp only [f]; linarith [norm_nonneg x]⟩,
    fun t ht ↦ ⟨differentiable_const _, by rw [hfderiv0 t ht]; exact uniformContinuous_const,
      ⟨0, fun x ↦ by rw [hfderiv0 t ht]; simp⟩⟩,
    hopt, ?_⟩
  intro _
  have hid_int : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ω) P := hid_P.integrable one_le_two
  have hint : Integrable (fun ω ↦ adjointTransition
      (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (id ω) s)) 1 1
      (closedLoopState f φ (id ω) 1 - id ω)) P := by
    have hres_eq : (fun ω ↦ adjointTransition
        (fun s ↦ closedLoopDeriv (f s) (φ s) (closedLoopState f φ (id ω) s)) 1 1
        (closedLoopState f φ (id ω) 1 - id ω)) = fun ω ↦ e0 - ω := by
      funext ω
      rw [adjointTransition_self, ContinuousLinearMap.id_apply, closedLoopState_succ]
      rfl
    rw [hres_eq]
    exact (integrable_const e0).sub hid_int
  have hrep : adjointVar P 1 f id id φ 1 =ᵐ[P]
      fun ω ↦ condAdjointFun P 1 f id id φ 1 (closedLoopState f φ (id ω) 0) :=
    adjointVar_ae_eq_condAdjointFun_prev le_rfl le_rfl measurable_id measurable_id hf_diff
      (fun s hs ↦ hopt.1.measurable hs) hcost hint
  have hlam : ∀ᵐ x ∂P, condAdjointFun P 1 f id id φ 1 x = f 0 x (φ 0 x) - id x := by
    have h := condAdjointFun_horizon_one_ae (P := P) (f := f) (φ := φ)
      measurable_id (hf_diff 0 Nat.zero_lt_one).continuous.measurable
      (hφ_pol.measurable Nat.zero_lt_one) measurable_id
    rwa [Measure.map_id] at h
  obtain ⟨hlam_e0, _⟩ := ae_eval_two_diracs hlam
  have hadj_all : ∀ ω, adjointVar P 1 f id id φ 1 ω = e0 - ω := fun ω ↦ by
    have hsm : StronglyMeasurable (fun ω ↦ e0 - ω) :=
      (continuous_const.sub continuous_id).stronglyMeasurable
    have hint_sub : Integrable (fun ω ↦ e0 - ω) P := (integrable_const e0).sub hid_int
    rw [adjointVar_T]
    change P[fun ω' ↦ e0 - ω' | MeasurableSpace.comap id
      (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin 1)))] ω = e0 - ω
    rw [MeasurableSpace.comap_id, condExp_of_stronglyMeasurable le_rfl hsm hint_sub]
  have hmem_disagree : (2 : ℝ) • e0 ∈ {ω | adjointVar P 1 f id id φ 1 ω ≠
      condAdjointFun P 1 f id id φ 1 (closedLoopState f φ (id ω) 1)} := by
    rw [Set.mem_ofPred_eq, ne_eq, hadj_all]
    have hx1_e0 : closedLoopState f φ (id ((2 : ℝ) • e0)) 1 = e0 := rfl
    rw [hx1_e0, hlam_e0]
    intro heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
    simp only [f, φ, id_eq, sub_self, PiLp.zero_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, he00] at h0
    linarith
  have hpos_atom : (0 : ℝ≥0∞) < P {(2 : ℝ) • e0} := by
    have hdir : Measure.dirac ((2 : ℝ) • e0) {(2 : ℝ) • e0} = 1 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton _)]
      simp
    calc (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) := by norm_num
      _ ≤ (2⁻¹ : ℝ≥0∞) * Measure.dirac e0 {(2 : ℝ) • e0} + (2⁻¹ : ℝ≥0∞) * 1 := by simp
      _ = P {(2 : ℝ) • e0} := by simp only [P, add_apply, smul_apply, smul_eq_mul, hdir]
  exact ⟨hrep, hpos_atom.trans_le (measure_mono (Set.singleton_subset_iff.mpr hmem_disagree))⟩

end ErratumTwo

end Papers.arxiv_2508_21026
