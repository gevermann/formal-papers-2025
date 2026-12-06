module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Adhikary, Md Abu Talhamainuddin
   Ansary, Savin Treanta, "Global Descent Method for Non-convex Multi-objective Optimization
   Problems", arXiv:2507.22390 (v1), https://arxiv.org/abs/2507.22390v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Shaping Kernels and Auxiliary Product Functions for Multi-Objective Global Descent

This module formalizes under standard Lean axioms the one-dimensional shaping functions
`V_ς : ℝ → ℝ` and auxiliary product functions `A_ς(y) = y * V_ς(y)` underlying the two-parameter
multi-objective global descent method of Adhikary, Ansary, and Treanță (`arXiv:2507.22390v1`),
together with all analytical monotonicity, mean-value, and derivative bounds used in the global
descent analysis and two explicit continuously differentiable shaping kernel families.

## Main declarations

- `Papers.arxiv_2507_22390.IsShapingFunction`: axiomatic shaping-kernel conditions `(V1)` and
  `(V2)` for a `C¹` function `V : ℝ → ℝ` with parameters `0 < ς < 1`, `τ > 0`, `0 < c ≤ 1`, and
  `c' ≥ 0`.
- `Papers.arxiv_2507_22390.auxA`: auxiliary product map `A(y) = y * V(y)` and its `C¹`
  smoothness and derivative formulas `hasDerivAt_auxA` and `deriv_auxA`.
- `Papers.arxiv_2507_22390.IsShapingFunction.gt_one_of_lt_neg_tau`,
  `Papers.arxiv_2507_22390.IsShapingFunction.le_of_nonneg`,
  `Papers.arxiv_2507_22390.IsShapingFunction.eq_of_nonneg_of_cPrime_eq_zero`,
  `Papers.arxiv_2507_22390.IsShapingFunction.sub_lt_auxA_sub_of_le_neg_tau`,
  `Papers.arxiv_2507_22390.IsShapingFunction.deriv_auxA_zero`,
  `Papers.arxiv_2507_22390.IsShapingFunction.deriv_auxA_le_of_pos`,
  `Papers.arxiv_2507_22390.IsShapingFunction.deriv_auxA_eq_of_pos_of_cPrime_eq_zero`:
  the four properties of the shaping kernel and auxiliary product function, plus Section 3
  derivative lower bounds `deriv_auxA_gt_of_neg` and `deriv_auxA_gt_neg_mul_of_pos`.
- `Papers.arxiv_2507_22390.expShapingBase`, `Papers.arxiv_2507_22390.expShaping`,
  `Papers.arxiv_2507_22390.expShapingCPrime`,
  `Papers.arxiv_2507_22390.isShapingFunction_expShaping`,
  `Papers.arxiv_2507_22390.tendsto_mul_expShapingCPrime_nhdsGT_zero`:
  the concrete exponential shaping function for `0 < c < 1` and verification of `(V1)`–`(V2)`
  together with the asymptotic vanishing law `lim_{ς → 0⁺} ς c'(ς) = 0`.
- `Papers.arxiv_2507_22390.flatRightShaping`,
  `Papers.arxiv_2507_22390.isShapingFunction_flatRightShaping`:
  concrete `C¹` quadratic-flat spline shaping function realizing the `c = 1`, `c' = 0` regime.

## Source correspondence

- Conditions `(V1)`–`(V2)` and definition of `A_ς`: `MOGDM.tex`,
  Section 3, lines 318–328.
- Four foundational properties of `V_ς` and `A_ς`: `MOGDM.tex`, Lemma 3.1
  (items 1–4), lines 344–351.
- Derivative lower bounds on `A_ς'` for positive and negative arguments: `MOGDM.tex`, proof of
  Theorem 3.3, lines 620–625 and 646–648.
- Concrete exponential shaping function: `MOGDM.tex`, Section 4, Eq. (15), lines 1182–1187.

## Formalization Notes

None in the results covered by this module.
-/

public section

namespace Papers.arxiv_2507_22390

/-! ### Axiomatic Shaping Functions -/

/-- Conditions defining a continuously differentiable shaping function `V : ℝ → ℝ` with level
parameter `ς ∈ (0, 1)`, shift threshold `τ > 0`, lower-bound factor `c ∈ (0, 1]`, and nonnegative
right-slope factor `c' ≥ 0`. -/
@[nolint defsWithUnderscore]
def IsShapingFunction (V : ℝ → ℝ) (ς τ c c' : ℝ) : Prop :=
  0 < ς ∧ ς < 1 ∧ 0 < τ ∧ 0 < c ∧ c ≤ 1 ∧ 0 ≤ c' ∧
    ContDiff ℝ 1 V ∧
    V (-τ) = 1 ∧ V 0 = ς ∧ (∀ y : ℝ, c * ς ≤ V y) ∧
    (∀ y : ℝ, y < 0 → deriv V y < 0) ∧
    (∀ y : ℝ, 0 ≤ y → -c' * ς ≤ deriv V y ∧ deriv V y ≤ 0)

/-- Explicit unfolding of `IsShapingFunction`. -/
theorem isShapingFunction_def (V : ℝ → ℝ) (ς τ c c' : ℝ) :
    IsShapingFunction V ς τ c c' ↔
      0 < ς ∧ ς < 1 ∧ 0 < τ ∧ 0 < c ∧ c ≤ 1 ∧ 0 ≤ c' ∧
        ContDiff ℝ 1 V ∧
        V (-τ) = 1 ∧ V 0 = ς ∧ (∀ y : ℝ, c * ς ≤ V y) ∧
        (∀ y : ℝ, y < 0 → deriv V y < 0) ∧
        (∀ y : ℝ, 0 ≤ y → -c' * ς ≤ deriv V y ∧ deriv V y ≤ 0) :=
  Iff.rfl

/-- Characterization of `IsShapingFunction` by its parameter and derivative conditions. -/
@[simp, grind =]
theorem isShapingFunction_iff (V : ℝ → ℝ) (ς τ c c' : ℝ) :
    IsShapingFunction V ς τ c c' ↔
      0 < ς ∧ ς < 1 ∧ 0 < τ ∧ 0 < c ∧ c ≤ 1 ∧ 0 ≤ c' ∧
        ContDiff ℝ 1 V ∧
        V (-τ) = 1 ∧ V 0 = ς ∧ (∀ y : ℝ, c * ς ≤ V y) ∧
        (∀ y : ℝ, y < 0 → deriv V y < 0) ∧
        (∀ y : ℝ, 0 ≤ y → -c' * ς ≤ deriv V y ∧ deriv V y ≤ 0) :=
  Iff.rfl

namespace IsShapingFunction

variable {V : ℝ → ℝ} {ς τ c c' : ℝ}

/-- The level parameter `ς` of a shaping function is strictly positive. -/
theorem varsigma_pos (hV : IsShapingFunction V ς τ c c') : 0 < ς :=
  hV.1

/-- The level parameter `ς` of a shaping function is strictly less than `1`. -/
theorem varsigma_lt_one (hV : IsShapingFunction V ς τ c c') : ς < 1 :=
  hV.2.1

/-- The shift threshold `τ` of a shaping function is strictly positive. -/
theorem tau_pos (hV : IsShapingFunction V ς τ c c') : 0 < τ :=
  hV.2.2.1

/-- The lower-bound factor `c` of a shaping function is strictly positive. -/
theorem c_pos (hV : IsShapingFunction V ς τ c c') : 0 < c :=
  hV.2.2.2.1

/-- The lower-bound factor `c` of a shaping function is at most `1`. -/
theorem c_le_one (hV : IsShapingFunction V ς τ c c') : c ≤ 1 :=
  hV.2.2.2.2.1

/-- The right-slope factor `c'` of a shaping function is nonnegative. -/
theorem cPrime_nonneg (hV : IsShapingFunction V ς τ c c') : 0 ≤ c' :=
  hV.2.2.2.2.2.1

/-- A shaping function is continuously differentiable of order `1` on `ℝ`. -/
theorem contDiff (hV : IsShapingFunction V ς τ c c') : ContDiff ℝ 1 V :=
  hV.2.2.2.2.2.2.1

/-- A shaping function is differentiable everywhere on `ℝ`. -/
theorem differentiable (hV : IsShapingFunction V ς τ c c') : Differentiable ℝ V :=
  hV.contDiff.differentiable one_ne_zero

/-- A shaping function is differentiable at every point `y : ℝ`. -/
theorem differentiableAt (hV : IsShapingFunction V ς τ c c') (y : ℝ) : DifferentiableAt ℝ V y :=
  hV.differentiable y

/-- A shaping function is continuous on `ℝ`. -/
theorem continuous (hV : IsShapingFunction V ς τ c c') : Continuous V :=
  hV.contDiff.continuous

/-- The derivative of a shaping function is continuous on `ℝ`. -/
theorem continuous_deriv (hV : IsShapingFunction V ς τ c c') : Continuous (deriv V) :=
  hV.contDiff.continuous_deriv le_rfl

/-- At `-τ`, a shaping function takes the normalized value `1`. -/
theorem eval_neg_tau (hV : IsShapingFunction V ς τ c c') : V (-τ) = 1 :=
  hV.2.2.2.2.2.2.2.1

/-- At `0`, a shaping function takes the value `ς`. -/
theorem eval_zero (hV : IsShapingFunction V ς τ c c') : V 0 = ς :=
  hV.2.2.2.2.2.2.2.2.1

/-- Uniform positive lower bound `c * ς ≤ V y` for a shaping function. -/
theorem ge_mul (hV : IsShapingFunction V ς τ c c') (y : ℝ) : c * ς ≤ V y :=
  hV.2.2.2.2.2.2.2.2.2.1 y

/-- Strict negativity of the derivative `deriv V y < 0` on `(-∞, 0)`. -/
theorem deriv_lt_zero_of_neg (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : y < 0) :
    deriv V y < 0 :=
  hV.2.2.2.2.2.2.2.2.2.2.1 y hy

/-- Lower bound `-c' * ς ≤ deriv V y` on `[0, ∞)`. -/
theorem deriv_ge_of_nonneg (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : 0 ≤ y) :
    -c' * ς ≤ deriv V y :=
  (hV.2.2.2.2.2.2.2.2.2.2.2 y hy).1

/-- Nonpositivity `deriv V y ≤ 0` on `[0, ∞)`. -/
theorem deriv_le_zero_of_nonneg (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : 0 ≤ y) :
    deriv V y ≤ 0 :=
  (hV.2.2.2.2.2.2.2.2.2.2.2 y hy).2

/-- The derivative of a shaping function is nonpositive everywhere on `ℝ`. -/
theorem deriv_nonpos (hV : IsShapingFunction V ς τ c c') (y : ℝ) : deriv V y ≤ 0 := by
  rcases lt_or_ge y 0 with hy | hy
  · exact (hV.deriv_lt_zero_of_neg hy).le
  · exact hV.deriv_le_zero_of_nonneg hy

/-- The uniform lower-bound product `c * ς` is strictly positive. -/
theorem mul_pos_c_varsigma (hV : IsShapingFunction V ς τ c c') : 0 < c * ς :=
  mul_pos hV.c_pos hV.varsigma_pos

/-- A shaping function is strictly positive at every real argument. -/
theorem pos (hV : IsShapingFunction V ς τ c c') (y : ℝ) : 0 < V y :=
  lt_of_lt_of_le hV.mul_pos_c_varsigma (hV.ge_mul y)

/-- A shaping function is nonnegative at every real argument. -/
theorem nonneg (hV : IsShapingFunction V ς τ c c') (y : ℝ) : 0 ≤ V y :=
  (hV.pos y).le

/-- Every shaping function is antitone on `ℝ`. -/
theorem antitone (hV : IsShapingFunction V ς τ c c') : Antitone V :=
  antitone_of_deriv_nonpos hV.differentiable hV.deriv_nonpos

/-- Every shaping function is strictly decreasing on `(-∞, 0]`. -/
theorem strictAntiOn_Iic_zero (hV : IsShapingFunction V ς τ c c') :
    StrictAntiOn V (Set.Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0) hV.continuous.continuousOn ?_
  intro x hx
  rw [interior_Iic] at hx
  exact hV.deriv_lt_zero_of_neg hx

end IsShapingFunction

/-! ### Auxiliary Product Function `auxA` -/

/-- Auxiliary product function `A(y) = y * V(y)` associated with a shaping kernel `V`. -/
@[expose, nolint defsWithUnderscore] def auxA (V : ℝ → ℝ) (y : ℝ) : ℝ :=
  y * V y

/-- Explicit unfolding of `auxA`. -/
theorem auxA_def (V : ℝ → ℝ) (y : ℝ) : auxA V y = y * V y :=
  rfl

/-- Pointwise evaluation rule for `auxA`. -/
@[simp, grind =]
theorem auxA_apply (V : ℝ → ℝ) (y : ℝ) : auxA V y = y * V y :=
  rfl

/-- Evaluation of `auxA` at `0` vanishes identically. -/
theorem auxA_zero (V : ℝ → ℝ) : auxA V 0 = 0 := by
  simp

/-- Product-rule `HasDerivAt` formula for `auxA V`. -/
theorem hasDerivAt_auxA {V : ℝ → ℝ} {y v' : ℝ} (h : HasDerivAt V v' y) :
    HasDerivAt (auxA V) (V y + y * v') y := by
  change HasDerivAt (fun x ↦ x * V x) (V y + y * v') y
  simpa only [one_mul, id_eq] using (hasDerivAt_id y).fun_mul h

/-- Product-rule `deriv` formula for `auxA V` at any point of differentiability of `V`. -/
theorem deriv_auxA {V : ℝ → ℝ} {y : ℝ} (h : DifferentiableAt ℝ V y) :
    deriv (auxA V) y = V y + y * deriv V y :=
  (hasDerivAt_auxA h.hasDerivAt).deriv

namespace IsShapingFunction

variable {V : ℝ → ℝ} {ς τ c c' : ℝ}

/-- For a shaping function `V`, `auxA V (-τ) = -τ`. -/
theorem auxA_neg_tau (hV : IsShapingFunction V ς τ c c') :
    Papers.arxiv_2507_22390.auxA V (-τ) = -τ := by
  rw [auxA_def, hV.eval_neg_tau, mul_one]

/-- For a shaping function `V`, the auxiliary product `auxA V` is `C¹` on `ℝ`. -/
theorem contDiff_auxA (hV : IsShapingFunction V ς τ c c') : ContDiff ℝ 1 (auxA V) := by
  change ContDiff ℝ 1 fun y ↦ y * V y
  exact contDiff_id.mul hV.contDiff

/-- For a shaping function `V`, the auxiliary product `auxA V` is differentiable on `ℝ`. -/
theorem differentiable_auxA (hV : IsShapingFunction V ς τ c c') : Differentiable ℝ (auxA V) :=
  hV.contDiff_auxA.differentiable one_ne_zero

/-- For a shaping function `V`, the auxiliary product `auxA V` is continuous on `ℝ`. -/
theorem continuous_auxA (hV : IsShapingFunction V ς τ c c') : Continuous (auxA V) :=
  hV.contDiff_auxA.continuous

/-- Pointwise `HasDerivAt` formula for `auxA V` when `V` is a shaping function. -/
theorem hasDerivAt_auxA (hV : IsShapingFunction V ς τ c c') (y : ℝ) :
    HasDerivAt (auxA V) (V y + y * deriv V y) y :=
  Papers.arxiv_2507_22390.hasDerivAt_auxA (hV.differentiableAt y).hasDerivAt

/-- Pointwise derivative formula for `auxA V` when `V` is a shaping function. -/
theorem deriv_auxA (hV : IsShapingFunction V ς τ c c') (y : ℝ) :
    deriv (auxA V) y = V y + y * deriv V y :=
  Papers.arxiv_2507_22390.deriv_auxA (hV.differentiableAt y)

/-- Since `V y > 0` everywhere, `auxA V y = 0` holds if and only if `y = 0`. -/
theorem auxA_eq_zero_iff (hV : IsShapingFunction V ς τ c c') {y : ℝ} :
    auxA V y = 0 ↔ y = 0 := by
  rw [auxA_def, mul_eq_zero]
  exact or_iff_left (hV.pos y).ne'

/-- Sign preservation of `auxA V`: `0 < auxA V y` holds if and only if `0 < y`. -/
theorem auxA_pos_iff (hV : IsShapingFunction V ς τ c c') {y : ℝ} :
    0 < auxA V y ↔ 0 < y := by
  rw [auxA_def]
  exact mul_pos_iff_of_pos_right (hV.pos y)

/-- Sign preservation of `auxA V`: `auxA V y < 0` holds if and only if `y < 0`. -/
theorem auxA_neg_iff (hV : IsShapingFunction V ς τ c c') {y : ℝ} :
    auxA V y < 0 ↔ y < 0 := by
  rw [auxA_def]
  constructor <;> intro h <;> nlinarith [hV.pos y]

/-! ### Monotonicity, Mean-Value, and Derivative Properties of `V` and `auxA` -/

/-- Strict lower bound `1 < V y` for all `y < -τ`. -/
theorem gt_one_of_lt_neg_tau (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : y < -τ) :
    1 < V y := by
  have htau_neg : -τ < 0 := neg_lt_zero.mpr hV.tau_pos
  have hy_mem : y ∈ Set.Iic (0 : ℝ) := (hy.trans htau_neg).le
  have htau_mem : -τ ∈ Set.Iic (0 : ℝ) := htau_neg.le
  simpa only [hV.eval_neg_tau] using hV.strictAntiOn_Iic_zero hy_mem htau_mem hy

/-- Upper bound `V y ≤ ς` for all `y ≥ 0`. -/
theorem le_of_nonneg (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : 0 ≤ y) :
    V y ≤ ς := by
  simpa only [hV.eval_zero] using hV.antitone hy

/-- When `c' = 0`, the shaping function is identically equal to `ς` on `[0, ∞)`. -/
theorem eq_of_nonneg_of_cPrime_eq_zero (hV : IsShapingFunction V ς τ c c') (hc' : c' = 0)
    {y : ℝ} (hy : 0 ≤ y) : V y = ς := by
  refine le_antisymm (hV.le_of_nonneg hy) ?_
  have hmono : MonotoneOn V (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hV.continuous.continuousOn
      hV.differentiable.differentiableOn ?_
    intro x hx
    rw [interior_Ici] at hx
    have hge := hV.deriv_ge_of_nonneg hx.le
    simpa [hc'] using hge
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  simpa only [hV.eval_zero] using hmono h0 hy hy

/-- Upper bound `auxA V y ≤ ς * y` for all `y ≥ 0`. -/
theorem auxA_le_mul_of_nonneg (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : 0 ≤ y) :
    auxA V y ≤ ς * y := by
  rw [auxA_def, mul_comm]
  exact mul_le_mul_of_nonneg_right (hV.le_of_nonneg hy) hy

/-- Upper bound `auxA V y ≤ ς * B` whenever `0 ≤ y ≤ B`. -/
theorem auxA_le_of_nonneg_of_le (hV : IsShapingFunction V ς τ c c') {y B : ℝ}
    (hy : 0 ≤ y) (hB : y ≤ B) : auxA V y ≤ ς * B :=
  (hV.auxA_le_mul_of_nonneg hy).trans (mul_le_mul_of_nonneg_left hB hV.varsigma_pos.le)

/-- Strict slope lower bound `1 < deriv (auxA V) y` for all `y < -τ`. -/
theorem one_lt_deriv_auxA_of_lt_neg_tau (hV : IsShapingFunction V ς τ c c') {y : ℝ}
    (hy : y < -τ) : 1 < deriv (auxA V) y := by
  rw [hV.deriv_auxA y]
  have hVy : 1 < V y := hV.gt_one_of_lt_neg_tau hy
  have hy_neg : y < 0 := hy.trans (neg_lt_zero.mpr hV.tau_pos)
  have hprod : 0 < y * deriv V y := mul_pos_of_neg_of_neg hy_neg (hV.deriv_lt_zero_of_neg hy_neg)
  linarith

/-- Strict increment expansion `0 < y₂ - y₁ < auxA V y₂ - auxA V y₁` whenever `y₁ < y₂ ≤ -τ`. -/
theorem sub_lt_auxA_sub_of_le_neg_tau (hV : IsShapingFunction V ς τ c c') {y₁ y₂ : ℝ}
    (hy12 : y₁ < y₂) (hy2 : y₂ ≤ -τ) :
    0 < y₂ - y₁ ∧ y₂ - y₁ < auxA V y₂ - auxA V y₁ := by
  have hsub : 0 < y₂ - y₁ := sub_pos.mpr hy12
  refine ⟨hsub, ?_⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (auxA V) hy12
    hV.continuous_auxA.continuousOn hV.differentiable_auxA.differentiableOn
  have hξ_lt : ξ < -τ := hξ.2.trans_le hy2
  have hderiv : 1 < deriv (auxA V) ξ := hV.one_lt_deriv_auxA_of_lt_neg_tau hξ_lt
  rw [hslope, lt_div_iff₀ hsub, one_mul] at hderiv
  exact hderiv

/-- For `y < -τ`, `auxA V y < y`. -/
theorem auxA_lt_self_of_lt_neg_tau (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : y < -τ) :
    auxA V y < y := by
  have h := (hV.sub_lt_auxA_sub_of_le_neg_tau hy le_rfl).2
  rw [hV.auxA_neg_tau] at h
  linarith

/-- At `0`, the derivative of `auxA V` equals `ς`. -/
theorem deriv_auxA_zero (hV : IsShapingFunction V ς τ c c') : deriv (auxA V) 0 = ς := by
  rw [hV.deriv_auxA 0, hV.eval_zero, zero_mul, add_zero]

/-- For `y ≥ 0`, the derivative of `auxA V` is bounded above by `ς`. -/
theorem deriv_auxA_le_of_nonneg (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : 0 ≤ y) :
    deriv (auxA V) y ≤ ς := by
  rw [hV.deriv_auxA y]
  have hVy : V y ≤ ς := hV.le_of_nonneg hy
  have hprod : y * deriv V y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hy (hV.deriv_le_zero_of_nonneg hy)
  linarith

/-- For `y > 0`, the derivative of `auxA V` is bounded above by `ς`. -/
theorem deriv_auxA_le_of_pos (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : 0 < y) :
    deriv (auxA V) y ≤ ς :=
  hV.deriv_auxA_le_of_nonneg hy.le

/-- When `c' = 0`, the derivative of `auxA V` is identically `ς` on `[0, ∞)`. -/
theorem deriv_auxA_eq_of_nonneg_of_cPrime_eq_zero (hV : IsShapingFunction V ς τ c c')
    (hc' : c' = 0) {y : ℝ} (hy : 0 ≤ y) : deriv (auxA V) y = ς := by
  rw [hV.deriv_auxA y, hV.eq_of_nonneg_of_cPrime_eq_zero hc' hy]
  have hge : 0 ≤ deriv V y := by
    have h := hV.deriv_ge_of_nonneg hy
    simpa [hc'] using h
  have hle : deriv V y ≤ 0 := hV.deriv_le_zero_of_nonneg hy
  have hzero : deriv V y = 0 := le_antisymm hle hge
  rw [hzero, mul_zero, add_zero]

/-- When `c' = 0`, the derivative of `auxA V` is identically `ς` on `(0, ∞)`. -/
theorem deriv_auxA_eq_of_pos_of_cPrime_eq_zero (hV : IsShapingFunction V ς τ c c')
    (hc' : c' = 0) {y : ℝ} (hy : 0 < y) : deriv (auxA V) y = ς :=
  hV.deriv_auxA_eq_of_nonneg_of_cPrime_eq_zero hc' hy.le

/-- Strict lower bound `c * ς < deriv (auxA V) y` for all `y < 0`. -/
theorem deriv_auxA_gt_of_neg (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : y < 0) :
    c * ς < deriv (auxA V) y := by
  rw [hV.deriv_auxA y]
  have hVy : c * ς ≤ V y := hV.ge_mul y
  have hprod : 0 < y * deriv V y := mul_pos_of_neg_of_neg hy (hV.deriv_lt_zero_of_neg hy)
  linarith

/-- Strict positivity `0 < deriv (auxA V) y` for all `y < 0`. -/
theorem deriv_auxA_pos_of_neg (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : y < 0) :
    0 < deriv (auxA V) y :=
  lt_trans hV.mul_pos_c_varsigma (hV.deriv_auxA_gt_of_neg hy)

/-- Nonnegative lower bound `c * ς ≤ deriv (auxA V) y` for all `y ≤ 0`. -/
theorem deriv_auxA_ge_of_nonpos (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : y ≤ 0) :
    c * ς ≤ deriv (auxA V) y := by
  rcases hy.lt_or_eq with hlt | rfl
  · exact (hV.deriv_auxA_gt_of_neg hlt).le
  · rw [hV.deriv_auxA_zero]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hV.c_le_one hV.varsigma_pos.le

/-- Strict positivity `0 < deriv (auxA V) y` for all `y ≤ 0`. -/
theorem deriv_auxA_pos_of_nonpos (hV : IsShapingFunction V ς τ c c') {y : ℝ} (hy : y ≤ 0) :
    0 < deriv (auxA V) y :=
  lt_of_lt_of_le hV.mul_pos_c_varsigma (hV.deriv_auxA_ge_of_nonpos hy)

/-- The auxiliary product `auxA V` is strictly increasing on `(-∞, 0]`. -/
theorem strictMonoOn_auxA_Iic_zero (hV : IsShapingFunction V ς τ c c') :
    StrictMonoOn (auxA V) (Set.Iic 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic 0) hV.continuous_auxA.continuousOn ?_
  intro x hx
  rw [interior_Iic] at hx
  exact hV.deriv_auxA_pos_of_neg hx

/-- When `c' = 0`, the auxiliary product `auxA V` is strictly increasing on all of `ℝ`. -/
theorem strictMono_auxA_of_cPrime_eq_zero (hV : IsShapingFunction V ς τ c c') (hc' : c' = 0) :
    StrictMono (auxA V) := by
  refine strictMono_of_deriv_pos fun y ↦ ?_
  rcases lt_or_ge y 0 with hy | hy
  · exact hV.deriv_auxA_pos_of_neg hy
  · rw [hV.deriv_auxA_eq_of_nonneg_of_cPrime_eq_zero hc' hy]
    exact hV.varsigma_pos

/-- Lower bound `-c' * ς * B < deriv (auxA V) y` whenever `0 ≤ y ≤ B`. -/
theorem deriv_auxA_gt_neg_mul_of_nonneg (hV : IsShapingFunction V ς τ c c') {y B : ℝ}
    (hy : 0 ≤ y) (hB : y ≤ B) : -c' * ς * B < deriv (auxA V) y := by
  rw [hV.deriv_auxA y]
  have hVy : 0 < V y := hV.pos y
  have hderiv : -c' * ς ≤ deriv V y := hV.deriv_ge_of_nonneg hy
  have hy_mul : y * (-c' * ς) ≤ y * deriv V y := mul_le_mul_of_nonneg_left hderiv hy
  have hneg_nonpos : -c' * ς ≤ 0 := by
    have hprod : 0 ≤ c' * ς := mul_nonneg hV.cPrime_nonneg hV.varsigma_pos.le
    linarith
  have hB_mul : (-c' * ς) * B ≤ (-c' * ς) * y := mul_le_mul_of_nonpos_left hB hneg_nonpos
  linarith

/-- Lower bound `-c' * ς * B < deriv (auxA V) y` whenever `0 < y ≤ B`. -/
theorem deriv_auxA_gt_neg_mul_of_pos (hV : IsShapingFunction V ς τ c c') {y B : ℝ}
    (hy : 0 < y) (hB : y ≤ B) : -c' * ς * B < deriv (auxA V) y :=
  hV.deriv_auxA_gt_neg_mul_of_nonneg hy.le hB

end IsShapingFunction

/-! ### Concrete Exponential Shaping Function (`0 < c < 1`) -/

/-- Base ratio `ς * (1 - c) / (1 - c * ς)` appearing in the exponential shaping function. -/
@[expose, nolint defsWithUnderscore]
noncomputable def expShapingBase (c ς : ℝ) : ℝ :=
  ς * (1 - c) / (1 - c * ς)

/-- Explicit unfolding of `expShapingBase`. -/
theorem expShapingBase_def (c ς : ℝ) :
    expShapingBase c ς = ς * (1 - c) / (1 - c * ς) :=
  rfl

/-- Evaluation rule for `expShapingBase`. -/
@[simp, grind =]
theorem expShapingBase_apply (c ς : ℝ) :
    expShapingBase c ς = ς * (1 - c) / (1 - c * ς) :=
  rfl

/-- Exponential shaping function `V(y) = ς * ((1 - c) * (expShapingBase c ς) ^ (y / τ) + c)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def expShaping (c τ ς y : ℝ) : ℝ :=
  ς * ((1 - c) * (expShapingBase c ς) ^ (y / τ) + c)

/-- Explicit unfolding of `expShaping`. -/
theorem expShaping_def (c τ ς y : ℝ) :
    expShaping c τ ς y = ς * ((1 - c) * (expShapingBase c ς) ^ (y / τ) + c) :=
  rfl

/-- Pointwise evaluation rule for `expShaping`. -/
@[simp, grind =]
theorem expShaping_apply (c τ ς y : ℝ) :
    expShaping c τ ς y = ς * ((1 - c) * (expShapingBase c ς) ^ (y / τ) + c) :=
  rfl

/-- Right-derivative slope constant `-(1 - c) * log (expShapingBase c ς) / τ` for `expShaping`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def expShapingCPrime (c τ ς : ℝ) : ℝ :=
  -(1 - c) * Real.log (expShapingBase c ς) / τ

/-- Explicit unfolding of `expShapingCPrime`. -/
theorem expShapingCPrime_def (c τ ς : ℝ) :
    expShapingCPrime c τ ς = -(1 - c) * Real.log (expShapingBase c ς) / τ :=
  rfl

/-- Evaluation rule for `expShapingCPrime`. -/
@[simp, grind =]
theorem expShapingCPrime_apply (c τ ς : ℝ) :
    expShapingCPrime c τ ς = -(1 - c) * Real.log (expShapingBase c ς) / τ :=
  rfl

private theorem one_sub_mul_pos {c ς : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hς1 : ς < 1) :
    0 < 1 - c * ς := by
  nlinarith

/-- For `0 < c < 1` and `0 < ς < 1`, the exponential shaping base is strictly positive. -/
theorem expShapingBase_pos {c ς : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hς0 : 0 < ς) (hς1 : ς < 1) :
    0 < expShapingBase c ς := by
  rw [expShapingBase_def]
  exact div_pos (mul_pos hς0 (sub_pos.mpr hc1)) (one_sub_mul_pos hc0 hc1 hς1)

/-- For `0 < c < 1` and `0 < ς < 1`, the exponential shaping base is strictly less than `1`. -/
theorem expShapingBase_lt_one {c ς : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hς0 : 0 < ς)
    (hς1 : ς < 1) : expShapingBase c ς < 1 := by
  rw [expShapingBase_def, div_lt_one (one_sub_mul_pos hc0 hc1 hς1)]
  have hsub : 0 < (1 - c) * (1 - ς) := mul_pos (sub_pos.mpr hc1) (sub_pos.mpr hς1)
  have hpos : 0 < c * ς := mul_pos hc0 hς0
  linarith

/-- For `0 < c < 1`, `τ > 0`, and `0 < ς < 1`, the constant `expShapingCPrime c τ ς` is strictly
positive. -/
theorem expShapingCPrime_pos {c τ ς : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hτ : 0 < τ)
    (hς0 : 0 < ς) (hς1 : ς < 1) : 0 < expShapingCPrime c τ ς := by
  rw [expShapingCPrime_def]
  have hb0 : 0 < expShapingBase c ς := expShapingBase_pos hc0 hc1 hς0 hς1
  have hb1 : expShapingBase c ς < 1 := expShapingBase_lt_one hc0 hc1 hς0 hς1
  have hlog : Real.log (expShapingBase c ς) < 0 := Real.log_neg hb0 hb1
  have hneg : -(1 - c) < 0 := neg_neg_of_pos (sub_pos.mpr hc1)
  exact div_pos (mul_pos_of_neg_of_neg hneg hlog) hτ

private theorem expShaping_eq_exp {c τ ς : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hς0 : 0 < ς)
    (hς1 : ς < 1) :
    expShaping c τ ς = fun y ↦
      ς * ((1 - c) * Real.exp (Real.log (expShapingBase c ς) * (y / τ)) + c) := by
  ext y
  rw [expShaping_def, Real.rpow_def_of_pos (expShapingBase_pos hc0 hc1 hς0 hς1)]

/-- Explicit `HasDerivAt` formula for `expShaping c τ ς` at every `y : ℝ`. -/
theorem hasDerivAt_expShaping {c τ ς : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hτ : 0 < τ)
    (hς0 : 0 < ς) (hς1 : ς < 1) (y : ℝ) :
    HasDerivAt (expShaping c τ ς)
      (-expShapingCPrime c τ ς * ς * (expShapingBase c ς) ^ (y / τ)) y := by
  have hb0 : 0 < expShapingBase c ς := expShapingBase_pos hc0 hc1 hς0 hς1
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.log (expShapingBase c ς) * (x / τ))
      (Real.log (expShapingBase c ς) * (1 / τ)) y :=
    ((hasDerivAt_id y).div_const τ).const_mul (Real.log (expShapingBase c ς))
  have hexp : HasDerivAt
      (fun x : ℝ ↦ ς * ((1 - c) * Real.exp (Real.log (expShapingBase c ς) * (x / τ)) + c))
      (ς * ((1 - c) * (Real.exp (Real.log (expShapingBase c ς) * (y / τ)) *
        (Real.log (expShapingBase c ς) * (1 / τ))))) y := by
    simpa only [add_zero] using ((hlin.exp.const_mul (1 - c)).add_const c).const_mul ς
  rw [← expShaping_eq_exp hc0 hc1 hς0 hς1, ← Real.rpow_def_of_pos hb0 (y / τ)] at hexp
  convert hexp using 1
  rw [expShapingCPrime_def]
  field_simp [hτ_ne]

/-- Pointwise derivative formula for `expShaping c τ ς`. -/
theorem deriv_expShaping {c τ ς : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hτ : 0 < τ)
    (hς0 : 0 < ς) (hς1 : ς < 1) (y : ℝ) :
    deriv (expShaping c τ ς) y =
      -expShapingCPrime c τ ς * ς * (expShapingBase c ς) ^ (y / τ) :=
  (hasDerivAt_expShaping hc0 hc1 hτ hς0 hς1 y).deriv

/-- Continuous differentiability (`C¹`) of `expShaping c τ ς` on `ℝ`. -/
theorem contDiff_expShaping {c τ ς : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hτ : 0 < τ)
    (hς0 : 0 < ς) (hς1 : ς < 1) : ContDiff ℝ 1 (expShaping c τ ς) := by
  have hb0 : 0 < expShapingBase c ς := expShapingBase_pos hc0 hc1 hς0 hς1
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_expShaping hc0 hc1 hτ hς0 hς1 y).differentiableAt, ?_⟩
  have hderiv : deriv (expShaping c τ ς) = fun y ↦ -expShapingCPrime c τ ς * ς *
      Real.exp (Real.log (expShapingBase c ς) * (y / τ)) := by
    ext y
    rw [deriv_expShaping hc0 hc1 hτ hς0 hς1 y, Real.rpow_def_of_pos hb0]
  rw [hderiv]
  exact continuous_const.mul
    (Real.continuous_exp.comp
      ((continuous_id.div_const τ).const_mul (Real.log (expShapingBase c ς))))

/-- The concrete exponential shaping function satisfies all axiomatic shaping-function conditions
with parameters `(ς, τ, c, expShapingCPrime c τ ς)`. -/
theorem isShapingFunction_expShaping {c τ ς : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hτ : 0 < τ)
    (hς0 : 0 < ς) (hς1 : ς < 1) :
    IsShapingFunction (expShaping c τ ς) ς τ c (expShapingCPrime c τ ς) := by
  have hb0 : 0 < expShapingBase c ς := expShapingBase_pos hc0 hc1 hς0 hς1
  have hb1 : expShapingBase c ς < 1 := expShapingBase_lt_one hc0 hc1 hς0 hς1
  have hc' : 0 < expShapingCPrime c τ ς := expShapingCPrime_pos hc0 hc1 hτ hς0 hς1
  refine ⟨hς0, hς1, hτ, hc0, hc1.le, hc'.le,
    contDiff_expShaping hc0 hc1 hτ hς0 hς1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [expShaping_def, neg_div, div_self hτ.ne', Real.rpow_neg_one, expShapingBase_def, inv_div]
    have hς_ne : ς ≠ 0 := hς0.ne'
    have hc_ne : 1 - c ≠ 0 := (sub_pos.mpr hc1).ne'
    field_simp [hς_ne, hc_ne]
    ring
  · rw [expShaping_def, zero_div, Real.rpow_zero]
    ring
  · intro y
    rw [expShaping_def]
    have hrpow : 0 < (expShapingBase c ς) ^ (y / τ) := Real.rpow_pos_of_pos hb0 (y / τ)
    have hterm : 0 < ς * ((1 - c) * (expShapingBase c ς) ^ (y / τ)) :=
      mul_pos hς0 (mul_pos (sub_pos.mpr hc1) hrpow)
    linarith
  · intro y _
    rw [deriv_expShaping hc0 hc1 hτ hς0 hς1 y]
    have hrpow : 0 < (expShapingBase c ς) ^ (y / τ) := Real.rpow_pos_of_pos hb0 (y / τ)
    have hneg : -expShapingCPrime c τ ς * ς < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos hc') hς0
    exact mul_neg_of_neg_of_pos hneg hrpow
  · intro y hy
    rw [deriv_expShaping hc0 hc1 hτ hς0 hς1 y]
    have hrpow_pos : 0 < (expShapingBase c ς) ^ (y / τ) := Real.rpow_pos_of_pos hb0 (y / τ)
    have hrpow_le : (expShapingBase c ς) ^ (y / τ) ≤ 1 :=
      Real.rpow_le_one hb0.le hb1.le (div_nonneg hy hτ.le)
    have hneg : -expShapingCPrime c τ ς * ς < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos hc') hς0
    refine ⟨?_, (mul_neg_of_neg_of_pos hneg hrpow_pos).le⟩
    simpa only [mul_one] using mul_le_mul_of_nonpos_left hrpow_le hneg.le

/-- Asymptotic vanishing property `lim_{ς → 0⁺} ς * expShapingCPrime c τ ς = 0`. -/
theorem tendsto_mul_expShapingCPrime_nhdsGT_zero {c τ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hτ : 0 < τ) :
    Filter.Tendsto (fun ς ↦ ς * expShapingCPrime c τ ς) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let U : ℝ → ℝ := fun ς ↦ -(1 - c) * (ς * Real.log ς + ς * Real.log (1 - c)) / τ
  have hU_cont : Continuous U :=
    (((Real.continuous_mul_log.add (continuous_id.mul continuous_const)).const_mul
      (-(1 - c))).div_const τ)
  have hU_zero : U 0 = 0 := by
    simp [U]
  have hU_lim : Filter.Tendsto U (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [hU_zero] using tendsto_nhdsWithin_of_tendsto_nhds (hU_cont.tendsto 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ς hς
    exact mul_nonneg hς.1.le (expShapingCPrime_pos hc0 hc1 hτ hς.1 hς.2).le
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ς hς
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    have hnum_pos : 0 < ς * (1 - c) := mul_pos hς.1 h1c
    have hden_pos : 0 < 1 - c * ς := one_sub_mul_pos hc0 hc1 hς.2
    have hden_le : 1 - c * ς ≤ 1 := by linarith [mul_pos hc0 hς.1]
    have hbase_ge : ς * (1 - c) ≤ expShapingBase c ς := by
      rw [expShapingBase_def, le_div_iff₀ hden_pos]
      nlinarith
    have hlog_le : Real.log (ς * (1 - c)) ≤ Real.log (expShapingBase c ς) :=
      Real.log_le_log hnum_pos hbase_ge
    have hlog_eq : ς * Real.log (ς * (1 - c)) = ς * Real.log ς + ς * Real.log (1 - c) := by
      rw [Real.log_mul hς.1.ne' h1c.ne', mul_add]
    have hmul_le :
        -(1 - c) * (ς * Real.log (expShapingBase c ς)) ≤
          -(1 - c) * (ς * Real.log ς + ς * Real.log (1 - c)) := by
      rw [← hlog_eq]
      exact mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_left hlog_le hς.1.le) (neg_nonpos.mpr h1c.le)
    calc
      ς * expShapingCPrime c τ ς
          = -(1 - c) * (ς * Real.log (expShapingBase c ς)) / τ := by
            rw [expShapingCPrime_def]
            ring
      _ ≤ U ς := div_le_div_of_nonneg_right hmul_le hτ.le

/-- Existence of a small level parameter `ς ∈ (0, 1)` making `expShaping c τ ς` a shaping function
with `ς * expShapingCPrime c τ ς < ε` for any prescribed tolerance `ε > 0`. -/
theorem exists_varsigma_expShaping_mul_lt {c τ ε : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ ς : ℝ, 0 < ς ∧ ς < 1 ∧
      IsShapingFunction (expShaping c τ ς) ς τ c (expShapingCPrime c τ ς) ∧
      ς * expShapingCPrime c τ ς < ε := by
  have hlim := tendsto_mul_expShapingCPrime_nhdsGT_zero hc0 hc1 hτ
  have hev : ∀ᶠ ς in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ς ∧ ς < 1 ∧
        IsShapingFunction (expShaping c τ ς) ς τ c (expShapingCPrime c τ ς) ∧
        ς * expShapingCPrime c τ ς < ε := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
      hlim.eventually (Iio_mem_nhds hε)] with ς hς hlt
    exact ⟨hς.1, hς.2, isShapingFunction_expShaping hc0 hc1 hτ hς.1 hς.2, hlt⟩
  exact hev.exists

/-! ### Concrete `C¹` Spline Shaping Function (`c = 1`, `c' = 0`) -/

/-- Piecewise quadratic-flat shaping function `V(y) = ς + (1 - ς) * (y / τ) ^ 2` for `y < 0` and
`V(y) = ς` for `y ≥ 0`, realizing the `c = 1`, `c' = 0` regime. -/
@[expose, nolint defsWithUnderscore]
noncomputable def flatRightShaping (τ ς y : ℝ) : ℝ :=
  if y < 0 then ς + (1 - ς) * (y / τ) ^ 2 else ς

/-- Explicit unfolding of `flatRightShaping`. -/
theorem flatRightShaping_def (τ ς y : ℝ) :
    flatRightShaping τ ς y = if y < 0 then ς + (1 - ς) * (y / τ) ^ 2 else ς :=
  rfl

/-- Pointwise evaluation rule for `flatRightShaping`. -/
@[simp, grind =]
theorem flatRightShaping_apply (τ ς y : ℝ) :
    flatRightShaping τ ς y = if y < 0 then ς + (1 - ς) * (y / τ) ^ 2 else ς :=
  rfl

/-- On `(-∞, 0)`, `flatRightShaping` agrees with the quadratic branch. -/
theorem flatRightShaping_of_neg (τ ς : ℝ) {y : ℝ} (hy : y < 0) :
    flatRightShaping τ ς y = ς + (1 - ς) * (y / τ) ^ 2 := by
  rw [flatRightShaping_def]
  split_ifs
  rfl

/-- On `[0, ∞)`, `flatRightShaping` is identically equal to `ς`. -/
theorem flatRightShaping_of_nonneg (τ ς : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    flatRightShaping τ ς y = ς := by
  rw [flatRightShaping_def]
  split_ifs with hlt
  · exfalso
    linarith
  · rfl

private theorem hasDerivAt_quadBranch (τ ς y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ς + (1 - ς) * (x / τ) ^ 2) (2 * (1 - ς) * y / τ ^ 2) y := by
  have hsq : HasDerivAt (fun x : ℝ ↦ (x / τ) ^ 2) (2 * (y / τ) ^ (2 - 1) * (1 / τ)) y :=
    ((hasDerivAt_id y).div_const τ).pow 2
  have hfull : HasDerivAt (fun x : ℝ ↦ ς + (1 - ς) * (x / τ) ^ 2)
      ((1 - ς) * (2 * (y / τ) ^ (2 - 1) * (1 / τ))) y := by
    simpa only [zero_add] using (hsq.const_mul (1 - ς)).const_add ς
  convert hfull using 1
  ring

/-- Pointwise `HasDerivAt` formula for `flatRightShaping τ ς` on `ℝ`, including continuity of
the left and right derivatives at `y = 0`. -/
theorem hasDerivAt_flatRightShaping (τ ς y : ℝ) :
    HasDerivAt (flatRightShaping τ ς) (if y < 0 then 2 * (1 - ς) * y / τ ^ 2 else 0) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · split_ifs with hlt
    · refine (hasDerivAt_quadBranch τ ς y).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hy] with x hx
      exact flatRightShaping_of_neg τ ς hx
    · exact False.elim (hlt hy)
  · split_ifs with h0
    · exact False.elim (lt_irrefl 0 h0)
    · have hleft : HasDerivWithinAt (flatRightShaping τ ς) 0 (Set.Iio 0) 0 := by
        have h0_deriv : HasDerivAt (fun x : ℝ ↦ ς + (1 - ς) * (x / τ) ^ 2) 0 0 := by
          simpa using hasDerivAt_quadBranch τ ς 0
        refine h0_deriv.hasDerivWithinAt.congr
          (fun x hx ↦ flatRightShaping_of_neg τ ς hx) ?_
        simp
      have hright : HasDerivWithinAt (flatRightShaping τ ς) 0 (Set.Ici 0) 0 := by
        refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) ς).congr
          (fun x hx ↦ flatRightShaping_of_nonneg τ ς hx) ?_
        simp
      have hunion := hleft.union hright
      rw [Set.Iio_union_Ici] at hunion
      exact hunion.hasDerivAt Filter.univ_mem
  · split_ifs with hlt
    · exfalso
      linarith
    · refine (hasDerivAt_const y ς).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hy] with x hx
      exact flatRightShaping_of_nonneg τ ς (le_of_lt hx)

/-- Pointwise derivative formula for `flatRightShaping τ ς`. -/
theorem deriv_flatRightShaping (τ ς y : ℝ) :
    deriv (flatRightShaping τ ς) y = if y < 0 then 2 * (1 - ς) * y / τ ^ 2 else 0 :=
  (hasDerivAt_flatRightShaping τ ς y).deriv

/-- Continuous differentiability (`C¹`) of `flatRightShaping τ ς` on `ℝ`. -/
theorem contDiff_flatRightShaping (τ ς : ℝ) : ContDiff ℝ 1 (flatRightShaping τ ς) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_flatRightShaping τ ς y).differentiableAt, ?_⟩
  have hderiv_eq : deriv (flatRightShaping τ ς) = fun y ↦ 2 * (1 - ς) * min y 0 / τ ^ 2 := by
    ext y
    rw [deriv_flatRightShaping]
    split_ifs with hy
    · rw [min_eq_left hy.le]
    · have h0 : 0 ≤ y := not_lt.mp hy
      rw [min_eq_right h0]
      ring
  rw [hderiv_eq]
  exact ((continuous_const.mul (continuous_id.min continuous_const)).div_const (τ ^ 2))

/-- The piecewise quadratic-flat spline `flatRightShaping τ ς` satisfies all axiomatic
shaping-function conditions with `c = 1` and `c' = 0` whenever `0 < ς < 1` and `τ > 0`. -/
theorem isShapingFunction_flatRightShaping {τ ς : ℝ} (hς0 : 0 < ς) (hς1 : ς < 1) (hτ : 0 < τ) :
    IsShapingFunction (flatRightShaping τ ς) ς τ 1 0 := by
  refine ⟨hς0, hς1, hτ, zero_lt_one, le_rfl, le_rfl,
    contDiff_flatRightShaping τ ς, ?_, ?_, ?_, ?_, ?_⟩
  · rw [flatRightShaping_of_neg τ ς (neg_lt_zero.mpr hτ), neg_div, div_self hτ.ne']
    ring
  · exact flatRightShaping_of_nonneg τ ς le_rfl
  · intro y
    rw [one_mul, flatRightShaping_def]
    split_ifs with hy
    · have hnonneg : 0 ≤ (1 - ς) * (y / τ) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hς1.le) (sq_nonneg (y / τ))
      linarith
    · exact le_rfl
  · intro y hy
    rw [deriv_flatRightShaping]
    split_ifs
    have hnum : 2 * (1 - ς) * y < 0 :=
      mul_neg_of_pos_of_neg (mul_pos zero_lt_two (sub_pos.mpr hς1)) hy
    exact div_neg_of_neg_of_pos hnum (pow_pos hτ 2)
  · intro y hy
    rw [deriv_flatRightShaping]
    split_ifs with hlt
    · exfalso
      linarith
    · simp

end Papers.arxiv_2507_22390

end
