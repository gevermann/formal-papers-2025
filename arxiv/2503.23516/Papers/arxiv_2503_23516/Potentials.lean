module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Microemulsion Free-Energy Potentials and Discrete Chain-Rule Identities

Pointwise algebraic, analytic, and coercivity foundations for the Gompper--Schick--Zschocke
microemulsion volumetric potential $f_0$, amphiphilic gradient-coupling coefficient $g$,
secant/midpoint approximation $\widehat{f_0}'$, discrete chain-rule identities, and pointwise
free-energy density $e(\phi, \nabla \phi, \sigma)$, built over `Mathlib`.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Volumetric potential `f0` and coercivity**: `f0`, `f0_def`, `f0_expanded`, `f0_even`,
  `f0_zero`, `f0_one`, `f0_neg_one`, `f0_nonneg`, `f0_eq_zero_iff`, `f0_pos_of_ne`,
  `continuous_f0`, `continuous_f0_prod`, `f0CoerciveShift`, `f0CoerciveShift_def`,
  `f0CoerciveShift_pos`, `f0CoerciveShift_nonneg`, `half_pow_six_sub_le_f0`.
- **Volumetric potential derivative `f0Deriv`**: `f0Deriv`, `f0Deriv_def`, `f0Deriv_expanded`,
  `f0Deriv_odd`, `f0Deriv_zero`, `f0Deriv_one`, `f0Deriv_neg_one`, `hasDerivAt_f0`,
  `differentiable_f0`, `deriv_f0`, `continuous_f0Deriv`.
- **Secant difference quotient `f0Secant`**: `f0Secant`, `f0Secant_def`,
  `f0Secant_eq_factored`, `f0Secant_symm`, `f0Secant_neg`, `f0Secant_self`,
  `f0Secant_mul_sub`, `f0Secant_eq_div`, `continuous_f0Secant`.
- **Gradient-coupling coefficient `gCoeff` and `gCoeffDeriv`**: `gCoeff`, `gCoeff_def`,
  `gCoeffDeriv`, `gCoeffDeriv_def`, `gCoeff_even`, `gCoeff_zero`, `gCoeffDeriv_odd`,
  `gCoeffDeriv_zero`, `gCoeff_ge`, `gCoeffDeriv_eq_add_mul`, `gCoeff_sub_gCoeff`,
  `hasDerivAt_gCoeff`, `differentiable_gCoeff`, `deriv_gCoeff`, `continuous_gCoeff`,
  `continuous_gCoeffDeriv`.
- **Discrete chain-rule and iterative quadratic identities**: `discrete_grad_energy_identity`,
  `discrete_energy_increment_pointwise`, `iterative_diff_quad_identity`.
- **Pointwise free-energy density `energyDensity`**: `energyDensity`, `energyDensity_def`,
  `energyDensity_zero`, `energyDensity_nonneg`, `energyDensity_sub_energyDensity_eq`,
  `continuous_energyDensity`, `hasDerivAt_gradEnergy`, `hasDerivAt_energyDensity`.
- **Nontrivial separation witnesses**: `f0_min_and_pos_witness`,
  `f0_neg_without_nonneg_witness`, `gCoeff_sign_change_witness`, `gCoeff_ge_witness`,
  `energyDensity_zero_and_pos_witness`, `energyDensity_neg_without_g0_nonneg_witness`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 2 (`\label{sec:model}`, lines 89--146, 223--279; `\label{eq:energy-orig}`,
  `\label{eq:deffunctiong}`, `\label{eq:chem-pot}`, `\label{eq:energy}`,
  `\label{eq:proofeneaux1}`, `\label{eq:proofeneaux2}`)**: `f0`, `f0Deriv`, `gCoeff`,
  `gCoeffDeriv`, `energyDensity`, `hasDerivAt_f0`, `hasDerivAt_gCoeff`,
  `hasDerivAt_gradEnergy`, `hasDerivAt_energyDensity`.
- **Section 3.2 (`\label{eq:scheme}`, lines 397--444; `\label{lem:stabilityandconservation}`,
  lines 478--550; existence proof lines 624--628, 745--816, 858--878)**: `f0Secant`,
  `f0Secant_eq_factored`, `f0Secant_mul_sub`, `f0Secant_eq_div`, `discrete_grad_energy_identity`,
  `discrete_energy_increment_pointwise`, `energyDensity_sub_energyDensity_eq`, `f0CoerciveShift`,
  `half_pow_six_sub_le_f0`.
- **Section 3.3 (`\label{eq:iterativealgorithm}`, lines 892--909; `\label{lem:iterativealgorithm}`,
  lines 935--1000, `\label{eq:iterativealgorithmproof}`, `\label{eq:iterativealgorithmproof2}`)**:
  `iterative_diff_quad_identity`.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2503_23516

/-! ### Volumetric double-well/triple-well potential `f0` -/

section VolumetricPotential

/-- Volumetric microemulsion free-energy potential `f₀(φ) = (φ² - 1)² (φ² + h₀)` with parameter
`h0 : ℝ`. -/
def f0 (h0 φ : ℝ) : ℝ :=
  (φ ^ 2 - 1) ^ 2 * (φ ^ 2 + h0)

/-- Definitional unfolding of `f0`. -/
theorem f0_def (h0 φ : ℝ) :
    f0 h0 φ = (φ ^ 2 - 1) ^ 2 * (φ ^ 2 + h0) :=
  rfl

/-- Expanded degree-6 polynomial form of `f0`. -/
theorem f0_expanded (h0 φ : ℝ) :
    f0 h0 φ = φ ^ 6 + (h0 - 2) * φ ^ 4 + (1 - 2 * h0) * φ ^ 2 + h0 := by
  rw [f0_def]
  ring

@[simp, grind =]
theorem f0_even (h0 φ : ℝ) : f0 h0 (-φ) = f0 h0 φ := by
  simp [f0_def]

@[simp, grind =]
theorem f0_zero (h0 : ℝ) : f0 h0 0 = h0 := by
  simp [f0_def]

@[simp, grind =]
theorem f0_one (h0 : ℝ) : f0 h0 1 = 0 := by
  simp [f0_def]

/-- Evaluation of `f0` at the oil-rich minimum `φ = -1`. -/
theorem f0_neg_one (h0 : ℝ) : f0 h0 (-1) = 0 := by
  simp

/-- Nonnegativity of `f0` whenever `0 ≤ h0`. -/
theorem f0_nonneg {h0 : ℝ} (hh0 : 0 ≤ h0) (φ : ℝ) : 0 ≤ f0 h0 φ := by
  rw [f0_def]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) hh0)

/-- When `0 < h0`, `f0` vanishes if and only if `φ = 1` or `φ = -1`. -/
theorem f0_eq_zero_iff {h0 : ℝ} (hh0 : 0 < h0) (φ : ℝ) :
    f0 h0 φ = 0 ↔ φ = 1 ∨ φ = -1 := by
  rw [f0_def, mul_eq_zero]
  have hpos : 0 < φ ^ 2 + h0 := add_pos_of_nonneg_of_pos (sq_nonneg _) hh0
  simp only [hpos.ne', or_false, sq_eq_zero_iff, sub_eq_zero, sq_eq_one_iff]

/-- Strict positivity of `f0 h0 φ` whenever `0 < h0` and `φ ∉ ({1, -1} : Set ℝ)`. -/
theorem f0_pos_of_ne {h0 : ℝ} (hh0 : 0 < h0) {φ : ℝ} (h1 : φ ≠ 1) (hm1 : φ ≠ -1) :
    0 < f0 h0 φ := by
  refine lt_of_le_of_ne (f0_nonneg hh0.le φ) ?_
  intro hzero
  rcases (f0_eq_zero_iff hh0 φ).mp hzero.symm with rfl | rfl
  · exact h1 rfl
  · exact hm1 rfl

/-- Continuity of `f0 h0` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_f0 (h0 : ℝ) : Continuous (f0 h0) := by
  unfold f0
  fun_prop

/-- Joint continuity of `f0` in `(h0, φ)`. -/
@[continuity, fun_prop]
theorem continuous_f0_prod : Continuous (fun p : ℝ × ℝ ↦ f0 p.1 p.2) := by
  unfold f0
  fun_prop

/-- Explicit nonnegative coercive offset `C(h0)` such that
`(1 / 2) * φ ^ 6 - C(h0) ≤ f0 h0 φ` for all `h0, φ : ℝ`. -/
noncomputable def f0CoerciveShift (h0 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (h0 ^ 2 - 2 * h0 + 3) ^ 3 + h0 ^ 2 + 1

/-- Definitional unfolding of `f0CoerciveShift`. -/
theorem f0CoerciveShift_def (h0 : ℝ) :
    f0CoerciveShift h0 = (1 / 2 : ℝ) * (h0 ^ 2 - 2 * h0 + 3) ^ 3 + h0 ^ 2 + 1 :=
  rfl

/-- Strict positivity of `f0CoerciveShift h0` for all `h0 : ℝ`. -/
theorem f0CoerciveShift_pos (h0 : ℝ) : 0 < f0CoerciveShift h0 := by
  rw [f0CoerciveShift_def]
  have hB : 0 < h0 ^ 2 - 2 * h0 + 3 := by nlinarith [sq_nonneg (h0 - 1)]
  positivity

/-- Nonnegativity of `f0CoerciveShift h0` for all `h0 : ℝ`. -/
theorem f0CoerciveShift_nonneg (h0 : ℝ) : 0 ≤ f0CoerciveShift h0 :=
  (f0CoerciveShift_pos h0).le

/-- Uniform degree-6 coercive polynomial lower bound
`(1 / 2) * φ ^ 6 - f0CoerciveShift h0 ≤ f0 h0 φ` for all `h0, φ : ℝ`. -/
theorem half_pow_six_sub_le_f0 (h0 φ : ℝ) :
    (1 / 2 : ℝ) * φ ^ 6 - f0CoerciveShift h0 ≤ f0 h0 φ := by
  set b : ℝ := h0 ^ 2 - 2 * h0 + 3
  have hb2 : 2 ≤ b := by
    dsimp [b]
    nlinarith [sq_nonneg (h0 - 1)]
  have hdiff :
      f0 h0 φ - ((1 / 2 : ℝ) * φ ^ 6 - f0CoerciveShift h0) =
        (1 / 4 : ℝ) * φ ^ 2 * (φ ^ 2 + 2 * (h0 - 2)) ^ 2 +
        (1 / 4 : ℝ) * (φ ^ 2 - b) ^ 2 * (φ ^ 2 + 2 * b) +
        (1 / 4 : ℝ) * b * (3 * b - 4) * φ ^ 2 +
        ((h0 + 1 / 2 : ℝ) ^ 2 + 3 / 4) := by
    rw [f0_expanded, f0CoerciveShift_def]
    dsimp [b]
    ring
  have ht1 : 0 ≤ (1 / 4 : ℝ) * φ ^ 2 * (φ ^ 2 + 2 * (h0 - 2)) ^ 2 := by positivity
  have ht2 : 0 ≤ (1 / 4 : ℝ) * (φ ^ 2 - b) ^ 2 * (φ ^ 2 + 2 * b) := by
    have hfac : 0 ≤ φ ^ 2 + 2 * b := by nlinarith [sq_nonneg φ]
    positivity
  have ht3 : 0 ≤ (1 / 4 : ℝ) * b * (3 * b - 4) * φ ^ 2 := by
    have hlin : 0 ≤ 3 * b - 4 := by linarith
    positivity
  have ht4 : 0 ≤ (h0 + 1 / 2 : ℝ) ^ 2 + 3 / 4 := by positivity
  linarith

end VolumetricPotential

/-! ### Derivative `f0Deriv` and secant quotient `f0Secant` -/

section VolumetricDerivAndSecant

/-- Derivative `f₀'(φ) = 2φ(φ² - 1)(2(φ² + h₀) + (φ² - 1))` of `f0 h0`. -/
def f0Deriv (h0 φ : ℝ) : ℝ :=
  2 * φ * (φ ^ 2 - 1) * (2 * (φ ^ 2 + h0) + (φ ^ 2 - 1))

/-- Definitional unfolding of `f0Deriv`. -/
theorem f0Deriv_def (h0 φ : ℝ) :
    f0Deriv h0 φ = 2 * φ * (φ ^ 2 - 1) * (2 * (φ ^ 2 + h0) + (φ ^ 2 - 1)) :=
  rfl

/-- Expanded degree-5 polynomial form of `f0Deriv`. -/
theorem f0Deriv_expanded (h0 φ : ℝ) :
    f0Deriv h0 φ = 6 * φ ^ 5 + 4 * (h0 - 2) * φ ^ 3 + 2 * (1 - 2 * h0) * φ := by
  rw [f0Deriv_def]
  ring

@[simp, grind =]
theorem f0Deriv_odd (h0 φ : ℝ) : f0Deriv h0 (-φ) = -f0Deriv h0 φ := by
  simp [f0Deriv_def]

@[simp, grind =]
theorem f0Deriv_zero (h0 : ℝ) : f0Deriv h0 0 = 0 := by
  simp [f0Deriv_def]

@[simp, grind =]
theorem f0Deriv_one (h0 : ℝ) : f0Deriv h0 1 = 0 := by
  simp [f0Deriv_def]

/-- Vanishing of `f0Deriv` at `φ = -1`. -/
theorem f0Deriv_neg_one (h0 : ℝ) : f0Deriv h0 (-1) = 0 := by
  simp

/-- Exact derivative identity `HasDerivAt (f0 h0) (f0Deriv h0 φ) φ` for all `h0, φ : ℝ`. -/
theorem hasDerivAt_f0 (h0 φ : ℝ) : HasDerivAt (f0 h0) (f0Deriv h0 φ) φ := by
  have hfun : f0 h0 = fun x : ℝ ↦ x ^ 6 + (h0 - 2) * x ^ 4 + (1 - 2 * h0) * x ^ 2 + h0 := by
    ext x
    exact f0_expanded h0 x
  rw [hfun, f0Deriv_expanded]
  have h6 : HasDerivAt (fun x : ℝ ↦ x ^ 6) (6 * φ ^ 5) φ := by
    simpa using (hasDerivAt_pow 6 φ)
  have h4 : HasDerivAt (fun x : ℝ ↦ (h0 - 2) * x ^ 4) ((h0 - 2) * (4 * φ ^ 3)) φ := by
    simpa using (hasDerivAt_pow 4 φ).const_mul (h0 - 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - 2 * h0) * x ^ 2) ((1 - 2 * h0) * (2 * φ)) φ := by
    simpa using (hasDerivAt_pow 2 φ).const_mul (1 - 2 * h0)
  have hc : HasDerivAt (fun _ : ℝ ↦ h0) 0 φ := hasDerivAt_const φ h0
  convert ((h6.add h4).add h2).add hc using 1
  ring

/-- Global differentiability of `f0 h0` on `ℝ`. -/
@[fun_prop]
theorem differentiable_f0 (h0 : ℝ) : Differentiable ℝ (f0 h0) :=
  fun φ ↦ (hasDerivAt_f0 h0 φ).differentiableAt

/-- Explicit `deriv` formula for `f0 h0`. -/
theorem deriv_f0 (h0 φ : ℝ) : deriv (f0 h0) φ = f0Deriv h0 φ :=
  (hasDerivAt_f0 h0 φ).deriv

/-- Continuity of `f0Deriv h0` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_f0Deriv (h0 : ℝ) : Continuous (f0Deriv h0) := by
  unfold f0Deriv
  fun_prop

/-- Division-free secant / discrete difference quotient approximation `\widehat{f₀}'(φNext, φCurr)`
of `f0Deriv h0`. -/
def f0Secant (h0 φNext φCurr : ℝ) : ℝ :=
  φNext ^ 5 + φNext ^ 4 * φCurr + φNext ^ 3 * φCurr ^ 2 + φNext ^ 2 * φCurr ^ 3 +
    φNext * φCurr ^ 4 + φCurr ^ 5 +
    (h0 - 2) * (φNext ^ 3 + φNext ^ 2 * φCurr + φNext * φCurr ^ 2 + φCurr ^ 3) +
    (1 - 2 * h0) * (φNext + φCurr)

/-- Definitional unfolding of `f0Secant`. -/
theorem f0Secant_def (h0 φNext φCurr : ℝ) :
    f0Secant h0 φNext φCurr =
      φNext ^ 5 + φNext ^ 4 * φCurr + φNext ^ 3 * φCurr ^ 2 + φNext ^ 2 * φCurr ^ 3 +
        φNext * φCurr ^ 4 + φCurr ^ 5 +
        (h0 - 2) * (φNext ^ 3 + φNext ^ 2 * φCurr + φNext * φCurr ^ 2 + φCurr ^ 3) +
        (1 - 2 * h0) * (φNext + φCurr) :=
  rfl

/-- Factored algebraic representation of `f0Secant`. -/
theorem f0Secant_eq_factored (h0 φNext φCurr : ℝ) :
    f0Secant h0 φNext φCurr =
      (1 / 2 : ℝ) * ((φNext + φCurr) ^ 2 + φNext ^ 2 + φCurr ^ 2) *
          (φNext ^ 3 + φCurr ^ 3) +
        (h0 - 2) * (φNext + φCurr) * (φNext ^ 2 + φCurr ^ 2) +
        (1 - 2 * h0) * (φNext + φCurr) := by
  rw [f0Secant_def]
  ring

/-- Symmetry of `f0Secant` in its two state arguments. -/
theorem f0Secant_symm (h0 φNext φCurr : ℝ) :
    f0Secant h0 φNext φCurr = f0Secant h0 φCurr φNext := by
  rw [f0Secant_def, f0Secant_def]
  ring

/-- Odd symmetry of `f0Secant` under simultaneous sign flip. -/
theorem f0Secant_neg (h0 φNext φCurr : ℝ) :
    f0Secant h0 (-φNext) (-φCurr) = -f0Secant h0 φNext φCurr := by
  rw [f0Secant_def, f0Secant_def]
  ring

@[simp, grind =]
theorem f0Secant_self (h0 φ : ℝ) : f0Secant h0 φ φ = f0Deriv h0 φ := by
  rw [f0Secant_def, f0Deriv_expanded]
  ring

/-- Fundamental secant telescoping identity
`f0Secant h0 φNext φCurr * (φNext - φCurr) = f0 h0 φNext - f0 h0 φCurr`. -/
theorem f0Secant_mul_sub (h0 φNext φCurr : ℝ) :
    f0Secant h0 φNext φCurr * (φNext - φCurr) = f0 h0 φNext - f0 h0 φCurr := by
  rw [f0Secant_def, f0_expanded, f0_expanded]
  ring

/-- Quotient identity for `f0Secant` away from the diagonal `φNext = φCurr`. -/
theorem f0Secant_eq_div {h0 φNext φCurr : ℝ} (hne : φNext ≠ φCurr) :
    f0Secant h0 φNext φCurr = (f0 h0 φNext - f0 h0 φCurr) / (φNext - φCurr) := by
  have hsub : φNext - φCurr ≠ 0 := sub_ne_zero.mpr hne
  exact (eq_div_iff hsub).mpr (f0Secant_mul_sub h0 φNext φCurr)

/-- Joint continuity of `f0Secant h0` in `(φNext, φCurr)`. -/
@[continuity, fun_prop]
theorem continuous_f0Secant (h0 : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ f0Secant h0 p.1 p.2) := by
  unfold f0Secant
  fun_prop

end VolumetricDerivAndSecant

/-! ### Gradient-coupling coefficient `gCoeff` and derivative `gCoeffDeriv` -/

section GradientCoupling

/-- Scalar-order-parameter-dependent interfacial gradient coefficient `g(φ) = g₂ φ² + g₀`. -/
def gCoeff (g2 g0 φ : ℝ) : ℝ :=
  g2 * φ ^ 2 + g0

/-- Definitional unfolding of `gCoeff`. -/
theorem gCoeff_def (g2 g0 φ : ℝ) : gCoeff g2 g0 φ = g2 * φ ^ 2 + g0 :=
  rfl

/-- Derivative `g'(φ) = 2 g₂ φ` of `gCoeff g2 g0`. -/
def gCoeffDeriv (g2 φ : ℝ) : ℝ :=
  2 * g2 * φ

/-- Definitional unfolding of `gCoeffDeriv`. -/
theorem gCoeffDeriv_def (g2 φ : ℝ) : gCoeffDeriv g2 φ = 2 * g2 * φ :=
  rfl

@[simp, grind =]
theorem gCoeff_even (g2 g0 φ : ℝ) : gCoeff g2 g0 (-φ) = gCoeff g2 g0 φ := by
  simp [gCoeff_def]

@[simp, grind =]
theorem gCoeff_zero (g2 g0 : ℝ) : gCoeff g2 g0 0 = g0 := by
  simp [gCoeff_def]

@[simp, grind =]
theorem gCoeffDeriv_odd (g2 φ : ℝ) : gCoeffDeriv g2 (-φ) = -gCoeffDeriv g2 φ := by
  simp [gCoeffDeriv_def]

@[simp, grind =]
theorem gCoeffDeriv_zero (g2 : ℝ) : gCoeffDeriv g2 0 = 0 := by
  simp [gCoeffDeriv_def]

/-- Lower bound `g0 ≤ gCoeff g2 g0 φ` whenever `0 ≤ g2`. -/
theorem gCoeff_ge {g2 : ℝ} (hg2 : 0 ≤ g2) (g0 φ : ℝ) : g0 ≤ gCoeff g2 g0 φ := by
  rw [gCoeff_def]
  exact le_add_of_nonneg_left (mul_nonneg hg2 (sq_nonneg φ))

/-- Midpoint identity `gCoeffDeriv g2 ((u + v) / 2) = g2 * (u + v)`. -/
theorem gCoeffDeriv_eq_add_mul (g2 u v : ℝ) :
    gCoeffDeriv g2 ((u + v) / 2) = g2 * (u + v) := by
  rw [gCoeffDeriv_def]
  ring

/-- Difference identity `gCoeff g2 g0 u - gCoeff g2 g0 v = g2 * (u + v) * (u - v)`. -/
theorem gCoeff_sub_gCoeff (g2 g0 u v : ℝ) :
    gCoeff g2 g0 u - gCoeff g2 g0 v = g2 * (u + v) * (u - v) := by
  rw [gCoeff_def, gCoeff_def]
  ring

/-- Exact derivative identity `HasDerivAt (gCoeff g2 g0) (gCoeffDeriv g2 φ) φ`. -/
theorem hasDerivAt_gCoeff (g2 g0 φ : ℝ) :
    HasDerivAt (gCoeff g2 g0) (gCoeffDeriv g2 φ) φ := by
  have hfun : gCoeff g2 g0 = fun x : ℝ ↦ g2 * x ^ 2 + g0 := by
    ext x
    exact gCoeff_def g2 g0 x
  rw [hfun, gCoeffDeriv_def]
  have h2 : HasDerivAt (fun x : ℝ ↦ g2 * x ^ 2) (g2 * (2 * φ)) φ := by
    simpa using (hasDerivAt_pow 2 φ).const_mul g2
  have hc : HasDerivAt (fun _ : ℝ ↦ g0) 0 φ := hasDerivAt_const φ g0
  convert h2.add hc using 1
  ring

/-- Global differentiability of `gCoeff g2 g0` on `ℝ`. -/
@[fun_prop]
theorem differentiable_gCoeff (g2 g0 : ℝ) : Differentiable ℝ (gCoeff g2 g0) :=
  fun φ ↦ (hasDerivAt_gCoeff g2 g0 φ).differentiableAt

/-- Explicit `deriv` formula for `gCoeff g2 g0`. -/
theorem deriv_gCoeff (g2 g0 φ : ℝ) : deriv (gCoeff g2 g0) φ = gCoeffDeriv g2 φ :=
  (hasDerivAt_gCoeff g2 g0 φ).deriv

/-- Continuity of `gCoeff g2 g0` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_gCoeff (g2 g0 : ℝ) : Continuous (gCoeff g2 g0) := by
  unfold gCoeff
  fun_prop

/-- Continuity of `gCoeffDeriv g2` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_gCoeffDeriv (g2 : ℝ) : Continuous (gCoeffDeriv g2) := by
  unfold gCoeffDeriv
  fun_prop

end GradientCoupling

/-! ### Discrete chain-rule identities and pointwise free-energy density -/

section EnergyDensity

variable {F : Type*} [SeminormedAddCommGroup F]

/-- Pointwise microemulsion free-energy density
`β f₀(φ) + (1 / 2) g(φ) ‖gφ‖² + (λ / 2) σ²`. -/
noncomputable def energyDensity (h0 β g2 g0 lam : ℝ) (φ : ℝ) (gφ : F) (σ : ℝ) : ℝ :=
  β * f0 h0 φ + (1 / 2 : ℝ) * gCoeff g2 g0 φ * ‖gφ‖ ^ 2 + (lam / 2) * σ ^ 2

/-- Definitional unfolding of `energyDensity`. -/
theorem energyDensity_def (h0 β g2 g0 lam : ℝ) (φ : ℝ) (gφ : F) (σ : ℝ) :
    energyDensity h0 β g2 g0 lam φ gφ σ =
      β * f0 h0 φ + (1 / 2 : ℝ) * gCoeff g2 g0 φ * ‖gφ‖ ^ 2 + (lam / 2) * σ ^ 2 :=
  rfl

@[simp, grind =]
theorem energyDensity_zero (h0 β g2 g0 lam : ℝ) :
    energyDensity h0 β g2 g0 lam 0 (0 : F) 0 = β * h0 := by
  simp [energyDensity_def]

/-- Pointwise nonnegativity of `energyDensity` when all model parameters are
nonnegative. -/
theorem energyDensity_nonneg {h0 β g2 g0 lam : ℝ} (hh0 : 0 ≤ h0) (hβ : 0 ≤ β)
    (hg2 : 0 ≤ g2) (hg0 : 0 ≤ g0) (hlam : 0 ≤ lam) (φ : ℝ) (gφ : F) (σ : ℝ) :
    0 ≤ energyDensity h0 β g2 g0 lam φ gφ σ := by
  rw [energyDensity_def]
  have hf : 0 ≤ β * f0 h0 φ := mul_nonneg hβ (f0_nonneg hh0 φ)
  have hg : 0 ≤ gCoeff g2 g0 φ := le_trans hg0 (gCoeff_ge hg2 g0 φ)
  have hgrad : 0 ≤ (1 / 2 : ℝ) * gCoeff g2 g0 φ * ‖gφ‖ ^ 2 := by positivity
  have hcurv : 0 ≤ (lam / 2) * σ ^ 2 := by positivity
  linarith

/-- Joint continuity of `energyDensity` on `ℝ × F × ℝ`. -/
@[continuity, fun_prop]
theorem continuous_energyDensity (h0 β g2 g0 lam : ℝ) :
    Continuous (fun p : ℝ × F × ℝ ↦ energyDensity h0 β g2 g0 lam p.1 p.2.1 p.2.2) := by
  unfold energyDensity
  have hf : Continuous (fun p : ℝ × F × ℝ ↦ β * f0 h0 p.1) :=
    continuous_const.mul ((continuous_f0 h0).comp continuous_fst)
  have hg : Continuous (fun p : ℝ × F × ℝ ↦ (1 / 2 : ℝ) * gCoeff g2 g0 p.1 * ‖p.2.1‖ ^ 2) :=
    (continuous_const.mul ((continuous_gCoeff g2 g0).comp continuous_fst)).mul
      ((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow 2)
  have hs : Continuous (fun p : ℝ × F × ℝ ↦ (lam / 2) * p.2.2 ^ 2) :=
    continuous_const.mul ((continuous_snd.comp continuous_snd).pow 2)
  exact (hf.add hg).add hs

end EnergyDensity

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Discrete gradient-energy telescoping identity in a real inner product space `F`:
combining the midpoint derivative term `(1 / 2) g'((u + v) / 2) ((‖du‖² + ‖dv‖²) / 2) (u - v)`
with the midpoint inner-product term `⟪((g(u) + g(v)) / 2) • ((1 / 2) • (du + dv)), du - dv⟫_ℝ`
yields `(1 / 2) * (g(u) * ‖du‖² - g(v) * ‖dv‖²)`. -/
theorem discrete_grad_energy_identity (g2 g0 u v : ℝ) (du dv : F) :
    (1 / 2 : ℝ) * (gCoeffDeriv g2 ((u + v) / 2) * ((‖du‖ ^ 2 + ‖dv‖ ^ 2) / 2)) * (u - v) +
      ⟪((gCoeff g2 g0 u + gCoeff g2 g0 v) / 2) • ((1 / 2 : ℝ) • (du + dv)), du - dv⟫_ℝ =
      (1 / 2 : ℝ) * (gCoeff g2 g0 u * ‖du‖ ^ 2 - gCoeff g2 g0 v * ‖dv‖ ^ 2) := by
  have h1 :
      (1 / 2 : ℝ) * (gCoeffDeriv g2 ((u + v) / 2) * ((‖du‖ ^ 2 + ‖dv‖ ^ 2) / 2)) * (u - v) =
        (1 / 4 : ℝ) * (gCoeff g2 g0 u - gCoeff g2 g0 v) * (‖du‖ ^ 2 + ‖dv‖ ^ 2) := by
    rw [gCoeffDeriv_eq_add_mul]
    have hsub := gCoeff_sub_gCoeff g2 g0 u v
    nlinarith [hsub]
  have hinner : ⟪du + dv, du - dv⟫_ℝ = ‖du‖ ^ 2 - ‖dv‖ ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm dv du]
    ring
  have h2 :
      ⟪((gCoeff g2 g0 u + gCoeff g2 g0 v) / 2) • ((1 / 2 : ℝ) • (du + dv)), du - dv⟫_ℝ =
        (1 / 4 : ℝ) * (gCoeff g2 g0 u + gCoeff g2 g0 v) * (‖du‖ ^ 2 - ‖dv‖ ^ 2) := by
    rw [real_inner_smul_left, real_inner_smul_left, hinner]
    ring
  rw [h1, h2]
  ring

/-- Pointwise discrete energy increment combining the volumetric secant identity and the
discrete gradient-energy chain rule. -/
theorem discrete_energy_increment_pointwise (h0 β g2 g0 u v : ℝ) (du dv : F) :
    β * f0Secant h0 u v * (u - v) +
      (1 / 2 : ℝ) * (gCoeffDeriv g2 ((u + v) / 2) * ((‖du‖ ^ 2 + ‖dv‖ ^ 2) / 2)) * (u - v) +
      ⟪((gCoeff g2 g0 u + gCoeff g2 g0 v) / 2) • ((1 / 2 : ℝ) • (du + dv)), du - dv⟫_ℝ =
      (β * f0 h0 u + (1 / 2 : ℝ) * gCoeff g2 g0 u * ‖du‖ ^ 2) -
        (β * f0 h0 v + (1 / 2 : ℝ) * gCoeff g2 g0 v * ‖dv‖ ^ 2) := by
  have hf : β * f0Secant h0 u v * (u - v) = β * (f0 h0 u - f0 h0 v) := by
    calc
      β * f0Secant h0 u v * (u - v) = β * (f0Secant h0 u v * (u - v)) := by ring
      _ = β * (f0 h0 u - f0 h0 v) := by rw [f0Secant_mul_sub]
  rw [add_assoc, discrete_grad_energy_identity, hf]
  ring

/-- Pointwise quadratic identity for the difference equation of the Picard-type iterative solver. -/
theorem iterative_diff_quad_identity (g2 g0 φ φl φn : ℝ) (dφ dφl dφn : F) :
    (g2 / 4) * (φ * (‖dφl‖ ^ 2 + ‖dφn‖ ^ 2)) * (4 * φ) +
      (1 / 4 : ℝ) * ⟪(gCoeff g2 g0 φl + gCoeff g2 g0 φn) • dφ, 4 • dφ⟫_ℝ =
      g2 * φ ^ 2 * (‖dφl‖ ^ 2 + ‖dφn‖ ^ 2) + g2 * (φl ^ 2 + φn ^ 2) * ‖dφ‖ ^ 2 +
        2 * g0 * ‖dφ‖ ^ 2 := by
  have hnsmul : (4 : ℕ) • dφ = (4 : ℝ) • dφ := (ofNat_smul_eq_nsmul (R := ℝ) 4 dφ).symm
  rw [hnsmul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    gCoeff_def, gCoeff_def]
  ring

/-- Pointwise discrete energy-density difference expressed in terms of the numerical scheme's
secant and midpoint fluxes. -/
theorem energyDensity_sub_energyDensity_eq (h0 β g2 g0 lam u v : ℝ) (du dv : F) (σu σv : ℝ) :
    energyDensity h0 β g2 g0 lam u du σu - energyDensity h0 β g2 g0 lam v dv σv =
      β * f0Secant h0 u v * (u - v) +
        (1 / 2 : ℝ) * (gCoeffDeriv g2 ((u + v) / 2) * ((‖du‖ ^ 2 + ‖dv‖ ^ 2) / 2)) * (u - v) +
        ⟪((gCoeff g2 g0 u + gCoeff g2 g0 v) / 2) • ((1 / 2 : ℝ) • (du + dv)), du - dv⟫_ℝ +
        lam * ((σu + σv) / 2) * (σu - σv) := by
  rw [energyDensity_def, energyDensity_def, discrete_energy_increment_pointwise]
  ring

/-- Chain-rule derivative along a smooth path `s ↦ (φ s, gφ s)` for the bulk-plus-gradient energy
density `β f₀(φ) + (1 / 2) g(φ) ‖gφ‖²`. -/
theorem hasDerivAt_gradEnergy (h0 β g2 g0 : ℝ) {φ : ℝ → ℝ} {gφ : ℝ → F} {φ' : ℝ} {gφ' : F}
    {t : ℝ} (hφ : HasDerivAt φ φ' t) (hgφ : HasDerivAt gφ gφ' t) :
    HasDerivAt
      (fun s ↦ β * f0 h0 (φ s) + (1 / 2 : ℝ) * gCoeff g2 g0 (φ s) * ‖gφ s‖ ^ 2)
      ((β * f0Deriv h0 (φ t) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ t) * ‖gφ t‖ ^ 2) * φ' +
        ⟪gCoeff g2 g0 (φ t) • gφ t, gφ'⟫_ℝ) t := by
  have hf : HasDerivAt (fun s ↦ β * f0 h0 (φ s)) (β * (f0Deriv h0 (φ t) * φ')) t :=
    ((hasDerivAt_f0 h0 (φ t)).comp t hφ).const_mul β
  have hg : HasDerivAt (fun s ↦ gCoeff g2 g0 (φ s)) (gCoeffDeriv g2 (φ t) * φ') t :=
    (hasDerivAt_gCoeff g2 g0 (φ t)).comp t hφ
  have hnorm : HasDerivAt (fun s ↦ ‖gφ s‖ ^ 2) (2 * ⟪gφ t, gφ'⟫_ℝ) t := hgφ.norm_sq
  have hprod :
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * gCoeff g2 g0 (φ s) * ‖gφ s‖ ^ 2)
        ((1 / 2 : ℝ) * (gCoeffDeriv g2 (φ t) * φ' * ‖gφ t‖ ^ 2 +
          gCoeff g2 g0 (φ t) * (2 * ⟪gφ t, gφ'⟫_ℝ))) t := by
    simpa only [mul_assoc] using (hg.fun_mul hnorm).const_mul (1 / 2 : ℝ)
  convert hf.fun_add hprod using 1
  rw [real_inner_smul_left]
  ring

/-- Chain-rule derivative along a smooth path `s ↦ (φ s, gφ s, σ s)` for the full pointwise
energy density `energyDensity`. -/
theorem hasDerivAt_energyDensity (h0 β g2 g0 lam : ℝ) {φ : ℝ → ℝ} {gφ : ℝ → F} {σ : ℝ → ℝ}
    {φ' : ℝ} {gφ' : F} {σ' : ℝ} {t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hgφ : HasDerivAt gφ gφ' t) (hσ : HasDerivAt σ σ' t) :
    HasDerivAt
      (fun s ↦ energyDensity h0 β g2 g0 lam (φ s) (gφ s) (σ s))
      ((β * f0Deriv h0 (φ t) + (1 / 2 : ℝ) * gCoeffDeriv g2 (φ t) * ‖gφ t‖ ^ 2) * φ' +
        ⟪gCoeff g2 g0 (φ t) • gφ t, gφ'⟫_ℝ + lam * σ t * σ') t := by
  have hfun :
      (fun s ↦ energyDensity h0 β g2 g0 lam (φ s) (gφ s) (σ s)) =
        fun s ↦ (β * f0 h0 (φ s) + (1 / 2 : ℝ) * gCoeff g2 g0 (φ s) * ‖gφ s‖ ^ 2) +
          (lam / 2) * (σ s) ^ 2 := by
    ext s
    exact energyDensity_def h0 β g2 g0 lam (φ s) (gφ s) (σ s)
  rw [hfun]
  have hcurv : HasDerivAt (fun s ↦ (lam / 2) * (σ s) ^ 2) ((lam / 2) * (2 * σ t * σ')) t := by
    have hsq : HasDerivAt (fun s ↦ (σ s) ^ 2) (2 * σ t ^ 1 * σ') t := by
      simpa using hσ.fun_pow 2
    convert hsq.const_mul (lam / 2) using 1
    ring
  convert (hasDerivAt_gradEnergy h0 β g2 g0 hφ hgφ).fun_add hcurv using 1
  ring

end InnerProduct

/-! ### Concrete non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Active witness on `ℝ` showing `f0` attains its zero minima at `±1` while
remaining strictly positive at the microemulsion phase `0` when `0 < h0`. -/
theorem f0_min_and_pos_witness : f0 1 1 = 0 ∧ f0 1 (-1) = 0 ∧ 0 < f0 1 0 := by
  norm_num [f0_def]

/-- Sharpness witness showing `0 ≤ h0` cannot be omitted in `f0_nonneg`:
for `h0 = -2`, `f0` takes both negative and positive values. -/
theorem f0_neg_without_nonneg_witness : f0 (-2) 0 < 0 ∧ 0 < f0 (-2) 2 := by
  norm_num [f0_def]

/-- Sign-change witness for `gCoeff` when `g0 < 0`:
`gCoeff 1 (-4)` is negative at `0` and positive at `3`. -/
theorem gCoeff_sign_change_witness : gCoeff 1 (-4) 0 < 0 ∧ 0 < gCoeff 1 (-4) 3 := by
  norm_num [gCoeff_def]

/-- Active witness for `gCoeff_ge` at `g2 = 1`, `g0 = 1`. -/
theorem gCoeff_ge_witness : 0 < gCoeff 1 1 0 ∧ 1 ≤ gCoeff 1 1 2 := by
  norm_num [gCoeff_def]

/-- Active witness on the nontrivial real inner product space `ℝ` showing
`energyDensity_nonneg` is non-vacuous and separates `0` from strictly positive
energy states. -/
theorem energyDensity_zero_and_pos_witness :
    energyDensity (F := ℝ) 1 1 1 1 1 1 0 0 = 0 ∧
      0 < energyDensity (F := ℝ) 1 1 1 1 1 0 1 1 := by
  norm_num [energyDensity_def, f0_def, gCoeff_def]

/-- Sharpness witness on `ℝ` showing `0 ≤ g0` is necessary for pointwise nonnegativity of
`energyDensity`: when `g0 = -4`, `energyDensity` can be strictly negative. -/
theorem energyDensity_neg_without_g0_nonneg_witness :
    energyDensity (F := ℝ) 1 1 1 (-4) 1 0 1 0 < 0 := by
  norm_num [energyDensity_def, f0_def, gCoeff_def]

end Witnesses

end Papers.arxiv_2503_23516
