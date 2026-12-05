module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly Shen, Simon Levin, Denis D.
   Patterson, "Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and
   timescale separation", arXiv:2505.01149 (v1), https://arxiv.org/abs/2505.01149v1, DOI:
   https://doi.org/10.1007/s00285-026-02363-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2505_01149.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Equilibrium Burning Cover Curve, Series Expansions, and Bifurcation Asymptotics

This module formalizes the equilibrium burning-cover curve `\overline{B}(F)`, its quadratic root
selection, asymptotic Taylor expansions near `F = 0` and `F = 1`, the transcritical branch-point
expansion `\eqref{eqn:BP}`, and the linear `\mu`-bifurcation regimes and elbow point `F^*`
(`arXiv:2505.01149v1`, Section 3.1.2, Appendix B `\label{secA2}`, and Appendix D
`\label{sec:mu_lines}`).

## Main declarations

* `equilibriumGFromB`, `burnQuadC0`, `burnQuadC1`, `burnQuadC2`,
  `ashAndBurnElimination_eq_zero_iff`: reduction of the `A` and `B` steady-state equations of
  `mfField4` on the simplex `F + G + B + A = 1` to the quadratic `c_0 + c_1 B + c_2 B^2 = 0`.
* `burnDiscriminant`, `burnBranchRoot`, `burnBranchRoot_solves_quad`, `burnBranchRoot_nonneg`,
  `burnBranchRoot_unique_pos`, `burnBranchRoot_c0_zero`: positive-branch root selection for
  `\overline{B}(F)`.
* `d0Coeff`, `d0SecondOrder`, `d1Zero`, `d1Exact`, `d2Zero`, `d0Tilde`, `d1Tilde`,
  `burnBranchRoot_isBigO_g0_cubed`, `burnBranchRoot_isBigO_f0_sq_at_one`,
  `hasDerivAt_burnBranchRoot_F_origin`, `hasDerivAt_burnBranchDerivAtZero_f0`,
  `hasDerivAt_burnBranchDerivAtZero_g0`, `d1Exact_eq_firstOrder_deriv_at_zero`,
  `hasDerivAt_burnBranchRoot_F_at_one`, `hasDerivAt_burnBranchDerivAtOne_f1`,
  `hasDerivAt_burnBranchDerivAtOne_g1`, `d1Tilde_eq_firstOrder_deriv_at_one`,
  `hasDerivAt_burnBranchDerivBelow_zero`, `hasDerivAt_deriv_burnBranchRoot_zero`: Taylor
  coefficients, `\mathcal{O}(g_0^3)` transcritical expansion `\eqref{eqn:BP}`, exact partial
  derivatives at `F = 0` and `F = 1`, and exact second derivative at `F = 0`.
* `elbowForestF`, `burnBranchDerivBelow`, `hasDerivAt_burnBranchRoot_zero_lt_elbow`,
  `hasDerivAt_burnBranchRoot_zero_gt_elbow`, `lowerLinearRegime_forest_formula`,
  `upperLinearRegime_forest_formula`: zero-baseline elbow `F^* = (\beta_G - q)/(\beta_G - \beta_F)`,
  piecewise derivatives of `\overline{B}(F)`, and exact linear `\mu`-regime intercepts and slopes.

## Source correspondence

* `arxiv_plain_version.tex` (`arXiv:2505.01149v1`):
  - Section 3.1.2 (Eq. `\eqref{eqn:BP}`, lines 521-525): `burnBranchRoot_isBigO_g0_cubed`.
  - Appendix B (`\label{secA2}`, lines 705-762): `equilibriumGFromB`, `burnQuadC0`, `burnQuadC1`,
    `burnQuadC2`, `ashAndBurnElimination_eq_zero_iff`, `burnBranchRoot`, `d0Coeff`, `d1Zero`,
    `d1Exact`, `d2Zero`, `d0Tilde`, `d1Tilde`, `hasDerivAt_burnBranchDerivAtOne_f1`,
    `hasDerivAt_burnBranchDerivAtOne_g1`, `hasDerivAt_deriv_burnBranchRoot_zero`.
  - Appendix D (`\label{sec:mu_lines}`, lines 815-848): `elbowForestF`, `burnBranchDerivBelow`,
    `hasDerivAt_burnBranchRoot_zero_lt_elbow`, `hasDerivAt_burnBranchRoot_zero_gt_elbow`,
    `lowerLinearRegime_forest_formula`, `upperLinearRegime_forest_formula`.

## Formalization Notes

* Appendix B (line 735) prints the `g_0` coefficient in `d_1` as
  `(q - \beta_F)(\beta_F - \beta_G) / (q - \beta_G)^3`; the exact mixed partial derivative
  `\partial_{g_0}\partial_F \overline{B}|_0` is `(q - \beta_F) / (\beta_G - q)^2` (see
  `hasDerivAt_burnBranchDerivAtZero_g0`).
* Appendix B (lines 730, 737) prints `d_2 F^3` instead of `d_2 F^2` and prints `(q + \varphi)`
  instead of `(q + \gamma)` in the numerator of `d_2`; the exact zeroth-order coefficient
  `\frac{1}{2}\overline{B}''(0)|_{g_0=f_0=0}` is `q \varphi ((\beta_F - \beta_G)(q + \gamma) +
  (q - \beta_G)\varphi) / (\beta_G (q + \gamma)^3)` (see `d2Zero`,
  `hasDerivAt_deriv_burnBranchRoot_zero`).
* Appendix D (line 826) writes the slope of the lower linear `\mu`-regime without the `\varphi`
  terms and minus sign in the denominator; the exact slope is `-1 / (\varphi + (\varphi + \beta_F)
  d_1)` (see `lowerLinearRegime_forest_formula`).
* Appendix D (line 838) prints the elbow point as `F^* = (q - \beta_G) / (\beta_G - \beta_F)`,
  which is negative for `\beta_G > q > \beta_F`; the zero of `c_1(F)` at `g_0 = 0` is
  `F^* = (\beta_G - q) / (\beta_G - \beta_F)` (see `elbowForestF`).
* Appendix D (line 844) omits the factor `F` in the final numerator term `q \beta_F (\gamma + 2 F
  \varphi)` of `\overline{B}'(F)` for `F < F^*` (see `burnBranchDerivBelow`).
-/

public section

namespace Papers.arxiv_2505_01149

open Asymptotics Filter Metric Set Topology

/-! ### 1. Equilibrium Burning Cover Curve `\overline{B}(F)` (Appendix B) -/

/-- Equilibrium grass cover `\overline{G}(F, B) = 1 - F - ((\gamma + \varphi F + q) /
(\gamma + \varphi F)) B` obtained by eliminating `\overline{A}` from `\dot{A} = 0` and
`F + G + B + A = 1`. -/
noncomputable def equilibriumGFromB (φ γ q F B : ℝ) : ℝ :=
  1 - F - ((γ + φ * F + q) / (γ + φ * F)) * B

theorem equilibriumGFromB_def (φ γ q F B : ℝ) :
    equilibriumGFromB φ γ q F B = 1 - F - ((γ + φ * F + q) / (γ + φ * F)) * B := by rfl

@[simp] theorem equilibriumGFromB_apply (φ γ q F B : ℝ) :
    equilibriumGFromB φ γ q F B = 1 - F - ((γ + φ * F + q) / (γ + φ * F)) * B := by rfl

/-- Constant coefficient `c_0(F) = g_0 (1 - F) + f_0 F` in the equilibrium burning quadratic. -/
def burnQuadC0 (g₀ f₀ F : ℝ) : ℝ :=
  g₀ * (1 - F) + f₀ * F

theorem burnQuadC0_def (g₀ f₀ F : ℝ) :
    burnQuadC0 g₀ f₀ F = g₀ * (1 - F) + f₀ * F := by rfl

@[simp] theorem burnQuadC0_apply (g₀ f₀ F : ℝ) :
    burnQuadC0 g₀ f₀ F = g₀ * (1 - F) + f₀ * F := by rfl

/-- Linear coefficient `c_1(F)` in the equilibrium burning quadratic
`c_0(F) + c_1(F) B + c_2(F) B^2 = 0`. -/
noncomputable def burnQuadC1 (βF βG q γ φ g₀ F : ℝ) : ℝ :=
  βG * (1 - F) - g₀ * ((γ + φ * F + q) / (γ + φ * F)) + βF * F - q

theorem burnQuadC1_def (βF βG q γ φ g₀ F : ℝ) :
    burnQuadC1 βF βG q γ φ g₀ F =
      βG * (1 - F) - g₀ * ((γ + φ * F + q) / (γ + φ * F)) + βF * F - q := by rfl

@[simp] theorem burnQuadC1_apply (βF βG q γ φ g₀ F : ℝ) :
    burnQuadC1 βF βG q γ φ g₀ F =
      βG * (1 - F) - g₀ * ((γ + φ * F + q) / (γ + φ * F)) + βF * F - q := by rfl

/-- Quadratic coefficient `c_2(F) = -\beta_G (\gamma + \varphi F + q) / (\gamma + \varphi F)` in
the equilibrium burning quadratic. -/
noncomputable def burnQuadC2 (βG q γ φ F : ℝ) : ℝ :=
  -βG * ((γ + φ * F + q) / (γ + φ * F))

theorem burnQuadC2_def (βG q γ φ F : ℝ) :
    burnQuadC2 βG q γ φ F = -βG * ((γ + φ * F + q) / (γ + φ * F)) := by rfl

@[simp] theorem burnQuadC2_apply (βG q γ φ F : ℝ) :
    burnQuadC2 βG q γ φ F = -βG * ((γ + φ * F + q) / (γ + φ * F)) := by rfl

/-- Under positive grass flammability `\beta_G > 0`, recovery rate `\gamma + \varphi F > 0`, and
fire extinction rate `q > 0`, the quadratic leading coefficient `c_2(F)` is strictly negative. -/
theorem burnQuadC2_neg {βG q γ φ F : ℝ} (hβG : 0 < βG) (hden : 0 < γ + φ * F) (hq : 0 < q) :
    burnQuadC2 βG q γ φ F < 0 := by
  rw [burnQuadC2_apply]
  have hfrac : 0 < (γ + φ * F + q) / (γ + φ * F) := div_pos (by linarith) hden
  nlinarith

theorem burnQuadC2_ne_zero {βG q γ φ F : ℝ} (hβG : 0 < βG) (hden : 0 < γ + φ * F) (hq : 0 < q) :
    burnQuadC2 βG q γ φ F ≠ 0 :=
  (burnQuadC2_neg hβG hden hq).ne

/-- Exact elimination of `(G, A)` from `\dot{B} = 0` and `\dot{A} = 0` in `mfField4` along the
simplex `x_0 + x_1 + x_2 + x_3 = 1` with constant flammability functions `g_0, f_0` and
`\varphi_G = \varphi_A = \varphi`. -/
theorem ashAndBurnElimination_eq_zero_iff
    {φ βF βG μ q γ g₀ f₀ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hsum : x 0 + x 1 + x 2 + x 3 = 1) (hden : γ + φ * x 0 ≠ 0) :
    (mfField4 φ φ βF βG μ q γ (fun _ ↦ g₀) (fun _ ↦ f₀) x 2 = 0 ∧
      mfField4 φ φ βF βG μ q γ (fun _ ↦ g₀) (fun _ ↦ f₀) x 3 = 0) ↔
    (x 1 = equilibriumGFromB φ γ q (x 0) (x 2) ∧
      x 3 = (q / (γ + φ * x 0)) * x 2 ∧
      burnQuadC0 g₀ f₀ (x 0) + burnQuadC1 βF βG q γ φ g₀ (x 0) * x 2 +
        burnQuadC2 βG q γ φ (x 0) * x 2 ^ 2 = 0) := by
  rw [mfField4_two, mfField4_three, equilibriumGFromB_apply, burnQuadC0_apply, burnQuadC1_apply,
    burnQuadC2_apply]
  have hA_iff : q * x 2 - γ * x 3 - φ * x 0 * x 3 = 0 ↔ x 3 = (q / (γ + φ * x 0)) * x 2 := by
    constructor
    · intro h
      have h1 : (γ + φ * x 0) * x 3 = q * x 2 := by linarith
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      linarith
    · intro h
      rw [h]
      field_simp [hden]
      ring
  constructor
  · rintro ⟨hB, hA⟩
    have hx3 := hA_iff.mp hA
    have hx1 : x 1 = 1 - x 0 - ((γ + φ * x 0 + q) / (γ + φ * x 0)) * x 2 := by
      rw [hx3] at hsum
      have h2 : x 1 = 1 - x 0 - x 2 - (q / (γ + φ * x 0)) * x 2 := by linarith
      have hfrac : ((γ + φ * x 0 + q) / (γ + φ * x 0)) * x 2 =
          x 2 + (q / (γ + φ * x 0)) * x 2 := by
        field_simp [hden]
      linarith
    refine ⟨hx1, hx3, ?_⟩
    rw [hx1] at hB
    linear_combination hB
  · rintro ⟨hx1, hx3, hQ⟩
    refine ⟨?_, hA_iff.mpr hx3⟩
    rw [hx1]
    linear_combination hQ

/-- Discriminant `\Delta(F) = c_1(F)^2 - 4 c_0(F) c_2(F)` of the equilibrium burning quadratic. -/
noncomputable def burnDiscriminant (βF βG q γ φ g₀ f₀ F : ℝ) : ℝ :=
  burnQuadC1 βF βG q γ φ g₀ F ^ 2 - 4 * burnQuadC0 g₀ f₀ F * burnQuadC2 βG q γ φ F

theorem burnDiscriminant_def (βF βG q γ φ g₀ f₀ F : ℝ) :
    burnDiscriminant βF βG q γ φ g₀ f₀ F =
      burnQuadC1 βF βG q γ φ g₀ F ^ 2 - 4 * burnQuadC0 g₀ f₀ F * burnQuadC2 βG q γ φ F := by rfl

@[simp] theorem burnDiscriminant_apply (βF βG q γ φ g₀ f₀ F : ℝ) :
    burnDiscriminant βF βG q γ φ g₀ f₀ F =
      burnQuadC1 βF βG q γ φ g₀ F ^ 2 - 4 * burnQuadC0 g₀ f₀ F * burnQuadC2 βG q γ φ F := by rfl

/-- Nonnegativity of `burnDiscriminant` when `c_0(F) \ge 0` and `c_2(F) < 0`. -/
theorem burnDiscriminant_nonneg {βF βG q γ φ g₀ f₀ F : ℝ}
    (hβG : 0 < βG) (hden : 0 < γ + φ * F) (hq : 0 < q) (hc0 : 0 ≤ burnQuadC0 g₀ f₀ F) :
    0 ≤ burnDiscriminant βF βG q γ φ g₀ f₀ F := by
  rw [burnDiscriminant_apply]
  have hc2 : burnQuadC2 βG q γ φ F < 0 := burnQuadC2_neg hβG hden hq
  have hsq : 0 ≤ burnQuadC1 βF βG q γ φ g₀ F ^ 2 := sq_nonneg _
  nlinarith

/-- Strict positivity of `burnDiscriminant` when `c_0(F) > 0` and `c_2(F) < 0`. -/
theorem burnDiscriminant_pos {βF βG q γ φ g₀ f₀ F : ℝ}
    (hβG : 0 < βG) (hden : 0 < γ + φ * F) (hq : 0 < q) (hc0 : 0 < burnQuadC0 g₀ f₀ F) :
    0 < burnDiscriminant βF βG q γ φ g₀ f₀ F := by
  rw [burnDiscriminant_apply]
  have hc2 : burnQuadC2 βG q γ φ F < 0 := burnQuadC2_neg hβG hden hq
  have hsq : 0 ≤ burnQuadC1 βF βG q γ φ g₀ F ^ 2 := sq_nonneg _
  nlinarith

/-- Ecologically selected quadratic root `\overline{B}(F) = (-c_1(F) - \sqrt{\Delta(F)}) /
(2 c_2(F))` of `c_0(F) + c_1(F) B + c_2(F) B^2 = 0`. -/
noncomputable def burnBranchRoot (βF βG q γ φ g₀ f₀ F : ℝ) : ℝ :=
  (-burnQuadC1 βF βG q γ φ g₀ F - Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ F)) /
    (2 * burnQuadC2 βG q γ φ F)

theorem burnBranchRoot_def (βF βG q γ φ g₀ f₀ F : ℝ) :
    burnBranchRoot βF βG q γ φ g₀ f₀ F =
      (-burnQuadC1 βF βG q γ φ g₀ F - Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ F)) /
        (2 * burnQuadC2 βG q γ φ F) := by rfl

@[simp] theorem burnBranchRoot_apply (βF βG q γ φ g₀ f₀ F : ℝ) :
    burnBranchRoot βF βG q γ φ g₀ f₀ F =
      (-burnQuadC1 βF βG q γ φ g₀ F - Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ F)) /
        (2 * burnQuadC2 βG q γ φ F) := by rfl

/-- `burnBranchRoot` solves the equilibrium burning quadratic whenever the discriminant is
nonnegative and `c_2 \ne 0`. -/
theorem burnBranchRoot_solves_quad {βF βG q γ φ g₀ f₀ F : ℝ}
    (hdisc : 0 ≤ burnDiscriminant βF βG q γ φ g₀ f₀ F)
    (hc2 : burnQuadC2 βG q γ φ F ≠ 0) :
    let B := burnBranchRoot βF βG q γ φ g₀ f₀ F
    burnQuadC0 g₀ f₀ F + burnQuadC1 βF βG q γ φ g₀ F * B +
      burnQuadC2 βG q γ φ F * B ^ 2 = 0 := by
  dsimp only
  rw [burnBranchRoot_apply]
  set c0 := burnQuadC0 g₀ f₀ F
  set c1 := burnQuadC1 βF βG q γ φ g₀ F
  set c2 := burnQuadC2 βG q γ φ F
  set s := Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ F)
  have hsq : s ^ 2 = c1 ^ 2 - 4 * c0 * c2 := by
    dsimp [s]
    rw [Real.sq_sqrt hdisc, burnDiscriminant_apply]
  calc c0 + c1 * ((-c1 - s) / (2 * c2)) + c2 * ((-c1 - s) / (2 * c2)) ^ 2
      = (4 * c0 * c2 - c1 ^ 2 + s ^ 2) / (4 * c2) := by field_simp [hc2]; ring
    _ = 0 := by rw [hsq]; ring

/-- Nonnegativity `0 \le \overline{B}(F)` whenever `c_0(F) \ge 0` and `c_2(F) < 0`. -/
theorem burnBranchRoot_nonneg {βF βG q γ φ g₀ f₀ F : ℝ}
    (hβG : 0 < βG) (hden : 0 < γ + φ * F) (hq : 0 < q) (hc0 : 0 ≤ burnQuadC0 g₀ f₀ F) :
    0 ≤ burnBranchRoot βF βG q γ φ g₀ f₀ F := by
  rw [burnBranchRoot_apply]
  have hc2 : burnQuadC2 βG q γ φ F < 0 := burnQuadC2_neg hβG hden hq
  have hle : burnQuadC1 βF βG q γ φ g₀ F ^ 2 ≤ burnDiscriminant βF βG q γ φ g₀ f₀ F := by
    rw [burnDiscriminant_apply]
    nlinarith
  have habs : |burnQuadC1 βF βG q γ φ g₀ F| ≤
      Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ F) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle
  have hnum : -burnQuadC1 βF βG q γ φ g₀ F -
      Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ F) ≤ 0 := by
    have h1 := neg_le_abs (burnQuadC1 βF βG q γ φ g₀ F)
    linarith
  rw [← neg_div_neg_eq]
  exact div_nonneg (by linarith) (by linarith)

/-- Strict positivity `0 < \overline{B}(F)` when `c_0(F) > 0` and `c_2(F) < 0`. -/
theorem burnBranchRoot_pos_of_c0_pos {βF βG q γ φ g₀ f₀ F : ℝ}
    (hβG : 0 < βG) (hden : 0 < γ + φ * F) (hq : 0 < q) (hc0 : 0 < burnQuadC0 g₀ f₀ F) :
    0 < burnBranchRoot βF βG q γ φ g₀ f₀ F := by
  rw [burnBranchRoot_apply]
  have hc2 : burnQuadC2 βG q γ φ F < 0 := burnQuadC2_neg hβG hden hq
  have hlt : burnQuadC1 βF βG q γ φ g₀ F ^ 2 < burnDiscriminant βF βG q γ φ g₀ f₀ F := by
    rw [burnDiscriminant_apply]
    nlinarith
  have habs : |burnQuadC1 βF βG q γ φ g₀ F| <
      Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ F) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hnum : -burnQuadC1 βF βG q γ φ g₀ F -
      Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ F) < 0 := by
    have h1 := neg_le_abs (burnQuadC1 βF βG q γ φ g₀ F)
    linarith
  exact div_pos_of_neg_of_neg hnum (by linarith)

/-- When `c_0(F) > 0` and `c_2(F) < 0`, `burnBranchRoot` is the unique nonnegative root of
`c_0(F) + c_1(F) B + c_2(F) B^2 = 0`. -/
theorem burnBranchRoot_unique_pos {βF βG q γ φ g₀ f₀ F B : ℝ}
    (hβG : 0 < βG) (hden : 0 < γ + φ * F) (hq : 0 < q)
    (hc0 : 0 < burnQuadC0 g₀ f₀ F) (hB : 0 ≤ B)
    (hquad : burnQuadC0 g₀ f₀ F + burnQuadC1 βF βG q γ φ g₀ F * B +
      burnQuadC2 βG q γ φ F * B ^ 2 = 0) :
    B = burnBranchRoot βF βG q γ φ g₀ f₀ F := by
  rw [burnBranchRoot_apply]
  have hc2 : burnQuadC2 βG q γ φ F < 0 := burnQuadC2_neg hβG hden hq
  have hdisc : 0 ≤ burnDiscriminant βF βG q γ φ g₀ f₀ F :=
    burnDiscriminant_nonneg hβG hden hq hc0.le
  set c0 := burnQuadC0 g₀ f₀ F
  set c1 := burnQuadC1 βF βG q γ φ g₀ F
  set c2 := burnQuadC2 βG q γ φ F
  set s := Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ F)
  have hsq : (2 * c2 * B + c1) ^ 2 = s ^ 2 := by
    dsimp [s]
    rw [Real.sq_sqrt hdisc, burnDiscriminant_apply]
    linear_combination 4 * c2 * hquad
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hplus | hminus
  · exfalso
    have hlt : c1 ^ 2 < burnDiscriminant βF βG q γ φ g₀ f₀ F := by
      rw [burnDiscriminant_apply]
      nlinarith
    have habs : |c1| < s := by
      dsimp [s]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    have h1 : c1 ≤ |c1| := le_abs_self c1
    have hpos : 0 < s - c1 := by linarith
    have hneg : 2 * c2 * B ≤ 0 := by nlinarith
    linarith
  · have h2c2 : 2 * c2 ≠ 0 := by linarith
    rw [eq_div_iff h2c2]
    linarith

/-- In the zero-ignition limit `c_0(F) = 0`, `burnBranchRoot` reduces to `-c_1(F) / c_2(F)` when
`c_1(F) > 0` and `0` when `c_1(F) \le 0`. -/
theorem burnBranchRoot_c0_zero {βF βG q γ φ g₀ f₀ F : ℝ}
    (hβG : 0 < βG) (hden : 0 < γ + φ * F) (hq : 0 < q) (hc0 : burnQuadC0 g₀ f₀ F = 0) :
    burnBranchRoot βF βG q γ φ g₀ f₀ F =
      if 0 < burnQuadC1 βF βG q γ φ g₀ F then
        -burnQuadC1 βF βG q γ φ g₀ F / burnQuadC2 βG q γ φ F
      else 0 := by
  rw [burnBranchRoot_apply, burnDiscriminant_apply, hc0]
  have hc2 : burnQuadC2 βG q γ φ F ≠ 0 := burnQuadC2_ne_zero hβG hden hq
  set c1 := burnQuadC1 βF βG q γ φ g₀ F
  set c2 := burnQuadC2 βG q γ φ F
  have hsqrt : Real.sqrt (c1 ^ 2 - 4 * 0 * c2) = |c1| := by
    rw [mul_zero, zero_mul, sub_zero, Real.sqrt_sq_eq_abs]
  rw [hsqrt]
  split_ifs with hc1
  · rw [abs_of_pos hc1]
    field_simp [hc2]
    ring
  · rw [abs_of_nonpos (le_of_not_gt hc1)]
    ring

/-! ### 2. Series Expansions and Transcritical Expansion `\eqref{eqn:BP}` -/

/-- First-order expansion `d_0` of `\overline{B}(0)` in `g_0` (Appendix B, line 734). -/
noncomputable def d0Coeff (βG q γ g₀ : ℝ) : ℝ :=
  (βG - q) * γ / (βG * (q + γ)) + (q / (βG * (βG - q))) * g₀

theorem d0Coeff_def (βG q γ g₀ : ℝ) :
    d0Coeff βG q γ g₀ = (βG - q) * γ / (βG * (q + γ)) + (q / (βG * (βG - q))) * g₀ := by rfl

@[simp] theorem d0Coeff_apply (βG q γ g₀ : ℝ) :
    d0Coeff βG q γ g₀ = (βG - q) * γ / (βG * (q + γ)) + (q / (βG * (βG - q))) * g₀ := by rfl

/-- Second-order coefficient `q (q + \gamma) / ((q - \beta_G)^3 \gamma)` in `g_0^2` appearing in
Eq. `\eqref{eqn:BP}` (line 523). -/
noncomputable def d0SecondOrder (βG q γ : ℝ) : ℝ :=
  q * (q + γ) / ((q - βG) ^ 3 * γ)

theorem d0SecondOrder_def (βG q γ : ℝ) :
    d0SecondOrder βG q γ = q * (q + γ) / ((q - βG) ^ 3 * γ) := by rfl

@[simp] theorem d0SecondOrder_apply (βG q γ : ℝ) :
    d0SecondOrder βG q γ = q * (q + γ) / ((q - βG) ^ 3 * γ) := by rfl

/-- Leading-order derivative `\overline{B}'(0)` at `(g_0, f_0) = (0, 0)` (Appendix B, line 735).
-/
noncomputable def d1Zero (βF βG q γ φ : ℝ) : ℝ :=
  ((βF - βG) * γ * (q + γ) + q * (βG - q) * φ) / (βG * (q + γ) ^ 2)

theorem d1Zero_def (βF βG q γ φ : ℝ) :
    d1Zero βF βG q γ φ =
      ((βF - βG) * γ * (q + γ) + q * (βG - q) * φ) / (βG * (q + γ) ^ 2) := by rfl

@[simp] theorem d1Zero_apply (βF βG q γ φ : ℝ) :
    d1Zero βF βG q γ φ =
      ((βF - βG) * γ * (q + γ) + q * (βG - q) * φ) / (βG * (q + γ) ^ 2) := by rfl

/-- Exact first-order expansion of `\overline{B}'(0)` in `(g_0, f_0)`, correcting the `g_0`
coefficient `(q - \beta_F)/(\beta_G - q)^2` in Appendix B (line 735). -/
noncomputable def d1Exact (βF βG q γ φ g₀ f₀ : ℝ) : ℝ :=
  d1Zero βF βG q γ φ + (1 / (βG - q)) * f₀ + ((q - βF) / (βG - q) ^ 2) * g₀

theorem d1Exact_def (βF βG q γ φ g₀ f₀ : ℝ) :
    d1Exact βF βG q γ φ g₀ f₀ =
      d1Zero βF βG q γ φ + (1 / (βG - q)) * f₀ + ((q - βF) / (βG - q) ^ 2) * g₀ := by rfl

@[simp] theorem d1Exact_apply (βF βG q γ φ g₀ f₀ : ℝ) :
    d1Exact βF βG q γ φ g₀ f₀ =
      d1Zero βF βG q γ φ + (1 / (βG - q)) * f₀ + ((q - βF) / (βG - q) ^ 2) * g₀ := by rfl

/-- Leading-order quadratic Taylor coefficient `d_2 = \frac{1}{2} \overline{B}''(0)` at
`(g_0, f_0) = (0, 0)`, correcting the `(q + \varphi)` factor to `(q + \gamma)` in Appendix B
(line 737). -/
noncomputable def d2Zero (βF βG q γ φ : ℝ) : ℝ :=
  q * φ * ((βF - βG) * (q + γ) + (q - βG) * φ) / (βG * (q + γ) ^ 3)

theorem d2Zero_def (βF βG q γ φ : ℝ) :
    d2Zero βF βG q γ φ =
      q * φ * ((βF - βG) * (q + γ) + (q - βG) * φ) / (βG * (q + γ) ^ 3) := by rfl

@[simp] theorem d2Zero_apply (βF βG q γ φ : ℝ) :
    d2Zero βF βG q γ φ =
      q * φ * ((βF - βG) * (q + γ) + (q - βG) * φ) / (βG * (q + γ) ^ 3) := by rfl

/-- Zeroth-order coefficient `\tilde{d}_0 = f_1 / (q - \beta_F)` of `\overline{B}(1)` near `F = 1`
(Appendix B, line 760). -/
noncomputable def d0Tilde (βF q f₁ : ℝ) : ℝ :=
  f₁ / (q - βF)

theorem d0Tilde_def (βF q f₁ : ℝ) :
    d0Tilde βF q f₁ = f₁ / (q - βF) := by rfl

@[simp] theorem d0Tilde_apply (βF q f₁ : ℝ) :
    d0Tilde βF q f₁ = f₁ / (q - βF) := by rfl

/-- First-order slope `\tilde{d}_1` of `\overline{B}(F)` at `F = 1` in `(g_1, f_1)` (Appendix B,
line 761). -/
noncomputable def d1Tilde (βF βG q g₁ f₁ : ℝ) : ℝ :=
  ((q - βG) / (q - βF) ^ 2) * f₁ + (1 / (βF - q)) * g₁

theorem d1Tilde_def (βF βG q g₁ f₁ : ℝ) :
    d1Tilde βF βG q g₁ f₁ = ((q - βG) / (q - βF) ^ 2) * f₁ + (1 / (βF - q)) * g₁ := by rfl

@[simp] theorem d1Tilde_apply (βF βG q g₁ f₁ : ℝ) :
    d1Tilde βF βG q g₁ f₁ = ((q - βG) / (q - βF) ^ 2) * f₁ + (1 / (βF - q)) * g₁ := by rfl

/-- At `(F, g_0, f_0) = (0, 0, 0)` with `\beta_G > q > 0` and `\gamma > 0`, `\overline{B}(0) =
(\beta_G - q)\gamma / (\beta_G (q + \gamma))`. -/
theorem burnBranchRoot_zero_at_origin {βF βG q γ φ : ℝ}
    (hβG : q < βG) (hq : 0 < q) (hγ : 0 < γ) :
    burnBranchRoot βF βG q γ φ 0 0 0 = d0Coeff βG q γ 0 := by
  have hden : 0 < γ + φ * 0 := by linarith
  have hβG_pos : 0 < βG := by linarith
  have hc0 : burnQuadC0 0 0 0 = 0 := by rw [burnQuadC0_apply]; ring
  rw [burnBranchRoot_c0_zero hβG_pos hden hq hc0]
  have hc1 : 0 < burnQuadC1 βF βG q γ φ 0 0 := by
    rw [burnQuadC1_apply]
    linarith
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h, burnQuadC1_apply, burnQuadC2_apply, d0Coeff_apply]
  have hqγ : q + γ ≠ 0 := by linarith
  have hγq : γ + q ≠ 0 := by linarith
  field_simp [hβG_pos.ne', hγ.ne', hqγ, hγq]
  ring

/-- Eq. `\eqref{eqn:BP}` (line 523): at `F = 0` and `f_0 = 0`, `\overline{B}(0)` admits the
second-order Taylor expansion `d_0(g_0) + \frac{q(q+\gamma)}{(q-\beta_G)^3\gamma} g_0^2 +
\mathcal{O}(g_0^3)` as `g_0 \to 0`. -/
theorem burnBranchRoot_isBigO_g0_cubed {βF βG q γ φ : ℝ}
    (hβG : q < βG) (hq : 0 < q) (hγ : 0 < γ) :
    (fun g₀ ↦ burnBranchRoot βF βG q γ φ g₀ 0 0 -
      (d0Coeff βG q γ g₀ + d0SecondOrder βG q γ * g₀ ^ 2))
    =O[𝓝 0] fun g₀ ↦ g₀ ^ 3 := by
  have hβG_pos : 0 < βG := by linarith
  have hqγ : q + γ ≠ 0 := by linarith
  have hsub : βG - q ≠ 0 := by linarith
  have hsub' : q - βG ≠ 0 := by linarith
  let P : ℝ → ℝ := fun g₀ ↦ d0Coeff βG q γ g₀ + d0SecondOrder βG q γ * g₀ ^ 2
  let Q : ℝ → ℝ := fun g₀ ↦
    -((q + γ) / γ) * d0SecondOrder βG q γ +
      burnQuadC2 βG q γ φ 0 *
        (2 * (q / (βG * (βG - q))) * d0SecondOrder βG q γ +
          d0SecondOrder βG q γ ^ 2 * g₀)
  have hpoly : ∀ g₀ : ℝ,
      burnQuadC0 g₀ 0 0 + burnQuadC1 βF βG q γ φ g₀ 0 * P g₀ +
        burnQuadC2 βG q γ φ 0 * P g₀ ^ 2 = g₀ ^ 3 * Q g₀ := by
    intro g₀
    dsimp [P, Q]
    rw [burnQuadC0_apply, burnQuadC1_apply, burnQuadC2_apply, d0Coeff_apply, d0SecondOrder_apply]
    field_simp [hβG_pos.ne', hγ.ne', hqγ, hsub, hsub']
    ring
  have hden0 : 0 < γ + φ * 0 := by linarith
  have hcont_c1 : Continuous (fun g₀ ↦ burnQuadC1 βF βG q γ φ g₀ 0) := by
    simp only [burnQuadC1_apply]
    fun_prop
  have hcont_disc : Continuous (fun g₀ ↦ burnDiscriminant βF βG q γ φ g₀ 0 0) := by
    simp only [burnDiscriminant_apply, burnQuadC0_apply, burnQuadC1_apply, burnQuadC2_apply]
    fun_prop
  have hcont_B : Continuous (fun g₀ ↦ burnBranchRoot βF βG q γ φ g₀ 0 0) := by
    simp only [burnBranchRoot_apply]
    exact (hcont_c1.neg.sub hcont_disc.sqrt).div_const _
  have hcont_P : Continuous P := by
    dsimp [P]
    simp only [d0Coeff_apply, d0SecondOrder_apply]
    fun_prop
  let D : ℝ → ℝ := fun g₀ ↦
    burnQuadC1 βF βG q γ φ g₀ 0 +
      burnQuadC2 βG q γ φ 0 * (burnBranchRoot βF βG q γ φ g₀ 0 0 + P g₀)
  have hcont_D : Continuous D :=
    hcont_c1.add (continuous_const.mul (hcont_B.add hcont_P))
  have hD0 : D 0 = -(βG - q) := by
    dsimp [D, P]
    rw [burnBranchRoot_zero_at_origin hβG hq hγ, d0Coeff_apply, burnQuadC1_apply, burnQuadC2_apply]
    field_simp [hβG_pos.ne', hγ.ne', hqγ]
    ring
  have hD_ev : ∀ᶠ g₀ in 𝓝 (0 : ℝ), (βG - q) / 2 ≤ |D g₀| := by
    have hcont_abs : Continuous (fun g₀ ↦ |D g₀|) := hcont_D.abs
    have hval : (βG - q) / 2 < |D 0| := by
      rw [hD0, abs_neg, abs_of_pos (by linarith)]
      linarith
    have hmem : {g₀ : ℝ | (βG - q) / 2 < |D g₀|} ∈ 𝓝 (0 : ℝ) :=
      (hcont_abs.isOpen_preimage _ isOpen_Ioi).mem_nhds hval
    exact Filter.Eventually.mono hmem fun _ hx ↦ le_of_lt hx
  have hdisc_ev : ∀ᶠ g₀ in 𝓝 (0 : ℝ), 0 ≤ burnDiscriminant βF βG q γ φ g₀ 0 0 := by
    have hval : 0 < burnDiscriminant βF βG q γ φ 0 0 0 := by
      rw [burnDiscriminant_apply, burnQuadC0_apply, burnQuadC1_apply]
      nlinarith
    have hmem : {g₀ : ℝ | 0 < burnDiscriminant βF βG q γ φ g₀ 0 0} ∈ 𝓝 (0 : ℝ) :=
      (hcont_disc.isOpen_preimage _ isOpen_Ioi).mem_nhds hval
    exact Filter.Eventually.mono hmem fun _ hx ↦ le_of_lt hx
  have hQ_cont : Continuous Q := by
    dsimp [Q]
    fun_prop
  have hQ_ev : ∀ᶠ g₀ in 𝓝 (0 : ℝ), |Q g₀| ≤ |Q 0| + 1 := by
    have hval : |Q 0| < |Q 0| + 1 := by linarith
    have hmem : {g₀ : ℝ | |Q g₀| < |Q 0| + 1} ∈ 𝓝 (0 : ℝ) :=
      (hQ_cont.abs.isOpen_preimage _ isOpen_Iio).mem_nhds hval
    exact Filter.Eventually.mono hmem fun _ hx ↦ le_of_lt hx
  have hc2_ne : burnQuadC2 βG q γ φ 0 ≠ 0 := burnQuadC2_ne_zero hβG_pos hden0 hq
  have hhalf : 0 < (βG - q) / 2 := by linarith
  refine IsBigO.of_bound ((|Q 0| + 1) / ((βG - q) / 2)) ?_
  filter_upwards [hD_ev, hdisc_ev, hQ_ev] with g₀ hD hdisc hQ
  have hBquad := burnBranchRoot_solves_quad hdisc hc2_ne
  dsimp only at hBquad
  have hfact : D g₀ * (burnBranchRoot βF βG q γ φ g₀ 0 0 - P g₀) = -(g₀ ^ 3 * Q g₀) := by
    dsimp [D]
    linear_combination hBquad - hpoly g₀
  have hnorm_eq : |D g₀| * ‖burnBranchRoot βF βG q γ φ g₀ 0 0 - P g₀‖ = ‖g₀ ^ 3‖ * |Q g₀| := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul, hfact, abs_neg, abs_mul]
  have hstep1 : |D g₀| * ‖burnBranchRoot βF βG q γ φ g₀ 0 0 - P g₀‖ ≤
      (|Q 0| + 1) * ‖g₀ ^ 3‖ := by
    rw [hnorm_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right hQ (norm_nonneg _)
  have hstep2 : ((βG - q) / 2) * ‖burnBranchRoot βF βG q γ φ g₀ 0 0 - P g₀‖ ≤
      (|Q 0| + 1) * ‖g₀ ^ 3‖ :=
    le_trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) hstep1
  rw [div_mul_eq_mul_div, le_div_iff₀' hhalf]
  linarith

/-- Near `F = 1` with `g_0 = 0` and `q > \beta_F`, `\overline{B}(1) = f_0 / (q - \beta_F) +
\mathcal{O}(f_0^2)` as `f_0 \to 0` (Appendix B, line 760). -/
theorem burnBranchRoot_isBigO_f0_sq_at_one {βF βG q γ φ : ℝ}
    (hβG : 0 < βG) (hβF : βF < q) (hq : 0 < q) (hden1 : 0 < γ + φ) :
    (fun f₀ ↦ burnBranchRoot βF βG q γ φ 0 f₀ 1 - d0Tilde βF q f₀)
    =O[𝓝 0] fun f₀ ↦ f₀ ^ 2 := by
  have hden : 0 < γ + φ * 1 := by linarith
  have hq_pos : 0 < q - βF := by linarith
  have hc2_neg : burnQuadC2 βG q γ φ 1 < 0 := by
    rw [burnQuadC2_apply]
    have hfrac : 0 < (γ + φ * 1 + q) / (γ + φ * 1) := div_pos (by linarith) hden
    nlinarith
  have hc2_ne : burnQuadC2 βG q γ φ 1 ≠ 0 := hc2_neg.ne
  let C : ℝ := |burnQuadC2 βG q γ φ 1| / (q - βF) ^ 2
  have hpoly : ∀ f₀ : ℝ,
      burnQuadC0 0 f₀ 1 + burnQuadC1 βF βG q γ φ 0 1 * d0Tilde βF q f₀ +
        burnQuadC2 βG q γ φ 1 * d0Tilde βF q f₀ ^ 2 =
      f₀ ^ 2 * (burnQuadC2 βG q γ φ 1 / (q - βF) ^ 2) := by
    intro f₀
    rw [burnQuadC0_apply, burnQuadC1_apply, d0Tilde_apply]
    field_simp [hq_pos.ne']
    ring
  have hcont_disc : Continuous (fun f₀ ↦ burnDiscriminant βF βG q γ φ 0 f₀ 1) := by
    simp only [burnDiscriminant_apply, burnQuadC0_apply, burnQuadC1_apply, burnQuadC2_apply]
    fun_prop
  have hcont_B : Continuous (fun f₀ ↦ burnBranchRoot βF βG q γ φ 0 f₀ 1) := by
    simp only [burnBranchRoot_apply]
    exact (continuous_const.sub hcont_disc.sqrt).div_const _
  have hcont_P : Continuous (fun f₀ ↦ d0Tilde βF q f₀) := by
    simp only [d0Tilde_apply]
    fun_prop
  let D : ℝ → ℝ := fun f₀ ↦
    burnQuadC1 βF βG q γ φ 0 1 +
      burnQuadC2 βG q γ φ 1 * (burnBranchRoot βF βG q γ φ 0 f₀ 1 + d0Tilde βF q f₀)
  have hcont_D : Continuous D :=
    continuous_const.add (continuous_const.mul (hcont_B.add hcont_P))
  have hB0 : burnBranchRoot βF βG q γ φ 0 0 1 = 0 := by
    rw [burnBranchRoot_apply, burnDiscriminant_apply, burnQuadC0_apply, burnQuadC1_apply]
    simp only [sub_self, zero_mul, add_zero, mul_zero, sub_zero, Real.sqrt_sq_eq_abs]
    rw [abs_of_nonpos (by linarith)]
    ring
  have hD0 : D 0 = -(q - βF) := by
    dsimp [D]
    rw [hB0, d0Tilde_apply, burnQuadC1_apply]
    ring
  have hD_ev : ∀ᶠ f₀ in 𝓝 (0 : ℝ), (q - βF) / 2 ≤ |D f₀| := by
    have hval : (q - βF) / 2 < |D 0| := by
      rw [hD0, abs_neg, abs_of_pos hq_pos]
      linarith
    have hmem : {f₀ : ℝ | (q - βF) / 2 < |D f₀|} ∈ 𝓝 (0 : ℝ) :=
      (hcont_D.abs.isOpen_preimage _ isOpen_Ioi).mem_nhds hval
    exact Filter.Eventually.mono hmem fun _ hx ↦ le_of_lt hx
  have hdisc_ev : ∀ᶠ f₀ in 𝓝 (0 : ℝ), 0 ≤ burnDiscriminant βF βG q γ φ 0 f₀ 1 := by
    have hval : 0 < burnDiscriminant βF βG q γ φ 0 0 1 := by
      rw [burnDiscriminant_apply, burnQuadC0_apply, burnQuadC1_apply]
      nlinarith
    have hmem : {f₀ : ℝ | 0 < burnDiscriminant βF βG q γ φ 0 f₀ 1} ∈ 𝓝 (0 : ℝ) :=
      (hcont_disc.isOpen_preimage _ isOpen_Ioi).mem_nhds hval
    exact Filter.Eventually.mono hmem fun _ hx ↦ le_of_lt hx
  have hhalf : 0 < (q - βF) / 2 := by linarith
  refine IsBigO.of_bound (C / ((q - βF) / 2)) ?_
  filter_upwards [hD_ev, hdisc_ev] with f₀ hD hdisc
  have hBquad := burnBranchRoot_solves_quad hdisc hc2_ne
  dsimp only at hBquad
  have hfact : D f₀ * (burnBranchRoot βF βG q γ φ 0 f₀ 1 - d0Tilde βF q f₀) =
      -(f₀ ^ 2 * (burnQuadC2 βG q γ φ 1 / (q - βF) ^ 2)) := by
    dsimp [D]
    linear_combination hBquad - hpoly f₀
  have hnorm_eq : |D f₀| * ‖burnBranchRoot βF βG q γ φ 0 f₀ 1 - d0Tilde βF q f₀‖ =
      ‖f₀ ^ 2‖ * C := by
    have habs_eq :
        |D f₀ * (burnBranchRoot βF βG q γ φ 0 f₀ 1 - d0Tilde βF q f₀)| =
          |-(f₀ ^ 2 * (burnQuadC2 βG q γ φ 1 / (q - βF) ^ 2))| := congrArg abs hfact
    rw [abs_mul, abs_neg, abs_mul, abs_div, abs_sq] at habs_eq
    have hsq_abs : |(q - βF) ^ 2| = (q - βF) ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [hsq_abs] at habs_eq
    dsimp [C]
    rw [abs_sq]
    exact habs_eq
  have hstep : ((q - βF) / 2) * ‖burnBranchRoot βF βG q γ φ 0 f₀ 1 - d0Tilde βF q f₀‖ ≤
      C * ‖f₀ ^ 2‖ := by
    calc ((q - βF) / 2) * ‖burnBranchRoot βF βG q γ φ 0 f₀ 1 - d0Tilde βF q f₀‖
        ≤ |D f₀| * ‖burnBranchRoot βF βG q γ φ 0 f₀ 1 - d0Tilde βF q f₀‖ :=
          mul_le_mul_of_nonneg_right hD (norm_nonneg _)
      _ = C * ‖f₀ ^ 2‖ := by rw [hnorm_eq, mul_comm]
  rw [div_mul_eq_mul_div, le_div_iff₀' hhalf]
  linarith

/-- Exact `F`-derivative `\overline{B}'(0)` as a function of `(g_0, f_0)` whenever the
discriminant at `F = 0` is strictly positive. -/
noncomputable def burnBranchDerivAtZero (βF βG q γ φ g₀ f₀ : ℝ) : ℝ :=
  let c0 := g₀
  let c0' := f₀ - g₀
  let c1 := βG - g₀ * ((γ + q) / γ) - q
  let c1' := βF - βG + g₀ * (q * φ / γ ^ 2)
  let c2 := -βG * ((γ + q) / γ)
  let c2' := βG * (q * φ / γ ^ 2)
  let disc := c1 ^ 2 - 4 * c0 * c2
  let disc' := 2 * c1 * c1' - 4 * (c0' * c2 + c0 * c2')
  let num := -c1 - Real.sqrt disc
  let num' := -c1' - disc' / (2 * Real.sqrt disc)
  let den := 2 * c2
  let den' := 2 * c2'
  (num' * den - num * den') / den ^ 2

/-- For `\gamma \ne 0`, `\beta_G \ne 0`, `\gamma + q \ne 0`, and positive discriminant at
`F = 0`, `burnBranchRoot` has derivative `burnBranchDerivAtZero` with respect to `F` at `F = 0`.
-/
theorem hasDerivAt_burnBranchRoot_F_at_zero {βF βG q γ φ g₀ f₀ : ℝ}
    (hβG : βG ≠ 0) (hγ : γ ≠ 0) (hγq : γ + q ≠ 0)
    (hdisc : 0 < burnDiscriminant βF βG q γ φ g₀ f₀ 0) :
    HasDerivAt (burnBranchRoot βF βG q γ φ g₀ f₀)
      (burnBranchDerivAtZero βF βG q γ φ g₀ f₀) 0 := by
  have hden0 : γ + φ * 0 ≠ 0 := by simpa using hγ
  have hfrac : HasDerivAt (fun F : ℝ ↦ (γ + φ * F + q) / (γ + φ * F)) (-(q * φ / γ ^ 2)) 0 := by
    have hnum : HasDerivAt (fun F : ℝ ↦ γ + φ * F + q) φ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul φ |>.const_add γ).add_const q
    have hden : HasDerivAt (fun F : ℝ ↦ γ + φ * F) φ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul φ |>.const_add γ
    refine (hnum.div hden hden0).congr_deriv ?_
    field_simp [hγ]
    ring
  have hc0 : HasDerivAt (fun F ↦ burnQuadC0 g₀ f₀ F) (f₀ - g₀) 0 := by
    simp only [burnQuadC0_def]
    have h1 : HasDerivAt (fun F : ℝ ↦ g₀ * (1 - F)) (-g₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).const_mul g₀
    have h2 : HasDerivAt (fun F : ℝ ↦ f₀ * F) f₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul f₀
    refine (h1.add h2).congr_deriv ?_
    ring
  have hc1 : HasDerivAt (fun F ↦ burnQuadC1 βF βG q γ φ g₀ F)
      (βF - βG + g₀ * (q * φ / γ ^ 2)) 0 := by
    simp only [burnQuadC1_def]
    have h1 : HasDerivAt (fun F : ℝ ↦ βG * (1 - F)) (-βG) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).const_mul βG
    have h2 : HasDerivAt (fun F : ℝ ↦ g₀ * ((γ + φ * F + q) / (γ + φ * F)))
        (g₀ * -(q * φ / γ ^ 2)) 0 := hfrac.const_mul g₀
    have h3 : HasDerivAt (fun F : ℝ ↦ βF * F) βF 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul βF
    refine (((h1.sub h2).add h3).sub_const q).congr_deriv ?_
    ring
  have hc2 : HasDerivAt (fun F ↦ burnQuadC2 βG q γ φ F) (βG * (q * φ / γ ^ 2)) 0 := by
    simp only [burnQuadC2_def]
    refine (hfrac.const_mul (-βG)).congr_deriv ?_
    ring
  have hdisc_deriv : HasDerivAt (fun F ↦ burnDiscriminant βF βG q γ φ g₀ f₀ F)
      (2 * burnQuadC1 βF βG q γ φ g₀ 0 * (βF - βG + g₀ * (q * φ / γ ^ 2)) -
        4 * ((f₀ - g₀) * burnQuadC2 βG q γ φ 0 +
          burnQuadC0 g₀ f₀ 0 * (βG * (q * φ / γ ^ 2)))) 0 := by
    simp only [burnDiscriminant_def]
    have hsq : HasDerivAt (fun F ↦ burnQuadC1 βF βG q γ φ g₀ F ^ 2)
        (2 * burnQuadC1 βF βG q γ φ g₀ 0 ^ (2 - 1) * (βF - βG + g₀ * (q * φ / γ ^ 2))) 0 :=
      hc1.pow 2
    have hprod : HasDerivAt (fun F ↦ 4 * burnQuadC0 g₀ f₀ F * burnQuadC2 βG q γ φ F)
        ((4 * (f₀ - g₀)) * burnQuadC2 βG q γ φ 0 +
          (4 * burnQuadC0 g₀ f₀ 0) * (βG * (q * φ / γ ^ 2))) 0 :=
      (hc0.const_mul 4).mul hc2
    refine (hsq.sub hprod).congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun F ↦ Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ F))
      ((1 / (2 * Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ 0))) *
        (2 * burnQuadC1 βF βG q γ φ g₀ 0 * (βF - βG + g₀ * (q * φ / γ ^ 2)) -
          4 * ((f₀ - g₀) * burnQuadC2 βG q γ φ 0 +
            burnQuadC0 g₀ f₀ 0 * (βG * (q * φ / γ ^ 2))))) 0 :=
    (Real.hasDerivAt_sqrt hdisc.ne').comp 0 hdisc_deriv
  have hnum : HasDerivAt
      (fun F ↦ -burnQuadC1 βF βG q γ φ g₀ F -
        Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ F))
      (-(βF - βG + g₀ * (q * φ / γ ^ 2)) -
        (1 / (2 * Real.sqrt (burnDiscriminant βF βG q γ φ g₀ f₀ 0))) *
          (2 * burnQuadC1 βF βG q γ φ g₀ 0 * (βF - βG + g₀ * (q * φ / γ ^ 2)) -
            4 * ((f₀ - g₀) * burnQuadC2 βG q γ φ 0 +
              burnQuadC0 g₀ f₀ 0 * (βG * (q * φ / γ ^ 2))))) 0 :=
    hc1.neg.sub hsqrt
  have hden_deriv : HasDerivAt (fun F ↦ 2 * burnQuadC2 βG q γ φ F)
      (2 * (βG * (q * φ / γ ^ 2))) 0 := hc2.const_mul 2
  have h2c2_ne : 2 * burnQuadC2 βG q γ φ 0 ≠ 0 := by
    rw [burnQuadC2_apply]
    simp only [mul_zero, add_zero]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (neg_ne_zero.mpr hβG) (div_ne_zero hγq hγ))
  change HasDerivAt (fun F ↦ burnBranchRoot βF βG q γ φ g₀ f₀ F)
    (burnBranchDerivAtZero βF βG q γ φ g₀ f₀) 0
  simp only [burnBranchRoot_def]
  refine (hnum.div hden_deriv h2c2_ne).congr_deriv ?_
  dsimp only [burnBranchDerivAtZero]
  rw [burnDiscriminant_apply, burnQuadC0_apply, burnQuadC1_apply, burnQuadC2_apply]
  simp only [mul_zero, add_zero, sub_zero, mul_one]
  ring

/-- At `(g_0, f_0) = (0, 0)`, `\overline{B}'(0)` equals `d1Zero \beta_F \beta_G q \gamma \varphi`.
-/
theorem hasDerivAt_burnBranchRoot_F_origin {βF βG q γ φ : ℝ}
    (hβG : q < βG) (hq : 0 < q) (hγ : 0 < γ) :
    HasDerivAt (burnBranchRoot βF βG q γ φ 0 0) (d1Zero βF βG q γ φ) 0 := by
  have hβG_pos : 0 < βG := by linarith
  have hγq : γ + q ≠ 0 := by linarith
  have hdisc : 0 < burnDiscriminant βF βG q γ φ 0 0 0 := by
    rw [burnDiscriminant_apply, burnQuadC0_apply, burnQuadC1_apply]
    nlinarith
  refine (hasDerivAt_burnBranchRoot_F_at_zero hβG_pos.ne' hγ.ne' hγq hdisc).congr_deriv ?_
  dsimp only [burnBranchDerivAtZero]
  have hsqrt : Real.sqrt ((βG - 0 * ((γ + q) / γ) - q) ^ 2 -
      4 * 0 * (-βG * ((γ + q) / γ))) = βG - q := by
    have h1 : (βG - 0 * ((γ + q) / γ) - q) ^ 2 - 4 * 0 * (-βG * ((γ + q) / γ)) =
        (βG - q) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by linarith)]
  rw [hsqrt, d1Zero_apply]
  have hqγ : q + γ ≠ 0 := by linarith
  field_simp [hβG_pos.ne', hγ.ne', hqγ, (sub_ne_zero.mpr hβG.ne')]
  ring

/-- Exact partial derivative `\partial_{f_0} \overline{B}'(0)|_{(0,0)} = 1 / (\beta_G - q)`. -/
theorem hasDerivAt_burnBranchDerivAtZero_f0 {βF βG q γ φ : ℝ}
    (hβG : q < βG) (hq : 0 < q) (hγ : 0 < γ) :
    HasDerivAt (fun f₀ ↦ burnBranchDerivAtZero βF βG q γ φ 0 f₀) (1 / (βG - q)) 0 := by
  have hβG_pos : 0 < βG := by linarith
  have hqγ : q + γ ≠ 0 := by linarith
  have hsub : βG - q ≠ 0 := by linarith
  have hsqrt : Real.sqrt ((βG - 0 * ((γ + q) / γ) - q) ^ 2 -
      4 * 0 * (-βG * ((γ + q) / γ))) = βG - q := by
    have h1 : (βG - 0 * ((γ + q) / γ) - q) ^ 2 - 4 * 0 * (-βG * ((γ + q) / γ)) =
        (βG - q) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by linarith)]
  have hlin : (fun f₀ ↦ burnBranchDerivAtZero βF βG q γ φ 0 f₀) =
      fun f₀ ↦ d1Zero βF βG q γ φ + (1 / (βG - q)) * f₀ := by
    ext f₀
    dsimp only [burnBranchDerivAtZero]
    rw [hsqrt, d1Zero_apply]
    field_simp [hβG_pos.ne', hγ.ne', hqγ, hsub]
    ring
  rw [hlin]
  refine ((hasDerivAt_const (0 : ℝ) (d1Zero βF βG q γ φ)).add
    ((hasDerivAt_id (0 : ℝ)).const_mul (1 / (βG - q)))).congr_deriv ?_
  ring

/-- Exact partial derivative `\partial_{g_0} \overline{B}'(0)|_{(0,0)} =
(q - \beta_F) / (\beta_G - q)^2` (correcting line 735 of Appendix B). -/
theorem hasDerivAt_burnBranchDerivAtZero_g0 {βF βG q γ φ : ℝ}
    (hβG : q < βG) (hq : 0 < q) (hγ : 0 < γ) :
    HasDerivAt (fun g₀ ↦ burnBranchDerivAtZero βF βG q γ φ g₀ 0)
      ((q - βF) / (βG - q) ^ 2) 0 := by
  have hβG_pos : 0 < βG := by linarith
  have hqγ : q + γ ≠ 0 := by linarith
  have hsub : βG - q ≠ 0 := by linarith
  let κ : ℝ := (γ + q) / γ
  let σ : ℝ := q * φ / γ ^ 2
  let c1 : ℝ → ℝ := fun g₀ ↦ βG - g₀ * κ - q
  let c1' : ℝ → ℝ := fun g₀ ↦ βF - βG + g₀ * σ
  let c2 : ℝ := -βG * κ
  let c2' : ℝ := βG * σ
  let disc : ℝ → ℝ := fun g₀ ↦ c1 g₀ ^ 2 - 4 * g₀ * c2
  let disc' : ℝ → ℝ := fun g₀ ↦ 2 * c1 g₀ * c1' g₀ - 4 * (-g₀ * c2 + g₀ * c2')
  have hc1_d : HasDerivAt c1 (-κ) 0 := by
    dsimp [c1]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const κ).const_sub βG |>.sub_const q
  have hc1'_d : HasDerivAt c1' σ 0 := by
    dsimp [c1']
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const σ).const_add (βF - βG)
  have hdisc_d : HasDerivAt disc
      (2 * c1 0 * (-κ) - 4 * c2) 0 := by
    dsimp [disc]
    have h1 : HasDerivAt (fun g₀ ↦ c1 g₀ ^ 2) (2 * c1 0 ^ (2 - 1) * (-κ)) 0 := hc1_d.pow 2
    have h2 : HasDerivAt (fun g₀ ↦ 4 * g₀ * c2) (4 * c2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 4).mul_const c2
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hdisc0_pos : 0 < disc 0 := by
    dsimp [disc, c1]
    nlinarith
  have hs_d : HasDerivAt (fun g₀ ↦ Real.sqrt (disc g₀))
      ((1 / (2 * Real.sqrt (disc 0))) * (2 * c1 0 * (-κ) - 4 * c2)) 0 :=
    (Real.hasDerivAt_sqrt hdisc0_pos.ne').comp 0 hdisc_d
  have hdisc'_d : HasDerivAt disc'
      (2 * (-κ * c1' 0 + c1 0 * σ) - 4 * (-c2 + c2')) 0 := by
    dsimp [disc']
    have h1 : HasDerivAt (fun g₀ ↦ 2 * c1 g₀ * c1' g₀)
        (2 * (-κ * c1' 0 + c1 0 * σ)) 0 := by
      refine ((hc1_d.const_mul 2).mul hc1'_d).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun g₀ ↦ 4 * (-g₀ * c2 + g₀ * c2')) (4 * (-c2 + c2')) 0 := by
      have ha : HasDerivAt (fun g₀ : ℝ ↦ -g₀ * c2) (-c2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const c2
      have hb : HasDerivAt (fun g₀ : ℝ ↦ g₀ * c2') c2' 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const c2'
      simpa using (ha.add hb).const_mul 4
    exact h1.sub h2
  have hs0_ne : 2 * Real.sqrt (disc 0) ≠ 0 := by positivity
  have hquot_d : HasDerivAt (fun g₀ ↦ disc' g₀ / (2 * Real.sqrt (disc g₀)))
      (((2 * (-κ * c1' 0 + c1 0 * σ) - 4 * (-c2 + c2')) * (2 * Real.sqrt (disc 0)) -
        disc' 0 * (2 * ((1 / (2 * Real.sqrt (disc 0))) * (2 * c1 0 * (-κ) - 4 * c2)))) /
        (2 * Real.sqrt (disc 0)) ^ 2) 0 :=
    hdisc'_d.div (hs_d.const_mul 2) hs0_ne
  have hnum'_d : HasDerivAt (fun g₀ ↦ -c1' g₀ - disc' g₀ / (2 * Real.sqrt (disc g₀)))
      (-σ - ((2 * (-κ * c1' 0 + c1 0 * σ) - 4 * (-c2 + c2')) * (2 * Real.sqrt (disc 0)) -
        disc' 0 * (2 * ((1 / (2 * Real.sqrt (disc 0))) * (2 * c1 0 * (-κ) - 4 * c2)))) /
        (2 * Real.sqrt (disc 0)) ^ 2) 0 :=
    hc1'_d.neg.sub hquot_d
  have hnum_d : HasDerivAt (fun g₀ ↦ -c1 g₀ - Real.sqrt (disc g₀))
      (-(-κ) - (1 / (2 * Real.sqrt (disc 0))) * (2 * c1 0 * (-κ) - 4 * c2)) 0 :=
    hc1_d.neg.sub hs_d
  have hfull : HasDerivAt
      (fun g₀ ↦ ((-c1' g₀ - disc' g₀ / (2 * Real.sqrt (disc g₀))) * (2 * c2) -
        (-c1 g₀ - Real.sqrt (disc g₀)) * (2 * c2')) / (2 * c2) ^ 2)
      ((((-σ - ((2 * (-κ * c1' 0 + c1 0 * σ) - 4 * (-c2 + c2')) * (2 * Real.sqrt (disc 0)) -
        disc' 0 * (2 * ((1 / (2 * Real.sqrt (disc 0))) * (2 * c1 0 * (-κ) - 4 * c2)))) /
        (2 * Real.sqrt (disc 0)) ^ 2)) * (2 * c2) -
        (-(-κ) - (1 / (2 * Real.sqrt (disc 0))) * (2 * c1 0 * (-κ) - 4 * c2)) * (2 * c2')) /
        (2 * c2) ^ 2) 0 :=
    ((hnum'_d.mul_const (2 * c2)).sub (hnum_d.mul_const (2 * c2'))).div_const ((2 * c2) ^ 2)
  have hsqrt0 : Real.sqrt (disc 0) = βG - q := by
    dsimp [disc, c1]
    have h1 : (βG - 0 * κ - q) ^ 2 - 4 * 0 * c2 = (βG - q) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by linarith)]
  dsimp only [burnBranchDerivAtZero]
  simp only [zero_sub]
  refine hfull.congr_deriv ?_
  rw [hsqrt0]
  dsimp only [disc', c1, c1', c2, c2', κ, σ]
  field_simp [hβG_pos.ne', hγ.ne', hqγ, hsub]
  ring

/-- `d1Exact` is the exact first-order Taylor expansion of `burnBranchDerivAtZero` in `(g_0, f_0)`
around `(0, 0)`. -/
theorem d1Exact_eq_firstOrder_deriv_at_zero {βF βG q γ φ g₀ f₀ : ℝ}
    (hβG : q < βG) (hq : 0 < q) (hγ : 0 < γ) :
    d1Exact βF βG q γ φ g₀ f₀ =
      burnBranchDerivAtZero βF βG q γ φ 0 0 +
        deriv (fun f ↦ burnBranchDerivAtZero βF βG q γ φ 0 f) 0 * f₀ +
        deriv (fun g ↦ burnBranchDerivAtZero βF βG q γ φ g 0) 0 * g₀ := by
  have hβG_pos : 0 < βG := by linarith
  have hγq : γ + q ≠ 0 := by linarith
  have hdisc : 0 < burnDiscriminant βF βG q γ φ 0 0 0 := by
    rw [burnDiscriminant_apply, burnQuadC0_apply, burnQuadC1_apply]
    nlinarith
  have h0 : burnBranchDerivAtZero βF βG q γ φ 0 0 = d1Zero βF βG q γ φ :=
    (hasDerivAt_burnBranchRoot_F_at_zero hβG_pos.ne' hγ.ne' hγq hdisc).unique
      (hasDerivAt_burnBranchRoot_F_origin hβG hq hγ)
  rw [h0, (hasDerivAt_burnBranchDerivAtZero_f0 hβG hq hγ).deriv,
    (hasDerivAt_burnBranchDerivAtZero_g0 hβG hq hγ).deriv, d1Exact_apply]

/-- Exact `F`-derivative `\overline{B}'(1)` as a function of `(g_1, f_1)` whenever the
discriminant at `F = 1` is strictly positive (Appendix B, lines 754-762). -/
noncomputable def burnBranchDerivAtOne (βF βG q γ φ g₁ f₁ : ℝ) : ℝ :=
  let a := γ + φ
  let c0 := f₁
  let c0' := f₁ - g₁
  let c1 := βF - g₁ * ((a + q) / a) - q
  let c1' := βF - βG + g₁ * (q * φ / a ^ 2)
  let c2 := -βG * ((a + q) / a)
  let c2' := βG * (q * φ / a ^ 2)
  let disc := c1 ^ 2 - 4 * c0 * c2
  let disc' := 2 * c1 * c1' - 4 * (c0' * c2 + c0 * c2')
  let num := -c1 - Real.sqrt disc
  let num' := -c1' - disc' / (2 * Real.sqrt disc)
  let den := 2 * c2
  let den' := 2 * c2'
  (num' * den - num * den') / den ^ 2

/-- For `\beta_G \ne 0`, `\gamma + \varphi \ne 0`, `\gamma + \varphi + q \ne 0`, and positive
discriminant at `F = 1`, `burnBranchRoot` has derivative `burnBranchDerivAtOne` with respect to
`F` at `F = 1`. -/
theorem hasDerivAt_burnBranchRoot_F_at_one {βF βG q γ φ g₁ f₁ : ℝ}
    (hβG : βG ≠ 0) (hγφ : γ + φ ≠ 0) (hγφq : γ + φ + q ≠ 0)
    (hdisc : 0 < burnDiscriminant βF βG q γ φ g₁ f₁ 1) :
    HasDerivAt (burnBranchRoot βF βG q γ φ g₁ f₁)
      (burnBranchDerivAtOne βF βG q γ φ g₁ f₁) 1 := by
  have hden1 : γ + φ * 1 ≠ 0 := by simpa using hγφ
  have hfrac : HasDerivAt (fun F : ℝ ↦ (γ + φ * F + q) / (γ + φ * F))
      (-(q * φ / (γ + φ) ^ 2)) 1 := by
    have hnum : HasDerivAt (fun F : ℝ ↦ γ + φ * F + q) φ 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul φ |>.const_add γ).add_const q
    have hden : HasDerivAt (fun F : ℝ ↦ γ + φ * F) φ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul φ |>.const_add γ
    refine (hnum.div hden hden1).congr_deriv ?_
    field_simp [hγφ]
    ring
  have hc0 : HasDerivAt (fun F ↦ burnQuadC0 g₁ f₁ F) (f₁ - g₁) 1 := by
    simp only [burnQuadC0_def]
    have h1 : HasDerivAt (fun F : ℝ ↦ g₁ * (1 - F)) (-g₁) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)).const_mul g₁
    have h2 : HasDerivAt (fun F : ℝ ↦ f₁ * F) f₁ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul f₁
    refine (h1.add h2).congr_deriv ?_
    ring
  have hc1 : HasDerivAt (fun F ↦ burnQuadC1 βF βG q γ φ g₁ F)
      (βF - βG + g₁ * (q * φ / (γ + φ) ^ 2)) 1 := by
    simp only [burnQuadC1_def]
    have h1 : HasDerivAt (fun F : ℝ ↦ βG * (1 - F)) (-βG) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)).const_mul βG
    have h2 : HasDerivAt (fun F : ℝ ↦ g₁ * ((γ + φ * F + q) / (γ + φ * F)))
        (g₁ * -(q * φ / (γ + φ) ^ 2)) 1 := hfrac.const_mul g₁
    have h3 : HasDerivAt (fun F : ℝ ↦ βF * F) βF 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul βF
    refine (((h1.sub h2).add h3).sub_const q).congr_deriv ?_
    ring
  have hc2 : HasDerivAt (fun F ↦ burnQuadC2 βG q γ φ F)
      (βG * (q * φ / (γ + φ) ^ 2)) 1 := by
    simp only [burnQuadC2_def]
    refine (hfrac.const_mul (-βG)).congr_deriv ?_
    ring
  have hdisc_deriv : HasDerivAt (fun F ↦ burnDiscriminant βF βG q γ φ g₁ f₁ F)
      (2 * burnQuadC1 βF βG q γ φ g₁ 1 * (βF - βG + g₁ * (q * φ / (γ + φ) ^ 2)) -
        4 * ((f₁ - g₁) * burnQuadC2 βG q γ φ 1 +
          burnQuadC0 g₁ f₁ 1 * (βG * (q * φ / (γ + φ) ^ 2)))) 1 := by
    simp only [burnDiscriminant_def]
    have hsq : HasDerivAt (fun F ↦ burnQuadC1 βF βG q γ φ g₁ F ^ 2)
        (2 * burnQuadC1 βF βG q γ φ g₁ 1 ^ (2 - 1) *
          (βF - βG + g₁ * (q * φ / (γ + φ) ^ 2))) 1 := hc1.pow 2
    have hprod : HasDerivAt (fun F ↦ 4 * burnQuadC0 g₁ f₁ F * burnQuadC2 βG q γ φ F)
        ((4 * (f₁ - g₁)) * burnQuadC2 βG q γ φ 1 +
          (4 * burnQuadC0 g₁ f₁ 1) * (βG * (q * φ / (γ + φ) ^ 2))) 1 :=
      (hc0.const_mul 4).mul hc2
    refine (hsq.sub hprod).congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun F ↦ Real.sqrt (burnDiscriminant βF βG q γ φ g₁ f₁ F))
      ((1 / (2 * Real.sqrt (burnDiscriminant βF βG q γ φ g₁ f₁ 1))) *
        (2 * burnQuadC1 βF βG q γ φ g₁ 1 * (βF - βG + g₁ * (q * φ / (γ + φ) ^ 2)) -
          4 * ((f₁ - g₁) * burnQuadC2 βG q γ φ 1 +
            burnQuadC0 g₁ f₁ 1 * (βG * (q * φ / (γ + φ) ^ 2))))) 1 :=
    (Real.hasDerivAt_sqrt hdisc.ne').comp 1 hdisc_deriv
  have hnum : HasDerivAt
      (fun F ↦ -burnQuadC1 βF βG q γ φ g₁ F -
        Real.sqrt (burnDiscriminant βF βG q γ φ g₁ f₁ F))
      (-(βF - βG + g₁ * (q * φ / (γ + φ) ^ 2)) -
        (1 / (2 * Real.sqrt (burnDiscriminant βF βG q γ φ g₁ f₁ 1))) *
          (2 * burnQuadC1 βF βG q γ φ g₁ 1 * (βF - βG + g₁ * (q * φ / (γ + φ) ^ 2)) -
            4 * ((f₁ - g₁) * burnQuadC2 βG q γ φ 1 +
              burnQuadC0 g₁ f₁ 1 * (βG * (q * φ / (γ + φ) ^ 2))))) 1 :=
    hc1.neg.sub hsqrt
  have hden_deriv : HasDerivAt (fun F ↦ 2 * burnQuadC2 βG q γ φ F)
      (2 * (βG * (q * φ / (γ + φ) ^ 2))) 1 := hc2.const_mul 2
  have h2c2_ne : 2 * burnQuadC2 βG q γ φ 1 ≠ 0 := by
    rw [burnQuadC2_apply]
    simp only [mul_one]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (neg_ne_zero.mpr hβG) (div_ne_zero hγφq hγφ))
  change HasDerivAt (fun F ↦ burnBranchRoot βF βG q γ φ g₁ f₁ F)
    (burnBranchDerivAtOne βF βG q γ φ g₁ f₁) 1
  simp only [burnBranchRoot_def]
  refine (hnum.div hden_deriv h2c2_ne).congr_deriv ?_
  dsimp only [burnBranchDerivAtOne]
  rw [burnDiscriminant_apply, burnQuadC0_apply, burnQuadC1_apply, burnQuadC2_apply]
  simp only [sub_self, mul_zero, zero_add, mul_one]
  have hc1eq : 0 - g₁ * ((γ + φ + q) / (γ + φ)) + βF - q =
      βF - g₁ * ((γ + φ + q) / (γ + φ)) - q := by ring
  rw [hc1eq]
  ring

/-- At `(g_1, f_1) = (0, 0)` with `\beta_F < q`, `\beta_G > 0`, `q > 0`, and `\gamma + \varphi > 0`,
`\overline{B}'(1) = 0`. -/
theorem hasDerivAt_burnBranchRoot_F_at_one_origin {βF βG q γ φ : ℝ}
    (hβF : βF < q) (hβG : 0 < βG) (hq : 0 < q) (hγφ : 0 < γ + φ) :
    HasDerivAt (burnBranchRoot βF βG q γ φ 0 0) 0 1 := by
  have hγφq : γ + φ + q ≠ 0 := by linarith
  have hdisc : 0 < burnDiscriminant βF βG q γ φ 0 0 1 := by
    rw [burnDiscriminant_apply, burnQuadC0_apply, burnQuadC1_apply]
    nlinarith
  refine (hasDerivAt_burnBranchRoot_F_at_one hβG.ne' hγφ.ne' hγφq hdisc).congr_deriv ?_
  dsimp only [burnBranchDerivAtOne]
  have hsqrt : Real.sqrt ((βF - 0 * ((γ + φ + q) / (γ + φ)) - q) ^ 2 -
      4 * 0 * (-βG * ((γ + φ + q) / (γ + φ)))) = q - βF := by
    have h1 : (βF - 0 * ((γ + φ + q) / (γ + φ)) - q) ^ 2 -
        4 * 0 * (-βG * ((γ + φ + q) / (γ + φ))) = (q - βF) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by linarith)]
  rw [hsqrt]
  have hsub : q - βF ≠ 0 := by linarith
  field_simp [hβG.ne', hγφ.ne', hγφq, hsub]
  ring

/-- Exact partial derivative `\partial_{f_1} \overline{B}'(1)|_{(0,0)} =
(q - \beta_G) / (q - \beta_F)^2` (Appendix B, line 761). -/
theorem hasDerivAt_burnBranchDerivAtOne_f1 {βF βG q γ φ : ℝ}
    (hβF : βF < q) (hβG : 0 < βG) (hq : 0 < q) (hγφ : 0 < γ + φ) :
    HasDerivAt (fun f₁ ↦ burnBranchDerivAtOne βF βG q γ φ 0 f₁)
      ((q - βG) / (q - βF) ^ 2) 0 := by
  have hγφq : γ + φ + q ≠ 0 := by linarith
  have hsub : q - βF ≠ 0 := by linarith
  let a : ℝ := γ + φ
  let c1 : ℝ := βF - q
  let c1' : ℝ := βF - βG
  let c2 : ℝ := -βG * ((a + q) / a)
  let c2' : ℝ := βG * (q * φ / a ^ 2)
  let disc : ℝ → ℝ := fun f₁ ↦ c1 ^ 2 - 4 * f₁ * c2
  let disc' : ℝ → ℝ := fun f₁ ↦ 2 * c1 * c1' - 4 * (f₁ * c2 + f₁ * c2')
  have hdisc_d : HasDerivAt disc (-4 * c2) 0 := by
    dsimp [disc]
    have h1 : HasDerivAt (fun f₁ : ℝ ↦ 4 * f₁ * c2) (4 * c2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 4).mul_const c2
    refine ((hasDerivAt_const (0 : ℝ) (c1 ^ 2)).sub h1).congr_deriv ?_
    ring
  have hdisc0_pos : 0 < disc 0 := by
    dsimp [disc, c1]
    nlinarith
  have hs_d : HasDerivAt (fun f₁ ↦ Real.sqrt (disc f₁))
      ((1 / (2 * Real.sqrt (disc 0))) * (-4 * c2)) 0 :=
    (Real.hasDerivAt_sqrt hdisc0_pos.ne').comp 0 hdisc_d
  have hdisc'_d : HasDerivAt disc' (-4 * (c2 + c2')) 0 := by
    dsimp [disc']
    have ha : HasDerivAt (fun f₁ : ℝ ↦ f₁ * c2) c2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const c2
    have hb : HasDerivAt (fun f₁ : ℝ ↦ f₁ * c2') c2' 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const c2'
    have h1 : HasDerivAt (fun f₁ : ℝ ↦ f₁ * c2 + f₁ * c2') (c2 + c2') 0 := ha.add hb
    refine ((hasDerivAt_const (0 : ℝ) (2 * c1 * c1')).sub (h1.const_mul 4)).congr_deriv ?_
    ring
  have hs0_ne : 2 * Real.sqrt (disc 0) ≠ 0 := by positivity
  have hquot_d : HasDerivAt (fun f₁ ↦ disc' f₁ / (2 * Real.sqrt (disc f₁)))
      (((-4 * (c2 + c2')) * (2 * Real.sqrt (disc 0)) -
        disc' 0 * (2 * ((1 / (2 * Real.sqrt (disc 0))) * (-4 * c2)))) /
        (2 * Real.sqrt (disc 0)) ^ 2) 0 :=
    hdisc'_d.div (hs_d.const_mul 2) hs0_ne
  have hnum'_d : HasDerivAt (fun f₁ ↦ -c1' - disc' f₁ / (2 * Real.sqrt (disc f₁)))
      (-(((-4 * (c2 + c2')) * (2 * Real.sqrt (disc 0)) -
        disc' 0 * (2 * ((1 / (2 * Real.sqrt (disc 0))) * (-4 * c2)))) /
        (2 * Real.sqrt (disc 0)) ^ 2)) 0 :=
    hquot_d.const_sub (-c1')
  have hnum_d : HasDerivAt (fun f₁ ↦ -c1 - Real.sqrt (disc f₁))
      (-((1 / (2 * Real.sqrt (disc 0))) * (-4 * c2))) 0 :=
    hs_d.const_sub (-c1)
  have hfull : HasDerivAt
      (fun f₁ ↦ ((-c1' - disc' f₁ / (2 * Real.sqrt (disc f₁))) * (2 * c2) -
        (-c1 - Real.sqrt (disc f₁)) * (2 * c2')) / (2 * c2) ^ 2)
      (((-(((-4 * (c2 + c2')) * (2 * Real.sqrt (disc 0)) -
        disc' 0 * (2 * ((1 / (2 * Real.sqrt (disc 0))) * (-4 * c2)))) /
        (2 * Real.sqrt (disc 0)) ^ 2)) * (2 * c2) -
        (-((1 / (2 * Real.sqrt (disc 0))) * (-4 * c2))) * (2 * c2')) / (2 * c2) ^ 2) 0 :=
    ((hnum'_d.mul_const (2 * c2)).sub (hnum_d.mul_const (2 * c2'))).div_const ((2 * c2) ^ 2)
  have hsqrt0 : Real.sqrt (disc 0) = q - βF := by
    dsimp [disc, c1]
    have h1 : (βF - q) ^ 2 - 4 * 0 * c2 = (q - βF) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by linarith)]
  have heq : (fun f₁ ↦ burnBranchDerivAtOne βF βG q γ φ 0 f₁) =
      fun f₁ ↦ ((-c1' - disc' f₁ / (2 * Real.sqrt (disc f₁))) * (2 * c2) -
        (-c1 - Real.sqrt (disc f₁)) * (2 * c2')) / (2 * c2) ^ 2 := by
    ext f₁
    dsimp only [burnBranchDerivAtOne, disc, disc', c1, c1', c2, c2', a]
    simp only [zero_mul, sub_zero, add_zero]
  rw [heq]
  refine hfull.congr_deriv ?_
  rw [hsqrt0]
  dsimp only [disc', c1, c1', c2, c2', a]
  field_simp [hβG.ne', hγφ.ne', hγφq, hsub]
  ring

/-- Exact partial derivative `\partial_{g_1} \overline{B}'(1)|_{(0,0)} = 1 / (\beta_F - q)`
(Appendix B, line 761). -/
theorem hasDerivAt_burnBranchDerivAtOne_g1 {βF βG q γ φ : ℝ}
    (hβF : βF < q) (hβG : 0 < βG) (hq : 0 < q) (hγφ : 0 < γ + φ) :
    HasDerivAt (fun g₁ ↦ burnBranchDerivAtOne βF βG q γ φ g₁ 0) (1 / (βF - q)) 0 := by
  have hγφq : γ + φ + q ≠ 0 := by linarith
  have hsub : βF - q ≠ 0 := by linarith
  let κ : ℝ := (γ + φ + q) / (γ + φ)
  have hev : (fun g₁ ↦ burnBranchDerivAtOne βF βG q γ φ g₁ 0) =ᶠ[𝓝 0]
      fun g₁ ↦ g₁ / (βF - g₁ * κ - q) := by
    have hopen : IsOpen {g₁ : ℝ | βF - g₁ * κ - q < 0} := by
      have hcont : Continuous (fun g₁ : ℝ ↦ βF - g₁ * κ - q) :=
        (continuous_const.sub (continuous_id.mul continuous_const)).sub continuous_const
      exact hcont.isOpen_preimage _ isOpen_Iio
    have hmem : {g₁ : ℝ | βF - g₁ * κ - q < 0} ∈ 𝓝 (0 : ℝ) :=
      hopen.mem_nhds (by change βF - 0 * κ - q < 0; linarith)
    refine Filter.Eventually.mono hmem fun g₁ hg₁ ↦ ?_
    have hc1_neg : βF - g₁ * κ - q < 0 := hg₁
    have hc1_ne : βF - g₁ * κ - q ≠ 0 := hc1_neg.ne
    dsimp only [burnBranchDerivAtOne]
    have hsqrt : Real.sqrt ((βF - g₁ * κ - q) ^ 2 -
        4 * 0 * (-βG * ((γ + φ + q) / (γ + φ)))) = -(βF - g₁ * κ - q) := by
      have h1 : (βF - g₁ * κ - q) ^ 2 - 4 * 0 * (-βG * ((γ + φ + q) / (γ + φ))) =
          (-(βF - g₁ * κ - q)) ^ 2 := by ring
      rw [h1, Real.sqrt_sq (by linarith)]
    change (((-(βF - βG + g₁ * (q * φ / (γ + φ) ^ 2)) -
      (2 * (βF - g₁ * κ - q) * (βF - βG + g₁ * (q * φ / (γ + φ) ^ 2)) -
        4 * ((0 - g₁) * (-βG * κ) + 0 * (βG * (q * φ / (γ + φ) ^ 2)))) /
        (2 * Real.sqrt ((βF - g₁ * κ - q) ^ 2 - 4 * 0 * (-βG * ((γ + φ + q) / (γ + φ)))))) *
      (2 * (-βG * κ)) -
      (-(βF - g₁ * κ - q) -
        Real.sqrt ((βF - g₁ * κ - q) ^ 2 - 4 * 0 * (-βG * ((γ + φ + q) / (γ + φ))))) *
      (2 * (βG * (q * φ / (γ + φ) ^ 2)))) / (2 * (-βG * κ)) ^ 2) = g₁ / (βF - g₁ * κ - q)
    rw [hsqrt]
    have hκ_ne : κ ≠ 0 := div_ne_zero hγφq hγφ.ne'
    field_simp [hβG.ne', hκ_ne, hc1_ne]
    ring
  have hden_d : HasDerivAt (fun g₁ : ℝ ↦ βF - g₁ * κ - q) (-κ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const κ).const_sub βF |>.sub_const q
  have hden0 : βF - 0 * κ - q ≠ 0 := by simpa using hsub
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  refine ((hasDerivAt_id (0 : ℝ)).div hden_d hden0).congr_deriv ?_
  simp only [id_eq]
  field_simp [hsub]
  ring

/-- `d1Tilde` is the exact first-order Taylor expansion of `burnBranchDerivAtOne` in `(g_1, f_1)`
around `(0, 0)` (Appendix B, line 761). -/
theorem d1Tilde_eq_firstOrder_deriv_at_one {βF βG q γ φ g₁ f₁ : ℝ}
    (hβF : βF < q) (hβG : 0 < βG) (hq : 0 < q) (hγφ : 0 < γ + φ) :
    d1Tilde βF βG q g₁ f₁ =
      burnBranchDerivAtOne βF βG q γ φ 0 0 +
        deriv (fun f ↦ burnBranchDerivAtOne βF βG q γ φ 0 f) 0 * f₁ +
        deriv (fun g ↦ burnBranchDerivAtOne βF βG q γ φ g 0) 0 * g₁ := by
  have hγφq : γ + φ + q ≠ 0 := by linarith
  have hdisc : 0 < burnDiscriminant βF βG q γ φ 0 0 1 := by
    rw [burnDiscriminant_apply, burnQuadC0_apply, burnQuadC1_apply]
    nlinarith
  have h0 : burnBranchDerivAtOne βF βG q γ φ 0 0 = 0 :=
    (hasDerivAt_burnBranchRoot_F_at_one hβG.ne' hγφ.ne' hγφq hdisc).unique
      (hasDerivAt_burnBranchRoot_F_at_one_origin hβF hβG hq hγφ)
  rw [h0, zero_add, (hasDerivAt_burnBranchDerivAtOne_f1 hβF hβG hq hγφ).deriv,
    (hasDerivAt_burnBranchDerivAtOne_g1 hβF hβG hq hγφ).deriv, d1Tilde_apply]

/-! ### 3. Linear `\mu`-Bifurcation Regimes and Elbow `F^*` (Appendix D) -/

/-- Zero-baseline elbow forest cover `F^* = (\beta_G - q) / (\beta_G - \beta_F)` where `c_1(F^*)`
vanishes for `g_0 = 0` (correcting the sign error `(q - \beta_G)/(\beta_G - \beta_F)` in line 838 of
Appendix D). -/
noncomputable def elbowForestF (q βG βF : ℝ) : ℝ :=
  (βG - q) / (βG - βF)

theorem elbowForestF_def (q βG βF : ℝ) :
    elbowForestF q βG βF = (βG - q) / (βG - βF) := by rfl

@[simp] theorem elbowForestF_apply (q βG βF : ℝ) :
    elbowForestF q βG βF = (βG - q) / (βG - βF) := by rfl

/-- At `g_0 = 0`, `c_1(F) = 0` holds if and only if `F = F^* = (\beta_G - q) / (\beta_G - \beta_F)`.
-/
theorem burnQuadC1_zero_limit_eq_zero_iff {βF βG q γ φ F : ℝ} (hdiff : βG ≠ βF) :
    burnQuadC1 βF βG q γ φ 0 F = 0 ↔ F = elbowForestF q βG βF := by
  rw [burnQuadC1_apply, elbowForestF_apply]
  have hsub : βG - βF ≠ 0 := sub_ne_zero.mpr hdiff
  simp only [zero_mul, sub_zero]
  constructor
  · intro h
    rw [eq_div_iff hsub]
    linarith
  · intro h
    rw [h]
    field_simp [hsub]
    ring

/-- For `\beta_F < \beta_G`, `c_1(F) > 0` at `g_0 = 0` holds if and only if `F < F^*`. -/
theorem burnQuadC1_zero_limit_pos_iff {βF βG q γ φ F : ℝ} (hβ : βF < βG) :
    0 < burnQuadC1 βF βG q γ φ 0 F ↔ F < elbowForestF q βG βF := by
  rw [burnQuadC1_apply, elbowForestF_apply]
  have hsub : 0 < βG - βF := sub_pos.mpr hβ
  simp only [zero_mul, sub_zero]
  rw [lt_div_iff₀ hsub]
  constructor <;> intro h <;> linarith

/-- For `\beta_F < \beta_G`, `c_1(F) < 0` at `g_0 = 0` holds if and only if `F^* < F`. -/
theorem burnQuadC1_zero_limit_neg_iff {βF βG q γ φ F : ℝ} (hβ : βF < βG) :
    burnQuadC1 βF βG q γ φ 0 F < 0 ↔ elbowForestF q βG βF < F := by
  rw [burnQuadC1_apply, elbowForestF_apply]
  have hsub : 0 < βG - βF := sub_pos.mpr hβ
  simp only [zero_mul, sub_zero]
  rw [div_lt_iff₀ hsub]
  constructor <;> intro h <;> linarith

/-- Exact derivative `\overline{B}'(F)` for `F < F^*` in the zero-flammability limit
`g_0 = f_0 = 0`, restoring the factor `F` in the last numerator term `q \beta_F (\gamma + 2 F
\varphi)` of line 844 in Appendix D. -/
noncomputable def burnBranchDerivBelow (βF βG q γ φ F : ℝ) : ℝ :=
  (-q ^ 2 * φ + q * βG * (-γ + φ - 2 * F * φ) + (βF - βG) * (γ + F * φ) ^ 2 +
    q * βF * (γ + 2 * F * φ)) / (βG * (q + γ + F * φ) ^ 2)

theorem burnBranchDerivBelow_def (βF βG q γ φ F : ℝ) :
    burnBranchDerivBelow βF βG q γ φ F =
      (-q ^ 2 * φ + q * βG * (-γ + φ - 2 * F * φ) + (βF - βG) * (γ + F * φ) ^ 2 +
        q * βF * (γ + 2 * F * φ)) / (βG * (q + γ + F * φ) ^ 2) := by rfl

@[simp] theorem burnBranchDerivBelow_apply (βF βG q γ φ F : ℝ) :
    burnBranchDerivBelow βF βG q γ φ F =
      (-q ^ 2 * φ + q * βG * (-γ + φ - 2 * F * φ) + (βF - βG) * (γ + F * φ) ^ 2 +
        q * βF * (γ + 2 * F * φ)) / (βG * (q + γ + F * φ) ^ 2) := by rfl

/-- Below the elbow `F < F^*`, `burnBranchRoot` at `g_0 = f_0 = 0` is smooth with derivative
`burnBranchDerivBelow`. -/
theorem hasDerivAt_burnBranchRoot_zero_lt_elbow {βF βG q γ φ F : ℝ}
    (hβG : 0 < βG) (hβ : βF < βG) (hq : 0 < q) (hden : 0 < γ + φ * F)
    (hF : F < elbowForestF q βG βF) :
    HasDerivAt (burnBranchRoot βF βG q γ φ 0 0) (burnBranchDerivBelow βF βG q γ φ F) F := by
  let g : ℝ → ℝ := fun y ↦
    (βG * (1 - y) + βF * y - q) * (γ + φ * y) / (βG * (q + γ + φ * y))
  have hev : burnBranchRoot βF βG q γ φ 0 0 =ᶠ[𝓝 F] g := by
    have hopen : IsOpen ({y : ℝ | 0 < γ + φ * y} ∩ Iio (elbowForestF q βG βF)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).isOpen_preimage _
        isOpen_Ioi).inter isOpen_Iio
    have hmem : ({y : ℝ | 0 < γ + φ * y} ∩ Iio (elbowForestF q βG βF)) ∈ 𝓝 F :=
      hopen.mem_nhds ⟨hden, hF⟩
    refine Filter.Eventually.mono hmem fun y ⟨hyden, hyF⟩ ↦ ?_
    simp only [mem_ofPred_eq, mem_Iio] at hyden hyF
    have hc0 : burnQuadC0 0 0 y = 0 := by rw [burnQuadC0_apply]; ring
    have hc1 : 0 < burnQuadC1 βF βG q γ φ 0 y := (burnQuadC1_zero_limit_pos_iff hβ).mpr hyF
    rw [burnBranchRoot_c0_zero hβG hyden hq hc0, ite_eq_left_iff.mpr fun h ↦ absurd hc1 h,
      burnQuadC1_apply, burnQuadC2_apply]
    dsimp [g]
    have hqden : q + γ + φ * y ≠ 0 := by linarith
    field_simp [hβG.ne', hyden.ne', hqden]
    ring
  have hnum : HasDerivAt (fun y : ℝ ↦ (βG * (1 - y) + βF * y - q) * (γ + φ * y))
      ((βF - βG) * (γ + φ * F) + (βG * (1 - F) + βF * F - q) * φ) F := by
    have h1 : HasDerivAt (fun y : ℝ ↦ βG * (1 - y) + βF * y - q) (βF - βG) F := by
      have ha : HasDerivAt (fun y : ℝ ↦ βG * (1 - y)) (-βG) F := by
        simpa using ((hasDerivAt_id F).const_sub (1 : ℝ)).const_mul βG
      have hb : HasDerivAt (fun y : ℝ ↦ βF * y) βF F := by
        simpa using (hasDerivAt_id F).const_mul βF
      refine (((ha.add hb).sub_const q).congr_deriv ?_)
      ring
    have h2 : HasDerivAt (fun y : ℝ ↦ γ + φ * y) φ F := by
      simpa using (hasDerivAt_id F).const_mul φ |>.const_add γ
    exact h1.mul h2
  have hden_d : HasDerivAt (fun y : ℝ ↦ βG * (q + γ + φ * y)) (βG * φ) F := by
    have h1 : HasDerivAt (fun y : ℝ ↦ q + γ + φ * y) φ F := by
      simpa using (hasDerivAt_id F).const_mul φ |>.const_add (q + γ)
    exact h1.const_mul βG
  have hqden_ne : βG * (q + γ + φ * F) ≠ 0 := by
    have : 0 < q + γ + φ * F := by linarith
    positivity
  refine (HasDerivAt.congr_of_eventuallyEq ?_ hev)
  refine (hnum.div hden_d hqden_ne).congr_deriv ?_
  rw [burnBranchDerivBelow_apply]
  have hqden : q + γ + φ * F ≠ 0 := by linarith
  have hqden' : q + γ + F * φ ≠ 0 := by linarith
  field_simp [hβG.ne', hqden, hqden']
  ring

/-- Exact derivative of `burnBranchDerivBelow` at `F = 0`:
`\overline{B}''(0)|_{g_0 = f_0 = 0} = 2 d_2^{\mathrm{exact}}` with
`d_2^{\mathrm{exact}} = q \varphi ((\beta_F - \beta_G)(q + \gamma) + (q - \beta_G)\varphi) /
(\beta_G (q + \gamma)^3)` (correcting `(q + \varphi)` to `(q + \gamma)` in Appendix B, line 737).
-/
theorem hasDerivAt_burnBranchDerivBelow_zero {βF βG q γ φ : ℝ}
    (hβG : βG ≠ 0) (hqγ : q + γ ≠ 0) :
    HasDerivAt (burnBranchDerivBelow βF βG q γ φ) (2 * d2Zero βF βG q γ φ) 0 := by
  have h1 : HasDerivAt (fun F : ℝ ↦ -q ^ 2 * φ + q * βG * (-γ + φ - 2 * F * φ))
      (q * βG * (-(2 * φ))) 0 := by
    have ha : HasDerivAt (fun F : ℝ ↦ -γ + φ - 2 * F * φ) (-(2 * φ)) 0 := by
      have hm : HasDerivAt (fun F : ℝ ↦ 2 * F * φ) (2 * φ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const φ
      exact (hasDerivAt_const (0 : ℝ) (-γ + φ)).sub hm |>.congr_deriv (by ring)
    exact (hasDerivAt_const (0 : ℝ) (-q ^ 2 * φ)).add (ha.const_mul (q * βG)) |>.congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun F : ℝ ↦ (βF - βG) * (γ + F * φ) ^ 2)
      ((βF - βG) * (2 * γ * φ)) 0 := by
    have ha : HasDerivAt (fun F : ℝ ↦ γ + F * φ) φ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const φ).const_add γ
    refine ((ha.pow 2).const_mul (βF - βG)).congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun F : ℝ ↦ q * βF * (γ + 2 * F * φ)) (q * βF * (2 * φ)) 0 := by
    have ha : HasDerivAt (fun F : ℝ ↦ γ + 2 * F * φ) (2 * φ) 0 := by
      have hm : HasDerivAt (fun F : ℝ ↦ 2 * F * φ) (2 * φ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const φ
      simpa using hm.const_add γ
    exact ha.const_mul (q * βF)
  have hnum : HasDerivAt (fun F : ℝ ↦
      -q ^ 2 * φ + q * βG * (-γ + φ - 2 * F * φ) + (βF - βG) * (γ + F * φ) ^ 2 +
        q * βF * (γ + 2 * F * φ))
      (q * βG * (-(2 * φ)) + (βF - βG) * (2 * γ * φ) + q * βF * (2 * φ)) 0 :=
    (h1.add h2).add h3
  have hden : HasDerivAt (fun F : ℝ ↦ βG * (q + γ + F * φ) ^ 2)
      (βG * (2 * (q + γ) * φ)) 0 := by
    have ha : HasDerivAt (fun F : ℝ ↦ q + γ + F * φ) φ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const φ).const_add (q + γ)
    refine ((ha.pow 2).const_mul βG).congr_deriv ?_
    ring
  have hden0 : βG * (q + γ + 0 * φ) ^ 2 ≠ 0 := by
    simp only [zero_mul, add_zero]
    exact mul_ne_zero hβG (pow_ne_zero 2 hqγ)
  change HasDerivAt (fun F ↦ burnBranchDerivBelow βF βG q γ φ F) (2 * d2Zero βF βG q γ φ) 0
  simp only [burnBranchDerivBelow_def]
  refine (hnum.div hden hden0).congr_deriv ?_
  rw [d2Zero_apply]
  field_simp [hβG, hqγ]
  ring

/-- Second derivative `\overline{B}''(0)|_{g_0 = f_0 = 0} = 2 d_2^{\mathrm{exact}}` directly on
`burnBranchRoot` for `0 < q < \beta_G`, `\beta_F < \beta_G`, and `0 < \gamma` (Appendix B,
lines 730 and 737). -/
theorem hasDerivAt_deriv_burnBranchRoot_zero {βF βG q γ φ : ℝ}
    (hβG : q < βG) (hβ : βF < βG) (hq : 0 < q) (hγ : 0 < γ) :
    HasDerivAt (deriv (burnBranchRoot βF βG q γ φ 0 0)) (2 * d2Zero βF βG q γ φ) 0 := by
  have hβG_pos : 0 < βG := by linarith
  have hqγ : q + γ ≠ 0 := by linarith
  have hF0 : (0 : ℝ) < elbowForestF q βG βF := by
    rw [elbowForestF_apply]
    exact div_pos (sub_pos.mpr hβG) (sub_pos.mpr hβ)
  have hev : deriv (burnBranchRoot βF βG q γ φ 0 0) =ᶠ[𝓝 0]
      burnBranchDerivBelow βF βG q γ φ := by
    have hopen : IsOpen ({y : ℝ | 0 < γ + φ * y} ∩ Iio (elbowForestF q βG βF)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).isOpen_preimage _
        isOpen_Ioi).inter isOpen_Iio
    have hmem : ({y : ℝ | 0 < γ + φ * y} ∩ Iio (elbowForestF q βG βF)) ∈ 𝓝 (0 : ℝ) :=
      hopen.mem_nhds ⟨by change 0 < γ + φ * 0; linarith, hF0⟩
    refine Filter.Eventually.mono hmem fun y ⟨hyden, hyF⟩ ↦ ?_
    simp only [mem_ofPred_eq, mem_Iio] at hyden hyF
    exact (hasDerivAt_burnBranchRoot_zero_lt_elbow hβG_pos hβ hq hyden hyF).deriv
  exact (hasDerivAt_burnBranchDerivBelow_zero hβG_pos.ne' hqγ).congr_of_eventuallyEq hev

/-- Above the elbow `F > F^*`, `burnBranchRoot` at `g_0 = f_0 = 0` vanishes identically on a
neighborhood of `F`, hence has derivative `0` (Appendix D, line 843). -/
theorem hasDerivAt_burnBranchRoot_zero_gt_elbow {βF βG q γ φ F : ℝ}
    (hβG : 0 < βG) (hβ : βF < βG) (hq : 0 < q) (hden : 0 < γ + φ * F)
    (hF : elbowForestF q βG βF < F) :
    HasDerivAt (burnBranchRoot βF βG q γ φ 0 0) 0 F := by
  have hev : burnBranchRoot βF βG q γ φ 0 0 =ᶠ[𝓝 F] fun _ ↦ (0 : ℝ) := by
    have hopen : IsOpen ({y : ℝ | 0 < γ + φ * y} ∩ Ioi (elbowForestF q βG βF)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).isOpen_preimage _
        isOpen_Ioi).inter isOpen_Ioi
    have hmem : ({y : ℝ | 0 < γ + φ * y} ∩ Ioi (elbowForestF q βG βF)) ∈ 𝓝 F :=
      hopen.mem_nhds ⟨hden, hF⟩
    refine Filter.Eventually.mono hmem fun y ⟨hyden, hyF⟩ ↦ ?_
    simp only [mem_ofPred_eq, mem_Ioi] at hyden hyF
    have hc0 : burnQuadC0 0 0 y = 0 := by rw [burnQuadC0_apply]; ring
    have hc1 : ¬ 0 < burnQuadC1 βF βG q γ φ 0 y :=
      not_lt.mpr ((burnQuadC1_zero_limit_neg_iff hβ).mpr hyF).le
    rw [burnBranchRoot_c0_zero hβG hyden hq hc0, ite_eq_right_iff.mpr fun h ↦ absurd h hc1]
  exact (hasDerivAt_const F (0 : ℝ)).congr_of_eventuallyEq hev

/-- Exact forest-equilibrium relation `\mu = \varphi (1 - F) - (\varphi + \beta_F) B - \Phi_F(G)`
for `F > 0` in `mfField4` along the simplex `F + G + B + A = 1` (Appendix D, line 818). -/
theorem forestEquilibrium_mu_eq_iff {φ βF βG μ q γ : ℝ} {ΦG ΦF : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hsum : x 0 + x 1 + x 2 + x 3 = 1) (hF : x 0 ≠ 0) :
    mfField4 φ φ βF βG μ q γ ΦG ΦF x 0 = 0 ↔
      μ = φ * (1 - x 0) - (φ + βF) * x 2 - ΦF (x 1) := by
  rw [mfField4_zero]
  have hGA : x 1 + x 3 = 1 - x 0 - x 2 := by linarith
  have hfac : (φ * x 1 + φ * x 3) * x 0 - βF * x 2 * x 0 - ΦF (x 1) * x 0 - μ * x 0 =
      x 0 * (φ * (1 - x 0) - (φ + βF) * x 2 - ΦF (x 1) - μ) := by
    calc (φ * x 1 + φ * x 3) * x 0 - βF * x 2 * x 0 - ΦF (x 1) * x 0 - μ * x 0
        = x 0 * (φ * (x 1 + x 3) - βF * x 2 - ΦF (x 1) - μ) := by ring
      _ = x 0 * (φ * (1 - x 0) - (φ + βF) * x 2 - ΦF (x 1) - μ) := by rw [hGA]; ring
  rw [hfac, mul_eq_zero, or_iff_right hF]
  constructor <;> intro h <;> linarith

/-- Lower linear `\mu`-regime (`F < F^*`, Appendix D lines 820-827): substituting the linear
approximation `\overline{B}(F) = d_0 + d_1 F` and `\Phi_F = f_0` yields the `\mu`-intercept
`\varphi - (\varphi + \beta_F) d_0 - f_0` at `F = 0` and slope `-1 / (\varphi + (\varphi +
\beta_F) d_1)`. -/
theorem lowerLinearRegime_forest_formula {φ βF d₀ d₁ f₀ μ F : ℝ}
    (hdenom : φ + (φ + βF) * d₁ ≠ 0) :
    μ = φ * (1 - F) - (φ + βF) * (d₀ + d₁ * F) - f₀ ↔
      F = (φ - (φ + βF) * d₀ - f₀) / (φ + (φ + βF) * d₁) +
        (-1 / (φ + (φ + βF) * d₁)) * μ := by
  have hlin : φ * (1 - F) - (φ + βF) * (d₀ + d₁ * F) - f₀ =
      (φ - (φ + βF) * d₀ - f₀) - (φ + (φ + βF) * d₁) * F := by ring
  rw [hlin]
  constructor
  · intro h
    have h1 : (φ + (φ + βF) * d₁) * F = (φ - (φ + βF) * d₀ - f₀) - μ := by linarith
    field_simp [hdenom]
    linarith
  · intro h
    have h1 : (φ + (φ + βF) * d₁) * F = (φ - (φ + βF) * d₀ - f₀) - μ := by
      calc (φ + (φ + βF) * d₁) * F
          = (φ + (φ + βF) * d₁) * ((φ - (φ + βF) * d₀ - f₀) / (φ + (φ + βF) * d₁) +
              (-1 / (φ + (φ + βF) * d₁)) * μ) := by rw [h]
        _ = (φ - (φ + βF) * d₀ - f₀) - μ := by field_simp [hdenom]; ring
    linarith

/-- Upper linear `\mu`-regime (`F > F^*`, Appendix D lines 828-835): substituting
`\overline{B}(F) = \tilde{d}_0 + \tilde{d}_1 (F - 1)` and `\Phi_F = f_1` yields the `F`-intercept
`(\varphi - (\varphi + \beta_F)(\tilde{d}_0 - \tilde{d}_1) - f_1) / (\varphi + (\varphi + \beta_F)
\tilde{d}_1)` and slope `-1 / (\varphi + (\varphi + \beta_F) \tilde{d}_1)`. -/
theorem upperLinearRegime_forest_formula {φ βF d₀Tilde d₁Tilde f₁ μ F : ℝ}
    (hdenom : φ + (φ + βF) * d₁Tilde ≠ 0) :
    μ = φ * (1 - F) - (φ + βF) * (d₀Tilde + d₁Tilde * (F - 1)) - f₁ ↔
      F = (φ - (φ + βF) * (d₀Tilde - d₁Tilde) - f₁) / (φ + (φ + βF) * d₁Tilde) +
        (-1 / (φ + (φ + βF) * d₁Tilde)) * μ := by
  have hlin : φ * (1 - F) - (φ + βF) * (d₀Tilde + d₁Tilde * (F - 1)) - f₁ =
      (φ - (φ + βF) * (d₀Tilde - d₁Tilde) - f₁) - (φ + (φ + βF) * d₁Tilde) * F := by ring
  rw [hlin]
  constructor
  · intro h
    have h1 : (φ + (φ + βF) * d₁Tilde) * F = (φ - (φ + βF) * (d₀Tilde - d₁Tilde) - f₁) - μ := by
      linarith
    field_simp [hdenom]
    linarith
  · intro h
    have h1 : (φ + (φ + βF) * d₁Tilde) * F = (φ - (φ + βF) * (d₀Tilde - d₁Tilde) - f₁) - μ := by
      calc (φ + (φ + βF) * d₁Tilde) * F
          = (φ + (φ + βF) * d₁Tilde) *
              ((φ - (φ + βF) * (d₀Tilde - d₁Tilde) - f₁) / (φ + (φ + βF) * d₁Tilde) +
                (-1 / (φ + (φ + βF) * d₁Tilde)) * μ) := by rw [h]
        _ = (φ - (φ + βF) * (d₀Tilde - d₁Tilde) - f₁) - μ := by field_simp [hdenom]; ring
    linarith

end Papers.arxiv_2505_01149
